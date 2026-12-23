/-
All markings are reached by moving marks along their components.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkTurn
import Canon.Lemmas.FoamCategories.Kirby.Invariance.RegionSegments

/-!
# Markings differ by turns

Two ways once around a component differ by a rotation, as each segment has one successor.  So
any two markings of a framed tangle are joined by finitely many steps that move one mark along
one segment, and agree as soon as each such step does.

## Main results

* `FoamCat.TangleMarking.exists_isMarkTurn`: every mark moves along its first segment.
* `FoamCat.TangleMarking.exists_rotate_eq`: two ways round a component differ by a rotation.
* `FoamCat.TangleMarking.agree_of_forall_markTurn`: markings agree if those of one step do.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}

/-- The way of a component turned by one goes once around it. -/
theorem isCircuit_rotate_one (M : TangleMarking T) (c : Fin r) :
    IsCircuit T.layers c ((M.path c).rotate 1) := by
  obtain ⟨⟨hne, hnd, hseg, hchain⟩, hall⟩ := M.isCircuit c
  have hL := M.one_lt_length_path c
  refine ⟨⟨by simpa using hne, List.nodup_rotate.2 hnd, fun s hs => hseg s (List.mem_rotate.1 hs),
    ?_⟩, fun s σ h₁ h₂ => List.mem_rotate.2 (hall s σ h₁ h₂)⟩
  rcases hp : M.path c with _ | ⟨s, _ | ⟨s', w⟩⟩ <;> simp [hp] at hL
  rw [hp, List.take_one, List.head?_cons, Option.toList_some] at hchain
  rw [List.rotate_cons_succ, List.rotate_zero]
  simp only [List.cons_append, List.take_succ_cons, List.take_zero]
  obtain ⟨h₁, h₂⟩ := List.isChain_cons_cons.1 hchain
  refine List.IsChain.append h₂ (List.IsChain.singleton s') fun x hx y hy => ?_
  obtain rfl : s = x := by simpa [List.getLast?_cons, List.getLast?_append] using hx
  obtain rfl : s' = y := by simpa using hy
  exact h₁

/-- **A mark moves along its first segment.** -/
theorem exists_isMarkTurn (M : TangleMarking T) (c : Fin r) :
    ∃ M' : TangleMarking T, IsMarkTurn M M' c ∧ M'.path c = (M.path c).rotate 1 := by
  refine ⟨⟨Function.update M.path c ((M.path c).rotate 1), fun i => ?_⟩, ⟨?_, fun i hi => ?_⟩,
    by simp [path]⟩
  · rcases eq_or_ne i c with rfl | hi
    · simpa using M.isCircuit_rotate_one i
    · simpa [Function.update_of_ne hi] using M.isCircuit i
  · have := M.one_lt_length_path c
    simp [path, List.rotate_eq_drop_append_take (show 1 ≤ (M.1 c).length by exact this.le)]
  · simp [path, Function.update_of_ne hi]

/-- **Two ways round a component differ by a rotation.** -/
theorem exists_rotate_eq (M M' : TangleMarking T) (c : Fin r) :
    ∃ n, M'.path c = (M.path c).rotate n := by
  have hmem : ∀ (N N' : TangleMarking T) s, s ∈ N.path c → s ∈ N'.path c := fun N N' s hs => by
    obtain ⟨σ, hσ, hi⟩ := (N.isCircuit c).1.2.2.1 s hs
    exact (N'.isCircuit c).2 s σ hσ hi
  have hlen : (M'.path c).length = (M.path c).length :=
    ((List.perm_ext_iff_of_nodup (M'.isCircuit c).1.2.1 (M.isCircuit c).1.2.1).2
      fun s => ⟨hmem M' M s, hmem M M' s⟩).length_eq
  have hpos : 0 < (M'.path c).length := List.length_pos_iff.2 (M'.isCircuit c).1.1
  obtain ⟨n, hn, hs⟩ := List.getElem_of_mem (hmem M' M _ (List.getElem_mem hpos))
  refine ⟨n, List.ext_getElem (by simp [hlen]) fun x hx hx' => ?_⟩
  rw [List.getElem_rotate]
  induction x with
  | zero => simp [← hs, Nat.mod_eq_of_lt hn]
  | succ x ih =>
    have h' := M'.follows_path c (p := x) (q := x + 1) (by omega) hx (Or.inl rfl)
    rw [ih (by omega) (by simp; omega)] at h'
    refine follows_right_unique T.isPath h' (M.follows_path c (Nat.mod_lt _ (by omega))
      (Nat.mod_lt _ (by omega)) ?_)
    rw [show x + 1 + n = x + n + 1 by omega, ← Nat.mod_add_mod]
    rcases Nat.lt_or_ge ((x + n) % (M.path c).length + 1) (M.path c).length with h | h
    · exact Or.inl (Nat.mod_eq_of_lt h)
    · have e : (x + n) % (M.path c).length + 1 = (M.path c).length :=
        le_antisymm (Nat.mod_lt _ (by omega)) h
      exact Or.inr ⟨e, by rw [e, Nat.mod_self]⟩

variable {k : Type} [Field k]

/-- **Markings agree if those that differ by one step of a mark do.** -/
theorem agree_of_forall_markTurn
    (hturn : ∀ (M M' : TangleMarking T) (c : Fin r), M.IsMarkTurn M' c → Agree k M M')
    (M M' : TangleMarking T) : Agree k M M' := by
  have one : ∀ (c : Fin r) (n : ℕ) (N N' : TangleMarking T), (∀ i, i ≠ c → N'.path i = N.path i) →
      N'.path c = (N.path c).rotate n → Agree k N N' := by
    intro c n
    induction n with
    | zero =>
      intro N N' ho hc
      obtain rfl : N = N' := Subtype.ext <| funext fun i => by
        rcases eq_or_ne i c with rfl | hi
        exacts [((List.rotate_zero _).symm.trans hc.symm), (ho i hi).symm]
      exact Agree.refl N
    | succ n ih =>
      intro N N' ho hc
      obtain ⟨P, hP, hPc⟩ := N.exists_isMarkTurn c
      refine (hturn N P c hP).trans (ih P N' (fun i hi => by rw [ho i hi, hP.path_other i hi]) ?_)
      rw [hc, hPc, List.rotate_rotate, Nat.add_comm]
  have main : ∀ s : Finset (Fin r), ∀ N : TangleMarking T,
      (∀ i, i ∉ s → N.path i = M'.path i) → Agree k N M' := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro N h
      obtain rfl : N = M' := Subtype.ext <| funext fun i => h i (Finset.notMem_empty i)
      exact Agree.refl N
    | insert c s _ ih =>
      intro N h
      obtain ⟨n, hn⟩ := N.exists_rotate_eq M' c
      let P : TangleMarking T := ⟨Function.update N.path c (M'.path c), fun i => by
        rcases eq_or_ne i c with rfl | hi
        · simpa using M'.isCircuit i
        · simpa [Function.update_of_ne hi] using N.isCircuit i⟩
      refine (one c n N P (fun i hi => Function.update_of_ne hi _ _)
        ((Function.update_self c _ _).trans hn)).trans (ih P fun i hi => ?_)
      rcases eq_or_ne i c with rfl | hic
      · exact Function.update_self i _ _
      · exact (Function.update_of_ne hic _ _).trans (h i (by simp [hic, hi]))
  exact main Finset.univ M fun i hi => absurd (Finset.mem_univ i) hi

end TangleMarking

end FoamCat

end
