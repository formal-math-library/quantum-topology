/-
The corners round which a path on a trivalent lattice turns.
-/
import Canon.Lemmas.CombinatorialMap.Trivalent
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup

/-!
# The corners of a path on a trivalent lattice

A path on a trivalent ribbon graph is given by the darts through which it comes to its vertices. If
it runs along no edge twice, then it passes no vertex twice. So at each vertex there is one corner
between the two legs that the path uses.

## Main results

* `FurtherNotions.BoundaryStrings.EdgePath.exists_corners`: the corners round which a path turns.
-/

open CombinatorialMapB

namespace FurtherNotions.BoundaryStrings.EdgePath

variable {D V E F : Type*} [Finite D] {Γ : CombinatorialMapB D V E F}

/-- The corner after the dart `c (Γ.vert d)` is the one between the dart `d` and the other end of
the dart `f`. -/
def TurnsAt (Γ : CombinatorialMapB D V E F) (c : V → D) (d f : D) : Prop :=
  d = c (Γ.vert d) ∧ Γ.flip f = Γ.rot d ∨
    Γ.flip f = c (Γ.vert (Γ.flip f)) ∧ d = Γ.rot (Γ.flip f)

/-- A path that runs along no edge twice passes no vertex twice. -/
private theorem eq_of_vert_eq (hΓ : Γ.IsTrivalent) {n : ℕ} {a : ℕ → D}
    (hstep : ∀ i ≤ n, Γ.vert (Γ.flip (a (i + 1))) = Γ.vert (a i) ∧ Γ.flip (a (i + 1)) ≠ a i)
    (honce : ∀ i ≤ n, ∀ j ≤ n, Γ.edge (a i) = Γ.edge (a j) → i = j)
    (hend : a (n + 1) = a 0 ∨ ∀ i ≤ n, Γ.edge (a i) ≠ Γ.edge (a (n + 1)))
    {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (h : Γ.vert (a i) = Γ.vert (a j)) : i = j := by
  wlog hij : i < j generalizing i j
  · rcases lt_trichotomy i j with h' | h' | h'
    · exact this hi hj h h'
    · exact h'
    · exact (this hj hi h.symm h').symm
  have hlast {k : ℕ} (hk : k ≤ n) (h' : Γ.edge (a k) = Γ.edge (a (j + 1))) :
      k = j + 1 ∨ k = 0 ∧ a (j + 1) = a 0 := by
    rcases hj.lt_or_eq with hj' | rfl
    · exact .inl (honce _ hk _ hj' h')
    · rcases hend with h2 | h2
      · exact .inr ⟨honce _ hk _ (Nat.zero_le _) (h'.trans (by rw [h2])), h2⟩
      · exact (h2 k hk h').elim
  refine (hΓ.not_four_distinct h.symm (hstep i hi).1 ((hstep j hj).1.trans h.symm)
    (fun h' => hij.ne (honce _ hi _ hj (by rw [h']))) (hstep i hi).2.symm (fun h' => ?_)
    (fun h' => ?_) (hstep j hj).2.symm fun h' => ?_).elim
  · rcases hlast hi (by rw [h', Γ.edge_flip_apply]) with h3 | ⟨rfl, h3⟩
    · omega
    · exact Γ.flip_ne _ (h'.trans (by rw [h3])).symm
  · rw [honce (i + 1) (by omega) _ hj (by rw [h', Γ.edge_flip_apply])] at h'
    exact Γ.flip_ne _ h'.symm
  · have h5 : a (i + 1) = a (j + 1) := Γ.flip.injective h'
    rcases hlast (k := i + 1) (by omega) (by rw [h5]) with h6 | ⟨h6, -⟩ <;> omega

/-- The corners round which a path turns, for a path given as a function. -/
private theorem exists_turnsAt (hΓ : Γ.IsTrivalent) {n : ℕ} {a : ℕ → D}
    (hstep : ∀ i ≤ n, Γ.vert (Γ.flip (a (i + 1))) = Γ.vert (a i) ∧ Γ.flip (a (i + 1)) ≠ a i)
    (honce : ∀ i ≤ n, ∀ j ≤ n, Γ.edge (a i) = Γ.edge (a j) → i = j)
    (hend : a (n + 1) = a 0 ∨ ∀ i ≤ n, Γ.edge (a i) ≠ Γ.edge (a (n + 1))) :
    ∃ c : V → D, (∀ v, Γ.vert (c v) = v) ∧ ∀ i ≤ n, TurnsAt Γ c (a i) (a (i + 1)) := by
  have key (v : V) : ∃ d, Γ.vert d = v ∧ ∀ i ≤ n, Γ.vert (a i) = v →
      a i = d ∧ Γ.flip (a (i + 1)) = Γ.rot (a i) ∨
        Γ.flip (a (i + 1)) = d ∧ a i = Γ.rot (Γ.flip (a (i + 1))) := by
    by_cases h : ∃ i ≤ n, Γ.vert (a i) = v
    · obtain ⟨i, hi, rfl⟩ := h
      have hu {j} (hj : j ≤ n) (h : Γ.vert (a j) = Γ.vert (a i)) : j = i :=
        eq_of_vert_eq hΓ hstep honce hend hj hi h
      rcases hΓ.eq_or_eq_or_eq_of_vert_eq (hstep i hi).1 with h | h | h
      · exact ((hstep i hi).2 h).elim
      · exact ⟨a i, rfl, fun j hj h' => by obtain rfl := hu hj h'; exact .inl ⟨rfl, h⟩⟩
      · refine ⟨_, (hstep i hi).1, fun j hj h' => ?_⟩
        obtain rfl := hu hj h'
        exact .inr ⟨rfl, by rw [h, hΓ.rot_rot_rot]⟩
    · obtain ⟨d, hd⟩ := Γ.vert_surjective v
      exact ⟨d, hd, fun i hi h' => (h ⟨i, hi, h'⟩).elim⟩
  choose c h1 h2 using key
  refine ⟨c, h1, fun i hi => ?_⟩
  rw [TurnsAt, (hstep i hi).1]
  exact h2 _ i hi rfl

variable {x y : D × Bool} {l : List (D × Bool)}

/-- A path that runs along no edge twice does not turn back. -/
private theorem isChain_flip_ne
    (h₁ : (x :: (l ++ [y])).IsChain fun z w => Γ.vert (Γ.flip w.1) = Γ.vert z.1)
    (h₂ : ((x :: l).map fun z => Γ.edge z.1).Nodup)
    (h₃ : y = x ∨ ∀ z ∈ x :: l, Γ.edge z.1 ≠ Γ.edge y.1) :
    (x :: (l ++ [y])).IsChain fun z w =>
      Γ.vert (Γ.flip w.1) = Γ.vert z.1 ∧ Γ.flip w.1 ≠ z.1 := by
  have he (z w : D × Bool) (h : Γ.flip w.1 = z.1) : Γ.edge z.1 = Γ.edge w.1 := by
    rw [← h, Γ.edge_flip_apply]
  have h₄ : ((x :: l) ++ [y]).IsChain fun z w => Γ.flip w.1 ≠ z.1 := by
    refine List.isChain_append.2 ⟨((List.pairwise_map.1 h₂).isChain).imp fun z w h h' =>
      h (he z w h'), List.isChain_singleton _, fun z hz w hw h => ?_⟩
    obtain rfl : y = w := by simpa using hw
    have hz' := List.mem_of_getLast? hz
    rcases h₃ with rfl | h₃
    · obtain rfl := List.inj_on_of_nodup_map h₂ hz' List.mem_cons_self (he z y h)
      exact Γ.flip_ne _ h
    · exact h₃ z hz' (he z y h)
  exact List.isChain_iff_getElem.2 fun i hi => ⟨h₁.getElem i hi, h₄.getElem i hi⟩

/-- **The corners of a path.** A path on a trivalent lattice is given by the darts through which it
comes to its vertices. If it runs along no edge twice, except that it may end on the edge on which
it starts, then there is one corner for each vertex, such that the path turns round these. -/
theorem exists_corners (hΓ : Γ.IsTrivalent)
    (h₁ : (x :: (l ++ [y])).IsChain fun z w => Γ.vert (Γ.flip w.1) = Γ.vert z.1)
    (h₂ : ((x :: l).map fun z => Γ.edge z.1).Nodup)
    (h₃ : y = x ∨ ∀ z ∈ x :: l, Γ.edge z.1 ≠ Γ.edge y.1) :
    ∃ c : V → D, (∀ v, Γ.vert (c v) = v) ∧
      ((x :: l).map Prod.fst ++ [y.1]).IsChain (TurnsAt Γ c) := by
  let L := x :: (l ++ [y])
  have hL : L.length = l.length + 2 := by simp [L]
  let a (i : ℕ) : D := if h : i < L.length then L[i].1 else x.1
  have ha (i : ℕ) (hi : i < L.length) : a i = L[i].1 := dif_pos hi
  have ha' (i : ℕ) (hi : i ≤ l.length) :
      a i = ((x :: l)[i]'(by simpa using Nat.lt_succ_of_le hi)).1 := by
    rw [ha i (by omega)]
    exact congrArg Prod.fst (List.getElem_append_left (as := x :: l) (bs := [y]) _)
  have hy : a (l.length + 1) = y.1 := by
    rw [ha _ (by omega)]
    exact congrArg Prod.fst (List.getElem_concat_length (l := x :: l) rfl _)
  obtain ⟨c, hc, h⟩ := exists_turnsAt hΓ (n := l.length) (a := a) (fun i hi => by
      rw [ha i (by omega), ha (i + 1) (by omega)]
      exact (isChain_flip_ne h₁ h₂ h₃).getElem i (show i + 1 < L.length by omega))
    (fun i hi j hj h => by
      rw [ha' i hi, ha' j hj] at h
      refine (h₂.getElem_inj_iff (hi := by simpa using Nat.lt_succ_of_le hi)
        (hj := by simpa using Nat.lt_succ_of_le hj)).1 ?_
      simpa only [List.getElem_map] using h) (by
      rw [hy]
      refine h₃.imp (fun h => by rw [h]; rfl) fun h i hi => ?_
      rw [ha' i hi]
      exact h _ (List.getElem_mem _))
  refine ⟨c, hc, ?_⟩
  have hm : (x :: l).map Prod.fst ++ [y.1] = L.map Prod.fst := by simp [L]
  rw [hm, List.isChain_iff_getElem]
  intro i hi
  have hi' : i + 1 < L.length := by simpa using hi
  have h4 := h i (by omega)
  rw [ha i (by omega), ha (i + 1) (by omega)] at h4
  simpa only [List.getElem_map] using h4

end FurtherNotions.BoundaryStrings.EdgePath
