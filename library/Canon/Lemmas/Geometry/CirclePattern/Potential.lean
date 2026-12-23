/-
Potentials on the vertices away from a connected set of a combinatorial sphere.
-/
import Mathlib.Algebra.BigOperators.Pi
import Canon.Lemmas.Geometry.CirclePattern.Sphere

/-!
# Potentials away from a connected set of vertices

If a dart function closes up every face that misses a connected set `L` of vertices, then it is a
difference of a function on vertices on all darts between vertices outside `L`: the defects of
the other faces are carried away by a flow on the darts at `L`.

## Main results

* `CirclePattern.Sphere.exists_flow`: flows with given face sums.
* `CirclePattern.Sphere.exists_potential_off`: the potential.
-/

namespace CirclePattern

namespace Sphere

variable {V F : Type*} [Fintype V] [Fintype F] (S : Sphere V F) {A : Type*} [AddCommGroup A]

/-- A dart function supported on a reversal-closed set of darts realises every defect of total
zero on faces connected to `f₀` through that set. -/
theorem exists_flow [DecidableEq F] {N : Set (F × Fin 3)} (hN : ∀ d ∈ N, S.mate d ∈ N) (f₀ : F)
    {r : F → A} (hreach : ∀ f, r f ≠ 0 →
      Relation.ReflTransGen (fun a b => ∃ d ∈ N, d.1 = a ∧ (S.mate d).1 = b) f f₀)
    (hsum : ∑ f, r f = 0) :
    ∃ x : F × Fin 3 → A, (∀ d, x (S.mate d) = -x d) ∧ (∀ d, d ∉ N → x d = 0) ∧
      ∀ f, ∑ d : F × Fin 3 with d.1 = f, x d = r f := by
  classical
  let P : (F → A) → Prop := fun ρ => ∃ x : F × Fin 3 → A, (∀ d, x (S.mate d) = -x d) ∧
    (∀ d, d ∉ N → x d = 0) ∧ ∀ f, ∑ d : F × Fin 3 with d.1 = f, x d = ρ f
  have hzero : P 0 := ⟨0, by simp⟩
  have hadd : ∀ ρ ρ', P ρ → P ρ' → P (ρ + ρ') := by
    rintro ρ ρ' ⟨x, hx, hx', hx''⟩ ⟨y, hy, hy', hy''⟩
    exact ⟨x + y, fun d => by simp only [Pi.add_apply, hx, hy]; abel,
      fun d hd => by simp [hx' d hd, hy' d hd],
      fun f => by simp only [Pi.add_apply, Finset.sum_add_distrib, hx'', hy'']⟩
  have hedge : ∀ d ∈ N, ∀ a : A, P (Pi.single d.1 a - Pi.single (S.mate d).1 a) := by
    intro d hd a
    refine ⟨Pi.single d a - Pi.single (S.mate d) a, fun e => ?_, fun e he => ?_, fun f => ?_⟩
    · have h1 : S.mate e = d ↔ e = S.mate d :=
        ⟨fun h => by rw [← h, S.mate_mate], fun h => by rw [h, S.mate_mate]⟩
      have h2 : S.mate e = S.mate d ↔ e = d :=
        ⟨fun h => by rw [← S.mate_mate e, h, S.mate_mate], fun h => by rw [h]⟩
      simp only [Pi.sub_apply, Pi.single_apply, h1, h2, neg_sub]
    · have h1 : e ≠ d := fun h => he (h ▸ hd)
      have h2 : e ≠ S.mate d := fun h => he (h ▸ hN d hd)
      simp [h1, h2]
    · simp only [Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply, eq_comm (a := f),
        Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
  have hpath : ∀ f, Relation.ReflTransGen (fun a b => ∃ d ∈ N, d.1 = a ∧ (S.mate d).1 = b) f f₀ →
      ∀ a : A, P (Pi.single f a - Pi.single f₀ a) := by
    intro f hf
    induction hf using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun a => by simpa using hzero
    | head h _ ih =>
      obtain ⟨d, hd, rfl, rfl⟩ := h
      intro a
      have := hadd _ _ (hedge d hd a) (ih a)
      rwa [sub_add_sub_cancel] at this
  have hall : ∀ T : Finset F, P (∑ f ∈ T, (Pi.single f (r f) - Pi.single f₀ (r f))) := fun T =>
    Finset.sum_induction _ P hadd hzero fun f _ => by
      by_cases hf : r f = 0
      · simpa [hf] using hzero
      · exact hpath f (hreach f hf) _
  have heq : ∑ f, (Pi.single f (r f) - Pi.single f₀ (r f) : F → A) = r := by
    funext g
    simp only [Finset.sum_apply, Pi.sub_apply, Finset.sum_sub_distrib, Pi.single_apply,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    split_ifs <;> simp [hsum]
  exact heq ▸ hall Finset.univ

/-- Adjacent faces at darts that start at a vertex are connected through such darts. -/
theorem reflTransGen_of_tail_eq {L : Set V} {d e : F × Fin 3} (hd : S.tail d ∈ L)
    (h : S.tail d = S.tail e) :
    Relation.ReflTransGen
      (fun a b => ∃ c ∈ {c | S.tail c ∈ L ∨ S.head c ∈ L}, c.1 = a ∧ (S.mate c).1 = b)
      d.1 e.1 := by
  obtain ⟨n, rfl⟩ := S.cycle d e h
  clear h
  induction n with
  | zero => exact .refl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ih.tail ⟨_, Or.inl ?_, rfl, rfl⟩
    have : ∀ m, S.tail ((fun d => ((S.mate d).1, (S.mate d).2 + 1))^[m] d) = S.tail d := fun m => by
      induction m with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply']; exact (S.tail_rot _).trans ihm
    rwa [this]

/-- **Potentials away from a connected set.** If the faces without a corner in `L` close up, `L`
being connected by darts, the dart function is a difference on the darts missing `L`. -/
theorem exists_potential_off [DecidableEq V] [DecidableEq F] {L : Finset V}
    (hL : ∀ a ∈ L, ∀ b ∈ L, Relation.ReflTransGen
      (fun a b => ∃ d, S.tail d = a ∧ S.head d = b ∧ b ∈ L) a b)
    (hne : L.Nonempty) {w : F × Fin 3 → A} (hanti : ∀ d, w (S.mate d) = -w d)
    (htotal : ∑ d, w d = 0)
    (hsum : ∀ f, (∀ i, S.corner f i ∉ L) → ∑ d : F × Fin 3 with d.1 = f, w d = 0) :
    ∃ p : V → A, ∀ d, S.tail d ∉ L → S.head d ∉ L → w d = p (S.head d) - p (S.tail d) := by
  obtain ⟨l, hl⟩ := hne
  obtain ⟨d₀, hd₀⟩ := S.exists_corner l
  change S.tail d₀ = l at hd₀
  have : Nonempty F := ⟨d₀.1⟩
  set N : Set (F × Fin 3) := {c | S.tail c ∈ (L : Set V) ∨ S.head c ∈ (L : Set V)}
  have hN : ∀ d ∈ N, S.mate d ∈ N := fun d hd => by
    simpa [N, S.tail_mate, S.head_mate, or_comm] using hd
  have hvert : ∀ b, Relation.ReflTransGen
      (fun a b => ∃ d, S.tail d = a ∧ S.head d = b ∧ b ∈ L) l b → b ∈ L ∧ ∀ d, S.tail d = b →
      Relation.ReflTransGen (fun a b => ∃ c ∈ N, c.1 = a ∧ (S.mate c).1 = b) d.1 d₀.1 := by
    intro b hb
    induction hb with
    | refl =>
      exact ⟨hl, fun d hd => S.reflTransGen_of_tail_eq (L := (L : Set V)) (hd ▸ hl)
        (hd.trans hd₀.symm)⟩
    | tail _ h ih =>
      obtain ⟨c, hc1, hc2, hcL⟩ := h
      refine ⟨hcL, fun d hd => ?_⟩
      have h1 := S.reflTransGen_of_tail_eq (L := (L : Set V)) (d := d) (e := S.mate c) (hd ▸ hcL)
        (by rw [hd, S.tail_mate, hc2])
      refine h1.trans (Relation.ReflTransGen.head ⟨S.mate c, ?_, rfl, ?_⟩ (ih.2 c hc1))
      · exact Or.inl (by rw [S.tail_mate, hc2]; exact hcL)
      · rw [S.mate_mate]
  obtain ⟨x, hx, hx0, hxs⟩ := S.exists_flow hN d₀.1
    (r := fun f => -∑ d : F × Fin 3 with d.1 = f, w d)
    (fun f hf => by
      obtain ⟨i, hi⟩ : ∃ i, S.corner f i ∈ L := by
        by_contra hno
        push Not at hno
        exact hf (by simp [hsum f hno])
      exact (hvert _ (hL l hl _ hi)).2 (f, i) rfl)
    (by rw [Finset.sum_neg_distrib, Finset.sum_fiberwise, htotal, neg_zero])
  obtain ⟨p, hp⟩ := S.exists_vertexPotential (w := fun d => w d + x d)
    (fun d => by rw [hanti, hx]; abel)
    (fun f => by rw [Finset.sum_add_distrib, hxs, add_neg_cancel])
  refine ⟨p, fun d h1 h2 => ?_⟩
  rw [← hp d, hx0 d (by simp [N, h1, h2]), add_zero]

end Sphere

end CirclePattern
