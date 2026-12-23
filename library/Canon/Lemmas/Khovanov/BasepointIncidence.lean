/-
Multiplication by `x` at a point of a diagram commutes with the edges of the cube.
-/
import Canon.Lemmas.Khovanov.Incidence

/-!
# The incidence numbers and the variable of a point

For a point `e` of a diagram, multiplication by `x` of the label of the circle through `e`
commutes with every edge of the cube of resolutions: along a merge because the product is that
of a commutative algebra, along a split because `Δ` is a map of modules over it.  Here this is
stated for the incidence numbers, between enhanced states with the label at `e` changed.

## Main results

* `KhovanovB.CubeCommutes.edgeCoeff_update_mark`: the statement for one edge.
* `KhovanovB.incidence_update_mark`: the statement for the Khovanov differential of a diagram.
-/

namespace KhovanovB

namespace CubeCommutes

variable {X A B : Type*} [Fintype X] [DecidableEq A] [DecidableEq B]

/-- One edge of the cube commutes with multiplication by `x` at the point `e`: changing the label
at `e` from `x` to `1` in the target and changing it from `1` to `x` in the source give equal
coefficients. -/
theorem edgeCoeff_update_mark {f : X → A} {g : X → B} {p q : X} (h : MergeOrSplit f g p q)
    (e : X) (ℓ : A → Bool) (ℓ' : B → Bool) :
    (if ℓ' (g e) = true then
        edgeCoeff f g p q mulCoeff comulCoeff ℓ (Function.update ℓ' (g e) false) else 0) =
      if ℓ (f e) = false then
        edgeCoeff f g p q mulCoeff comulCoeff (Function.update ℓ (f e) true) ℓ' else 0 := by
  classical
  have hval : ∀ a b c : Bool, ((if c = true then mulCoeff a b false else 0) =
      if a = false then mulCoeff true b c else 0) ∧
      ((if c = true then mulCoeff a b false else 0) =
      if b = false then mulCoeff a true c else 0) ∧
      ((if b = true then comulCoeff a false c else 0) =
      if a = false then comulCoeff true b c else 0) ∧
      ((if c = true then comulCoeff a b false else 0) =
      if a = false then comulCoeff true b c else 0) := by decide
  by_cases hon : f e = f p ∨ f e = f q
  · -- the point lies on a circle at the crossing
    have hoff : ∀ z, f z ≠ f p → f z ≠ f q → g z ≠ g e ∧ f z ≠ f e := by
      intro z hz hz'
      have hfz : f z ≠ f e := by
        rcases hon with h1 | h1 <;> rw [h1] <;> assumption
      refine ⟨fun hg => ?_, hfz⟩
      rcases h with R | R
      · rcases (R.2.2 z e).1 hg with h2 | ⟨h2, -⟩
        · exact hfz h2
        · exact h2.elim hz hz'
      · exact hfz (R.of_fine_eq hg)
    have hcompat : (∀ z, f z ≠ f p → f z ≠ f q →
        Function.update ℓ' (g e) false (g z) = ℓ (f z)) ↔
        ∀ z, f z ≠ f p → f z ≠ f q → ℓ' (g z) = ℓ (f z) :=
      forall₃_congr fun z hz hz' => by rw [Function.update_of_ne (hoff z hz hz').1]
    have hcompat' : (∀ z, f z ≠ f p → f z ≠ f q →
        ℓ' (g z) = Function.update ℓ (f e) true (f z)) ↔
        ∀ z, f z ≠ f p → f z ≠ f q → ℓ' (g z) = ℓ (f z) :=
      forall₃_congr fun z hz hz' => by rw [Function.update_of_ne (hoff z hz hz').2]
    unfold edgeCoeff
    simp only [hcompat, hcompat']
    by_cases hC : ∀ z, f z ≠ f p → f z ≠ f q → ℓ' (g z) = ℓ (f z)
    · simp only [if_pos hC]
      by_cases he : f p = f q
      · have R := h.split he
        have hfe : f e = f p := hon.elim id fun h1 => h1.trans he.symm
        simp only [if_pos he, hfe, Function.update_self]
        rcases (R.coarse_eq_iff e).1 hfe with h2 | h2
        · simp only [h2, Function.update_self, Function.update_of_ne (Ne.symm R.1)]
          exact (hval _ _ _).2.2.1
        · simp only [h2, Function.update_self, Function.update_of_ne R.1]
          exact (hval _ _ _).2.2.2
      · have R := h.merge he
        have hge : g e = g p := (R.coarse_eq_iff e).2 hon
        simp only [if_neg he, hge, Function.update_self]
        rcases hon with h2 | h2
        · simp only [h2, Function.update_self, Function.update_of_ne (Ne.symm he)]
          exact (hval _ _ _).1
        · simp only [h2, Function.update_self, Function.update_of_ne he]
          exact (hval _ _ _).2.1
    · simp only [if_neg hC, ite_self]
  · -- the circle of the point does not pass through the crossing
    rw [not_or] at hon
    have hiff : ∀ z, g z = g e ↔ f z = f e := by
      intro z
      rcases h with R | R
      · constructor
        · intro hg
          rcases (R.2.2 z e).1 hg with h2 | ⟨-, h2⟩
          · exact h2
          · exact absurd h2 (not_or.2 hon)
        · exact R.of_fine_eq
      · refine ⟨R.of_fine_eq, fun hf => ?_⟩
        rcases (R.2.2 z e).1 hf with h2 | ⟨-, h2⟩
        · exact h2
        · exact absurd ((R.coarse_eq_iff e).2 h2) hon.1
    have hgp : g p ≠ g e := fun h1 => hon.1 ((hiff p).1 h1).symm
    have hgq : g q ≠ g e := fun h1 => hon.2 ((hiff q).1 h1).symm
    unfold edgeCoeff
    simp only [Function.update_of_ne hgp, Function.update_of_ne hgq,
      Function.update_of_ne (Ne.symm hon.1), Function.update_of_ne (Ne.symm hon.2)]
    rw [← ite_and, ← ite_and]
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨hy, hC⟩
      refine ⟨?_, fun z hz hz' => ?_⟩
      · have := hC e hon.1 hon.2
        rwa [Function.update_self, eq_comm] at this
      · by_cases hz'' : f z = f e
        · rw [hz'', Function.update_self, (hiff z).2 hz'', hy]
        · have := hC z hz hz'
          rw [Function.update_of_ne (mt (hiff z).1 hz'')] at this
          rw [Function.update_of_ne hz'', this]
    · rintro ⟨hx, hC⟩
      refine ⟨?_, fun z hz hz' => ?_⟩
      · have := hC e hon.1 hon.2
        rwa [Function.update_self] at this
      · by_cases hz'' : f z = f e
        · rw [(hiff z).2 hz'', Function.update_self, hz'', hx]
        · have := hC z hz hz'
          rw [Function.update_of_ne hz''] at this
          rw [Function.update_of_ne (mt (hiff z).1 hz''), this]

end CubeCommutes

open Diagram

/-- The Khovanov differential commutes with multiplication by `x` at the arc `a`: changing the
label of the circle through `a` from `x` to `1` in the target and changing it from `1` to `x` in
the source give equal incidence numbers. -/
theorem incidence_update_mark (D : PD) (a : D.Edge) (x y : EnhancedState D) :
    (if y.label (D.circleOf y.state a) = true then
        incidence D x ⟨y.state, Function.update y.label (D.circleOf y.state a) false⟩ else 0) =
      if x.label (D.circleOf x.state a) = false then
        incidence D ⟨x.state, Function.update x.label (D.circleOf x.state a) true⟩ y else 0 := by
  rw [incidence_eq_planarCube D.isPlanar, incidence_eq_planarCube D.isPlanar]
  unfold PlanarCube.incidence
  rw [CubeCommutes.cubeIncidence_eq, CubeCommutes.cubeIncidence_eq]
  rw [Finset.ite_sum_zero, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold CubeCommutes.edgeEntry
  show _ = _
  by_cases hc : x.state c = false ∧ y.state = Function.update x.state c true
  · have hms : CubeCommutes.MergeOrSplit (D.circleOf x.state) (D.circleOf y.state)
        (D.edgeOf (c, 0)) (D.edgeOf (c, 2)) :=
      CubeCommutes.mergeOrSplit_of_forall D.circleOf (fun c => D.edgeOf (c, 0))
        (fun c => D.edgeOf (c, 2)) (fun s c hs => D.isPlanar.circleOf_merge_or_split s c hs)
        _ _ c hc.1 hc.2
    have key := CubeCommutes.edgeCoeff_update_mark hms a x.label y.label
    rw [← mul_ite_zero, ← mul_ite_zero]
    congr 1
    dsimp only [EnhancedState.equivSigma, Equiv.coe_fn_mk]
    simp only [hc.1, hc.2.symm, true_and, if_true]
    exact key
  · rw [← mul_ite_zero, ← mul_ite_zero]
    congr 1
    dsimp only [EnhancedState.equivSigma, Equiv.coe_fn_mk]
    erw [if_neg hc, if_neg hc, ite_self, ite_self]

end KhovanovB
