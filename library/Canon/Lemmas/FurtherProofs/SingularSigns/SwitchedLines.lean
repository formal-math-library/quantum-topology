/-
Operators over the cylinder whose terms are switched to complex linear ones.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ValueTerms

/-!
# Switched terms and complex linear operators

## Main results

* `FurtherProofs.Orbifold.SliceDatum.UnitForm.line_comp_jetStructure`: operators over the cylinder
  with complex linear terms are complex linear.
* `FurtherProofs.Orbifold.SliceDatum.UnitForm.switch`: the term `β` late and its complex linear
  part early.
-/

open scoped Manifold ContDiff Quaternion BoundedContinuousFunction Topology
open Set SingularInstanton MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold

set_option maxSynthPendingDepth 3

/-- Operators with varying terms are complex linear if the terms have the right commutator with the
complex structure. -/
private theorem comp_eq_comp {A L R : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedRing R] {U : (ℝ →ᵇ R) → L →L[ℝ] L}
    (hU : ∀ {b b' c : ℝ →ᵇ R}, (∀ t, c t = b t * b' t) → U c = U b ∘L U b')
    (hU' : ∀ b b', U (b + b') = U b + U b') {D D₀ j : A →L[ℝ] L} {J : A →L[ℝ] A} {p q : R}
    {b : ℝ →ᵇ R} (hD : D = D₀ + U b ∘L j) (hj : ∀ K, j (J K) = U (.const ℝ p) (j K))
    (hJ : ∀ K, D₀ (J K) = U (.const ℝ p) (D₀ K) + U (.const ℝ q) (j K))
    (h : ∀ t, p * b t - b t * p = q) : D ∘L J = U (.const ℝ p) ∘L D := by
  have h1 : U (.const ℝ q) + U b ∘L U (.const ℝ p) = U (.const ℝ p) ∘L U b := by
    rw [← hU (c := b * .const ℝ p) fun _ => rfl, ← hU']
    exact hU fun t => (sub_eq_iff_eq_add.1 (h t)).symm
  subst hD
  refine ContinuousLinearMap.ext fun K => ?_
  have h2 : U (.const ℝ q) (j K) + U b (U (.const ℝ p) (j K)) = U (.const ℝ p) (U b (j K)) :=
    DFunLike.congr_fun h1 (j K)
  simp [hj, hJ, add_assoc, h2]

namespace SliceDatum.UnitForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : SliceDatum I} (v : N.UnitForm)

/-- Operators over the cylinder with complex linear terms are complex linear. -/
theorem line_comp_jetStructure {c b : ℝ →ᵇ N.ZeroTerm}
    (hc : ∀ t, c t = v.complexPart (b t)) :
    N.line c ∘L v.jetStructure = v.lpStructure ∘L N.line c := by
  have h1 := line_add 0 c
  rw [zero_add] at h1
  exact comp_eq_comp (U := N.valueTerm) valueTerm_comp valueTerm_add h1 v.jetValue_jetStructure
    v.line_jetStructure fun t => (hc t).symm ▸ v.product_comp_complexPart (b t)

/-- The term `β` late and its complex linear part early. -/
def switch (β : N.ZeroTerm) : ℝ →ᵇ N.ZeroTerm :=
  .ofNormedAddCommGroup (fun t => (1 - Real.smoothTransition (-t)) • β +
      Real.smoothTransition (-t) • v.complexPart β) (by fun_prop) (‖β‖ + ‖v.complexPart β‖)
    fun t => by
      have h0 := Real.smoothTransition.nonneg (-t)
      have h1 := Real.smoothTransition.le_one (-t)
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_of_nonneg (by linarith)]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
      · rw [norm_smul, Real.norm_of_nonneg h0]
        exact mul_le_of_le_one_left (norm_nonneg _) h1

end SliceDatum.UnitForm

end FurtherProofs.Orbifold
