/-
The gradients of the perturbations of a bifold are slice terms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Critical
import Canon.Lemmas.FurtherProofs.Orbifold.Official.CylinderTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Volume

/-!
# Perturbations of the Chern-Simons function of a bifold

The gradient of a finite sum of cylinder functions on the connections of a marked bundle over a
bifold is the gradient of a smooth slice term over the orbifold.

## Main result

* `FurtherProofs.Orbifold.Official.exists_isSmoothTerm`: the slice term.
-/

open scoped ContDiff NNReal ENNReal RealInnerProductSpace
open MeasureTheory InstantonWeb GaugeAnalysis
open FurtherProofs.InstantonKnot (AllAvoid)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [T2Space M] [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] {K : Set M}
  {A : BifoldAtlas 3 I M K} (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B : FrameOneForm A} {U w : Set M}
  (π : InstantonWeb.Perturbation A U w) (L : SpinLift P (U \ (K ∪ w)))

/-- A slice term with the function of a perturbation has the gradient of it, up to the factor of the
two products. -/
theorem isTermOf_smul (hB : P.IsConnection B) {Q : SliceTerm (quaternionBundle g ho hA hB)}
    (hQ : ∀ a, (quaternionBundle g ho hA hB).IsConnection a →
      Q.function a = π.eval L (B + ofForm g hA P a)) :
    IsTermOf g ho hA π L hB ((1 / 4 : ℝ) • Q) := fun B' hB' => by
  have hd := isOneForm_sub hB' hB
  have ha := isConnection_toForm g ho hA hB hd
  set a := toForm g hA (B' - B)
  set σ := ((1 / 4 : ℝ) • Q).toFun a
  have hσ : (quaternionBundle g ho hA hB).IsConnection σ := ((1 / 4 : ℝ) • Q).isConnection ha
  have hν := isOneForm_ofForm g ho hA hB hσ.1
  have hσν : toForm g hA (ofForm g hA P σ) = σ := toForm_ofForm g hA P hσ.2
  refine hσν.symm.trans (congrArg (toForm g hA)
    (gradient_eq_of_isGradient (π := π) (L := L) (B := B') (g := g)
      ⟨hν, fun i C hC hCr hCi b hb h0 => ?_⟩).symm)
  have hc := isConnection_toForm g ho hA hB hb
  have h1 := Q.hasDerivAt_function 0 (ha.line hc)
  have h2 (s : ℝ) : Q.function (a + s • toForm g hA b) = π.eval L (B' + s • b) := by
    rw [hQ _ ((ha.line hc).isConnection s), ← toForm_smul, ← toForm_add,
      ofForm_toForm g hA (isOneForm_add hd (isOneForm_smul s hb)), ← add_assoc, add_sub_cancel]
  simp only [h2] at h1
  refine h1.congr_deriv ?_
  have h3 := integral_inner_toForm g ho hA hB hν hb hC hCr hCi h0
  have h4 (p : Bifold A) : deriv (fun s : ℝ => (a + s • toForm g hA b) p) 0 = toForm g hA b p := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (toForm g hA b p)).const_add (a p)).deriv
  have h5 (p : Bifold A) : ⟪σ p, toForm g hA b p⟫ = 1 / 4 * ⟪Q.toFun a p, toForm g hA b p⟫ :=
    real_inner_smul_left _ _ _
  simp only [hσν, h5, integral_const_mul] at h3
  simp only [h4, zero_smul, add_zero]
  linarith

/-- **The gradient of a perturbation** is that of a smooth slice term.  Its majorant does not depend
on the values in a set which the solid tori avoid. -/
theorem exists_isSmoothTerm (hB : P.IsConnection B) :
    ∃ Q : SliceTerm (quaternionBundle g ho hA hB),
      (Q.IsSmoothTerm ∧ ∀ K', AllAvoid π K' → DependsOn Q.majorant.toFun K'ᶜ) ∧
        IsTermOf g ho hA π L hB Q :=
  let ⟨_, hQs, hQ⟩ := exists_sliceTerm_eval g ho hA hB L π
  ⟨_, ⟨SliceTerm.isSmoothTerm_ofField (hQs.1.smul _), fun K' hK' _ _ hf =>
    congrArg (((1 + ‖(1 / 4 : ℝ)‖₊ : ℝ≥0) : ℝ≥0∞) • ·) (hQs.2 K' hK' hf)⟩,
      isTermOf_smul g ho hA π L hB hQ⟩

end FurtherProofs.Orbifold.Official
