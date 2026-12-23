/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.TwistedModuli.ExtensionClasses
import Canon.Lemmas.FurtherProofs.TwistedModuli.GeneratedBundles
import Canon.Lemmas.FurtherProofs.TwistedModuli.UniformTwist
import Canon.Lemmas.FurtherProofs.TwistedModuli.UnimodularHoms
import Canon.Lemmas.FurtherProofs.UnitaryBundles.ChartPoints

/-!
# The bundles of all representations in one family of extensions

After a twist the bundles of all representations with the same holonomy around a point are generated
by global sections, so they are extensions of one line bundle by a trivial bundle.

## Main results

* `TwistedModuli.IsProjectiveFrame.exists_familyMatrix`
-/

noncomputable section

open Matrix UpperHalfPlane FlatConnection UnitaryBundles QuantumRep.SUn
open ClassicalLanglands.Picard (TwoChartCurve)
open FurtherProofs.LaszloSection
open LowDimensionalTopology.TwistedHodge (RelatorGroup)
open scoped MatrixGroups

namespace TwistedModuli

variable {g n : ℕ} {ζ : Subgroup.center (specialUnitaryGroup (Fin n) ℂ)}
  {j : RelatorGroup g →* SL(2, ℝ)} {C : TwoChartCurve ℂ} {U : Cover j C}
  {ρ₀ ρ : centralHolonomyVariety g _ ζ} {e₀ : {z // z ∉ U.D₀} → GL (Fin n) ℂ}
  {e₁ : {z // z ∉ U.D₁} → GL (Fin n) ℂ} {G : GL (Fin n) C.A}

/-- The frames over the second chart. -/
theorem IsProjectiveFrame.conj_eq (he : IsProjectiveFrame U ρ₀ e₀ e₁ G)
    (z : {z // z ∉ U.D₀ ∪ U.D₁}) (Y : Matrix (Fin n) (Fin n) C.A) :
    (e₁ ⟨z, fun h => z.2 (.inr h)⟩).1 * Y.map (U.v z) * (e₁ ⟨z, fun h => z.2 (.inr h)⟩)⁻¹.1 =
      (e₀ ⟨z, fun h => z.2 (.inl h)⟩).1 * (G.1 * Y * G⁻¹.1).map (U.v z) *
        (e₀ ⟨z, fun h => z.2 (.inl h)⟩)⁻¹.1 := by
  obtain ⟨r, hr⟩ := he.eq_smul z
  rw [conj_eq_of_eq_smul (b := e₀ ⟨z, fun h => z.2 (.inl h)⟩ *
    GeneralLinearGroup.map (U.v z).toRingHom G) hr, _root_.mul_inv_rev, ← map_inv, Matrix.map_mul,
    Matrix.map_mul]
  simp only [Units.val_mul, mul_assoc]
  rfl

/-- The composition of two endomorphisms in a frame. -/
theorem conj_mul_conj {E : Type*} [CommRing E] [Algebra ℂ E] (e : GL (Fin n) ℂ) (f : E →ₐ[ℂ] ℂ)
    (X Y : Matrix (Fin n) (Fin n) E) :
    e.1 * X.map f * e⁻¹.1 * (e.1 * Y.map f * e⁻¹.1) = e.1 * (X * Y).map f * e⁻¹.1 := by
  simp only [Matrix.map_mul, mul_assoc, Units.inv_mul_cancel_left]

/-- The determinant of an endomorphism in a frame. -/
theorem det_conj {E : Type*} [CommRing E] [Algebra ℂ E] (e : GL (Fin n) ℂ) (f : E →ₐ[ℂ] ℂ)
    (X : Matrix (Fin n) (Fin n) E) : (e.1 * X.map f * e⁻¹.1).det = f X.det := by
  rw [det_mul_right_comm, Units.mul_inv, Matrix.one_mul, AlgHom.map_det]
  rfl

/-- Homomorphisms that are equal have the same matrices. -/
theorem eq_of_mul_conj_eq {f X Y : Matrix (Fin n) (Fin n) ℂ} (hf : f.det = 1) {e : GL (Fin n) ℂ}
    (h : f * (e.1 * X * e⁻¹.1) = f * (e.1 * Y * e⁻¹.1)) : X = Y :=
  e.isUnit.mul_left_cancel <| e⁻¹.isUnit.mul_right_cancel <|
    ((isUnit_iff_isUnit_det f).2 (hf ▸ isUnit_one)).mul_left_cancel h

/-- The values on the overlap of functions on the first chart. -/
theorem map_i₀ (z : {z // z ∉ U.D₀ ∪ U.D₁}) (X : Matrix (Fin n) (Fin n) C.A₀) :
    X.map (U.v₀ ⟨z, fun h => z.2 (.inl h)⟩) = (X.map C.i₀).map (U.v z) :=
  Matrix.ext fun _ _ => (U.apply_i₀ z _).symm

/-- The values on the overlap of functions on the second chart. -/
theorem map_i₁ (z : {z // z ∉ U.D₀ ∪ U.D₁}) (X : Matrix (Fin n) (Fin n) C.A₁) :
    X.map (U.v₁ ⟨z, fun h => z.2 (.inr h)⟩) = (X.map C.i₁).map (U.v z) :=
  Matrix.ext fun _ _ => (U.apply_i₁ z _).symm

/-- A matrix that glues an isomorphic bundle. -/
theorem IsTwistedFlat.of_mul_eq (he : IsProjectiveFrame U ρ₀ e₀ e₁ G)
    {M M' : Matrix (Fin n) (Fin n) C.A} (h : IsTwistedFlat U ρ₀ e₀ G ρ M)
    {u₀ : Matrix (Fin n) (Fin n) C.A₀} {u₁ : Matrix (Fin n) (Fin n) C.A₁} (h₀ : u₀.det = 1)
    (h₁ : u₁.det = 1) (hu : M * u₁.map C.i₁ = u₀.map C.i₀ * M') :
    IsTwistedFlat U ρ₀ e₀ G ρ M' := by
  obtain ⟨f₀, f₁, hf₀, hf₁, hd₀, hd₁, hf⟩ := h
  refine ⟨_, _, hf₀.mul (he.isScalarFrame₀.isFlatHom U.isChart₀ u₀),
    hf₁.mul (he.isScalarFrame₁.isFlatHom U.isChart₁ u₁), fun z => ?_, fun z => ?_, fun z => ?_⟩
  · rw [det_mul, hd₀, det_conj, h₀, map_one, one_mul]
  · rw [det_mul, hd₁, det_conj, h₁, map_one, one_mul]
  · rw [map_i₀, map_i₁, he.conj_eq, hf, mul_assoc (f₀ _), mul_assoc (f₀ _), conj_mul_conj,
      conj_mul_conj]
    congr 4
    rw [← mul_assoc, ← mul_assoc, Units.inv_mul_cancel_right, hu, mul_assoc]

/-- The matrices of homomorphisms over the charts. -/
theorem IsProjectiveFrame.exists_map_eq (he : IsProjectiveFrame U ρ₀ e₀ e₁ G)
    {M : Matrix (Fin n) (Fin n) C.A} {f₀ F₀ : {z // z ∉ U.D₀} → Matrix (Fin n) (Fin n) ℂ}
    {f₁ F₁ : {z // z ∉ U.D₁} → Matrix (Fin n) (Fin n) ℂ} (hf₀ : IsFlatHom j ρ₀ ρ f₀)
    (hf₁ : IsFlatHom j ρ₀ ρ f₁) (hd₀ : ∀ z, (f₀ z).det = 1) (hd₁ : ∀ z, (f₁ z).det = 1)
    (hf : ∀ z : {z // z ∉ U.D₀ ∪ U.D₁}, f₁ ⟨z, fun h => z.2 (.inr h)⟩ =
      f₀ ⟨z, fun h => z.2 (.inl h)⟩ * ((e₀ ⟨z, fun h => z.2 (.inl h)⟩).1 *
        (M * G⁻¹.1).map (U.v z) * (e₀ ⟨z, fun h => z.2 (.inl h)⟩)⁻¹.1))
    (hF₀ : IsFlatHom j ρ₀ ρ F₀) (hF₁ : IsFlatHom j ρ₀ ρ F₁)
    (hF : ∀ z : {z // z ∉ U.D₀ ∪ U.D₁}, F₁ ⟨z, fun h => z.2 (.inr h)⟩ =
      F₀ ⟨z, fun h => z.2 (.inl h)⟩ * ((e₀ ⟨z, fun h => z.2 (.inl h)⟩).1 *
        G⁻¹.1.map (U.v z) * (e₀ ⟨z, fun h => z.2 (.inl h)⟩)⁻¹.1)) :
    ∃ (X : Matrix (Fin n) (Fin n) C.A₀) (Y : Matrix (Fin n) (Fin n) C.A₁),
      X.map C.i₀ = M * Y.map C.i₁ ∧
        (∀ z, F₀ z = f₀ z * ((e₀ z).1 * X.map (U.v₀ z) * (e₀ z)⁻¹.1)) ∧
          ∀ z, F₁ z = f₁ z * ((e₁ z).1 * Y.map (U.v₁ z) * (e₁ z)⁻¹.1) := by
  obtain ⟨X, hX⟩ := he.isScalarFrame₀.exists_eq_conj U.isChart₀ ((hf₀.inv hd₀).mul hF₀)
  obtain ⟨Y, hY⟩ := he.isScalarFrame₁.exists_eq_conj U.isChart₁ ((hf₁.inv hd₁).mul hF₁)
  have hX' (z) : F₀ z = f₀ z * ((e₀ z).1 * X.map (U.v₀ z) * (e₀ z)⁻¹.1) := by
    rw [← hX, mul_nonsing_inv_cancel_left _ _ (hd₀ z ▸ isUnit_one)]
  have hY' (z) : F₁ z = f₁ z * ((e₁ z).1 * Y.map (U.v₁ z) * (e₁ z)⁻¹.1) := by
    rw [← hY, mul_nonsing_inv_cancel_left _ _ (hd₁ z ▸ isUnit_one)]
  have h1 : X.map C.i₀ * G⁻¹.1 = M * Y.map C.i₁ * G⁻¹.1 := by
    refine Matrix.ext fun a b => U.isChart.eq_of_forall fun z => ?_
    have h1 := hF z
    rw [hX', hY', hf, map_i₀, map_i₁, he.conj_eq, mul_assoc (f₀ _), mul_assoc (f₀ _), conj_mul_conj,
      conj_mul_conj] at h1
    have h2 := eq_of_mul_conj_eq (hd₀ _) h1
    rw [← mul_assoc, ← mul_assoc, Units.inv_mul_cancel_right] at h2
    exact congrFun₂ h2.symm a b
  exact ⟨X, Y, G⁻¹.isUnit.mul_right_cancel h1, hX', hY'⟩

variable {m : ℕ} {ζ : Subgroup.center (specialUnitaryGroup (Fin (m + 1)) ℂ)}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} {U : Cover (mirrorHom h) C}
  {ρ₀ : centralHolonomyVariety g _ ζ} {e₀ : {z // z ∉ U.D₀} → GL (Fin (m + 1)) ℂ}
  {e₁ : {z // z ∉ U.D₁} → GL (Fin (m + 1)) ℂ} {G : GL (Fin (m + 1)) C.A}

/-- **The bundles of all representations are members of one family** of extensions, after a twist
by a power of the coordinate. -/
theorem IsProjectiveFrame.exists_familyMatrix (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (he : IsProjectiveFrame U ρ₀ e₀ e₁ G) :
    ∃ (G : GL (Fin (m + 1)) C.A) (N : ℕ) (w : Fin N → C.A), IsProjectiveFrame U ρ₀ e₀ e₁ G ∧
      IsComplementBasis G.1.det w ∧ ∀ ρ : centralHolonomyVariety g _ ζ, ∃ v,
        IsGenerated (familyMatrix G.1.det w v) ∧
          IsTwistedFlat U ρ₀ e₀ G ρ (familyMatrix G.1.det w v) := by
  have := C.finiteType₀
  have := C.finiteType₁
  have hj := isProperCocompact_mirrorHom hg hh
  obtain ⟨G, he, hG⟩ := he.exists_twist hg hh
  have hG' := (isUnit_iff_isUnit_det G.1).1 G.isUnit
  obtain ⟨N, w, hw⟩ := exists_isComplementBasis hG'
  refine ⟨G, N, w, he, hw, fun ρ => ?_⟩
  have hs₀ := U.isChart₀.surjective hj
  have hs₁ := U.isChart₁.surjective hj
  obtain ⟨f₀, hf₀, hd₀⟩ := he.isScalarFrame₀.exists_isFlatHom_det_eq_one hg hh U.isChart₀ hs₀ ρ
  obtain ⟨f₁, hf₁, hd₁⟩ := he.isScalarFrame₁.exists_isFlatHom_det_eq_one hg hh U.isChart₁ hs₁ ρ
  have hD₀ : U.D₀ ⊆ U.D₀ ∪ U.D₁ := Set.subset_union_left
  have hD₁ : U.D₁ ⊆ U.D₀ ∪ U.D₁ := Set.subset_union_right
  obtain ⟨X, hX⟩ := (he.isScalarFrame₀.restrict hD₀).exists_eq_conj U.isChart
    (((hf₀.inv hd₀).restrict hD₀).mul (hf₁.restrict hD₁))
  have hX' : X.det = 1 := U.isChart.eq_of_forall fun z => by
    rw [← det_conj, ← hX, det_mul, det_nonsing_inv, hd₀, hd₁, map_one, Ring.inverse_one, one_mul]
  have hf (z : {z // z ∉ U.D₀ ∪ U.D₁}) : f₁ ⟨z, fun h => z.2 (.inr h)⟩ =
      f₀ ⟨z, fun h => z.2 (.inl h)⟩ * ((e₀ ⟨z, fun h => z.2 (.inl h)⟩).1 *
        (X * G.1 * G⁻¹.1).map (U.v z) * (e₀ ⟨z, fun h => z.2 (.inl h)⟩)⁻¹.1) := by
    rw [Units.mul_inv_cancel_right, ← hX, mul_nonsing_inv_cancel_left _ _ (hd₀ _ ▸ isUnit_one)]
  have hM : (X * G.1).det = G.1.det := by rw [det_mul, hX', one_mul]
  have hgen : IsGenerated (X * G.1) := by
    refine ⟨fun x u => ?_, fun x u => ?_⟩
    · obtain ⟨z, rfl⟩ := hs₀ x
      obtain ⟨F₀, F₁, hF₀, hF₁, hz, hF⟩ :=
        (hG ρ).1 z (f₀ z * ((e₀ z).1 * of (fun a _ => u a) * (e₀ z)⁻¹.1))
      obtain ⟨Y₀, Y₁, hY, hY₀, -⟩ := he.exists_map_eq hf₀ hf₁ hd₀ hd₁ hf hF₀ hF₁ hF
      refine ⟨(Y₀.col 0, Y₁.col 0), mem_globalSections.2 (congrArg (·.col 0) hY), ?_⟩
      exact congrArg (·.col 0) (eq_of_mul_conj_eq (hd₀ z) ((hY₀ z).symm.trans hz))
    · obtain ⟨z, rfl⟩ := hs₁ x
      obtain ⟨F₀, F₁, hF₀, hF₁, hz, hF⟩ :=
        (hG ρ).2 z (f₁ z * ((e₁ z).1 * of (fun a _ => u a) * (e₁ z)⁻¹.1))
      obtain ⟨Y₀, Y₁, hY, -, hY₁⟩ := he.exists_map_eq hf₀ hf₁ hd₀ hd₁ hf hF₀ hF₁ hF
      refine ⟨(Y₀.col 0, Y₁.col 0), mem_globalSections.2 (congrArg (·.col 0) hY), ?_⟩
      exact congrArg (·.col 0) (eq_of_mul_conj_eq (hd₁ z) ((hY₁ z).symm.trans hz))
  obtain ⟨v, S₀, S₁, hv⟩ := exists_isExtension_familyMatrix hgen (hM ▸ hG') (hM ▸ hw)
  rw [hM] at hv
  refine ⟨v, hv.isEquivalent.isGenerated hgen, ?_⟩
  obtain ⟨u₀, u₁, h₀, h₁, -, -, hu⟩ := hv
  exact IsTwistedFlat.of_mul_eq he ⟨f₀, f₁, hf₀, hf₁, hd₀, hd₁, hf⟩ h₀ h₁ hu

end TwistedModuli
