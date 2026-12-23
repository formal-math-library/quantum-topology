/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MainEquivalence.Groups.PointMatrix
import Canon.Lemmas.FurtherProofs.BasicBundle.GluedFamily
import Canon.Lemmas.FurtherProofs.TwistedModuli.FlatHoms
import Canon.Lemmas.FurtherProofs.UnitaryBundles.Isomorphisms
import Canon.Lemmas.FurtherProofs.UnitaryBundles.PolarFrames
import Canon.Lemmas.FurtherProofs.UnitaryBundles.SpecialLinear

/-!
# Flat bundles glued by a matrix

A bundle with trivial determinant on a curve with two charts is glued by a matrix of determinant
one.  It is the flat bundle of a representation if and only if the matrix is a quotient of flat
homomorphisms to the trivial bundle over the two charts.

## Main results

* `UnitaryBundles.Cover.isFlatAt_iff_of_isGluedBy`: any structure group.
* `TwistedModuli.isFlatAt_iff_exists_isFlatHom`: the special linear group.
-/

noncomputable section

open TensorProduct UpperHalfPlane HopfAlgebra FlatConnection QuantumRep.SUn FurtherTheory.Faithful
open HopfAlgebra.SpecialLinearFunctions UnitaryBundles
open LowDimensionalTopology.TwistedHodge (RelatorGroup)
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor)
open scoped MatrixGroups

namespace UnitaryBundles

variable {Γ : Type} [Group Γ] {j : Γ →* SL(2, ℝ)} {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  {K : Type} [Group K] {ι : K →* WithConv (A →ₐ[ℂ] ℂ)} {ρ : Γ →* K}

/-- A frame of the trivial torsor, read in a trivialisation. -/
theorem exists_isFlatFrame {D : Set ℍ} {B : Type} [CommRing B] [Algebra ℂ B]
    {v : {z // z ∉ D} → B →ₐ[ℂ] ℂ} (hv : ∀ b, ∃ n, HasPoles n fun z => v z b)
    (hv' : ∀ γ (z z' : {z // z ∉ D}), j γ • z.1 = z' → v z' = v z) {P : AffineTorsor ℂ A B}
    (τ : P.Trivialisation) {g : {z // z ∉ D} → A →ₐ[ℂ] ℂ}
    (hg : IsFlatFrame j ι ρ (fun _ => AlgHom.id ℂ ℂ) (AffineTorsor.unit ℂ A) g) :
    ∃ σ, IsFlatFrame j ι ρ v P σ ∧ ∀ z, (σ z).comp τ.toAlgHom = g z := by
  have h : (fun _ => AlgHom.id ℂ ℂ) = fun z => (v z).comp (Algebra.ofId ℂ B) :=
    Subsingleton.elim _ _
  exact (h ▸ hg).exists_comp_eq τ hv hv'

/-- **Flat bundles from functions with values in the group**: a bundle glued by the point `γ` is
flat if and only if there are functions over the two charts that change by the representation and
differ by the values of `γ`. -/
theorem Cover.isFlatAt_iff_of_isGluedBy {C : TwoChartCurve ℂ} {U : Cover j C} {R : Type}
    [CommRing R] [Algebra ℂ R] {T : TwoChartTorsor A C R} {γ : Points ℂ A (R ⊗[ℂ] C.A)}
    (hγ : T.IsGluedBy γ) {χ : R →ₐ[ℂ] ℂ} :
    U.IsFlatAt ι ρ T χ ↔
      ∃ (g₀ : {z // z ∉ U.D₀} → A →ₐ[ℂ] ℂ) (g₁ : {z // z ∉ U.D₁} → A →ₐ[ℂ] ℂ),
        IsFlatFrame j ι ρ (fun _ => AlgHom.id ℂ ℂ) (AffineTorsor.unit ℂ A) g₀ ∧
        IsFlatFrame j ι ρ (fun _ => AlgHom.id ℂ ℂ) (AffineTorsor.unit ℂ A) g₁ ∧
        ∀ z : {z // z ∉ U.D₀ ∪ U.D₁}, Points.ofAlgHom ℂ A (g₀ ⟨z, fun h => z.2 (.inl h)⟩) =
          pointsMap ℂ A (Algebra.TensorProduct.lift χ (U.v z) fun _ _ => .all _ _) γ *
            Points.ofAlgHom ℂ A (g₁ ⟨z, fun h => z.2 (.inr h)⟩) := by
  obtain ⟨τ₀, τ₁, hτ⟩ := hγ
  have hT {φ : R ⊗[ℂ] C.A →ₐ[ℂ] ℂ} {σ : T.P →ₐ[ℂ] ℂ} (hσ : ∀ b, σ (algebraMap _ T.P b) = φ b) :
      Points.ofAlgHom ℂ A ((σ.comp T.ι₀.toAlgHom).comp τ₀.toAlgHom) = pointsMap ℂ A φ γ *
        Points.ofAlgHom ℂ A ((σ.comp T.ι₁.toAlgHom).comp τ₁.toAlgHom) := by
    refine (congrArg (fun τ => pointsMap ℂ A σ (AffineTorsor.homPoint τ)) hτ).symm.trans ?_
    rw [AffineTorsor.homPoint_translateLeft, map_mul, pointsMap_pointsMap_apply,
      show σ.comp T.P.baseMap = φ from AlgHom.ext hσ]
    rfl
  constructor
  · rintro ⟨σ₀, σ₁, σ, hσ₀, hσ₁, hσ, c₀, c₁⟩
    refine ⟨_, _, Subsingleton.elim (fun _ => _) (fun _ => AlgHom.id ℂ ℂ) ▸ hσ₀.comp τ₀,
      Subsingleton.elim (fun _ => _) (fun _ => AlgHom.id ℂ ℂ) ▸ hσ₁.comp τ₁, fun z => ?_⟩
    rw [← show (σ z).comp T.ι₀.toAlgHom = σ₀ _ from AlgHom.ext (c₀ z),
      ← show (σ z).comp T.ι₁.toAlgHom = σ₁ _ from AlgHom.ext (c₁ z)]
    exact hT (hσ.apply_algebraMap z)
  · rintro ⟨g₀, g₁, h₀, h₁, hg⟩
    obtain ⟨σ₀, hσ₀, k₀⟩ := exists_isFlatFrame (U.isChart₀.exists_hasPoles_lift χ)
      (fun γ z z' hz => by rw [U.isChart₀.apply_smul γ z z' hz]) τ₀ h₀
    obtain ⟨σ₁, hσ₁, k₁⟩ := exists_isFlatFrame (U.isChart₁.exists_hasPoles_lift χ)
      (fun γ z z' hz => by rw [U.isChart₁.apply_smul γ z z' hz]) τ₁ h₁
    obtain ⟨σ, hσ, k⟩ := exists_isFlatFrame (U.isChart.exists_hasPoles_lift χ)
      (fun γ z z' hz => by rw [U.isChart.apply_smul γ z z' hz]) (T.ι₀.mapTrivialisation τ₀)
      (g := fun z => g₀ ⟨z, fun h => z.2 (.inl h)⟩) ⟨fun _ => h₀.apply_algebraMap _, fun a =>
        (h₀.exists_hasPoles a).imp fun _ h => h.restrict Set.subset_union_left,
        fun δ z z' hz => h₀.apply_smul δ ⟨z, fun h => z.2 (.inl h)⟩ ⟨z', fun h => z'.2 (.inl h)⟩ hz⟩
    have e₀ z : (σ z).comp T.ι₀.toAlgHom = σ₀ ⟨z, fun h => z.2 (.inl h)⟩ :=
      τ₀.algHom_ext (DFunLike.congr_fun ((k z).trans (k₀ _).symm)) fun b => by
        refine (congrArg (σ z) (T.ι₀.map_algebraMap b)).trans ((hσ.apply_algebraMap z _).trans
          (Eq.trans ?_ (hσ₀.apply_algebraMap _ b).symm))
        induction b using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul r b => simp [U.apply_i₀]
    have e₁ z : (σ z).comp T.ι₁.toAlgHom = σ₁ ⟨z, fun h => z.2 (.inr h)⟩ := by
      refine τ₁.algHom_ext (fun a => ?_) fun b => ?_
      · have h1 := hT (hσ.apply_algebraMap z)
        rw [e₀, k₀, hg] at h1
        exact (congrArg (fun g : Points ℂ A ℂ => g.toAlgHom a) (mul_left_cancel h1)).symm.trans
          (DFunLike.congr_fun (k₁ _) a).symm
      · refine (congrArg (σ z) (T.ι₁.map_algebraMap b)).trans ((hσ.apply_algebraMap z _).trans
          (Eq.trans ?_ (hσ₁.apply_algebraMap _ b).symm))
        induction b using TensorProduct.induction_on with
        | zero => simp only [map_zero]
        | add x y hx hy => simp only [map_add, hx, hy]
        | tmul r b => simp [U.apply_i₁]
    exact ⟨σ₀, σ₁, σ, hσ₀, hσ₁, hσ, fun z => DFunLike.congr_fun (e₀ z),
      fun z => DFunLike.congr_fun (e₁ z)⟩

end UnitaryBundles

namespace TwistedModuli

variable {g L : ℕ} [NeZero L] {j : RelatorGroup g →* SL(2, ℝ)} {D : Set ℍ}
  {τ₁ τ : centralHolonomyVariety g _ (specialUnitaryCentre L 0)}

/-- The condition at the generators gives that at all elements of the group. -/
theorem IsFlatHom.mul_surfaceHom (hD : ∀ γ z, j γ • z ∈ D ↔ z ∈ D) (hτ₁ : surfaceHom τ₁ = 1)
    {f : {z // z ∉ D} → Matrix (Fin L) (Fin L) ℂ} (h : IsFlatHom j τ τ₁ f) (γ : RelatorGroup g) :
    ∀ (z z' : {z // z ∉ D}), j γ • z.1 = z' → f z' * (surfaceHom τ γ).1 = f z := by
  induction (PresentedGroup.closure_range_of {FreeGroup.mk (surfaceWord g)}).ge
    (Subgroup.mem_top γ) using Subgroup.closure_induction with
  | mem _ hx =>
    obtain ⟨x, rfl⟩ := hx
    intro z z' hz
    rw [surfaceHom_of, h.apply_smul x z z' hz, ← surfaceHom_of, hτ₁]
    exact one_mul _
  | one =>
    intro z z' h
    rw [map_one, one_smul] at h
    rw [Subtype.ext h, map_one, Submonoid.coe_one, mul_one]
  | mul a b _ _ ha hb =>
    intro z z' h
    rw [map_mul, Submonoid.coe_mul, ← mul_assoc, ha ⟨j b • z.1, fun h' => z.2 ((hD b _).1 h')⟩ z'
      (by rw [← h, map_mul, mul_smul]), hb z _ rfl]
  | inv a _ ha =>
    intro z z' h
    rw [← ha z' z (by rw [← h, map_inv, smul_inv_smul]), mul_assoc, ← Submonoid.coe_mul, ← map_mul,
      mul_inv_cancel, map_one, Submonoid.coe_one, mul_one]

/-- The frames of the trivial bundle with values in the special linear group are homomorphisms. -/
theorem isFlatFrame_iff_isFlatHom (hD : ∀ γ z, j γ • z ∈ D ↔ z ∈ D) (hτ₁ : surfaceHom τ₁ = 1)
    {p : {z // z ∉ D} → SpecialLinearFunctions ℂ L →ₐ[ℂ] ℂ} :
    IsFlatFrame j (unitaryPoint L) (surfaceHom τ) (fun _ => AlgHom.id ℂ ℂ)
      (AffineTorsor.unit ℂ _) p ↔
      IsFlatHom j τ τ₁ fun z => pointMatrix (.refl ℂ _) (Points.ofAlgHom ℂ _ (p z)) := by
  have hp γ (z z' : {z // z ∉ D}) : translatePoint (P := .unit ℂ _) (p z') (unitaryPoint L
      (surfaceHom τ γ)) = p z ↔ pointMatrix (.refl ℂ _) (Points.ofAlgHom ℂ _ (p z')) *
        (surfaceHom τ γ).1 = pointMatrix (.refl ℂ _) (Points.ofAlgHom ℂ _ (p z)) := by
    have h1 : pointMatrix (.refl ℂ _) (Points.ofAlgHom ℂ _ (unitaryPoint L
        (surfaceHom τ γ)).ofConv) = (surfaceHom τ γ).1 :=
      Matrix.ext fun a b => unitaryPoint_entry _ a b
    have h2 : Points.ofAlgHom ℂ _ (translatePoint (P := .unit ℂ _) (p z') (unitaryPoint L
        (surfaceHom τ γ))) = Points.ofAlgHom ℂ _ (p z') * Points.ofAlgHom ℂ _ (unitaryPoint L
          (surfaceHom τ γ)).ofConv :=
      Points.toAlgHom_injective (AlgHom.ext fun x => (AlgHom.convMul_apply _ _ x).symm)
    rw [← h1, ← pointMatrix_mul, ← h2, (pointMatrix_injective _).eq_iff]
    exact ⟨congrArg _, fun h => (congrArg Points.toAlgHom h :)⟩
  refine ⟨fun h => ⟨fun a b => h.exists_hasPoles _, fun x z z' hz => ?_⟩,
    fun h => ⟨fun z b => (p z).commutes b, fun a => ?_, fun γ z z' hz => (hp γ z z').2
      (h.mul_surfaceHom hD hτ₁ γ z z' hz)⟩⟩
  · rw [← surfaceHom_of, ← surfaceHom_of, (hp _ z z').1 (h.apply_smul _ z z' hz), hτ₁]
    exact (one_mul _).symm
  · obtain ⟨F, hF⟩ := h.exists_matrix
    let ε (z : {z // z ∉ D}) : polarFunctions D →ₐ[ℂ] ℂ :=
      (Pi.evalAlgHom ℂ (fun _ => ℂ) z).comp (polarFunctions D).val
    have hF z : F.map (ε z) = pointMatrix (.refl ℂ _) (Points.ofAlgHom ℂ _ (p z)) :=
      (congrFun hF z).symm
    have h1 : F.det = 1 := Subtype.ext <| funext fun z => ((ε z).map_det F).trans <|
      (congrArg Matrix.det (hF z)).trans (det_pointMatrix _ _)
    have h2 z : p z = (ε z).comp (lift F h1) := algHom_ext fun a b => by
      rw [AlgHom.comp_apply, lift_entry]
      exact (congrFun (congrFun (hF z) a) b).symm
    simp only [h2]
    exact (lift F h1 a).2

/-- **Flat bundles with trivial determinant**: a bundle glued by a matrix is flat if and only if
there are homomorphisms to the trivial bundle over the two charts that differ by the matrix. -/
theorem isFlatAt_iff_exists_isFlatHom {C : TwoChartCurve ℂ} {U : Cover j C}
    (hτ₁ : surfaceHom τ₁ = 1) {R : Type} [CommRing R] [Algebra ℂ R]
    {T : TwoChartTorsor (SpecialLinearFunctions ℂ L) C R} {γ : Points ℂ _ (R ⊗[ℂ] C.A)}
    (hγ : T.IsGluedBy γ) {χ : R →ₐ[ℂ] ℂ} :
    U.IsFlatAt (unitaryPoint L) (surfaceHom τ) T χ ↔
      ∃ (m₀ : {z // z ∉ U.D₀} → Matrix (Fin L) (Fin L) ℂ)
        (m₁ : {z // z ∉ U.D₁} → Matrix (Fin L) (Fin L) ℂ),
        IsFlatHom j τ τ₁ m₀ ∧ IsFlatHom j τ τ₁ m₁ ∧ (∀ z, (m₀ z).det = 1) ∧ (∀ z, (m₁ z).det = 1) ∧
          ∀ z : {z // z ∉ U.D₀ ∪ U.D₁}, m₀ ⟨z, fun h => z.2 (.inl h)⟩ =
            (pointMatrix (.refl ℂ _) γ).map (Algebra.TensorProduct.lift χ (U.v z) fun _ _ =>
              .all _ _) * m₁ ⟨z, fun h => z.2 (.inr h)⟩ := by
  rw [Cover.isFlatAt_iff_of_isGluedBy hγ]
  constructor
  · rintro ⟨g₀, g₁, h₀, h₁, hg⟩
    refine ⟨_, _, (isFlatFrame_iff_isFlatHom U.isChart₀.smul_mem_iff hτ₁).1 h₀,
      (isFlatFrame_iff_isFlatHom U.isChart₁.smul_mem_iff hτ₁).1 h₁,
      fun z => det_pointMatrix _ _, fun z => det_pointMatrix _ _, fun z => ?_⟩
    rw [hg, pointMatrix_mul, pointMatrix_pointsMap]
  · rintro ⟨m₀, m₁, h₀, h₁, d₀, d₁, hm⟩
    choose g₀ hg₀ using fun z => exists_pointMatrix_eq (.refl ℂ _) (d₀ z)
    choose g₁ hg₁ using fun z => exists_pointMatrix_eq (.refl ℂ _) (d₁ z)
    refine ⟨fun z => (g₀ z).toAlgHom, fun z => (g₁ z).toAlgHom,
      (isFlatFrame_iff_isFlatHom U.isChart₀.smul_mem_iff hτ₁).2 ?_,
      (isFlatFrame_iff_isFlatHom U.isChart₁.smul_mem_iff hτ₁).2 ?_, fun z => ?_⟩
    · simpa only [Points.ofAlgHom_toAlgHom, hg₀] using h₀
    · simpa only [Points.ofAlgHom_toAlgHom, hg₁] using h₁
    · refine pointMatrix_injective (.refl ℂ _) ?_
      rw [pointMatrix_mul, pointMatrix_pointsMap, Points.ofAlgHom_toAlgHom,
        Points.ofAlgHom_toAlgHom, hg₀, hg₁, hm]

end TwistedModuli
