/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.InverseRelation
import Canon.Lemmas.OblomkovRozansky.UnitLaw
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FiniteConvolution.MixedRows

/-!
# Units from the mixed equations

The entries below the diagonal of `g₂⁻¹ X g₁` and of `g₁⁻¹ g₂` have the same zeros as the equations
of the unit: the automorphism `X ↦ g₁ g₂⁻¹ X` carries the one to the other and preserves the zeros.
So a stabilisation of their Koszul complex, with the weight and parity of the unit in degree zero,
is a unit of the convolution up to homotopy.

## Main results

* `FurtherNotions.OblomkovRozansky.exists_isInvariantPresentation_mixedRow`.
* `FurtherNotions.OblomkovRozansky.nonempty_convolution_iso`.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization EquivariantFactorization OblomkovRozansky

namespace FurtherNotions.OblomkovRozansky

variable {n : ℕ}

/-- The point with `g X` in place of `X` for `g = g₁ g₂⁻¹`. -/
def shear (z : ConfigPoint n 2) : ConfigPoint n 2 :=
  { z with X := (z.g 0 * (z.g 1)⁻¹).val * z.X }

/-- The point with `g⁻¹ X` in place of `X` for `g = g₁ g₂⁻¹`. -/
def unshear (z : ConfigPoint n 2) : ConfigPoint n 2 :=
  { z with X := (z.g 1 * (z.g 0)⁻¹).val * z.X }

theorem unshear_shear (z : ConfigPoint n 2) : unshear (shear z) = z := by
  ext1 <;> simp [unshear, shear, ← Matrix.mul_assoc]

theorem shear_unshear (z : ConfigPoint n 2) : shear (unshear z) = z := by
  ext1 <;> simp [unshear, shear, ← Matrix.mul_assoc]

theorem unitRow_shear (a : Root n 2) (z : ConfigPoint n 2) :
    unitRow a (shear z) = mixedRow a z := by
  simp [unitRow, mixedRow, mixedX, framedX, transition, shear, ← Matrix.mul_assoc]

theorem shear_smul (g : GL (Fin n) ℂ) (z : ConfigPoint n 2) :
    shear (((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2) • z) =
      ((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2) • shear z := by
  refine ConfigPoint.ext ?_ rfl rfl
  simp [shear, smul_X, smul_g, Matrix.mul_assoc]

theorem unshear_smul (g : GL (Fin n) ℂ) (z : ConfigPoint n 2) :
    unshear (((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2) • z) =
      ((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2) • unshear z := by
  rw [← unshear_shear ((_ : EquivGroup (GL (Fin n) ℂ) n 2) • unshear z), shear_smul,
    shear_unshear]

theorem comp_shear_mem {a : ConfigPoint n 2 → ℂ} (ha : a ∈ configRing n 2) :
    (fun z => a (shear z)) ∈ configRing n 2 := by
  refine comp_mem_configRing (φ := shear) ?_ (fun k => g_mem_configRing k)
    (fun k => detInv_mem_configRing k) (fun k i j => Y_mem_configRing k i j) ha
  simpa [shear] using matrixMul_mem (matrixMul_mem (g_mem_configRing (n := n) (ℓ := 2) 0)
    (gInv_mem_configRing 1)) X_mem_configRing

theorem comp_unshear_mem {a : ConfigPoint n 2 → ℂ} (ha : a ∈ configRing n 2) :
    (fun z => a (unshear z)) ∈ configRing n 2 := by
  refine comp_mem_configRing (φ := unshear) ?_ (fun k => g_mem_configRing k)
    (fun k => detInv_mem_configRing k) (fun k i j => Y_mem_configRing k i j) ha
  simpa [unshear] using matrixMul_mem (matrixMul_mem (g_mem_configRing (n := n) (ℓ := 2) 1)
    (gInv_mem_configRing 0)) X_mem_configRing

/-- The change of `X` on regular functions. -/
def shearEquiv (n : ℕ) :
    (configurationSpace n 2).ring ≃ₐ[ℂ] (configurationSpace n 2).ring where
  toFun a := ⟨fun z => a.1 (shear z), comp_shear_mem a.2⟩
  invFun a := ⟨fun z => a.1 (unshear z), comp_unshear_mem a.2⟩
  left_inv a := Subtype.ext (funext fun z => congrArg a.1 (shear_unshear z))
  right_inv a := Subtype.ext (funext fun z => congrArg a.1 (unshear_shear z))
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem mixedRow_mem (a : Root n 2) : mixedRow a ∈ (configurationSpace n 2).leftInvariants := by
  obtain ⟨h, hG⟩ := BorelSpace.mem_leftInvariants.1 (unitRow_mem a)
  rw [← funext (unitRow_shear a)]
  exact BorelSpace.mem_leftInvariants.2 ⟨comp_shear_mem h, fun g z =>
    (congrArg (unitRow a) (shear_smul g z)).trans (hG g _)⟩

theorem shear_mem_unitLocus {z : (configurationSpace n 2).Point} :
    shear z ∈ (unitLocus n).carrier ↔ z ∈ unitLocus n := by
  refine (forall_unitRow_eq_zero_iff.trans ?_).trans forall_unitRow_eq_zero_iff.symm
  refine and_congr_left fun hu => ?_
  let b : borelSubgroup n := ⟨(z.g 0)⁻¹ * z.g 1, fun _ _ h => hu _ _ h⟩
  have hX : framedX (shear z) = ((b⁻¹ : borelSubgroup n) : GL (Fin n) ℂ).val * framedX z *
      (((1 : borelSubgroup n) : GL (Fin n) ℂ)⁻¹).val := by
    simp [framedX, shear, b, Matrix.mul_assoc]
  have hX' : framedX z = (b : GL (Fin n) ℂ).val * framedX (shear z) *
      (((1 : borelSubgroup n) : GL (Fin n) ℂ)⁻¹).val := by
    simp [framedX, shear, b, Matrix.mul_assoc]
  exact ⟨fun h k l hkl => (congrFun₂ hX' k l).trans (borel_mul_apply_eq_zero b 1 h hkl),
    fun h k l hkl => (congrFun₂ hX k l).trans (borel_mul_apply_eq_zero b⁻¹ 1 h hkl)⟩

/-- The entries below the diagonal of `g₂⁻¹ X g₁` and of `g₁⁻¹ g₂` present the locus of the unit. -/
theorem exists_isInvariantPresentation_mixedRow (n : ℕ) :
    ∃ l, IsInvariantPresentation (configurationSpace n 2) (unitLocus n)
      (fun a => ⟨mixedRow a, mixedRow_mem a⟩) l (coordinateSection 0).retraction := by
  obtain ⟨l, hl⟩ := exists_isInvariantPresentation_unitRow n
  have hrow : ∀ a, shearEquiv n ⟨unitRow a, (unitRow_mem a).1⟩ = ⟨mixedRow a, (mixedRow_mem a).1⟩ :=
    fun a => Subtype.ext (funext (unitRow_shear a))
  refine ⟨l, hl.nodup, hl.mem, hl.retract, ?_, fun a z hz => ?_, fun a ha hG => ?_⟩
  · refine ((shearEquiv n).toRingEquiv.toAddEquiv.isWeaklyRegular_congr ?_).1 hl.regular
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro b _ x
    exact (map_mul (shearEquiv n) _ x).trans (congrArg (· * _) (hrow b))
  · exact (unitRow_shear a z).symm.trans (hl.vanishes a _ (shear_mem_unitLocus.2 hz))
  · have h := hl.mem_span ((shearEquiv n).symm a)
      (fun z hz => ha _ (shear_mem_unitLocus.1 ((shear_unshear z).symm ▸ hz)))
      (BorelSpace.mem_leftInvariants.2 ⟨((shearEquiv n).symm a).2, fun g z =>
        (congrArg a.1 (unshear_smul g z)).trans ((BorelSpace.mem_leftInvariants.1 hG).2 g _)⟩)
    rw [smul_eq_mul, Ideal.mul_top] at h ⊢
    have h' : shearEquiv n ((shearEquiv n).symm a) ∈ _ :=
      Ideal.mem_map_of_mem (shearEquiv n).toRingEquiv.toRingHom h
    rw [Ideal.map_ofList, List.map_map, AlgEquiv.apply_symm_apply] at h'
    exact (congrArg (a ∈ Ideal.ofList ·) (List.map_congr_left fun b _ => hrow b)).mp h'

variable {X U : MixedFactorization (configurationSpace n 2) (potential n)}

theorem mixedRowWeight_scalingElement (a : Root n 2) (μ : ℂˣ) :
    mixedRowWeight a (scalingElement n 2 μ) = μ := by
  simp [mixedRowWeight, scalingElement]

/-- A stabilisation of the Koszul complex of the entries below the diagonal of `g₂⁻¹ X g₁` and of
`g₁⁻¹ g₂`, with the weight and parity of the unit in degree zero, is isomorphic to the units up to
homotopy. -/
theorem nonempty_iso_of_isUnitFactorization
    (hX : IsKoszulStabilisation mixedRow mixedRowWeight unitBottom (lowerCount n) X)
    (hU : IsUnitFactorization U) :
    Nonempty ((homotopyClass n).obj X ≅ (homotopyClass n).obj U) := by
  obtain ⟨l, hl⟩ := exists_isInvariantPresentation_mixedRow n
  obtain ⟨l', hl'⟩ := exists_isInvariantPresentation_unitRow n
  refine nonempty_iso_of_isResolvedBy_image (fun _ => potential_eq_zero_of_mem_unitLocus)
    ⟨Iso.refl X⟩ ⟨Iso.refl U⟩
    (exists_isResolvedBy_bottomScalar (χ₀ := unitBottomCharacter n) (p₀ := lowerCount n)
      (χ := mixedRowWeight) ?_ mixedRowWeight_scalingElement (fun a g => by simp [mixedRowWeight])
      unitBottomCharacter_mem.1 hl)
    (exists_isResolvedBy_bottomScalar (χ := unitRowWeight) ?_ unitRowWeight_scalingElement
      (fun a g => by simp [unitRowWeight]) unitBottomCharacter_mem.1 hl')
  · rw [coe_unitBottomCharacter]
    exact hX
  · rw [coe_unitBottomCharacter]
    exact hU

/-- What is isomorphic to such a stabilisation up to homotopy is a right unit of the convolution. -/
theorem nonempty_convolution_iso
    (hX : IsKoszulStabilisation mixedRow mixedRowWeight unitBottom (lowerCount n) X)
    (e : Nonempty ((homotopyClass n).obj U ≅ (homotopyClass n).obj X))
    (F : MixedFactorization (configurationSpace n 2) (potential n)) :
    Nonempty ((homotopyClass n).obj (convolutionObj F U) ≅ (homotopyClass n).obj F) := by
  obtain ⟨K, hK⟩ := exists_isUnitFactorization n
  obtain ⟨e⟩ := e
  obtain ⟨e'⟩ := nonempty_iso_of_isUnitFactorization hX hK
  obtain ⟨r⟩ := hK.nonempty_rightUnitor
  exact ⟨(Prod.sectR ((homotopyClass n).obj F) _ ⋙ convolution n).mapIso (e ≪≫ e') ≪≫
    r.app ((homotopyClass n).obj F)⟩

end FurtherNotions.OblomkovRozansky
