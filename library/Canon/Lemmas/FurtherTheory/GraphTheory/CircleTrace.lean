/-
The number of the product of a surface without first cohomology with the circle.
-/
import Canon.Lemmas.Bordism.BentCylinderTrace
import Canon.Lemmas.CGP.EmptySumGluing

/-!
# The product of a surface without first cohomology with the circle

Along a surface without first real cohomology weights just add, so the zigzag of the two bent
cylinders of weight `0` is the identity, and the closed bordism of weight `0` glued from them has
the dimension of the space of the surface as its number.

## Main results

* `FurtherTheory.GraphTheory.number_bentGluing_eq_finrank`.
-/

open scoped Manifold ContDiff TensorProduct
open CategoryTheory MonoidalCategory AlgebraicTopology BordismB BordismB.ExtendedTQFTB
open BordismB.ClosedOrientedManifold

noncomputable section

namespace FurtherTheory.GraphTheory

variable {V : ExtendedSurface → Type*} [∀ S, AddCommGroup (V S)] [∀ S, Module ℂ (V S)]
  (Z : ExtendedTQFTB V) {S T U : ExtendedSurface}

/-- A disjoint union of surfaces without first cohomology has none. -/
theorem subsingleton_sum (S T : ExtendedSurface)
    [Subsingleton (singularCohomologyB ℝ S.surface.carrier ℝ 1)]
    [Subsingleton (singularCohomologyB ℝ T.surface.carrier ℝ 1)] :
    Subsingleton (singularCohomologyB ℝ (S.sum T).surface.carrier ℝ 1) :=
  (bijective_prod_map_sumInl_map_sumInr S.surface T.surface).1.subsingleton

/-- Along a surface without first cohomology composable bordisms compose with the weights
added. -/
theorem exists_comp_add [Subsingleton (singularCohomologyB ℝ T.surface.carrier ℝ 1)]
    (A : ExtendedBordismB S T) (B : ExtendedBordismB T U) :
    ∃ X : BordismB S.surface U.surface,
      Hom.mk X = (Hom.mk A.toBordismB).comp (Hom.mk B.toBordismB) ∧
      Z.map (⟨X, A.weight + B.weight⟩ : ExtendedBordismB S U) = Z.map B ∘ₗ Z.map A := by
  obtain ⟨X, j₁, j₂, h⟩ := BordismB.exists_isGluing A.toBordismB B.toBordismB
  obtain ⟨β, hβ, -⟩ := T.isLagrangian
  exact ⟨X, (Hom.mk_comp_mk_eq_of_isGluing h).symm,
    Z.map_gluing A B _ j₁ j₂ ⟨h, β, hβ, by
      rw [LinearMap.BilinForm.maslovIndex_of_subsingleton, sub_zero]⟩⟩

variable [Subsingleton (singularCohomologyB ℝ S.surface.carrier ℝ 1)]

variable (S) in
/-- Contracting the bent vector with a vector gives the vector back. -/
theorem zigzag_eq (x : V S) :
    TensorProduct.lift ((LinearMap.lsmul ℂ (V S)).flip.compl₂ ((Z.bentPairing S).flip x))
      (Z.bentVector S) = x := by
  have : Subsingleton (singularCohomologyB ℝ (opposite S).surface.carrier ℝ 1) :=
    inferInstanceAs (Subsingleton (singularCohomologyB ℝ S.surface.carrier ℝ 1))
  have : Subsingleton (singularCohomologyB ℝ ExtendedSurface.empty.surface.carrier ℝ 1) := by
    have := isEmpty_singularSimplex (X := ExtendedSurface.empty.surface.carrier) 1
    unfold singularCohomologyB
    infer_instance
  let cyl := ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian
  let coev : ExtendedBordismB ExtendedSurface.empty (S.sum (opposite S)) :=
    ⟨(cylinder S.surface).bendIn, 0⟩
  let ev : ExtendedBordismB ((opposite S).sum S) ExtendedSurface.empty :=
    ⟨(cylinder S.surface).bendOut, 0⟩
  let α := ExtendedBordismB.mappingCylinder (S := (S.sum (opposite S)).sum S)
    (S' := S.sum ((opposite S).sum S)) (sumAssoc S.surface S.surface.reverse S.surface)
    (preserves_sumAssoc S.surface S.surface.reverse S.surface)
  let ρ := ExtendedBordismB.mappingCylinder (S := S.sum ExtendedSurface.empty) (S' := S)
    (sumEmpty S.surface) (preserves_sumEmpty S.surface)
  have := subsingleton_sum S (opposite S)
  have := subsingleton_sum (S.sum (opposite S)) S
  have := subsingleton_sum (opposite S) S
  have := subsingleton_sum S ((opposite S).sum S)
  have := subsingleton_sum S ExtendedSurface.empty
  obtain ⟨X₁, hX₁, h₁⟩ := exists_comp_add Z α (cyl.sum ev)
  obtain ⟨X₂, hX₂, h₂⟩ := exists_comp_add Z (coev.sum cyl)
    (⟨X₁, α.weight + (cyl.sum ev).weight⟩ : ExtendedBordismB _ _)
  obtain ⟨X₃, hX₃, h₃⟩ := exists_comp_add Z
    (⟨X₂, (coev.sum cyl).weight + (α.weight + (cyl.sum ev).weight)⟩ : ExtendedBordismB _ _) ρ
  let lu := ExtendedBordismB.mappingCylinder (S := ExtendedSurface.empty.sum S) (S' := S)
    (emptySum S.surface) (preserves_emptySum S.surface)
  have hcl : Hom.mk X₃ = Hom.ofDiffeo (emptySum S.surface) (preserves_emptySum S.surface) := by
    have eα : Hom.mk α.toBordismB = Hom.ofDiffeo (sumAssoc S.surface S.surface.reverse S.surface)
        (preserves_sumAssoc S.surface S.surface.reverse S.surface) :=
      mk_mappingCylinder_toBordismB _
    have eρ : Hom.mk ρ.toBordismB = Hom.ofDiffeo (sumEmpty S.surface)
        (preserves_sumEmpty S.surface) := mk_mappingCylinder_toBordismB _
    rw [hX₃, hX₂, hX₁, eα, eρ]
    refine (congrArg (fun φ => Hom.comp φ _) (Hom.zigzag S.surface)).trans ?_
    rw [Hom.comp_assoc]
    refine Eq.trans (congrArg _ ?_) (Hom.comp_id _)
    exact (isoOfDiffeo (sumEmpty S.surface) (preserves_sumEmpty S.surface)).inv_hom_id
  have hlu : Hom.mk lu.toBordismB = Hom.mk X₃ :=
    (mk_mappingCylinder_toBordismB _).trans hcl.symm
  have he := (Z.map_eq_of_mk_eq (W' := (⟨X₃, (coev.sum cyl).weight +
    (α.weight + (cyl.sum ev).weight) + ρ.weight⟩ : ExtendedBordismB _ _)) hlu rfl).trans h₃
  have hx := LinearMap.congr_fun he
    (Z.tensor ExtendedSurface.empty S (Z.unit.symm 1 ⊗ₜ[ℂ] x))
  rw [Z.map_leftUnitor, LinearEquiv.apply_symm_apply, one_smul, h₂, h₁] at hx
  simp only [LinearMap.comp_apply] at hx
  have hcyl : ∀ v, Z.map cyl v = v := LinearMap.congr_fun (Z.map_cylinder S)
  rw [Z.map_sum, hcyl,
    show Z.map coev (Z.unit.symm 1) = Z.tensor S (opposite S) (Z.bentVector S) from
      ((Z.tensor S (opposite S)).apply_symm_apply _).symm] at hx
  refine Eq.trans ?_ hx.symm
  clear hx
  induction Z.bentVector S using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    refine Eq.trans ?_ (congrArg (fun v => Z.map ρ (Z.map (cyl.sum ev) v))
      (Z.map_associator S (opposite S) S a b x)).symm
    refine Eq.trans ?_ (congrArg (Z.map ρ) (Z.map_sum cyl ev _ _)).symm
    refine Eq.trans ?_ (Z.map_rightUnitor S _ _).symm
    rw [hcyl]
    rfl
  | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, hs, ht]

/-- **The number of the product with the circle is the dimension**: a closed bordism glued from
the two bent cylinders over a surface without first cohomology, with the weight `0`, has the
dimension of the space of the surface as its number. -/
theorem number_bentGluing_eq_finrank
    {X : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
    {j₁ j₂ : (cylinder S.surface).carrier → X.carrier}
    (hj : IsGluing (cylinder S.surface).bendIn
      ((cylinder S.surface).bendOut.relabelIn (sumComm S.surface S.surface.reverse)
        (preserves_sumComm S.surface S.surface.reverse)) X j₁ j₂) :
    Z.unit (Z.map (⟨X, 0⟩ : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty)
      (Z.unit.symm 1)) = (Module.finrank ℂ (V S) : ℂ) := by
  have : FiniteDimensional ℂ (V S) := (Z.finiteDimensional_and_bijective_pairing S).1
  have : Subsingleton (singularCohomologyB ℝ (opposite S).surface.carrier ℝ 1) :=
    inferInstanceAs (Subsingleton (singularCohomologyB ℝ S.surface.carrier ℝ 1))
  have := subsingleton_sum S (opposite S)
  have := subsingleton_sum (opposite S) S
  let coev : ExtendedBordismB ExtendedSurface.empty (S.sum (opposite S)) :=
    ⟨(cylinder S.surface).bendIn, 0⟩
  let ev : ExtendedBordismB ((opposite S).sum S) ExtendedSurface.empty :=
    ⟨(cylinder S.surface).bendOut, 0⟩
  let σ := ExtendedBordismB.mappingCylinder (S := S.sum (opposite S))
    (S' := (opposite S).sum S) (sumComm S.surface S.surface.reverse)
    (preserves_sumComm S.surface S.surface.reverse)
  obtain ⟨X₁, hX₁, h₁⟩ := exists_comp_add Z σ ev
  obtain ⟨X₂, hX₂, h₂⟩ := exists_comp_add Z coev
    (⟨X₁, σ.weight + ev.weight⟩ : ExtendedBordismB _ _)
  have hcl : Hom.mk X = Hom.mk X₂ := by
    have eσ : Hom.mk σ.toBordismB = Hom.ofDiffeo (sumComm S.surface S.surface.reverse)
        (preserves_sumComm S.surface S.surface.reverse) := mk_mappingCylinder_toBordismB _
    rw [hX₂, hX₁, eσ]
    refine Eq.trans (Hom.mk_comp_mk_eq_of_isGluing hj).symm ?_
    exact congrArg _ (Hom.ofDiffeo_comp_mk _ _ _).symm
  have he := Z.map_eq_of_mk_eq (W := (⟨X, 0⟩ : ExtendedBordismB _ _))
    (W' := (⟨X₂, coev.weight + (σ.weight + ev.weight)⟩ : ExtendedBordismB _ _)) hcl rfl
  obtain ⟨F, hF⟩ := TensorProduct.exists_finset (Z.bentVector S)
  have hid : LinearMap.id = ∑ i ∈ F, ((Z.bentPairing S) i.2).smulRight i.1 := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.sum_apply, LinearMap.id_apply]
    refine (zigzag_eq Z S x).symm.trans ?_
    rw [hF, _root_.map_sum]
    rfl
  rw [he, h₂, h₁]
  simp only [LinearMap.comp_apply]
  rw [show Z.map coev (Z.unit.symm 1) = Z.tensor S (opposite S) (Z.bentVector S) from
      ((Z.tensor S (opposite S)).apply_symm_apply _).symm, hF, ← LinearMap.trace_id, hid]
  simp only [_root_.map_sum, LinearMap.trace_smulRight]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun v => Z.unit (Z.map ev v)) (Z.map_braiding S (opposite S) _ _)

end FurtherTheory.GraphTheory

end
