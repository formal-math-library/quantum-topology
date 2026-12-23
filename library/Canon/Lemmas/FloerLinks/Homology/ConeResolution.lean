/-
The map of mapping cones of a square commuting up to homotopy.
-/
import Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# The map of mapping cones of a square commuting up to homotopy

* `FloerLinks.quasiIso_mapOfHomotopy`: it is a quasi-isomorphism when the two vertical maps
  of the square are.
* `FloerLinks.projective_mappingCone_X`: the cone of a map of complexes with projective terms
  has projective terms.
-/

universe v u

open CategoryTheory Limits Pretriangulated

namespace FloerLinks

variable {A : Type u} [Category.{v} A] [Abelian A]
  {K₁ L₁ K₂ L₂ : CochainComplex A ℤ} {φ₁ : K₁ ⟶ L₁} {φ₂ : K₂ ⟶ L₂} {a : K₁ ⟶ K₂} {b : L₁ ⟶ L₂}

attribute [local instance] HasDerivedCategory.standard in
/-- A square commuting up to homotopy with quasi-isomorphisms as verticals gives a
quasi-isomorphism of the cones. -/
theorem quasiIso_mapOfHomotopy (H : Homotopy (φ₁ ≫ b) (a ≫ φ₂)) [QuasiIso a] [QuasiIso b] :
    QuasiIso (CochainComplex.mappingCone.mapOfHomotopy H) := by
  let q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  let T₁ := DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle φ₁)
  let T₂ := DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle φ₂)
  let τ : T₁ ⟶ T₂ := Triangle.homMk _ _ (DerivedCategory.Q.map a) (DerivedCategory.Q.map b)
    (DerivedCategory.Q.map (CochainComplex.mappingCone.mapOfHomotopy H))
    (by
      show DerivedCategory.Q.map φ₁ ≫ DerivedCategory.Q.map b =
        DerivedCategory.Q.map a ≫ DerivedCategory.Q.map φ₂
      rw [← Functor.map_comp, ← Functor.map_comp]
      have h : DerivedCategory.Qh.map (q.map (φ₁ ≫ b)) = DerivedCategory.Qh.map (q.map (a ≫ φ₂)) :=
        congrArg _ (HomotopyCategory.eq_of_homotopy _ _ H)
      have e := DerivedCategory.quotientCompQhIso A
      exact (cancel_epi (e.hom.app K₁)).1
        ((e.hom.naturality _).symm.trans ((congrArg (· ≫ e.hom.app L₂) h).trans
          (e.hom.naturality _))))
    (by
      show DerivedCategory.Q.map (CochainComplex.mappingCone.inr φ₁) ≫
          DerivedCategory.Q.map (CochainComplex.mappingCone.mapOfHomotopy H) =
        DerivedCategory.Q.map b ≫ DerivedCategory.Q.map (CochainComplex.mappingCone.inr φ₂)
      rw [← Functor.map_comp, ← Functor.map_comp,
        CochainComplex.mappingCone.triangleMapOfHomotopy_comm₂])
    (by
      show (DerivedCategory.Q.map (CochainComplex.mappingCone.triangle φ₁).mor₃ ≫
            (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app K₁) ≫
          (shiftFunctor _ (1 : ℤ)).map (DerivedCategory.Q.map a) =
        DerivedCategory.Q.map (CochainComplex.mappingCone.mapOfHomotopy H) ≫
          DerivedCategory.Q.map (CochainComplex.mappingCone.triangle φ₂).mor₃ ≫
            (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app K₂
      refine (Category.assoc _ _ _).trans ?_
      refine (congrArg (DerivedCategory.Q.map (CochainComplex.mappingCone.triangle φ₁).mor₃ ≫ ·)
        ((DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.naturality a).symm).trans ?_
      refine (Category.assoc _ _ _).symm.trans
        (Eq.trans (congrArg (· ≫ (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app K₂) ?_)
          (Category.assoc _ _ _))
      exact (DerivedCategory.Q.map_comp _ _).symm.trans ((congrArg DerivedCategory.Q.map
        (CochainComplex.mappingCone.triangleMapOfHomotopy_comm₃ H).symm).trans
          (DerivedCategory.Q.map_comp _ _)))
  have h₁ : IsIso τ.hom₁ := (DerivedCategory.isIso_Q_map_iff_quasiIso A a).2 inferInstance
  have h₂ : IsIso τ.hom₂ := (DerivedCategory.isIso_Q_map_iff_quasiIso A b).2 inferInstance
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso A _).1
    (isIso₃_of_isIso₁₂ τ (DerivedCategory.mappingCone_triangle_distinguished φ₁)
      (DerivedCategory.mappingCone_triangle_distinguished φ₂) h₁ h₂)

/-- The cone of a map of complexes with projective terms has projective terms. -/
theorem projective_mappingCone_X (φ : K₁ ⟶ L₁) (h₁ : ∀ i, Projective (K₁.X i))
    (h₂ : ∀ i, Projective (L₁.X i)) (i : ℤ) :
    Projective ((CochainComplex.mappingCone φ).X i) := by
  have := h₁ (i + 1)
  have := h₂ i
  exact Projective.of_iso (HomologicalComplex.homotopyCofiber.XIsoBiprod φ i (i + 1) rfl).symm
    inferInstance

end FloerLinks
