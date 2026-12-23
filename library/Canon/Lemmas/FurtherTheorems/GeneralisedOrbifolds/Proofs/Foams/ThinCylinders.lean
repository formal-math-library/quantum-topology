/-
Cylinders of small rank.
-/
import Canon.DefectTQFT.Proofs.RT.AnyUniverse.Theory
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.PlainFoams
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.FoamRetracts
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.PointsGraph
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.PlainBound

/-!
# Cylinders of small rank

Over a surface without strands a cylinder has a pair of an identity and of a map whose rank is at
most the dimension of the space of the surface in the theory of the bimodules with crossings.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.FoamMaps.exists_thin`.
-/

open CategoryTheory DefectTQFT DefectTQFT.SpecialOrbifoldDatum
  DefectTQFT.SpecialOrbifoldDatum.CrossingObject DGGPR MonoidalCategory FieldTheoryResults.Orbifold
open DecoratedSurface (ofExtended)

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive CrossingObject.monoidalLinear

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r : k} {D : SpecialOrbifoldDatum k θ}

/-- **Cylinders of small rank**: over a triangulated surface without strands a cylinder has a pair
of an identity of the second theory and a map of the first of no bigger rank. -/
theorem FoamMaps.exists_thin (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (hD : D.IsSimple) {Z : RTTheory k θ r}
    {Z' : RTTheory k (orbifoldTwist D) (D.sqrtDim r)} (F : FoamMaps Z Z')
    (S : BordismB.ExtendedSurface) (τ : OrderedTriangulation S.surface) :
    ∃ e, (e, 𝟙 _) ∈ bordismPairs Z Z' (𝟙 S.surface)
        (plainSkeleton D (S := ofExtended S) rfl τ).coloured
        (plainSkeleton D (S := ofExtended S) rfl τ).coloured ∧
      Module.finrank k (LinearMap.range e.hom) ≤ Module.finrank k (Z'.obj (ofExtended S)) := by
  obtain ⟨hL, hθ', -, hr', -, -⟩ := exists_structure hθ hr hD
  obtain ⟨V, hV, hcomp, hunion⟩ :=
    exists_values_of_inputs (D := D) hθ hr Z (Rigidity.hasFigures Z hθ hr)
  obtain ⟨t, Γ, hΓ⟩ := hV.exists_foam (trivialCylinder S).toBordismB τ τ
  let _ : RigidCategory D.CrossingObject := BraidedCategory.rigidCategoryOfRightRigidCategory
  obtain ⟨R, line, point, hR, hR0, hc, hmap⟩ := exists_pointsGraph (V := D.CrossingObject) hθ' hr'
    Z' (S := ofExtended S) (S' := ofExtended S) rfl rfl t
  let M : DecoratedCobordism (ofExtended S : DecoratedSurface D.CrossingObject) (ofExtended S) :=
    ⟨(trivialCylinder S).toBordismB, R, 0⟩
  have hM : Z'.map M = 𝟙 _ := (hmap (CobordismGraph.withoutRibbons rfl rfl _)
    (inferInstanceAs (IsEmpty (Fin 0))) (inferInstanceAs (IsEmpty (Fin 0))) 0).trans
      (map_plain_id Z' S)
  have hfoam := isFoamification_plain rfl rfl (isRibbonDiagram_plain hL (M := M)
    (isEqualInCalculus_equivalence.refl _) hR hR0 hc) hΓ
  have hp := F.mem_bordismPairs hθ hr hD hθ' hr' M (plainSkeleton D rfl τ) (plainSkeleton D rfl τ)
    t Γ hfoam
  rw [hM] at hp
  have hfin := RT.finite_obj_of_isModular hθ hr Z
  have hdim := finrank_range_cylinder_le hθ hr hD Z' hV hcomp hunion S τ
  rw [← hV.map_foam (trivialCylinder S) τ τ t Γ hΓ] at hdim
  have key {A B : ModuleCat.{v} k} [Module.Finite k B] (d : A ⟶ B) (f : B ⟶ B) (a : B ⟶ A) :
      Module.finrank k (LinearMap.range (d ≫ f ≫ a).hom) ≤
        Module.finrank k (LinearMap.range f.hom) := by
    have h₁ : LinearMap.range (d ≫ f ≫ a).hom ≤ (LinearMap.range f.hom).map a.hom := by
      rintro _ ⟨x, rfl⟩
      exact ⟨_, ⟨d.hom x, rfl⟩, rfl⟩
    exact (Submodule.finrank_mono h₁).trans (Submodule.finrank_map_le _ _)
  have key' {A B : ModuleCat.{v} k} (e : A ≅ B) : e.hom ≫ 𝟙 B ≫ e.inv = 𝟙 A := by simp
  rw [key'] at hp
  exact ⟨_, hp, (key _ _ _).trans hdim⟩

end FurtherTheorems.GeneralisedOrbifolds

end
