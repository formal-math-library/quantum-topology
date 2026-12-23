import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.InfinityCat.FamilyTensor.Transport

/-!
# CoCartesian sections at a point of the parameters

For a coCartesian family with parameters `f : P ⟶ S`, the coCartesian sections at `v` over a
vertex `p` of `P` are the fibre over `p` of the objects over `v`, and a map over `P` acts on
them by its map of fibres.

## Main results

* `InfinityCat.familyOver.exists_isIso_toFibre`: the identification.
* `InfinityCat.familyOver.toFibre_comp_fibreMap`: maps act by their maps of fibres.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.familyOver

variable {X S P : SSet.{u}} {q : X ⟶ S ⊗ NFin.{u}} {f : P ⟶ S} {v w : NFin.{u} _⦋0⦌}

variable (q f v) in
/-- The sections over a vertex of the parameters, in the fibre. -/
def toFibre (p : P _⦋0⦌) :
    (sectionsAt q ((SSet.const p : (Δ[0] : SSet.{u}) ⟶ P) ▷ NFin.{u} ≫ f ▷ NFin.{u}) v :
      SSet.{u}) ⟶ (fibre (proj q f v) p : SSet.{u}) :=
  Subcomplex.lift
    (CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
      sectionFamily q f v (SSet.const p : (Δ[0] : SSet.{u}) ⟶ P))
    (range_le_fibre _ _ _ (by
      rw [Category.assoc, sectionFamily_proj, lift_fst_assoc, const_comp, const_app_vertex]))

/-- The inclusion of the fibre gives back the value of the section. -/
@[reassoc]
theorem toFibre_ι (p : P _⦋0⦌) :
    toFibre q f v p ≫ (fibre (proj q f v) p).ι =
      CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        sectionFamily q f v (SSet.const p : (Δ[0] : SSet.{u}) ⟶ P) :=
  Subcomplex.lift_ι _ _

/-- A map over the parameters acts on the sections over a vertex by its map of fibres. -/
theorem toFibre_comp_fibreMap (Ψ : familyOver q f v ⟶ familyOver q f w)
    (hΨ : Ψ ≫ proj q f w = proj q f v) (p : P _⦋0⦌)
    {φ : (sectionsAt q ((SSet.const p : (Δ[0] : SSet.{u}) ⟶ P) ▷ NFin.{u} ≫ f ▷ NFin.{u}) v :
      SSet.{u}) ⟶
      (sectionsAt q ((SSet.const p : (Δ[0] : SSet.{u}) ⟶ P) ▷ NFin.{u} ≫ f ▷ NFin.{u}) w :
      SSet.{u})}
    (hφ : (Δ[0] : SSet.{u}) ◁ φ ≫ sectionFamily q f w (SSet.const p) =
      sectionFamily q f v (SSet.const p) ≫ Ψ) :
    φ ≫ toFibre q f w p = toFibre q f v p ≫ fibreMap Ψ hΨ p := by
  rw [← cancel_mono (fibre (proj q f w) p).ι, Category.assoc, Category.assoc, toFibre_ι,
    fibreMap, Subcomplex.lift_ι, toFibre_ι_assoc, ← hφ, comp_lift_const_assoc]

section Fibration

variable [Quasicategory S] [Quasicategory P] (hq : IsCoCartesianFibration q)

include hq

/-- **The sections over a vertex are the fibre.** -/
theorem exists_isIso_toFibre (p : P _⦋0⦌) : IsIso (toFibre q f v p) := by
  have := (isCoCartesianFibration_proj (f := f) (v := v) hq).1
  let F : SSet.{u} := (fibre (proj q f v) p : SSet.{u})
  obtain ⟨φ, hφ⟩ := exists_lift hq (SSet.const p : (Δ[0] : SSet.{u}) ⟶ P)
    (snd _ F ≫ (fibre (proj q f v) p).ι)
    (by rw [Category.assoc, fibre_ι_comp, comp_const, comp_const])
    (fun y e => by
      rw [← Category.assoc, lift_snd, const_comp, const_app_one]
      exact isCoCartesianEdge_σ inferInstance _)
  have h₁ : φ ≫ toFibre q f v p = 𝟙 _ := by
    rw [← cancel_mono (fibre (proj q f v) p).ι, Category.assoc, toFibre_ι, Category.id_comp,
      comp_lift_const_assoc, hφ, lift_snd_assoc, Category.id_comp]
  refine ⟨φ, sectionFamily_hom_ext ?_, h₁⟩
  have hpt : snd (Δ[0] : SSet.{u})
        (sectionsAt q ((SSet.const p : (Δ[0] : SSet.{u}) ⟶ P) ▷ NFin.{u} ≫ f ▷ NFin.{u}) v :
          SSet.{u}) ≫
      CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) = 𝟙 _ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    rw [Category.assoc, lift_snd, Category.comp_id, Category.id_comp]
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hφ, whiskerLeft_snd_assoc, toFibre_ι,
    reassoc_of% hpt, MonoidalCategory.whiskerLeft_id, Category.id_comp]

end Fibration

end InfinityCat.familyOver
