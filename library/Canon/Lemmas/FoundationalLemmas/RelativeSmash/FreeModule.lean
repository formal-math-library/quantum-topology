import Canon.AlgebraicTopology.Spectrum.SModule.RelativeSmash
import Canon.Lemmas.StableHomotopy.SphereBraidUnit

/-!
# The relative smash product with a free module

For an S-algebra `R`, a right `R`-module `M` and an S-module `X`, the relative smash product of
`M` with the free module `R ∧ X` is `M ∧ X`, with the action of `R` on `M` as quotient map: the
defining pair of maps is split by the unit of `R`.

No coequalizers are assumed to exist.

## Main results

* `FoundationalLemmas.RelativeSmash.exists_relativeSmash_smashRModule`: `M ∧_R (R ∧ X) = M ∧ X`.
-/

universe u v

open CategoryTheory Limits CoordinateFree CoordinateFree.LSmashStructure.SAlgebra

noncomputable section

namespace FoundationalLemmas.RelativeSmash

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : Monad (Spectrum.{u, v} (IndexingSet.univ : IndexingSet U))} {L : LSmashStructure 𝕃}
  {R : L.SAlgebra}

/-- The section `X → R ∧ X` that the unit of `R` gives for an S-module `X`. -/
def unitSection (X : L.SModule) : X.obj ⟶ (L.smash.obj R.carrier.obj).obj X.obj :=
  have : IsIso (L.unitMap.app X.obj) := X.property
  inv (L.unitMap.app X.obj) ≫ (L.smash.map R.unit).app X.obj

/-- Inserting the unit of `R` and letting it act is the identity, for every action of `R` on the
right that is unital. -/
theorem map_unitSection_act {K : 𝕃.Algebra} (ρ : (L.smash.obj K).obj R.carrier.obj ⟶ K)
    (hρ : (L.smash.obj K).map R.unit ≫ ρ = (L.braid K L.sphere).hom ≫ L.unitMap.app K)
    (X : L.SModule) :
    (L.smash.obj K).map (unitSection (R := R) X) ≫ (L.assoc K R.carrier.obj X.obj).inv ≫
      (L.smash.map ρ).app X.obj = 𝟙 _ := by
  have : IsIso (L.unitMap.app X.obj) := X.property
  have h : (L.smash.obj K).map ((L.smash.map R.unit).app X.obj) ≫
      (L.assoc K R.carrier.obj X.obj).inv = (L.assoc K L.sphere X.obj).inv ≫
        (L.smash.map ((L.smash.obj K).map R.unit)).app X.obj := by
    rw [Iso.comp_inv_eq, Category.assoc, L.assoc_naturality_middle, Iso.inv_hom_id_assoc]
  rw [unitSection, Functor.map_comp, Category.assoc, reassoc_of% h, ← NatTrans.comp_app,
    ← Functor.map_comp L.smash, hρ, ← L.assoc_comp_map_unitMap, Iso.inv_hom_id_assoc,
    ← Functor.map_comp]
  exact (congrArg (L.smash.obj K).map (IsIso.inv_hom_id (L.unitMap.app X.obj))).trans
    ((L.smash.obj K).map_id _)

/-- The map `M ∧ (R ∧ X) → M ∧ X` given by the action of `R` on `M`. -/
def freeπ (M : R.RightMod) (X : 𝕃.Algebra) :
    (L.smash.obj M.carrier).obj ((L.smash.obj R.carrier.obj).obj X) ⟶
      (L.smash.obj M.carrier).obj X :=
  (L.assoc M.carrier R.carrier.obj X).inv ≫ (L.smash.map M.ract).app X

/-- The action of `R` on `M` coequalizes the defining pair of maps of `M` and a free module. -/
theorem freeπ_condition (M : R.RightMod) (X : 𝕃.Algebra) :
    (L.smash.map M.ract).app ((L.smash.obj R.carrier.obj).obj X) ≫ freeπ M X =
      ((L.assoc M.carrier R.carrier.obj ((L.smash.obj R.carrier.obj).obj X)).hom ≫
        (L.smash.obj M.carrier).map (L.smashRModule R X).obj.act) ≫ freeπ M X := by
  have h₁ : (L.smash.map M.ract).app ((L.smash.obj R.carrier.obj).obj X) ≫
      (L.assoc M.carrier R.carrier.obj X).inv =
        (L.assoc ((L.smash.obj M.carrier).obj R.carrier.obj) R.carrier.obj X).inv ≫
          (L.smash.map ((L.smash.map M.ract).app R.carrier.obj)).app X := by
    rw [Iso.comp_inv_eq, Category.assoc, L.assoc_naturality_left, Iso.inv_hom_id_assoc]
  have h₂ : (L.smash.obj M.carrier).map ((L.smash.map R.mul).app X) ≫
      (L.assoc M.carrier R.carrier.obj X).inv =
        (L.assoc M.carrier ((L.smash.obj R.carrier.obj).obj R.carrier.obj) X).inv ≫
          (L.smash.map ((L.smash.obj M.carrier).map R.mul)).app X := by
    rw [Iso.comp_inv_eq, Category.assoc, L.assoc_naturality_middle, Iso.inv_hom_id_assoc]
  have h₃ : (L.assoc M.carrier R.carrier.obj ((L.smash.obj R.carrier.obj).obj X)).hom ≫
      (L.smash.obj M.carrier).map (L.assoc R.carrier.obj R.carrier.obj X).inv ≫
        (L.assoc M.carrier ((L.smash.obj R.carrier.obj).obj R.carrier.obj) X).inv =
      (L.assoc ((L.smash.obj M.carrier).obj R.carrier.obj) R.carrier.obj X).inv ≫
        (L.smash.map (L.assoc M.carrier R.carrier.obj R.carrier.obj).hom).app X := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← L.pentagon]
    simp only [Category.assoc, Iso.map_hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  change (L.smash.map M.ract).app ((L.smash.obj R.carrier.obj).obj X) ≫ freeπ M X =
    ((L.assoc M.carrier R.carrier.obj ((L.smash.obj R.carrier.obj).obj X)).hom ≫
      (L.smash.obj M.carrier).map
        ((L.assoc R.carrier.obj R.carrier.obj X).inv ≫ (L.smash.map R.mul).app X)) ≫ freeπ M X
  rw [freeπ, reassoc_of% h₁, Functor.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% h₂, reassoc_of% h₃, ← NatTrans.comp_app, ← Functor.map_comp, M.ract_assoc,
    Functor.map_comp, NatTrans.comp_app, Functor.map_comp, NatTrans.comp_app]

/-- Every map that coequalizes the defining pair factors through the action, by the unit. -/
theorem freeπ_section (M : R.RightMod) (X : L.SModule) {Z : 𝕃.Algebra}
    (f : (L.smash.obj M.carrier).obj ((L.smash.obj R.carrier.obj).obj X.obj) ⟶ Z)
    (hf : (L.smash.map M.ract).app ((L.smash.obj R.carrier.obj).obj X.obj) ≫ f =
      ((L.assoc M.carrier R.carrier.obj ((L.smash.obj R.carrier.obj).obj X.obj)).hom ≫
        (L.smash.obj M.carrier).map (L.smashRModule R X.obj).obj.act) ≫ f) :
    freeπ M X.obj ≫ (L.smash.obj M.carrier).map (unitSection X) ≫ f = f := by
  rw [freeπ, Category.assoc, ← (L.smash.map M.ract).naturality_assoc]
  change (L.assoc M.carrier R.carrier.obj X.obj).inv ≫
    (L.smash.obj ((L.smash.obj M.carrier).obj R.carrier.obj)).map (unitSection X) ≫
      (L.smash.map M.ract).app ((L.smash.obj R.carrier.obj).obj X.obj) ≫ f = f
  rw [hf]
  change (L.assoc M.carrier R.carrier.obj X.obj).inv ≫
    (L.smash.obj ((L.smash.obj M.carrier).obj R.carrier.obj)).map (unitSection X) ≫
      ((L.assoc M.carrier R.carrier.obj ((L.smash.obj R.carrier.obj).obj X.obj)).hom ≫
        (L.smash.obj M.carrier).map ((L.assoc R.carrier.obj R.carrier.obj X.obj).inv ≫
          (L.smash.map R.mul).app X.obj)) ≫ f = f
  rw [Category.assoc, reassoc_of% (L.assoc_naturality_right M.carrier R.carrier.obj
      (unitSection (R := R) X)), Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc,
    map_unitSection_act R.mul R.mul_unit X]
  exact (((L.smash.obj M.carrier).map_id _).symm ▸ Category.id_comp f :)

/-- **The free module.** For an S-module `X` the smash product `M ∧ X`, with the action of `R` on
`M` as quotient map, is a relative smash product of `M` and the free module `R ∧ X`. -/
theorem exists_relativeSmash_smashRModule (M : R.RightMod) (X : L.SModule) :
    ∃ (P : RelativeSmash M (L.smashRModule R X.obj))
      (e : P.obj.obj ≅ (L.smash.obj M.carrier).obj X.obj),
        P.π.hom ≫ e.hom = freeπ M X.obj := by
  have hs : (L.smash.obj M.carrier).map (unitSection X) ≫ freeπ M X.obj = 𝟙 _ :=
    map_unitSection_act M.ract M.ract_unit X
  refine ⟨{
    obj := ⟨(L.smash.obj M.carrier).obj X.obj, L.isSModule_smash M.isSModule _⟩
    π := ObjectProperty.homMk (freeπ M X.obj)
    condition := ObjectProperty.hom_ext _ (freeπ_condition M X.obj)
    isColimit := Cofork.IsColimit.mk' _ fun s =>
      ⟨ObjectProperty.homMk ((L.smash.obj M.carrier).map (unitSection X) ≫ s.π.hom),
        ObjectProperty.hom_ext _ (freeπ_section M X s.π.hom
          (congrArg (fun φ => φ.hom) s.condition)), fun {m} hm => ?_⟩ }, Iso.refl _, ?_⟩
  · refine ObjectProperty.hom_ext _ ?_
    change m.hom = (L.smash.obj M.carrier).map (unitSection X) ≫ s.π.hom
    rw [← hm]
    exact (Category.id_comp _).symm.trans ((congrArg (· ≫ m.hom) hs.symm).trans
      (Category.assoc _ _ _))
  · exact Category.comp_id _

end FoundationalLemmas.RelativeSmash
