import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Homology of a complex of modules tensored with a coefficient module

Let `K` be a complex of modules over a commutative ring `R` and `π` an `R`-module.  The complex
`K ⊗ π` has the terms `K_i ⊗ π` and the differentials `d ⊗ id`; it is
`((tensorRight π).mapHomologicalComplex c).obj K` in Mathlib, and a linear map `f : π ⟶ ρ` induces
the chain map `id ⊗ f`, which is
`(NatTrans.mapHomologicalComplex ((tensoringRight _).map f) c).app K`.

## Main results

* `HomologicalComplex.homologyIsoX`: in a degree `j` where the differentials to and from `K_j`
  vanish, the homology is `K_j`; `HomologicalComplex.homologyIsoX_hom_naturality`: naturally in
  the complex.
* `HomologicalComplex.isZero_homology_tensorRight`: where `K_j` is zero, so is the homology of
  `K ⊗ π`.
* `HomologicalComplex.exists_homology_tensorRight_iso`: where `K_j` is free of rank one and the
  two differentials vanish, the homology of `K ⊗ π` in degree `j` is `π`, naturally in `π`.
* `HomologicalComplex.tensorRightUnitIso`: the isomorphism `K ⊗ R ≅ K`.
-/

universe u

open CategoryTheory Limits MonoidalCategory

namespace HomologicalComplex

section General

variable {V : Type*} [Category V] [Abelian V] {ι : Type*} {c : ComplexShape ι}

/-- In a degree `j` where the differentials to and from the term `K_j` vanish, the homology of the
complex `K` is `K_j`. -/
noncomputable def homologyIsoX (K : HomologicalComplex V c) (j : ι)
    (h₁ : K.d (c.prev j) j = 0) (h₂ : K.d j (c.next j) = 0) : K.homology j ≅ K.X j :=
  (K.isoHomologyπ (c.prev j) j rfl h₁).symm ≪≫ K.iCyclesIso j (c.next j) rfl h₂

/-- The isomorphisms `homologyIsoX` commute with the maps induced by a chain map. -/
theorem homologyIsoX_hom_naturality {K L : HomologicalComplex V c} (φ : K ⟶ L) (j : ι)
    (h₁ : K.d (c.prev j) j = 0) (h₂ : K.d j (c.next j) = 0)
    (h₁' : L.d (c.prev j) j = 0) (h₂' : L.d j (c.next j) = 0) :
    homologyMap φ j ≫ (L.homologyIsoX j h₁' h₂').hom =
      (K.homologyIsoX j h₁ h₂).hom ≫ φ.f j := by
  rw [← cancel_epi (K.homologyπ j)]
  simp only [homologyIsoX, Iso.trans_hom, Iso.symm_hom, iCyclesIso_hom, Category.assoc,
    homologyπ_naturality_assoc, isoHomologyπ_hom_inv_id_assoc, cyclesMap_i]

end General

section Tensor

variable {R : Type u} [CommRing R] {ι : Type*} {c : ComplexShape ι}

/-- Where the term `K_j` is zero, the homology of `K ⊗ π` in degree `j` is zero. -/
theorem isZero_homology_tensorRight (K : HomologicalComplex (ModuleCat.{u} R) c)
    (π : ModuleCat.{u} R) (j : ι) (h : IsZero (K.X j)) :
    IsZero ((((tensorRight π).mapHomologicalComplex c).obj K).homology j) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ ((tensorRight π).map_isZero h)

/-- Let `K` be a complex of `R`-modules whose term `K_j` is isomorphic to `R` and whose
differentials to and from `K_j` vanish.  Then the homology of `K ⊗ π` in degree `j` is
isomorphic to `π`, by isomorphisms under which the map induced by `id ⊗ f` corresponds to `f`,
for every linear map `f : π ⟶ ρ`. -/
theorem exists_homology_tensorRight_iso (K : HomologicalComplex (ModuleCat.{u} R) c) (j : ι)
    (e : K.X j ≅ 𝟙_ (ModuleCat.{u} R)) (h₁ : K.d (c.prev j) j = 0)
    (h₂ : K.d j (c.next j) = 0) :
    ∃ φ : ∀ π : ModuleCat.{u} R,
        (((tensorRight π).mapHomologicalComplex c).obj K).homology j ≅ π,
      ∀ (π ρ : ModuleCat.{u} R) (f : π ⟶ ρ),
        homologyMap ((NatTrans.mapHomologicalComplex ((tensoringRight _).map f) c).app K) j ≫
            (φ ρ).hom = (φ π).hom ≫ f := by
  have hd₁ : ∀ π : ModuleCat.{u} R,
      (((tensorRight π).mapHomologicalComplex c).obj K).d (c.prev j) j = 0 := fun π => by
    rw [Functor.mapHomologicalComplex_obj_d, h₁, Functor.map_zero]
    rfl
  have hd₂ : ∀ π : ModuleCat.{u} R,
      (((tensorRight π).mapHomologicalComplex c).obj K).d j (c.next j) = 0 := fun π => by
    rw [Functor.mapHomologicalComplex_obj_d, h₂, Functor.map_zero]
    rfl
  refine ⟨fun π => homologyIsoX _ j (hd₁ π) (hd₂ π) ≪≫ (tensorRight π).mapIso e ≪≫ λ_ π,
    fun π ρ f => ?_⟩
  have key := homologyIsoX_hom_naturality
    ((NatTrans.mapHomologicalComplex ((tensoringRight _).map f) c).app K) j
    (hd₁ π) (hd₂ π) (hd₁ ρ) (hd₂ ρ)
  simp only [Iso.trans_hom, Category.assoc]
  rw [reassoc_of% key]
  congr 1
  change (K.X j ◁ f) ≫ (e.hom ▷ ρ) ≫ (λ_ ρ).hom = (e.hom ▷ π) ≫ (λ_ π).hom ≫ f
  rw [whisker_exchange_assoc, leftUnitor_naturality]

/-- Tensoring a complex of `R`-modules with the module `R` gives back the complex: the
isomorphism `K ⊗ R ≅ K` is the right unitor `K_i ⊗ R ≅ K_i` in every degree. -/
noncomputable def tensorRightUnitIso (K : HomologicalComplex (ModuleCat.{u} R) c) :
    ((tensorRight (𝟙_ (ModuleCat.{u} R))).mapHomologicalComplex c).obj K ≅ K :=
  Hom.isoOfComponents (fun i => ρ_ (K.X i)) fun i j _ => (rightUnitor_naturality (K.d i j)).symm

end Tensor

end HomologicalComplex
