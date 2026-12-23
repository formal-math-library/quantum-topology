import Canon.Lemmas.StatementNotions.WebsterWilliamson.ClosedTransport
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Recollement

/-!
# Direct images and closed subsets

The derived direct image of a complex that is supported in the preimage of a closed subset is
supported in the subset. Let `h` be a map such that the direct image of an inverse image is the
given complex, and let `b` be a proper map. Then the derived direct image along `h ≫ b` commutes on
inverse images along `h` with restriction to closed subsets.

## Main results

* `FurtherNotions.WebsterWilliamson.hasStalksIn_directImagePlus`
* `FurtherNotions.WebsterWilliamson.isIso_supportPlus_map_directImage`
* `FurtherNotions.WebsterWilliamson.isIso_cutClosedPlus_map_directImage`
-/

universe w w' u

open CategoryTheory TopologicalSpace TopCat.Sheaf.Microlocal StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {R : Type u} [Ring R] {X Y Z : TopCat.{u}}
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} R)]

/-- A complex supported in a closed subset is its derived sections supported there. -/
theorem isIso_supportPlusMap (C : Closeds X) {A : DPlus R X} (hA : HasStalksInPlus (C : Set X) A) :
    IsIso ((supportPlusMap R C).app A) := by
  obtain ⟨a, ha⟩ := (bijective_comp_supportPlusMap C hA A).2 (𝟙 A)
  refine ⟨a, (bijective_comp_supportPlusMap C (hasStalksIn_supportPlus C A) A).1 ?_, ha⟩
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ha).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm))

/-- The derived sections supported in a closed subset invert their map to the identity. -/
theorem isIso_map_supportPlusMap (C : Closeds X) (E : DPlus R X) :
    IsIso ((supportPlus R C).map ((supportPlusMap R C).app E)) := by
  have h := isIso_supportPlusMap C (hasStalksIn_supportPlus C E)
  have h' : (supportPlus R C).map ((supportPlusMap R C).app E) = (supportPlusMap R C).app _ :=
    (bijective_comp_supportPlusMap C (hasStalksIn_supportPlus C _) E).1
      ((supportPlusMap R C).naturality ((supportPlusMap R C).app E))
  rwa [h']

/-- The derived direct image of a complex supported in the preimage of a closed subset is supported
in the subset. -/
theorem hasStalksIn_directImagePlus (f : X ⟶ Y) (C : Closeds Y) {A : DPlus R X}
    (hA : HasStalksInPlus (C.preimage f.hom.continuous : Set X) A) :
    HasStalksInPlus (C : Set Y) ((directImagePlus R f).obj A) := fun y hy ↦ by
  have := isIso_supportPlusMap _ hA
  exact (hasStalksIn_supportPlus C _ y hy).of_iso ((stalkPlus R y).mapIso
    ((directImagePlus R f).mapIso (asIso ((supportPlusMap R _).app A)).symm ≪≫
      (RespectsClosed.supportIso (directImageAdjunction R f)
        (respectsClosed_inverseImagePlus f C)).app A))

/-- The derived direct image commutes with the derived sections supported in a closed subset. -/
theorem isIso_supportPlus_map_directImage (f : X ⟶ Y) (C : Closeds Y) (E : DPlus R X) :
    IsIso ((supportPlus R C).map ((directImagePlus R f).map
      ((supportPlusMap R (C.preimage f.hom.continuous)).app E))) :=
  (NatIso.isIso_map_iff (RespectsClosed.supportIso (directImageAdjunction R f)
    (respectsClosed_inverseImagePlus f C)) _).1
      (@Functor.map_isIso _ _ _ _ _ _ (directImagePlus R f) _ (isIso_map_supportPlusMap _ E))

/-- Let the unit of the inverse and direct image along `h` be invertible, and let `b` be a closed
map with compact fibres. On inverse images along `h`, the derived direct image along `h ≫ b`
commutes with restriction to a closed subset. -/
theorem isIso_cutClosedPlus_map_directImage [T2Space Y] {h : X ⟶ Y}
    (hh : IsIso (directImageAdjunction R h).unit) {b : Y ⟶ Z} (hb : IsClosedMap b)
    (hc : ∀ z, IsCompact (b ⁻¹' {z})) (C : Closeds Z) {E : DPlus R X}
    (hE : (inverseImagePlus R h).essImage E) :
    IsIso ((cutClosedPlus R C).map ((directImagePlus R (h ≫ b)).map
      ((cutClosedPlusMap R (C.preimage (h ≫ b).hom.continuous)).app E))) := by
  obtain ⟨F, ⟨e⟩⟩ := hE
  let D := C.preimage b.hom.continuous
  let D' := C.preimage (h ≫ b).hom.continuous
  let r := respectsClosed_inverseImagePlus (R := R) h D
  refine isIso_cutClosedPlus_map C _ fun z hz ↦ ?_
  let G := directImagePlus R (h ≫ b) ⋙ stalkPlus R z
  have h₁ : IsIso ((stalkPlus R z).map
      ((directImagePlus R b).map ((cutClosedPlusMap R D).app F))) :=
    isIso_stalkPlus_directImagePlus_map hb hc _ z fun y hy ↦
      isIso_stalk_cutClosedPlusMap D (show b y ∈ C from hy ▸ hz) F
  have h₂ : IsIso (G.map ((inverseImagePlus R h).map ((cutClosedPlusMap R D).app F))) :=
    (NatIso.isIso_map_iff (Functor.isoWhiskerRight (asIso (directImageAdjunction R h).unit)
      (directImagePlus R b ⋙ stalkPlus R z) ≪≫ Functor.isoWhiskerLeft (inverseImagePlus R h)
        (Functor.isoWhiskerRight (directImageCompIso R h b).symm (stalkPlus R z)))
          ((cutClosedPlusMap R D).app F)).1 h₁
  rw [← r.cutClosedPlusMap_cutIso F, G.map_comp] at h₂
  have h₃ : IsIso (G.map ((cutClosedPlusMap R D').app ((inverseImagePlus R h).obj F))) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ (Functor.map_isIso G (r.cutIso.hom.app F)) h₂
  exact (NatTrans.isIso_app_iff_of_iso (Functor.whiskerRight (cutClosedPlusMap R D') G) e).1 h₃

end FurtherNotions.WebsterWilliamson
