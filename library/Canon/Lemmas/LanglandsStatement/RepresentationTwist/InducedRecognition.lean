/-
Recognising torsors with connection induced along a homomorphism of groups.
-/
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.InducedSystems

/-!
# Recognising induced torsors with connection

Let a map from a torsor with connection to one for another group be equivariant along a homomorphism
of the groups and horizontal.  Then the second is the torsor with connection which the first
induces, and this identification is natural.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.IsInducing.IsHorizontal`: horizontal maps.
* `ClassicalLanglands.LocalSystemPoint.isoInduced`: the identification.

## Main results

* `ClassicalLanglands.LocalSystemPoint.comp_isoInduced`: **it is natural.**
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.Scheme.diagonalNeighbourhood
  LanglandsTheory.BunPicard

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G G' : Over B} [GrpObj G] [GrpObj G'] {π : G ⟶ G'}

/-- An isomorphism of induced torsors that extends an isomorphism of torsors is the induced one. -/
theorem IsInducing.iso_eq {Y : Over B} {Q Q₁ : SchemeTorsor G Y} {Q' Q₁' : SchemeTorsor G' Y}
    {s : Q.tot ⟶ Q'.tot} {s₁ : Q₁.tot ⟶ Q₁'.tot} (hs : IsInducing π s) (hs₁ : IsInducing π s₁)
    {e : Q ≅ Q₁} {e' : Q' ≅ Q₁'} (h : s ≫ e'.hom.hom = e.hom.hom ≫ s₁) : hs.iso hs₁ e = e' :=
  Iso.ext ((hs.existsUnique_hom hs₁ e.hom).unique (hs.comp_iso_hom hs₁ e) h)

section

variable [IsMonHom π] [IsAffineHom G'.hom] [Flat G'.hom] [LocallyOfFinitePresentation G'.hom]
  {Y : Over B} {P : SchemeTorsor G Y} {P' : SchemeTorsor G' Y} {t : P.tot ⟶ P'.tot}

/-- The identification of a torsor with the one induced from a torsor that maps to it. -/
def inducedAlongIso (ht : IsInducing π t) : inducedAlong π P ≅ P' :=
  (isInducing_toInducedAlong π P).iso ht (Iso.refl P)

@[reassoc (attr := simp)]
theorem toInducedAlong_inducedAlongIso (ht : IsInducing π t) :
    toInducedAlong π P ≫ (inducedAlongIso ht).hom.hom = t :=
  ((isInducing_toInducedAlong π P).comp_iso_hom ht _).trans (Category.id_comp t)

@[reassoc (attr := simp)]
theorem comp_inducedAlongIso_inv (ht : IsInducing π t) :
    t ≫ (inducedAlongIso ht).inv.hom = toInducedAlong π P :=
  (congrArg (· ≫ _) (toInducedAlong_inducedAlongIso ht).symm).trans (by
    rw [Category.assoc, ← comp_hom, Iso.hom_inv_id, id_hom, Category.comp_id])

end

variable {X S : Over B} [IsSeparated X.hom] {P : SchemeTorsor G (X ⊗ S)}
  {P' : SchemeTorsor G' (X ⊗ S)} {t : P.tot ⟶ P'.tot}

/-- A map between torsors for two groups, equivariant along a homomorphism, is **horizontal** for
connections on them if it commutes with the identifications of the fibres at infinitesimally close
points. -/
def IsInducing.IsHorizontal (ht : IsInducing π t) (C : P.ConnectionAlongFst)
    (C' : P'.ConnectionAlongFst) : Prop :=
  C.iso.hom.hom ≫ ht.pull (firstFst X ▷ S) = ht.pull (firstSnd X ▷ S) ≫ C'.iso.hom.hom

/-- For a horizontal map the connection on the target is the induced one. -/
theorem IsInducing.IsHorizontal.iso_eq {ht : IsInducing π t} {C : P.ConnectionAlongFst}
    {C' : P'.ConnectionAlongFst} (h : ht.IsHorizontal C C') :
    (ht.isInducing_pull _).iso (ht.isInducing_pull _) C.iso = C'.iso :=
  IsInducing.iso_eq _ _ h.symm

variable [IsMonHom π] [IsAffineHom G'.hom] [Flat G'.hom] [LocallyOfFinitePresentation G'.hom]

/-- The identification of the fibres of an induced torsor at infinitesimally close points. -/
theorem ConnectionAlongFst.induced_iso (C : P.ConnectionAlongFst) : (C.induced π).iso =
    ((isInducing_toInducedAlong π P).isInducing_pull _).iso
      ((isInducing_toInducedAlong π P).isInducing_pull _) C.iso :=
  rfl

/-- The map to the induced torsor with connection is horizontal. -/
theorem isHorizontal_toInducedAlong (C : P.ConnectionAlongFst) :
    (isInducing_toInducedAlong π P).IsHorizontal C (C.induced π) := by
  rw [IsInducing.IsHorizontal, ConnectionAlongFst.induced_iso, IsInducing.comp_iso_hom]

end AlgebraicGeometry.SchemeTorsor

namespace ClassicalLanglands.LocalSystemPoint

variable {k : CommRingCat.{u}} {X : Over (Spec k)}

/-- The identity of an algebra gives the identity of the base. -/
theorem whiskerLeft_algSpec_map_id (Y : Over (Spec k)) (R : CommAlgCat.{u} k) :
    Y ◁ (algSpec k).map (𝟙 R : R ⟶ R).op = 𝟙 _ := by
  simp

/-- An isomorphism of bundles over one algebra as a map over its identity. -/
@[simps]
def mapOverOfIso {G : Over (Spec k)} [GrpObj G] {R : CommAlgCat.{u} k}
    {P P' : SchemeTorsor G (X ⊗ (algSpec k).obj (op R))} (e : P ≅ P') :
    MapOver (X ◁ (algSpec k).map (𝟙 R : R ⟶ R).op) P P' where
  hom := e.hom.hom
  isPullback := isPullback_of_equivariant _ (by
    rw [Hom.hom_proj, whiskerLeft_algSpec_map_id, Category.comp_id]) e.hom.act_hom
  act_hom := e.hom.act_hom

variable [IsSeparated X.hom] {G G' : Over (Spec k)} [GrpObj G] [GrpObj G'] {π : G ⟶ G'}

/-- Isomorphisms of induced torsors that extend the identity commute with the connections. -/
theorem commutes_mapOverOfIso {R : CommAlgCat.{u} k}
    {E : SchemeTorsor G (X ⊗ (algSpec k).obj (op R))} {D : E.ConnectionAlongFst}
    {P P' : SchemeTorsor G' (X ⊗ (algSpec k).obj (op R))} {C : P.ConnectionAlongFst}
    {C' : P'.ConnectionAlongFst} {s : E.tot ⟶ P.tot} {s' : E.tot ⟶ P'.tot} {hs : IsInducing π s}
    {hs' : IsInducing π s'} (h : hs.IsHorizontal D C) (h' : hs'.IsHorizontal D C') {e : P ≅ P'}
    (he : s ≫ e.hom.hom = s') :
    (mapOverOfIso e).Commutes (firstOver X ◁ (algSpec k).map (𝟙 R : R ⟶ R).op)
      (whisker_exchange (firstSnd X) _) (whisker_exchange (firstFst X) _) C.iso C'.iso := by
  have := hs.commutes_iso hs' (m := .idMap E (whiskerLeft_algSpec_map_id X R))
    (m' := mapOverOfIso e) (he.trans (Category.id_comp s').symm)
    (MapOver.commutes_idMap E _ (whiskerLeft_algSpec_map_id _ R) (whisker_exchange (firstSnd X) _)
      (whisker_exchange (firstFst X) _) D.iso)
  rwa [h.iso_eq, h'.iso_eq] at this

variable [SmoothOfRelativeDimension 1 X.hom] [IsMonHom π] [IsAffineHom G'.hom] [Flat G'.hom]
  [LocallyOfFinitePresentation G'.hom] {A A' : LocalSystemPoint X G'}
  {Q : SchemeTorsor G (X ⊗ (algSpec k).obj (op A.toBunPoint.algebra))} {C : Q.ConnectionAlongFst}
  {t : Q.tot ⟶ A.toBunPoint.torsor.tot} {ht : IsInducing π t}

/-- **A torsor with connection to which another one has a horizontal equivariant map is the one
induced from it.** -/
def isoInduced (h : ht.IsHorizontal C A.connection) :
    A ≅ (induced X π).obj ⟨⟨A.toBunPoint.algebra, Q⟩, C⟩ where
  hom := ⟨⟨𝟙 _, mapOverOfIso (inducedAlongIso ht)⟩,
    commutes_mapOverOfIso (isHorizontal_toInducedAlong C) h (toInducedAlong_inducedAlongIso ht)⟩
  inv := ⟨⟨𝟙 _, mapOverOfIso (inducedAlongIso ht).symm⟩,
    commutes_mapOverOfIso h (isHorizontal_toInducedAlong C) (comp_inducedAlongIso_inv ht)⟩
  hom_inv_id := Hom.ext (BunPoint.Hom.ext (Category.id_comp _) (by
    change (inducedAlongIso ht).inv.hom ≫ (inducedAlongIso ht).hom.hom = 𝟙 _
    rw [← comp_hom, Iso.inv_hom_id, id_hom]))
  inv_hom_id := Hom.ext (BunPoint.Hom.ext (Category.id_comp _) (by
    change (inducedAlongIso ht).hom.hom ≫ (inducedAlongIso ht).inv.hom = 𝟙 _
    rw [← comp_hom, Iso.hom_inv_id, id_hom]))

/-- **The identification with the induced torsor is natural.** -/
theorem comp_isoInduced
    {Q' : SchemeTorsor G (X ⊗ (algSpec k).obj (op A'.toBunPoint.algebra))}
    {C' : Q'.ConnectionAlongFst} {t' : Q'.tot ⟶ A'.toBunPoint.torsor.tot} {ht' : IsInducing π t'}
    (h : ht.IsHorizontal C A.connection) (h' : ht'.IsHorizontal C' A'.connection) (m : A ⟶ A')
    (n : (⟨⟨A.toBunPoint.algebra, Q⟩, C⟩ : LocalSystemPoint X G) ⟶
      ⟨⟨A'.toBunPoint.algebra, Q'⟩, C'⟩) (hn : n.toBunHom.map = m.toBunHom.map)
    (hmn : t' ≫ m.toBunHom.torsor.hom = n.toBunHom.torsor.hom ≫ t) :
    m ≫ (isoInduced h').hom = (isoInduced h).hom ≫ (induced X π).map n := by
  refine Hom.ext (BunPoint.Hom.ext ?_ ?_)
  · exact (Category.comp_id _).trans (hn.symm.trans (Category.id_comp _).symm)
  · change (inducedAlongIso ht').hom.hom ≫ m.toBunHom.torsor.hom =
      (inducedMapOver π n.toBunHom.torsor).hom ≫ (inducedAlongIso ht).hom.hom
    refine (isInducing_toInducedAlong π Q').hom_ext (q := X ◁ (algSpec k).map m.toBunHom.map.op)
      ?_ ?_ ?_ ?_ ?_
    · rw [Category.assoc, m.toBunHom.torsor.isPullback.w, reassoc_of% Hom.hom_proj]
    · rw [reassoc_of% Hom.act_hom, m.toBunHom.torsor.act_hom, comp_lift_assoc]
      simp
    · rw [Category.assoc, Hom.hom_proj, (inducedMapOver π n.toBunHom.torsor).isPullback.w, hn]
    · rw [reassoc_of% (inducedMapOver π n.toBunHom.torsor).act_hom, Hom.act_hom, comp_lift_assoc]
      simp
    · rw [toInducedAlong_inducedAlongIso_assoc, hmn, toInducedAlong_inducedMapOver_assoc,
        toInducedAlong_inducedAlongIso]

end ClassicalLanglands.LocalSystemPoint

end
