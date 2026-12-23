/-
Twists of torsors with connection.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.LocalSystemLifts
import Canon.Lemmas.LanglandsStatement.RepresentationTwist.ProductConnections
import Canon.MainEquivalence.TorsorTwist

/-!
# Twists of torsors with connection

Let `ρ : G × F ⟶ G` be a homomorphism of group schemes, such as the product of the points of `G`
with those of a central subgroup `F`.  On a smooth curve `X` a torsor `E` of `F` with connection
twists the torsors of `G` with connection: the twist of `P` is induced along `ρ` from the fibre
product of `P` and `E`, with its connection.

## Main definitions

* `AlgebraicGeometry.TorsorWithConnection.constantFamily E`: the inverse images of `E` on the `X_R`.
* `LanglandsStatement.systemTwist ρ E`: the twist, as a functor.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.Scheme.diagonalNeighbourhood ClassicalLanglands
  LanglandsTheory.BunPicard SatakeTheory.MainEquivalence

variable {k : CommRingCat.{u}} {X G F : Over (Spec k)} [GrpObj G] [GrpObj F] [IsSeparated X.hom]

namespace AlgebraicGeometry.TorsorWithConnection

variable (E : TorsorWithConnection F X)

/-- The inverse image on `X × S` of a torsor with connection on `X` has a compatible connection. -/
theorem exists_commutes_ofPullback (S : Over (Spec k)) :
    ∃ e, (MapOver.ofPullback E.torsor (fst X S)).Commutes (fst (firstOver X) S)
      (whiskerRight_fst (firstSnd X) S).symm (whiskerRight_fst (firstFst X) S).symm e
        E.connection.iso :=
  MapOver.exists_commutes _ _ _ _ _

/-- The connection along `X` on the inverse image on `X × S` of a torsor with connection on `X`. -/
def connectionAlongFst (S : Over (Spec k)) : (E.torsor.pullback (fst X S)).ConnectionAlongFst :=
  ⟨(E.exists_commutes_ofPullback S).choose,
    (E.exists_commutes_ofPullback S).choose_spec.isIdOnSection
      (whiskerRight_fst (firstDiag X) S) _ _ _ _ E.connection.iso_diag⟩

/-- The maps of these inverse images carry the connections to each other. -/
theorem commutes_pullbackFstMap {S S' : Over (Spec k)} (g : S' ⟶ S) :
    (pullbackFstMap E.torsor g).Commutes (firstOver X ◁ g) (whisker_exchange (firstSnd X) g)
      (whisker_exchange (firstFst X) g) (E.connectionAlongFst S').iso
        (E.connectionAlongFst S).iso :=
  .of_comp (whiskerLeft_fst X g) (MapOver.lift_hom_fst _ _ _ (whiskerLeft_fst X g)).symm
    (whiskerLeft_fst (firstOver X) g).symm (E.exists_commutes_ofPullback S).choose_spec
      (E.exists_commutes_ofPullback S').choose_spec

variable [SmoothOfRelativeDimension 1 X.hom]

/-- **The constant families of a torsor with connection** on a curve `X`: its inverse images on the
`X_R`. -/
def constantFamily : CommAlgCat.{u} k ⥤ LocalSystemPoint X F where
  obj R := ⟨⟨R, E.torsor.pullback (fst X _)⟩, E.connectionAlongFst _⟩
  map f := ⟨⟨f, pullbackFstMap E.torsor _⟩, E.commutes_pullbackFstMap _⟩
  map_id R := LocalSystemPoint.Hom.ext (BunPoint.Hom.ext rfl
    (congrArg MapOver.hom (pullbackFstMap_id E.torsor (by simp))))
  map_comp f g := LocalSystemPoint.Hom.ext (BunPoint.Hom.ext rfl
    (congrArg MapOver.hom (pullbackFstMap_comp E.torsor (by simp))))

end AlgebraicGeometry.TorsorWithConnection

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G F : Over B} [GrpObj G] [GrpObj F] {Y : Over B} (P : SchemeTorsor G Y)
  (E : SchemeTorsor F Y)

theorem isIso_lift_fst_snd : IsIso (lift (fst G F) (snd G F)) := by
  rw [lift_fst_snd]
  infer_instance

theorem isInducing_prodFst : IsInducing (fst G F) (P.prodFst E) :=
  ⟨rfl, P.act_prodFst E⟩

theorem isInducing_prodSnd : IsInducing (snd G F) (P.prodSnd E) :=
  ⟨(P.isPullback_prodFst E).w.symm, P.act_prodSnd E⟩

end AlgebraicGeometry.SchemeTorsor

namespace LanglandsStatement

attribute [local instance] isIso_lift_fst_snd

/-- The connection on the fibre product of a torsor on `X × S` and the inverse image of `E`. -/
def prodConnection (E : TorsorWithConnection F X) {S : Over (Spec k)} {P : SchemeTorsor G (X ⊗ S)}
    (c : P.ConnectionAlongFst) : (P.prod (E.torsor.pullback (fst X S))).ConnectionAlongFst :=
  .ofParts (isInducing_prodFst _ _) (isInducing_prodSnd _ _) c (E.connectionAlongFst S)

theorem prodConnection_iso (E : TorsorWithConnection F X) {S : Over (Spec k)}
    {P : SchemeTorsor G (X ⊗ S)} (c : P.ConnectionAlongFst) : (prodConnection E c).iso =
      (isInducing_prodFst P _).pullIso (isInducing_prodSnd P _) c.iso
        (E.connectionAlongFst S).iso :=
  rfl

/-- The maps of fibre products carry the connections to each other. -/
theorem commutes_prodMapOver (E : TorsorWithConnection F X) {S S' : Over (Spec k)} {g : S' ⟶ S}
    {P : SchemeTorsor G (X ⊗ S)} {P' : SchemeTorsor G (X ⊗ S')} {c : P.ConnectionAlongFst}
    {c' : P'.ConnectionAlongFst} {m : MapOver (X ◁ g) P' P}
    (h : m.Commutes (firstOver X ◁ g) (whisker_exchange (firstSnd X) g)
      (whisker_exchange (firstFst X) g) c'.iso c.iso) :
    (prodMapOver m (pullbackFstMap E.torsor g)).Commutes (firstOver X ◁ g)
      (whisker_exchange (firstSnd X) g) (whisker_exchange (firstFst X) g)
      (prodConnection E c').iso (prodConnection E c).iso :=
  (isInducing_prodFst _ _).commutes_pullIso (isInducing_prodSnd _ _) (isInducing_prodFst _ _)
    (isInducing_prodSnd _ _) (prodMapOver_hom_fst _ _) (prodMapOver_hom_snd _ _) h
      (E.commutes_pullbackFstMap g)

variable (ρ : G ⊗ F ⟶ G) [IsMonHom ρ] [IsAffineHom G.hom] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom]

/-- The maps of twists carry the connections to each other. -/
theorem commutes_twistMap (E : TorsorWithConnection F X) {S S' : Over (Spec k)} {g : S' ⟶ S}
    {P : SchemeTorsor G (X ⊗ S)} {P' : SchemeTorsor G (X ⊗ S')} {c : P.ConnectionAlongFst}
    {c' : P'.ConnectionAlongFst} {m : MapOver (X ◁ g) P' P}
    (h : m.Commutes (firstOver X ◁ g) (whisker_exchange (firstSnd X) g)
      (whisker_exchange (firstFst X) g) c'.iso c.iso) :
    (twistMap ρ m (pullbackFstMap E.torsor g)).Commutes (firstOver X ◁ g)
      (whisker_exchange (firstSnd X) g) (whisker_exchange (firstFst X) g)
      ((prodConnection E c').induced ρ).iso ((prodConnection E c).induced ρ).iso :=
  (isInducing_toInducedAlong ρ _).commutes_iso (isInducing_toInducedAlong ρ _)
    (toInducedAlong_inducedMapOver _) (commutes_prodMapOver E h)

variable [SmoothOfRelativeDimension 1 X.hom] (E : TorsorWithConnection F X)

/-- **The twist of torsors with connection** on a curve by a torsor with connection `E`, along a
homomorphism `G × F ⟶ G`: the torsor induced from the fibre product with `E`, with its
connection. -/
def systemTwist : LocalSystemPoint X G ⥤ LocalSystemPoint X G where
  obj A := ⟨(twistFunctor ρ E.torsor).obj A.toBunPoint, (prodConnection E A.connection).induced ρ⟩
  map m := ⟨(twistFunctor ρ E.torsor).map m.toBunHom, commutes_twistMap ρ E m.comm⟩
  map_id A := LocalSystemPoint.Hom.ext ((twistFunctor ρ E.torsor).map_id A.toBunPoint)
  map_comp m n :=
    LocalSystemPoint.Hom.ext ((twistFunctor ρ E.torsor).map_comp m.toBunHom n.toBunHom)

end LanglandsStatement

end
