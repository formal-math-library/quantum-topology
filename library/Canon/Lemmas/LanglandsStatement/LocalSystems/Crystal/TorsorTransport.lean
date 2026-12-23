import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Algebra
import Canon.Lemmas.LanglandsStatement.LocalSystems.ConnectionTransport
import Canon.Lemmas.LanglandsStatement.LocalSystems.Crystal.GlobalTransport

/-!
# A connection on a torsor is a crystal of torsors

On a smooth curve in characteristic zero a connection on a torsor under an affine group extends to
exactly one transport of its points along all nilpotently close points. The transport commutes
with the action, and maps of torsors with connection commute with it: the torsors with connection
are the torsors with equivariant descent data to the de Rham space.

## Main results

* `AlgebraicGeometry.SchemeTorsor.Connection.existsUnique_transport`: existence and uniqueness.
* `AlgebraicGeometry.SchemeTorsor.Connection.map_act`: the transport is equivariant.
* `AlgebraicGeometry.TorsorWithConnection.map_hom`: maps commute with the transports.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits DeRhamCrystal
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd)

namespace AlgebraicGeometry.SchemeTorsor.Connection

variable {k : Type u} [CommRing k] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] {P : SchemeTorsor G X}
  (C : P.Connection)

/-- The first order data of a connection. -/
def firstTransport : FirstTransport P.proj where
  map c p hp := C.transport c p hp
  map_proj c p hp := C.transport_proj c p hp
  comp_map φ c p hp _ := C.comp_transport c p hp (algHomEquivSpec φ)
  map_diag _ p h := C.transport_diag _ p h rfl

variable [Algebra ℚ k] [SmoothOfRelativeDimension 1 X.hom] [IsAffineHom G.hom]

/-- **A connection extends to exactly one transport along nilpotently close points.** -/
theorem existsUnique_transport :
    ∃! τ : Transport P.proj (fun _ _ _ a b => IsClose a b), τ.Extends C.firstTransport :=
  have := P.isAffineHom_proj
  C.firstTransport.existsUnique_transport

variable {C}

set_option backward.isDefEq.respectTransparency.types false in
/-- **The transport commutes with the action.** -/
theorem map_act {τ : Transport P.proj (fun _ _ _ a b => IsClose a b)}
    (hτ : τ.Extends C.firstTransport) {T : Type u} [CommRing T] [Algebra k T]
    (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot)
    (g : (Spec (.of T)).asOver (Spec (.of k)) ⟶ G) (b) (h : IsClose (p ≫ P.proj) b) (h') :
    τ.map (lift p g ≫ P.act) b h' = lift (τ.map p b h) g ≫ P.act := by
  have := P.isAffineHom_proj
  have hfst : IsAffineHom (fst P.tot G).left := by
    rw [Over.fst_left]
    exact MorphismProperty.pullback_fst _ _ inferInstance
  have : IsAffineHom (fst P.tot G ≫ P.proj).left := by
    rw [Over.comp_left]
    infer_instance
  -- the product carries the transport of `P` and the constant one of `G`
  have hfst' : ∀ {T : Type u} [CommRing T] [Algebra k T]
      (q : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot ⊗ G) (b : _ ⟶ X),
      IsClose (q ≫ fst P.tot G ≫ P.proj) b → IsClose ((q ≫ fst P.tot G) ≫ P.proj) b :=
    fun q b h => by rwa [Category.assoc]
  let σ : Transport (fst P.tot G ≫ P.proj) (fun _ _ _ a b => IsClose a b) :=
  { map := fun q b h => lift (τ.map (q ≫ fst P.tot G) b (hfst' q b h)) (q ≫ snd P.tot G)
    map_proj := fun q b h => by rw [lift_fst_assoc, τ.map_proj]
    comp_map := fun φ q b h h' => by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, lift_fst, τ.comp_map φ _ _ _ (by simpa using h')]
        exact τ.map_congr (Category.assoc _ _ _).symm rfl
      · simp
    map_self := fun q h => by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst]
        exact (τ.map_congr rfl (Category.assoc _ _ _).symm (h' := .refl _)).trans (τ.map_self _ _)
      · simp
    map_map := fun q b b' h h' h'' => by
      apply CartesianMonoidalCategory.hom_ext
      · refine (lift_fst _ _).trans (Eq.trans ?_ (lift_fst _ _).symm)
        refine (τ.map_congr (lift_fst _ _) rfl (h' := ?_)).trans (τ.map_map _ _ _ _ _ _)
        simpa using h'
      · simp }
  have hσ : IsClose ((lift p g) ≫ fst P.tot G ≫ P.proj) b := by
    rwa [lift_fst_assoc]
  refine (σ.map_comp_of_firstOrder_curve τ P.act P.act_proj (fun c q hq k₁ k₂ => ?_)
    (lift p g) b hσ h').trans ?_
  · have hq' : (q ≫ fst P.tot G) ≫ P.proj = c ≫ firstSnd X := by rw [Category.assoc, hq]
    have hqa : (lift (q ≫ fst P.tot G) (q ≫ snd P.tot G) ≫ P.act) ≫ P.proj = c ≫ firstSnd X := by
      rw [Category.assoc, P.act_proj, lift_fst_assoc, hq']
    have hsplit : q ≫ P.act = lift (q ≫ fst P.tot G) (q ≫ snd P.tot G) ≫ P.act := by
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    refine (τ.map_congr hsplit rfl (h' := hsplit ▸ k₂)).trans ((hτ c _ hqa _).trans ?_)
    refine (C.transport_act c _ hq' _).trans ?_
    exact congrArg (fun z => lift z (q ≫ snd P.tot G) ≫ P.act)
      (hτ c _ hq' (hfst' q _ k₁)).symm
  · change lift (τ.map (lift p g ≫ fst P.tot G) b _) (lift p g ≫ snd P.tot G) ≫ P.act = _
    rw [τ.map_congr (lift_fst p g) rfl (h' := h), lift_snd]

end AlgebraicGeometry.SchemeTorsor.Connection

namespace AlgebraicGeometry.TorsorWithConnection

variable {k : Type u} [CommRing k] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] {P Q : TorsorWithConnection G X}

/-- A map of torsors with connection commutes with the transport of first order. -/
theorem transport_hom (φ : P ⟶ Q) {T : Over (Spec (CommRingCat.of k))}
    (c : T ⟶ firstOver X) (p : T ⟶ P.torsor.tot) (hp : p ≫ P.torsor.proj = c ≫ firstSnd X) :
    P.connection.transport c p hp ≫ φ.toTorsorHom.hom =
      Q.connection.transport c (p ≫ φ.toTorsorHom.hom)
        (by rw [Category.assoc, SchemeTorsor.Hom.hom_proj, hp]) := by
  have h := congrArg SchemeTorsor.Hom.hom φ.comm
  simp only [SchemeTorsor.comp_hom] at h
  have hl : (P.torsor.isPullback_pullbackFst (firstSnd X)).lift p c hp ≫
      (SchemeTorsor.pullbackMap (firstSnd X) φ.toTorsorHom).hom =
      (Q.torsor.isPullback_pullbackFst (firstSnd X)).lift (p ≫ φ.toTorsorHom.hom) c
        (by rw [Category.assoc, SchemeTorsor.Hom.hom_proj, hp]) := by
    apply (Q.torsor.isPullback_pullbackFst (firstSnd X)).hom_ext
    · simp [SchemeTorsor.pullbackMap_fst]
    · simp
  simp only [SchemeTorsor.Connection.transport, Category.assoc, ← hl, reassoc_of% h,
    SchemeTorsor.pullbackMap_fst]

variable [Algebra ℚ k] [SmoothOfRelativeDimension 1 X.hom] [IsAffineHom G.hom]

/-- **A map of torsors with connection commutes with the transports along all close points.** -/
theorem map_hom (φ : P ⟶ Q)
    {τ : Transport P.torsor.proj (fun _ _ _ a b => IsClose a b)}
    (hτ : τ.Extends P.connection.firstTransport)
    {τ' : Transport Q.torsor.proj (fun _ _ _ a b => IsClose a b)}
    (hτ' : τ'.Extends Q.connection.firstTransport) {T : Type u} [CommRing T] [Algebra k T]
    (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.torsor.tot) (b)
    (h : IsClose (p ≫ P.torsor.proj) b) (h') :
    τ'.map (p ≫ φ.toTorsorHom.hom) b h' = τ.map p b h ≫ φ.toTorsorHom.hom := by
  have := P.torsor.isAffineHom_proj
  have := Q.torsor.isAffineHom_proj
  refine τ.map_comp_of_firstOrder_curve τ' _ φ.toTorsorHom.hom_proj (fun c q hq k₁ k₂ => ?_)
    p b h h'
  rw [hτ c q hq k₁, hτ' c _ (by rw [Category.assoc, SchemeTorsor.Hom.hom_proj, hq]) k₂]
  exact (transport_hom φ c q hq).symm

end AlgebraicGeometry.TorsorWithConnection
