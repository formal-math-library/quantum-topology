/-
Fields with boundary values of the proofs and official bundles with a given boundary value.
-/
import Canon.FiniteGauge.RelativeBundle
import Canon.Lemmas.FiniteGauge.BundleMap
import Canon.Lemmas.FiniteGauge.RelativeBundle
import Canon.Lemmas.Links2.Proofs.Bordism.Structure
import Canon.Lemmas.Links2.Proofs.FiniteGauge.PrincipalBundle
import Canon.Other.Proofs.TQFT.FiniteGauge.BoundaryField
import Canon.Published2.Bordism.BoundaryInclusion

/-!
# Fields with prescribed boundary values

A field `Canon.FiniteGauge.BoundaryField` on a bordism is a bundle with identifications of its
restrictions to the two ends with two given bundles.  These are the objects of the official
groupoid `FiniteGauge.RelativeBundle` of the bundles over the same bordism whose restriction to the
whole boundary, the disjoint union of the ends, is identified with the disjoint union of the two
bundles.  The isomorphisms of fields are its morphisms, so the classes and their masses agree too.

## Main definitions

* `Published2.Links.FiniteGauge.fieldEquiv`: the fields are the objects of the groupoid.
* `Published2.Links.FiniteGauge.fieldIsoEquiv`: the isomorphisms of fields are its morphisms.
* `Published2.Links.FiniteGauge.fieldClassEquiv`: the classes of fields are its classes.

## Main results

* `Published2.Links.FiniteGauge.boundaryInclusion_eq_sumElim`: the inclusions of the ends.
* `Published2.Links.FiniteGauge.mass_eq`: the mass of a class is one over the order of the official
  automorphism group.
-/

open CategoryTheory FiniteGauge PrincipalBundleB
open Canon.FiniteGauge (BoundaryField inInclusion outInclusion)
open Published2.Bordism (boundaryInclusion)
open Published2.Links.Bordism

noncomputable section

namespace Published2.Links.FiniteGauge

variable {d : ℕ} {X Y : Canon.ClosedOrientedManifold d} {G : Type} [Group G]

/-! ### The ends -/

/-- The inclusion of the incoming end of a bordism is the official one. -/
theorem inEnd_official (W : Canon.Bordism X Y) (x : X.carrier) :
    (official W).inEnd x = officialPoint W (inInclusion W x) :=
  congrArg (fun t => officialPoint W (W.inCollar (x, t))) BordismB.halfLineMk_zero

/-- The inclusion of the outgoing end of a bordism is the official one. -/
theorem outEnd_official (W : Canon.Bordism X Y) (y : Y.carrier) :
    (official W).outEnd y = officialPoint W (outInclusion W y) :=
  congrArg (fun t => officialPoint W (W.outCollar (y, t))) BordismB.halfLineMk_zero

/-- The official inclusion of the boundary of a bordism consists of the inclusions of the incoming
and of the outgoing end in the proofs. -/
theorem boundaryInclusion_eq_sumElim (W : Canon.Bordism X Y) (x : X.carrier ⊕ Y.carrier) :
    boundaryInclusion (official W) x =
      officialPoint W (Sum.elim (inInclusion W) (outInclusion W) x) := by
  rcases x with x | y
  · exact inEnd_official W x
  · exact outEnd_official W y

/-! ### The fields -/

variable {W : Canon.Bordism X Y} {Qin : Canon.FiniteGauge.PrincipalBundle G X.carrier}
  {Qout : Canon.FiniteGauge.PrincipalBundle G Y.carrier}

variable (Qin Qout) in
/-- The two boundary values of a field as one bundle over the whole boundary. -/
def boundaryValue : PrincipalBundleB G ((BordismB.ClosedOrientedManifold.ofOther X).carrier ⊕
    (BordismB.ClosedOrientedManifold.ofOther Y).carrier) :=
  (principalBundle Qin).sum (principalBundle Qout)

/-- The bundle of a field, over the official bordism. -/
def fieldBundle (A : BoundaryField W Qin Qout) : PrincipalBundleB G (official W).carrier :=
  principalBundle A.bundle

/-- The two boundary identifications of a field as one map of bundles from the boundary. -/
def boundaryMap (A : BoundaryField W Qin Qout) :
    ContinuousBundleMap (boundaryValue Qin Qout) (fieldBundle A) where
  toFun := Sum.elim A.inMap A.outMap
  continuous_toFun := A.inMap.continuous'.sumElim A.outMap.continuous'
  map_smul' g q := by
    rcases q with q | q
    exacts [A.inMap.map_smul' g q, A.outMap.map_smul' g q]

/-- The boundary identifications of a field cover the inclusion of the boundary. -/
theorem proj_boundaryMap (A : BoundaryField W Qin Qout) (q : Qin.TotalSpace ⊕ Qout.TotalSpace) :
    (fieldBundle A).proj ((boundaryMap A).toFun q) =
      boundaryInclusion (official W) ((boundaryValue Qin Qout).proj q) := by
  rcases q with q | q
  · exact (A.inMap.proj_apply' q).trans (inEnd_official W _).symm
  · exact (A.outMap.proj_apply' q).trans (outEnd_official W _).symm

/-- The boundary identifications of a field as a morphism of bundles over the boundary. -/
def boundaryHom (A : BoundaryField W Qin Qout) :
    boundaryValue Qin Qout ⟶ (fieldBundle A).pullback (boundaryInclusion (official W)) :=
  (boundaryMap A).toPullback _ (proj_boundaryMap A)

/-- A field with boundary values as an official bundle with a given boundary value. -/
def relativeBundle (A : BoundaryField W Qin Qout) :
    RelativeBundle (boundaryInclusion (official W)) (boundaryValue Qin Qout) :=
  CostructuredArrow.mk (Y := Core.mk (fieldBundle A))
    (⟨(asIso (boundaryHom A)).symm⟩ : (pullbackFunctor G (boundaryInclusion (official W))).core.obj
      (Core.mk (fieldBundle A)) ⟶ Core.mk (boundaryValue Qin Qout))

/-- A morphism to the pull-back of a bundle covers the map of bases. -/
theorem proj_hom_pullback {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    {P : PrincipalBundleB G M} {Q : PrincipalBundleB G N} {f : C(N, M)} (h : Q ⟶ P.pullback f)
    (q : Q.TotalSpace) :
    P.proj ((ContinuousBundleMap.ofPullback P f).toFun (h.toFun q)) = f (Q.proj q) :=
  (Subtype.prop (show {q : N × P.TotalSpace // f q.1 = P.proj q.2} from h.toFun q)).symm.trans
    (congrArg f (h.proj_toFun q))

/-- An official bundle with a given boundary value as a field with boundary values. -/
def ofRelativeBundle
    (R : RelativeBundle (boundaryInclusion (official W)) (boundaryValue Qin Qout)) :
    BoundaryField W Qin Qout :=
  let φ : ContinuousBundleMap (boundaryValue Qin Qout) R.left.of :=
    (Hom.toContinuousBundleMap R.hom.iso.inv).comp (ContinuousBundleMap.ofPullback R.left.of _)
  { bundle := principalBundle.symm (R.left.of : PrincipalBundleB G (official W).carrier)
    inMap :=
      { toFun := fun q => φ.toFun (Sum.inl q)
        continuous' := φ.continuous_toFun.comp continuous_inl
        map_smul' := fun g q => φ.map_smul' g (Sum.inl q)
        proj_apply' := fun q =>
          (proj_hom_pullback R.hom.iso.inv (Sum.inl q)).trans (inEnd_official W _) }
    outMap :=
      { toFun := fun q => φ.toFun (Sum.inr q)
        continuous' := φ.continuous_toFun.comp continuous_inr
        map_smul' := fun g q => φ.map_smul' g (Sum.inr q)
        proj_apply' := fun q =>
          (proj_hom_pullback R.hom.iso.inv (Sum.inr q)).trans (outEnd_official W _) } }

/-- An official bundle with a boundary value is recovered from its field. -/
theorem relativeBundle_ofRelativeBundle
    (R : RelativeBundle (boundaryInclusion (official W)) (boundaryValue Qin Qout)) :
    relativeBundle (ofRelativeBundle R) = R := by
  obtain ⟨⟨P⟩, ⟨⟨⟩⟩, ⟨θ⟩⟩ := R
  have h : boundaryHom (ofRelativeBundle ⟨⟨P⟩, ⟨⟨⟩⟩, ⟨θ⟩⟩) = θ.inv := by
    refine Hom.ext (funext fun q => Subtype.ext (Prod.ext (θ.inv.proj_toFun q).symm ?_))
    rcases q with q | q <;> rfl
  have h' : (asIso (boundaryHom (ofRelativeBundle ⟨⟨P⟩, ⟨⟨⟩⟩, ⟨θ⟩⟩))).symm = θ := Iso.ext_inv h
  unfold relativeBundle
  rw [h']
  rfl

/-- **The fields on a bordism with two given boundary values are the official bundles with the two
boundary values**: the bundle and the identifications are the same. -/
def fieldEquiv :
    BoundaryField W Qin Qout ≃
      RelativeBundle (boundaryInclusion (official W)) (boundaryValue Qin Qout) where
  toFun := relativeBundle
  invFun := ofRelativeBundle
  left_inv _ := rfl
  right_inv := relativeBundle_ofRelativeBundle

/-! ### Isomorphisms and classes -/

variable {A B : BoundaryField W Qin Qout}

/-- A morphism of bundles commutes with the boundary identifications of two fields exactly when it
does so with the official ones. -/
theorem boundaryHom_comp_iff (φ : fieldBundle A ⟶ fieldBundle B) :
    boundaryHom A ≫ φ.pullback (boundaryInclusion (official W)) = boundaryHom B ↔
      (∀ q, φ.toFun (A.inMap q) = B.inMap q) ∧ ∀ q, φ.toFun (A.outMap q) = B.outMap q := by
  constructor
  · intro h
    have h' := fun q => congrArg (ContinuousBundleMap.ofPullback _ _).toFun
      (congrFun (congrArg Hom.toFun h) q)
    exact ⟨fun q => h' (Sum.inl q), fun q => h' (Sum.inr q)⟩
  · rintro ⟨h, h'⟩
    refine Hom.ext (funext fun q => Subtype.ext (Prod.ext rfl ?_))
    rcases q with q | q
    exacts [h q, h' q]

/-- A morphism of bundles is one of official bundles with boundary values exactly when it commutes
with the boundary identifications. -/
theorem core_map_comp_iff (φ : fieldBundle A ≅ fieldBundle B) :
    (pullbackFunctor G (boundaryInclusion (official W))).core.map ⟨φ⟩ ≫ (relativeBundle B).hom =
        (relativeBundle A).hom ↔
      (∀ q, φ.hom.toFun (A.inMap q) = B.inMap q) ∧
        ∀ q, φ.hom.toFun (A.outMap q) = B.outMap q := by
  rw [← boundaryHom_comp_iff]
  constructor
  · intro h
    have h' := congrArg (fun t => t.iso.hom) h
    have h'' : φ.hom.pullback (boundaryInclusion (official W)) ≫ inv (boundaryHom B) =
        inv (boundaryHom A) := h'
    rw [IsIso.comp_inv_eq] at h''
    rw [h'', IsIso.hom_inv_id_assoc]
  · intro h
    refine CoreHom.ext (Iso.ext ?_)
    show φ.hom.pullback (boundaryInclusion (official W)) ≫ inv (boundaryHom B) = inv (boundaryHom A)
    rw [IsIso.comp_inv_eq, ← h, IsIso.inv_hom_id_assoc]

/-- The isomorphism of bundles of an isomorphism of fields, as an official one. -/
def fieldBundleIso (φ : Canon.FiniteGauge.BoundaryField.Iso A B) : fieldBundle A ≅ fieldBundle B :=
  asIso (show fieldBundle A ⟶ fieldBundle B from isoEquivHom φ.toIso)

/-- **The isomorphisms of fields are the official morphisms**: the isomorphism of bundles is the
same. -/
def fieldIsoEquiv : Canon.FiniteGauge.BoundaryField.Iso A B ≃ (fieldEquiv A ⟶ fieldEquiv B) where
  toFun φ := CostructuredArrow.homMk (f := relativeBundle A) (f' := relativeBundle B)
    (CoreHom.mk (fieldBundleIso φ))
    ((core_map_comp_iff (fieldBundleIso φ)).2 ⟨φ.inMap_comp, φ.outMap_comp⟩)
  invFun ψ :=
    have h := (core_map_comp_iff (A := A) (B := B) ψ.left.iso).1 (CostructuredArrow.w ψ)
    ⟨isoEquivHom.symm ψ.left.iso.hom, h.1, h.2⟩
  left_inv _ := Canon.FiniteGauge.BoundaryField.Iso.ext fun _ => rfl
  right_inv _ := CostructuredArrow.hom_ext _ _ (CoreHom.ext (Iso.ext rfl))

/-- The official bundles with a given boundary value form a groupoid. -/
theorem isGroupoid_relativeBundle {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    (f : C(N, M)) (Q : PrincipalBundleB G N) : IsGroupoid (RelativeBundle f Q) :=
  CostructuredArrow.isGroupoid_of_isGroupoid _ _

variable (W Qin Qout) in
/-- **The classes of fields are the official isomorphism classes** of bundles with the two boundary
values. -/
def fieldClassEquiv : Canon.FiniteGauge.BoundaryField.Classes W Qin Qout ≃
    Quotient (isIsomorphicSetoid
      (RelativeBundle (boundaryInclusion (official W)) (boundaryValue Qin Qout))) :=
  Quot.congr fieldEquiv fun _ _ => by
    have := isGroupoid_relativeBundle (boundaryInclusion (official W)) (boundaryValue Qin Qout)
    exact ⟨fun ⟨φ⟩ => ⟨asIso (fieldIsoEquiv φ)⟩, fun ⟨e⟩ => ⟨fieldIsoEquiv.symm e.hom⟩⟩

/-- The mass of the class of a field is one over the order of its official automorphism group. -/
theorem mass_eq (A : BoundaryField W Qin Qout) :
    Canon.FiniteGauge.BoundaryField.Classes.mass (Quot.mk _ A) =
      (Nat.card (Aut (fieldEquiv A)) : ℚ)⁻¹ := by
  have := isGroupoid_relativeBundle (boundaryInclusion (official W)) (boundaryValue Qin Qout)
  rw [card_aut_eq_card_end, ← Nat.card_congr fieldIsoEquiv]
  rfl

end Published2.Links.FiniteGauge

end
