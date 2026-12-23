import Canon.AlgebraicTopology.TQFT.FiniteGauge.Bundle
import Canon.FiniteGauge.RelativeBundle
import Canon.Lemmas.CategoryTheory.CostructuredArrowCore
import Canon.Lemmas.FiniteGauge.BundleMap
import Canon.Lemmas.Links3.Proofs.FiniteGauge.Bundle
import Canon.Other.Proofs.TQFT.FiniteGauge.BoundaryField

/-!
# Bundles on a bordism with prescribed boundary values

A field of the proofs on a bordism, with boundary values `Qin` and `Qout`, is a bundle on the
bordism with bundle maps from `Qin` and `Qout` over the inclusions of the two ends.  Officially it
is a bundle with an isomorphism from its pull-back to the disjoint union of the two ends to the
disjoint union of `Qin` and `Qout`.  The two notions have the same objects, the same isomorphisms
and the same masses.

## Main results

* `fieldEquiv`: the fields are the official relative bundles.
* `fieldIsoEquiv`, `fieldClassEquiv`: so are their isomorphisms and their isomorphism classes.
* `isoClassMass_fieldClassEquiv`: a class of fields has the official mass.
-/

open CategoryTheory FiniteGauge.PrincipalBundleB
open Canon.FiniteGauge (BoundaryField inInclusion outInclusion)
open scoped ENNReal

noncomputable section

namespace Published3.Links.GaugeBundle

variable {G : Type} [Group G] {d : ℕ} {X Y : Canon.ClosedOrientedManifold d}

/-- The inclusion of both ends of a bordism, on their disjoint union. -/
def ends (W : Canon.Bordism X Y) : C(X.carrier ⊕ Y.carrier, W.carrier) :=
  ⟨Sum.elim (inInclusion W) (outInclusion W),
    (inInclusion W).continuous.sumElim (outInclusion W).continuous⟩

variable {W : Canon.Bordism X Y} {Qin : Canon.FiniteGauge.PrincipalBundle G X.carrier}
  {Qout : Canon.FiniteGauge.PrincipalBundle G Y.carrier}

/-- The two bundle maps of a field, as an identification of the boundary values with the restriction
of the bundle to both ends. -/
def boundaryHom (A : BoundaryField W Qin Qout) :
    (toOfficial Qin).sum (toOfficial Qout) ⟶ (toOfficial A.bundle).pullback (ends W) :=
  ContinuousBundleMap.toPullback
    { toFun := Sum.elim A.inMap A.outMap
      continuous_toFun := A.inMap.continuous'.sumElim A.outMap.continuous'
      map_smul' := fun g => by
        rintro (q | q)
        exacts [A.inMap.map_smul' g q, A.outMap.map_smul' g q] }
    (ends W) (by
      rintro (q | q)
      exacts [A.inMap.proj_apply' q, A.outMap.proj_apply' q])

/-- The field given by a bundle and an identification of the boundary values with its restriction to
both ends. -/
def ofBoundaryHom {P : FiniteGauge.PrincipalBundleB G W.carrier}
    (θ : (toOfficial Qin).sum (toOfficial Qout) ⟶ P.pullback (ends W)) :
    BoundaryField W Qin Qout :=
  let φ := (Hom.toContinuousBundleMap θ).comp (ContinuousBundleMap.ofPullback P (ends W))
  have h (q) : P.proj (φ.toFun q) = ends W (Sum.map Qin.proj Qout.proj q) :=
    (θ.toFun q).2.symm.trans (congrArg (ends W) (θ.proj_toFun q))
  { bundle := ofOfficial P
    inMap :=
      { toFun := φ.toFun ∘ Sum.inl
        continuous' := φ.continuous_toFun.comp continuous_inl
        map_smul' := fun g q => φ.map_smul' g (Sum.inl q)
        proj_apply' := fun q => h (Sum.inl q) }
    outMap :=
      { toFun := φ.toFun ∘ Sum.inr
        continuous' := φ.continuous_toFun.comp continuous_inr
        map_smul' := fun g q => φ.map_smul' g (Sum.inr q)
        proj_apply' := fun q => h (Sum.inr q) } }

/-- The identification that defines a field is the one that its bundle maps give. -/
theorem boundaryHom_ofBoundaryHom {P : FiniteGauge.PrincipalBundleB G W.carrier}
    (θ : (toOfficial Qin).sum (toOfficial Qout) ⟶ P.pullback (ends W)) :
    boundaryHom (ofBoundaryHom θ) = θ := by
  refine Hom.ext (funext fun q => Subtype.ext (Prod.ext (θ.proj_toFun q).symm ?_))
  rcases q with q | q <;> rfl

variable (W Qin Qout) in
/-- The fields with given boundary values are the official bundles on the bordism whose restriction
to both ends is identified with the boundary values. -/
def fieldEquiv : BoundaryField W Qin Qout ≃
    FiniteGauge.RelativeBundle (ends W) ((toOfficial Qin).sum (toOfficial Qout)) where
  toFun A := CostructuredArrow.mkCore (pullbackFunctor G (ends W)) (asIso (boundaryHom A)).symm
  invFun a := ofBoundaryHom a.hom.iso.inv
  left_inv _ := rfl
  right_inv a := congrArg (CostructuredArrow.mkCore (pullbackFunctor G (ends W)))
    (Iso.ext_inv (boundaryHom_ofBoundaryHom a.hom.iso.inv))

/-- An isomorphism of the bundles over a bordism respects the boundary identifications exactly when
its restriction to the two ends does. -/
theorem map_comp_hom_eq_iff {A B : BoundaryField W Qin Qout} (φ : A.bundle.Iso B.bundle) :
    (isoHom φ).pullback (ends W) ≫ inv (boundaryHom B) = inv (boundaryHom A) ↔
      (∀ q, φ (A.inMap q) = B.inMap q) ∧ ∀ q, φ (A.outMap q) = B.outMap q := by
  rw [IsIso.comp_inv_eq, IsIso.eq_inv_comp]
  constructor
  · intro h
    have h' (q) := congrArg (fun t => t.1.2) (congrFun (congrArg Hom.toFun h) q)
    exact ⟨fun q => h' (Sum.inl q), fun q => h' (Sum.inr q)⟩
  · rintro ⟨h₁, h₂⟩
    refine Hom.ext (funext fun q => Subtype.ext (Prod.ext rfl ?_))
    rcases q with q | q
    exacts [h₁ q, h₂ q]

/-- The isomorphisms of fields are the morphisms of the official relative bundles. -/
def fieldIsoEquiv (A B : BoundaryField W Qin Qout) :
    A.Iso B ≃ (fieldEquiv W Qin Qout A ⟶ fieldEquiv W Qin Qout B) where
  toFun φ := CostructuredArrow.homMkCore
    (asIso (isoHom φ.toIso) : toOfficial A.bundle ≅ toOfficial B.bundle)
    ((map_comp_hom_eq_iff φ.toIso).2 ⟨φ.inMap_comp, φ.outMap_comp⟩)
  invFun f :=
    have h := (map_comp_hom_eq_iff ((isoEquiv A.bundle B.bundle).symm f.left.iso.hom)).1
      (CostructuredArrow.w_core f)
    ⟨(isoEquiv A.bundle B.bundle).symm f.left.iso.hom, h.1, h.2⟩
  left_inv _ := BoundaryField.Iso.ext fun _ => rfl
  right_inv _ := CostructuredArrow.hom_ext_core _ _ rfl

/-- The relative bundles form a groupoid. -/
instance : IsGroupoid
    (FiniteGauge.RelativeBundle (ends W) ((toOfficial Qin).sum (toOfficial Qout))) :=
  CostructuredArrow.isGroupoid_core _ _

/-- Two fields are isomorphic exactly when the official relative bundles are. -/
theorem nonempty_fieldIso_iff {A B : BoundaryField W Qin Qout} :
    Nonempty (A.Iso B) ↔ IsIsomorphic (fieldEquiv W Qin Qout A) (fieldEquiv W Qin Qout B) :=
  (fieldIsoEquiv A B).nonempty_congr.trans isIsomorphic_iff_nonempty_hom.symm

variable (W Qin Qout) in
/-- The classes of fields are the isomorphism classes of the official relative bundles. -/
def fieldClassEquiv : BoundaryField.Classes W Qin Qout ≃
    Quotient (isIsomorphicSetoid
      (FiniteGauge.RelativeBundle (ends W) ((toOfficial Qin).sum (toOfficial Qout)))) :=
  Quot.congr (fieldEquiv W Qin Qout) fun _ _ => nonempty_fieldIso_iff

/-- The mass of a class of fields is one over the number of automorphisms of an official relative
bundle in the class. -/
theorem inv_card_aut_out_fieldClassEquiv (c : BoundaryField.Classes W Qin Qout) :
    (Nat.card (Aut (fieldClassEquiv W Qin Qout c).out) : ℚ)⁻¹ = c.mass := by
  obtain ⟨A, rfl⟩ := Quot.exists_rep c
  obtain ⟨e⟩ : IsIsomorphic (fieldClassEquiv W Qin Qout (Quot.mk _ A)).out
    (fieldEquiv W Qin Qout A) := Quotient.mk_out (s := isIsomorphicSetoid _) _
  rw [Nat.card_congr e.conjAut.toEquiv, card_aut_eq_card_end, ← Nat.card_congr (fieldIsoEquiv A A)]
  rfl

/-- **The mass of a class of fields is the official mass** of the corresponding class of relative
bundles; both are zero if there are infinitely many automorphisms. -/
theorem isoClassMass_fieldClassEquiv (c : BoundaryField.Classes W Qin Qout) :
    isoClassMass (fieldClassEquiv W Qin Qout c) = ENNReal.ofReal c.mass := by
  rw [← inv_card_aut_out_fieldClassEquiv, isoClassMass, autMass]
  cases finite_or_infinite (Aut (fieldClassEquiv W Qin Qout c).out)
  · rw [ENat.card_eq_coe_natCard]
    have : 0 < Nat.card (Aut (fieldClassEquiv W Qin Qout c).out) := Nat.card_pos
    push_cast
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
  · simp

end Published3.Links.GaugeBundle
