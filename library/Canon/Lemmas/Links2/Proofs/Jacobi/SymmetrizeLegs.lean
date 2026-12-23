/-
The symmetrization of the legs of some colours.
-/
import Canon.Lemmas.Links2.Proofs.Jacobi.Symmetrization

/-!
# The symmetrization of the legs of some colours

A map `f` from colours to new colours and `none` gives the linear map
`Canon.FiniteType.JacobiSpace.symmetrizeLegs` of the proofs, which puts the legs whose colour goes
to `none` on a new circle, in all orders, and takes the mean.  After the change of colours it is the
official symmetrization at the site of these legs.

## Main statement

* `Published2.Links.Jacobi.spaceEquiv_symmetrizeLegs`: the two maps agree.
-/

noncomputable section

open Function Jacobi Canon.FiniteType Canon.FiniteType.JacobiDiagram Canon.FiniteType.JacobiSpace

namespace Published2.Links.Jacobi

section Recolour

variable (R : Type*) [CommRing R] {X : Skeleton} {C C' : Type}

/-- The change of colours commutes with merging two points of the skeleton. -/
theorem mergePoints_mapColour (g : C → C') (T : JacobiDiagram X C) (x : X.Component) (p : ℕ)
    (hp : p + 1 < T.numPoints x) :
    (T.mapColour g).mergePoints x p hp = (T.mergePoints x p hp).mapColour g := by
  have key : ∀ (hm) (hne) (f) (hf : Bijective f), f = T.mergeEnd x p hp →
      ofBijection (g ∘ T.colour) (Sum.map T.mate Fin.rev) hm hne f hf =
        (T.mergePoints x p hp).mapColour g := by
    rintro _ _ _ _ rfl
    rfl
  refine key _ _ _ _ (funext fun e => ?_)
  rcases e with (e | ⟨y, j⟩ | e) | e <;> rfl

/-- The class of a diagram whose legs of colour `c` get the colour `g c`. -/
def recolourClass (g : C → C') (D : JacobiDiagram X C) : StarredSpace R X C' :=
  cls R (D.mapColour g)

theorem linearCombination_recolourClass (g : C → C') (r : JacobiDiagram X C →₀ R)
    (hr : r ∈ jacobiRelations R) : Finsupp.linearCombination R (recolourClass R g) r = 0 := by
  rcases hr with ((⟨D, E, ⟨e⟩, rfl⟩ | ⟨D, w, rfl⟩) | ⟨D, u, i, w, j, huw, h, rfl⟩) |
      ⟨T, x, p, hp, rfl⟩ <;>
    simp only [map_add, map_sub, Finsupp.linearCombination_single, one_smul, recolourClass]
  · rw [cls_eq_of_iso (e.mapColour g), sub_self]
  · exact (congrArg _ (cls_flipVertex (D.mapColour g) w)).trans (add_neg_cancel _)
  · exact cls_ihx (D.mapColour g) huw h
  · rw [← mergePoints_mapColour, cls_stu (T.mapColour g) x p hp, sub_right_comm, sub_self, zero_sub]
    exact neg_add_cancel _

/-- The linear map that gives each leg of colour `c` the colour `g c`. -/
def recolour (g : C → C') : StarredSpace R X C →ₗ[R] StarredSpace R X C' :=
  JacobiModule.lift (fun D => recolourClass R g D.1) fun r hr =>
    (Finsupp.linearCombination_mapDomain (v' := recolourClass R g) R Subtype.val r).symm.trans
      (linearCombination_recolourClass R g _ hr)

theorem recolour_mk (g : C → C') (D : JacobiDiagram X C) (h : D.HasNoClosedComponent) :
    recolour R g (JacobiModule.mk D h) =
      (JacobiModule.mk (D.mapColour g) h : StarredSpace R X C') :=
  (JacobiModule.lift_mk _ _ D h).trans (cls_of (D := D.mapColour g) h)

end Recolour

variable (k : Type*) [Field k] [CharZero k] {S : Type} [DecidableEq S] {X : Skeleton}
  {C C' : Type} (e : S ≃ X.Component ⊕ Option C') {κ κ' : S → SiteKind}
  (hκ₀ : ∀ s, kinds X (Option C') false (e s) = κ s)
  (hκ' : ∀ s, kinds X.addCircle C' false (e.trans (addCircleSites X C') s) = κ' s)

/-- **The symmetrization of the legs of some colours is the official one**, at the site of these
legs. -/
theorem spaceEquiv_symmetrizeLegs (f : C → Option C') (hs hκ) (x : StarredSpace k X C) :
    spaceEquiv k (e.trans (addCircleSites X C')) hκ' (symmetrizeLegs k f x) =
      symmetrizationAt k (e.symm (.inr none)) κ κ' hs hκ (spaceEquiv k e hκ₀ (recolour k f x)) := by
  refine LinearMap.congr_fun
    (f := (spaceEquiv k (e.trans (addCircleSites X C')) hκ').toLinearMap ∘ₗ symmetrizeLegs k f)
    (g := symmetrizationAt k (e.symm (.inr none)) κ κ' hs hκ ∘ₗ
      (spaceEquiv k e hκ₀).toLinearMap ∘ₗ recolour k f)
    (JacobiModule.linearMap_ext fun D h => ?_) x
  obtain ⟨T, ⟨m⟩⟩ := exists_matching_embedSites e (D.mapColour f) h
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, symmetrizeLegs_mk, recolour_mk]
  exact (spaceEquiv_attachMean hκ' k hs hκ m).trans (congrArg _ (spaceEquiv_mk k hκ₀ m h).symm)

end Published2.Links.Jacobi
