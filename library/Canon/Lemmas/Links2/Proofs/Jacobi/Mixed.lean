/-
The spaces of mixed Jacobi diagrams.
-/
import Canon.Jacobi.MixedSpace
import Canon.Lemmas.Links2.Proofs.Jacobi.Graft
import Canon.Lemmas.Links2.Proofs.Jacobi.Spaces

/-!
# The spaces of mixed Jacobi diagrams of the proofs are the official ones

On a skeleton of circles and intervals, and for any set of colours, the space
`Canon.FiniteType.MixedJacobiSpace` of the proofs is the official space `Jacobi.MixedSpace`: the
link relations of the two spaces are the same up to the sign.

## Main statements

* `Published2.Links.Jacobi.mixedSpaceEquiv`: the isomorphism of the two spaces.
* `Published2.Links.Jacobi.mixedSpaceEquiv_mk`: it takes each diagram to the same diagram.
-/

noncomputable section

open Jacobi Jacobi.TangleDiagram Canon.FiniteType Canon.FiniteType.JacobiDiagram

namespace Published2.Links.Jacobi

variable {X : Skeleton} {C : Type} [DecidableEq C] {T : TangleDiagram (X.Component ⊕ C)}
  {D : JacobiDiagram X C}

/-- The sum over the other legs of one colour. -/
theorem sum_legs_eq (m : Matching T D) {l : T.L} {a : Fin D.numLegs} (ha : m.leg l = .inr a) (y : C)
    {M : Type*} [AddCommMonoid M] (f : ∀ v, v ≠ l → M) :
    ∑ v : {v // v ≠ l}, (if v.1 ∈ T.legs (.inr y) then f v.1 v.2 else 0) =
      ∑ b : {b // b ≠ a ∧ D.colour b = y}, f (m.leg.symm (.inr b.1)) fun h =>
        b.2.1 (Sum.inr_injective (((Equiv.symm_apply_eq _).1 h).trans ha)) := by
  rw [← Finset.sum_filter]
  refine (Finset.sum_bij (fun b _ => ⟨m.leg.symm (.inr b.1), fun h =>
    b.2.1 (Sum.inr_injective (((Equiv.symm_apply_eq _).1 h).trans ha))⟩) (fun b _ => ?_)
    (fun b _ b' _ h => ?_) (fun v hv => ?_) fun b _ => rfl).symm
  · simp [m.mem_legs, site, b.2.2]
  · simpa [Subtype.ext_iff] using h
  · obtain ⟨j, hj, hc⟩ := m.exists_leg_eq_inr (Finset.mem_filter.1 hv).2
    refine ⟨⟨j, fun h => v.2 (m.leg.injective (by rw [hj, ha, h])), hc⟩, Finset.mem_univ _, ?_⟩
    exact Subtype.ext ((Equiv.symm_apply_eq _).2 hj.symm)

variable (R : Type*) [CommRing R]

/-- The link relations of the proofs hold in the official space. -/
theorem linkRelations_le_ker :
    linkRelations R (X := X) (C := C) ≤ LinearMap.ker (toTangleSpace R true) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨D, a, y, h, hD, rfl⟩
  let m := matchingToTangle D hD
  have key := (sum_legs_eq m (Equiv.apply_symm_apply m.leg (.inr a)) y fun v hv =>
    TangleSpace.of R (kinds X C true) ((toTangle D hD).fuse v _ hv)).symm.trans
    (TangleSpace.of_link_of_mem (toTangle D hD) rfl (.inr rfl) (m.mem_colour a))
  refine LinearMap.mem_ker.2 ((map_sum _ _ _).trans (Eq.trans ?_ (neg_eq_zero.2 key)))
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨m'⟩ := m.graft (fun e => b.2.1 (Sum.inr_injective (m.leg.symm.injective e)))
    (m.leg.apply_symm_apply (.inr a)) (m.leg.apply_symm_apply (.inr b.1)) b.2.1
  exact (toTangleSpace_mk R m' _).trans (TangleSpace.of_swapSlots _ _ (by decide))

/-- The link relations of the official space hold in the space of the proofs. -/
theorem sum_numberedClass_mem (T : TangleDiagram (X.Component ⊕ C)) {y : C} {l : T.L}
    (hl : l ∈ T.legs (.inr y)) :
    ∑ v : {v // v ≠ l}, (if v.1 ∈ T.legs (.inr y) then numberedClass R (T.fuse v.1 l v.2) else 0) ∈
      linkRelations R := by
  obtain ⟨D, ⟨m⟩⟩ := exists_matching T
  obtain ⟨a, ha, -⟩ := m.exists_leg_eq_inr hl
  have h (b : {b : Fin D.numLegs // b ≠ a ∧ D.colour b = y}) := m.graft (fun e => b.2.1
    (Sum.inr_injective (((Equiv.symm_apply_eq _).1 e).trans ha))) ha
    (m.leg.apply_symm_apply (.inr b.1)) b.2.1
  rw [sum_legs_eq m ha y fun v hv => numberedClass R (T.fuse v l hv), ← Submodule.neg_mem_iff,
    ← Finset.sum_neg_distrib]
  refine Submodule.subset_span ⟨D, a, y, fun b => (h b).some.hasNoClosedComponent,
    m.hasNoClosedComponent, Finset.sum_congr rfl fun b _ => ?_⟩
  exact ((numberedClass_swapSlots _ _ (by decide)).symm.trans (numberedClass_eq (h b).some)).trans
    (JacobiSpace.cls_of _)

/-- The mixed diagrams of the proofs as official diagrams. -/
def toMixedSpace : MixedJacobiSpace R X C →ₗ[R] TangleSpace R (kinds X C true) :=
  (linkRelations R).liftQ (toTangleSpace R true) (linkRelations_le_ker R)

/-- The official mixed diagrams as diagrams of the proofs. -/
def ofMixedSpace : TangleSpace R (kinds X C true) →ₗ[R] MixedJacobiSpace R X C :=
  TangleSpace.lift (fun T => (linkRelations R).mkQ (numberedClass R T))
    (fun _ _ h => congrArg _ (numberedClass_of_iso h))
    (fun T v _ _ hij => (congrArg _ (numberedClass_swapSlots T v hij)).trans (map_neg _ _))
    (fun T _ _ h hvw => (congrArg _ (numberedClass_ihx T h hvw)).trans (map_add _ _ _))
    (fun T s _ _ _ _ hpq hs hl => by
      rcases s with x | c
      · exact (congrArg _ (numberedClass_fuse T hpq hl)).trans (map_sub _ _ _)
      · rcases hs with hs | hs <;> cases hs)
    fun T s l hs hl => by
      rcases s with (x | x) | c
      · cases hs
      · cases hs
      · refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) ((map_sum (linkRelations R).mkQ _ _
          ).symm.trans ((Submodule.Quotient.mk_eq_zero _).2 (sum_numberedClass_mem R T hl)))
        split_ifs
        exacts [rfl, (map_zero _).symm]

theorem ofMixedSpace_of (m : Matching T D) :
    ofMixedSpace R (TangleSpace.of R (kinds X C true) T) =
      (linkRelations R).mkQ (JacobiModule.mk D m.hasNoClosedComponent) :=
  (TangleSpace.lift_of ..).trans (congrArg _ ((numberedClass_eq m).trans (JacobiSpace.cls_of _)))

/-- The space of mixed diagrams. -/
def mixedSpaceEquiv (R : Type*) [CommRing R] (X : Skeleton) (C : Type) [DecidableEq C] :
    MixedJacobiSpace R X C ≃ₗ[R] MixedSpace R (X := X.Component) Sum.isLeft C :=
  .ofLinearMap (toMixedSpace R) (ofMixedSpace R)
    (TangleSpace.hom_ext fun T => by
      obtain ⟨D, ⟨m⟩⟩ := exists_matching T
      exact (congrArg _ (ofMixedSpace_of R m)).trans (toTangleSpace_mk R m _))
    (Submodule.linearMap_qext _ (JacobiModule.linearMap_ext fun D h => by
      exact (congrArg _ (toTangleSpace_mk R (matchingToTangle D h) h)).trans
        (ofMixedSpace_of R (matchingToTangle D h))))

/-- Each diagram goes to itself. -/
theorem mixedSpaceEquiv_mk (m : Matching T D) (h : D.HasNoClosedComponent) :
    mixedSpaceEquiv R X C ((linkRelations R).mkQ (JacobiModule.mk D h)) = TangleSpace.of R _ T :=
  toTangleSpace_mk R m h

end Published2.Links.Jacobi
