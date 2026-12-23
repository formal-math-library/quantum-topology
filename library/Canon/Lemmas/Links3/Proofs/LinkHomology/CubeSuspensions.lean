import Canon.Lemmas.Links3.Proofs.LinkHomology.SubfunctorRealizations
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RefinementSuspension
import Canon.Published3.Burnside.RefinementSuspension

/-!
# Suspensions of spatial refinements

Both the proofs and the official notions suspend a spatial refinement by taking the products of its
boxes with the unit interval.  In the proofs the interval is the first factor, officially it is the
last one.  So the boxes agree after a rotation of the coordinates.  The rotation of the coordinates
of the spheres is a homeomorphism of the realisations, and it carries the one homeomorphism with the
suspension of the realisation to the other.

## Main results

* `Published3.Links.CubeSuspensions.box_thicken`: little boxes.
* `Published3.Links.CubeSuspensions.box_suspend`: refinements.
* `Published3.Links.CubeSuspensions.suspensionRealization_eq`,
  `Published3.Links.CubeSuspensions.suspensionToRealization_eq`: realisations.
-/

open CategoryTheory Burnside HomotopyCoherentDiagram
open Canon.LinkHomology (BoxSpace CubeVertex IsChainBetween SphereWedge)
open Published3.BurnsideFunctor Published3.Links.SubfunctorRealizations
open scoped unitInterval

namespace Published3.Links.CubeSuspensions

variable {k n : ℕ}

section Boxes

variable {A X Y : Type} {s : A → X}

/-- A permutation of the coordinates as a homeomorphism of a wedge of spheres. -/
def permute (τ : Equiv.Perm (Fin k)) : SphereWedge k X ≃ₜ SphereWedge k X where
  toFun := Quot.map (Sum.map (fun z => ⟨z.1, z.2 ∘ τ⟩) id) (by
    rintro _ _ ⟨z, rfl, rfl, i, hi⟩
    exact ⟨_, rfl, rfl, τ.symm i, by simpa using hi⟩)
  invFun := Quot.map (Sum.map (fun z => ⟨z.1, z.2 ∘ τ.symm⟩) id) (by
    rintro _ _ ⟨z, rfl, rfl, i, hi⟩
    exact ⟨_, rfl, rfl, τ i, by simpa using hi⟩)
  left_inv := Quot.ind (by
    rintro (⟨x, p⟩ | _)
    · exact congrArg (SphereWedge.mk x) (funext fun i => congrArg p (τ.apply_symm_apply i))
    · rfl)
  right_inv := Quot.ind (by
    rintro (⟨x, p⟩ | _)
    · exact congrArg (SphereWedge.mk x) (funext fun i => congrArg p (τ.symm_apply_apply i))
    · rfl)
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp
    ((continuous_sigma fun x => (@continuous_sigmaMk X (fun _ => Fin k → I) _ x).comp
      (by fun_prop)).sumMap continuous_id))
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp
    ((continuous_sigma fun x => (@continuous_sigmaMk X (fun _ => Fin k → I) _ x).comp
      (by fun_prop)).sumMap continuous_id))

/-- The map of wedges that little boxes induce commutes with permutations of the coordinates. -/
theorem boxMap_permute (t : A → Y) (τ : Equiv.Perm (Fin k)) {e e' : BoxSpace k s}
    (hl : ∀ a j, (e'.box a).lower j = (e.box a).lower (τ j))
    (hu : ∀ a j, (e'.box a).upper j = (e.box a).upper (τ j)) (z : SphereWedge k X) :
    SphereWedge.boxMap t e' (permute τ z) = permute τ (SphereWedge.boxMap t e z) := by
  induction z using Quot.ind with
  | mk z =>
    rcases z with ⟨x, p⟩ | u
    swap
    · rfl
    change SphereWedge.boxMapAux t e' x (p ∘ τ) = permute τ (SphereWedge.boxMapAux t e x p)
    have hp (a : A) : (fun i => ((p ∘ τ) i : ℝ)) ∈ (e'.box a).openSet ↔
        (fun i => (p i : ℝ)) ∈ (e.box a).openSet := by
      refine (τ.forall_congr fun i => ?_)
      rw [hl, hu]
      rfl
    by_cases h : ∃ a, s a = x ∧ (fun i => (p i : ℝ)) ∈ (e.box a).openSet
    · obtain ⟨a, ha, hpa⟩ := h
      rw [SphereWedge.boxMapAux_of_mem t e ha (SphereWedge.openSet_subset_toSet _ hpa),
        SphereWedge.boxMapAux_of_mem t e' ha (SphereWedge.openSet_subset_toSet _ ((hp a).2 hpa))]
      refine congrArg (SphereWedge.mk (t a)) (funext fun i => ?_)
      simp only [Canon.LinkHomology.Box.normalize, hl, hu]
      rfl
    · rw [SphereWedge.boxMapAux, SphereWedge.boxMapAux, dif_neg h,
        dif_neg fun ⟨a, ha, hpa⟩ => h ⟨a, ha, (hp a).1 hpa⟩]
      rfl

/-- **Little boxes.**  The products of the boxes with the unit interval agree, after a rotation of
the coordinates. -/
theorem box_thicken (e : BoxMap.Config k s) (a : A) (j : Fin (k + 1)) :
    (stabilize e).lower a j = ((boxSpaceOfConfig e).thicken.box a).lower (finRotate _ j) ∧
      (stabilize e).upper a j = ((boxSpaceOfConfig e).thicken.box a).upper (finRotate _ j) :=
  ⟨congrFun (Fin.snoc_eq_cons_rotate _ _) j, congrFun (Fin.snoc_eq_cons_rotate _ _) j⟩

end Boxes

variable {L : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{0}}
  (R : SpatialRefinement L k)

/-- **Spatial refinements.**  The boxes of the suspensions of a spatial refinement agree, after a
rotation of the coordinates. -/
theorem box_suspend {u w : CubeVertex n} {m : ℕ} {c : Fin m → CubeVertex n}
    (hc : IsChainBetween u c w) (t : Fin m → I) (a : (L.map (cubeArrow hc.1.le).toLoc).carrier)
    (j : Fin (k + 1)) :
    (((refinementSuspension R).toCubeRefinement.boxes hc t).box a).lower j =
        ((R.toCubeRefinement.suspend.boxes hc t).box a).lower (finRotate _ j) ∧
      (((refinementSuspension R).toCubeRefinement.boxes hc t).box a).upper j =
        ((R.toCubeRefinement.suspend.boxes hc t).box a).upper (finRotate _ j) :=
  box_thicken (R.cubeBoxes hc t) a j

/-- The rotation of the coordinates of the spheres of the enlarged diagram. -/
noncomputable def spaceRotation : ∀ x : Canon.LinkHomology.CubePlus n,
    R.toCubeRefinement.suspend.diagram.space x ≃ₜ
      (refinementSuspension R).toCubeRefinement.diagram.space x
  | some _ => permute (finRotate (k + 1))
  | none => @Homeomorph.refl _ (R.toCubeRefinement.suspend.diagram.topologicalSpace none)

/-- **Realisations.**  The homeomorphism of the realisations of the two suspensions of a spatial
refinement that rotates the coordinates of the spheres. -/
noncomputable def realizationRotation : R.toCubeRefinement.suspend.Realization ≃ₜ
    (refinementSuspension R).realization.space.right :=
  (Canon.LinkHomology.HomotopyCoherentDiagram.hocolimCongr (spaceRotation R)
    (by rintro (- | v) <;> rfl) (by
      rintro (- | u) (- | w) m c hc t p
      · exact absurd hc.1 Canon.LinkHomology.CubePlus.not_lt_star
      · exact absurd hc.1 Canon.LinkHomology.CubePlus.not_lt_star
      · rfl
      · exact (boxMap_permute _ _ (fun a j => (box_suspend R _ t a j).1)
          (fun a j => (box_suspend R _ t a j).2) p).symm)).trans (realizationHomeomorph _)

/-- **Realisations.**  The two homeomorphisms from the suspension of the realisation of a spatial
refinement to the realisation of its suspension agree.  Every point of the suspension is given by a
point `z` and a height `u`. -/
theorem suspensionRealization_eq (z : R.toCubeRefinement.Realization) (u : Fin 1 → I) :
    realizationRotation R (R.toCubeRefinement.suspensionRealization (Quot.mk _ (.inl (z, u)))) =
      realizationSuspension R (Quot.mk _ (realizationHomeomorph R z, u 0)) := by
  induction z using Quot.ind with
  | mk z =>
    rcases z with ⟨C, t, p⟩ | _
    · rcases C with ⟨- | v, C⟩
      · refine congrArg (Hocolim.mk (CubePlus.extend (refinementSuspension R).diagram)
          (SpatialRefinement.cellPath ⟨none, C⟩) _) ?_
        rfl
      · refine congrArg (Hocolim.mk (CubePlus.extend (refinementSuspension R).diagram)
          (SpatialRefinement.cellPath ⟨some v, C⟩) _) ?_
        induction p using Quot.ind with
        | mk p =>
          rcases p with ⟨x, p⟩ | _
          · refine congrArg (BoxMap.Wedge.mk x) ?_
            exact (Fin.snoc_eq_cons_rotate p (u 0)).symm
          · rfl
    · rfl

/-- The two maps from the suspension of the realisation to the realisation of the suspension
agree. -/
theorem suspensionToRealization_eq (z : R.toCubeRefinement.Realization) (u : Fin 1 → I) :
    realizationRotation R (R.toCubeRefinement.suspensionToRealization (Quot.mk _ (.inl (z, u)))) =
      realizationSuspension R (Quot.mk _ (realizationHomeomorph R z, u 0)) :=
  suspensionRealization_eq R z u

end Published3.Links.CubeSuspensions
