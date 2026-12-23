import Canon.Lemmas.FloerTheory.AbsoluteGrading.Frames.Proofs.Marking.Puncture
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Frames.Proofs.Marking.Rim
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Frames.Proofs.Marking.Straighten
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Frames.Proofs.Marking.Model
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Frames.Proofs.Marking.Placement
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Frames.Proofs.Marking.Transfer

/-!
# The side marking of a pointed system

For a pointed system on a Riemann surface of positive genus the fundamental group of the surface
minus the marked point, at a point of a small chart rim, has a side marking whose circles are the
circles of the system, in their order, and which reads the rim, counterclockwise in the chart, as
the surface word.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.IsPointedSystem.exists_sideMarking`: the
  marking. -/

open Set Function Metric Topology FundamentalGroup

open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {z : S} {g : ℕ}
  {a : Fin g → Circle → S}

/-- A map that fixes the points of a circle fixes its class. -/
theorem mapOfEq_circleClass_of_fix {X : Type*} [TopologicalSpace X] (f : C(X, X))
    {γ : C(Circle, X)} (h : ∀ u, f (γ u) = γ u) :
    mapOfEq f (h 1) (circleClass γ) = circleClass γ := by
  rw [mapOfEq_apply, circleClass]
  show ((Path.Homotopic.Quotient.mk (circleLoop γ)).map f).cast _ _ = _
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  exact congrArg (fun p => fromPath (Path.Homotopic.Quotient.mk p))
    (Path.ext (funext fun t => h _))

/-- A marking at the rim of some disc around the marked point. -/
private theorem exists_sideMarking_disc (hg : 0 < g) (ha : IsPointedSystem z a) :
    ∃ (D : EuclideanSpace ℝ (Fin 2) → S) (C : Fin g → C(Circle, ↥({z}ᶜ : Set S))),
      IsOpenEmbedding D ∧ D 0 = z ∧ (∀ i, Disjoint (range (a i)) (D '' closedBall 0 1)) ∧
      (∀ i, Subtype.val '' range (C i) = range (a i)) ∧
      ∀ rim : C(Circle, ↥({z}ᶜ : Set S)), (∀ u, (rim u : S) = D (Surface.circlePlane u)) →
        ∃ E : FundamentalGroup ↥({z}ᶜ : Set S) (rim 1) ≃* FreeGroup (Fin g ⊕ Fin g),
          IsSideMarking E C ∧ E (circleClass rim) = Surface.surfaceRelator g := by
  obtain ⟨D, h, c, hD, hemb, hrange, hhc, hchain, hoff, hdisc, hconn⟩ := Bands.exists_coreModel hg
  obtain ⟨-, E, hE, hrel⟩ := Bands.exists_isSideMarking hg c hchain
  have hsimple : ∀ i, Surface.IsSimpleClosedCurve (range (h.comp (Bands.core g i))) := fun i =>
    ⟨_, hemb.comp ((Bands.core g i).continuous.isClosedEmbedding (hE.injective i)).isEmbedding,
      rfl⟩
  obtain ⟨e, hez, hea⟩ := ha.exists_homeomorph hsimple (fun i j hij => by
      show Disjoint (range (h ∘ _)) (range (h ∘ _))
      rw [range_comp, range_comp, disjoint_image_iff hemb.injective]
      exact Bands.disjoint_range_core hij)
    (q := D 0) (fun i hi => disjoint_left.1 (hdisc i) hi ⟨0, mem_closedBall_self zero_le_one, rfl⟩)
    hconn
  subst hez
  have hD₀ : IsOpenEmbedding (e ∘ D) := e.isOpenEmbedding.comp hD
  obtain ⟨ι, r, hι, hrι, hout, hsph, hhom⟩ := exists_retraction_compl_centre hD₀
    ((⟨e, e.continuous⟩ : C(Surface.standard g, S)).comp h) (e.isEmbedding.comp hemb) (by
      show range (e ∘ h) = _
      rw [range_comp, hrange, e.image_compl, ← image_comp])
  obtain ⟨E', hE', hE'ι⟩ := hE.of_retraction ι r (rfl : ι (c 1) = ι (c 1)) (hrι _) hrι (hhom _)
    fun y i hy => by
    by_cases hb : (y : S) ∈ (e ∘ D) '' ball 0 1
    · obtain ⟨v, hv, hv'⟩ := hsph y (image_mono ball_subset_closedBall hb)
      rw [← Surface.range_circlePlane] at hv
      obtain ⟨u, rfl⟩ := hv
      have hru : r y = c u :=
        hemb.injective (e.injective (hv'.symm.trans (congrArg e (hhc u).symm)))
      rw [hru] at hy
      exact absurd (Bands.mem_iUnion_core_iff.1 (mem_iUnion.2 ⟨i, hy⟩)) (hoff u)
    · obtain ⟨u, hu⟩ := hy
      exact ⟨u, Subtype.ext ((hι _).trans (by rw [hu]; exact hout y hb))⟩
  refine ⟨e ∘ D, fun i => ι.comp (Bands.core g i), hD₀, rfl, fun i => ?_, fun i => ?_,
    fun rim hrim => ?_⟩
  · rw [← hea i, image_comp, disjoint_image_iff e.injective]
    exact hdisc i
  · rw [← hea i, ← range_comp, ← range_comp]
    exact congrArg range (funext fun u => hι _)
  · obtain rfl : rim = ι.comp c := ContinuousMap.ext fun u => Subtype.ext <|
      (hrim u).trans ((congrArg e (hhc u)).symm.trans (hι (c u)).symm)
    refine ⟨E', hE', ?_⟩
    rw [← hrel, ← hE'ι]
    refine congrArg E' ?_
    rw [mapOfEq_apply, circleClass, circleClass]
    show _ = ((Path.Homotopic.Quotient.mk (circleLoop c)).map ι).cast _ _
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg (fun p => fromPath (Path.Homotopic.Quotient.mk p))
      (Path.ext (funext fun t => rfl))

/-- A marking at every small chart rim, the circles perhaps renumbered. -/
private theorem exists_sideMarking_perm (hg : 0 < g) (ha : IsPointedSystem z a) :
    ∃ (τ : Equiv.Perm (Fin g)) (δ : ℝ), 0 < δ ∧
      closedBall (chartAt ℂ z z) δ ⊆ (chartAt ℂ z).target ∧
      (∀ i, Disjoint (range (a i)) ((chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) δ)) ∧
      ∀ r : ℝ, 0 < r → r ≤ δ → ∀ rim : C(Circle, ↥({z}ᶜ : Set S)),
        (∀ u, (rim u : S) = (chartAt ℂ z).symm (chartAt ℂ z z + r * u)) →
        ∃ (C : Fin g → C(Circle, ↥({z}ᶜ : Set S)))
          (E : FundamentalGroup ↥({z}ᶜ : Set S) (rim 1) ≃* FreeGroup (Fin g ⊕ Fin g)),
          (∀ i, Subtype.val '' range (C i) = range (a (τ i))) ∧
          IsSideMarking E C ∧ E (circleClass rim) = Surface.surfaceRelator g := by
  obtain ⟨D, C, hD, h0, hdisc, hC, hmark⟩ := exists_sideMarking_disc hg ha
  obtain ⟨η, δ, hη, hδ, htgt, hsub, hH⟩ := exists_homotopy_chartRim hD h0
  have hne : ∀ u : Circle, D (Surface.circlePlane u) ∈ ({z}ᶜ : Set S) := fun u e => by
    rw [mem_singleton_iff, ← h0] at e
    simpa [hD.injective e] using Surface.norm_circlePlane u
  let rimD : C(Circle, ↥({z}ᶜ : Set S)) :=
    ⟨fun u => ⟨D (Surface.circlePlane u), hne u⟩,
      (hD.continuous.comp Surface.continuous_circlePlane).subtype_mk _⟩
  obtain ⟨E, hE, hrel⟩ := hmark rimD fun u => rfl
  have hoff : ∀ x : ↥({z}ᶜ : Set S), (x : S) ∈ D '' closedBall 0 1 →
      x ∉ ⋃ i, range (C i) := fun x hx hxC => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hxC
    exact disjoint_left.1 (hdisc i) (hC i ▸ mem_image_of_mem _ hi) hx
  have hdis : ∀ i, Disjoint (range (a i)) ((chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) δ) :=
    fun i => (hdisc i).mono_right hsub
  rcases hη with rfl | rfl
  · refine ⟨1, δ, hδ, htgt, hdis, fun r hr hrδ rim hrim => ?_⟩
    obtain ⟨F, hF⟩ := hH r hr hrδ rimD rim (fun u => rfl) hrim
    refine ⟨C, _, hC, hE.rebase (F.evalAt 1).symm fun t => hoff _ (hF _), ?_⟩
    rw [← hrel]
    refine congrArg E ((MulEquiv.symm_apply_eq _).2 ?_)
    rw [← fundamentalGroupMulEquivOfPath_symm_apply (F.evalAt 1) (circleClass rim)]
    exact congrArg _ (mulEquivOfPath_circleClass F)
  · refine ⟨Fin.revPerm, δ, hδ, htgt, hdis, fun r hr hrδ rim hrim => ?_⟩
    obtain ⟨F, hF⟩ := hH r hr hrδ rimD rim (fun u => rfl) hrim
    obtain ⟨q, hqF, hq⟩ := exists_mulEquivOfPath_circleClass_inv F (γ := rimD) fun u => rfl
    refine ⟨fun i => C i.rev, _, fun i => hC i.rev,
      (hE.rebase q.symm fun t => ?_).mirror, ?_⟩
    · rw [Path.symm_apply, Function.comp_apply, hqF]
      exact hoff _ (hF _)
    · have h : (fundamentalGroupMulEquivOfPath q.symm).symm (circleClass rim) =
          (circleClass rimD)⁻¹ := by
        rw [MulEquiv.symm_apply_eq, ← hq, fundamentalGroupMulEquivOfPath_symm_apply]
      show sideMirror g (E ((fundamentalGroupMulEquivOfPath q.symm).symm (circleClass rim))) = _
      rw [h, map_inv, map_inv, hrel, sideMirror_surfaceRelator, inv_inv]

/-- **The side marking of a pointed system**: at every small chart rim around the marked point
there is a marking with the circles of the system, in their order, that reads the counterclockwise
rim as the surface word. -/
theorem IsPointedSystem.exists_sideMarking (hg : 0 < g) (ha : IsPointedSystem z a) :
    ∃ δ : ℝ, 0 < δ ∧ closedBall (chartAt ℂ z z) δ ⊆ (chartAt ℂ z).target ∧
      (∀ i, Disjoint (range (a i)) ((chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) δ)) ∧
      ∀ r : ℝ, 0 < r → r ≤ δ → ∀ rim : C(Circle, ↥({z}ᶜ : Set S)),
        (∀ u, (rim u : S) = (chartAt ℂ z).symm (chartAt ℂ z z + r * u)) →
        ∃ (C : Fin g → C(Circle, ↥({z}ᶜ : Set S)))
          (E : FundamentalGroup ↥({z}ᶜ : Set S) (rim 1) ≃* FreeGroup (Fin g ⊕ Fin g)),
          (∀ i, Subtype.val '' range (C i) = range (a i)) ∧
          IsSideMarking E C ∧ E (circleClass rim) = Surface.surfaceRelator g := by
  obtain ⟨τ, δ, hδ, htgt, hdisj, hmark⟩ := exists_sideMarking_perm hg ha
  -- carry the circles `a (τ i)` to the circles `a i`, fixing a small disc
  obtain ⟨Φ, hΦdet, hΦz, hΦ⟩ := (ha.comp_perm τ).exists_transport ha
  obtain ⟨k, -, hkout, δ', hδ', hk⟩ := exists_straighten Φ z (hΦdet z)
    ha.isClosed_iUnion.isOpen_compl (by
      rw [hΦz]
      exact fun h => (mem_iUnion.1 h).elim fun i hi => ha.notMem i hi)
  set K := Φ.trans k
  rw [hΦz] at hk
  have hKz : K z = z := by
    have := hk 0 (by simpa using hδ'.le)
    rwa [add_zero, (chartAt ℂ z).left_inv (mem_chart_source ℂ z)] at this
  have hKa : ∀ i, K '' range (a (τ i)) = range (a i) := fun i => by
    show (k ∘ Φ) '' range (a (τ i)) = _
    rw [image_comp, show Φ '' range (a (τ i)) = range (a i) from hΦ i]
    exact (EqOn.image_eq fun x hx => hkout x fun h => h (mem_iUnion.2 ⟨i, hx⟩)).trans (image_id _)
  refine ⟨min δ δ', lt_min hδ hδ', (closedBall_subset_closedBall (min_le_left _ _)).trans htgt,
    fun i => (hdisj i).mono_right (image_mono (closedBall_subset_closedBall (min_le_left _ _))),
    fun r hr hrδ rim hrim => ?_⟩
  obtain ⟨C, E, hC, hE, hrel⟩ := hmark r hr (hrδ.trans (min_le_left _ _)) rim hrim
  have hpre : ({z}ᶜ : Set S) = K.toHomeomorph ⁻¹' {z}ᶜ := by
    ext x
    exact (K.injective.eq_iff' hKz).not.symm
  let h : ↥({z}ᶜ : Set S) ≃ₜ ↥({z}ᶜ : Set S) := K.toHomeomorph.sets hpre
  have hh : ∀ x, (h x : S) = K (x : S) := fun x => rfl
  have hfix : ∀ u, h (rim u) = rim u := fun u => Subtype.ext <| by
    rw [hh, hrim]
    refine hk _ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Circle.norm_coe, mul_one]
    exact hrδ.trans (min_le_right _ _)
  let fwd : C(↥({z}ᶜ : Set S), ↥({z}ᶜ : Set S)) := ⟨h, h.continuous⟩
  let back : C(↥({z}ᶜ : Set S), ↥({z}ᶜ : Set S)) := ⟨h.symm, h.symm.continuous⟩
  have hid : fwd.comp back = ContinuousMap.id _ := ContinuousMap.ext h.apply_symm_apply
  have hback : back (rim 1) = rim 1 :=
    (congrArg h.symm (hfix 1).symm).trans (h.symm_apply_apply _)
  obtain ⟨E', hE', hE'h⟩ := hE.of_retraction fwd back (hfix 1) hback h.symm_apply_apply
    (hid ▸ ContinuousMap.HomotopicRel.refl _)
    fun y i ⟨u, hu⟩ => ⟨u, (congrArg h hu).trans (h.apply_symm_apply y)⟩
  refine ⟨_, E', fun i => ?_, hE', ?_⟩
  · rw [← hKa i, ← hC i, ← range_comp, ← range_comp, ← range_comp]
    rfl
  · rw [← hrel, ← hE'h]
    exact congrArg E' (mapOfEq_circleClass_of_fix fwd hfix).symm

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
