/-
Circle closures of the unknot.
-/
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SameClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.UnknotRotation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.ChangeTube

/-!
# Circle closures of the unknot

The circle acts freely on the complement of the unknot, and the orbits near the unknot are its
meridians.  So the action of a circle closure extends over all of it.

## Main results

* `InstantonKnot.IsCircleClosure.exists_isFreeCircleAction`: extensions of the action.
* `InstantonKnot.Marked.Closes.isProduct`: a circle closure of the unknot is a product.
-/

open scoped Manifold ContDiff
open Set Filter Topology Knot

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {n : ℕ} {L : Link (𝓡 3) M n} {T : Tube L}
  {o : Manifold.Orientation (𝓡 3) M} {A : Marked} {incl : M → A.Y} {act : Circle → A.Y → A.Y}

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
private theorem exterior_subset (T : Tube L) : T.exterior ⊆ L.carrierᶜ := fun x hx hxL => by
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hxL
  rw [← T.core, T.apply_mem_exterior_iff, norm_zero] at hx
  exact absurd hx (by norm_num)

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
private theorem mapsTo_exterior {rot : Circle → M → M} (hrot : IsFreeCircleAction rot L.carrierᶜ)
    (htube : ∀ (c : Circle) j t (w : ℂ), w ≠ 0 → ‖w‖ < 1 → rot c (T j (t, w)) = T j (t, c * w))
    (c : Circle) : MapsTo (rot c) T.exterior T.exterior := fun x hx => by
  have hL := exterior_subset T
  by_contra hc
  obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, hi⟩ := mem_iUnion.1 (not_not.1 hc)
  rw [mem_ball_zero_iff] at hw
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hrot.mapsTo c (hL hx) (mem_iUnion.2 ⟨i, t, (T.core i t).symm.trans hi⟩)
  have h1 : x = T i (t, (c⁻¹ : Circle) * w) := by
    rw [← htube _ _ _ _ hw0 hw, hi, ← hrot.mul _ _ _ (hL hx), inv_mul_cancel, hrot.one _ (hL hx)]
  rw [h1, T.apply_mem_exterior_iff, norm_mul, Circle.norm_coe, one_mul] at hx
  exact not_lt.2 hx hw

/-- A free action on the complement of the link whose orbits near the link are the meridians extends
the action of a circle closure over the exterior. -/
theorem IsCircleClosure.exists_isFreeCircleAction [CompactSpace M]
    (h : IsCircleClosure o T A incl act) {rot : Circle → M → M}
    (hrot : IsFreeCircleAction rot L.carrierᶜ)
    (htube : ∀ (c : Circle) j t (w : ℂ), w ≠ 0 → ‖w‖ < 1 → rot c (T j (t, w)) = T j (t, c * w)) :
    ∃ act' : Circle → A.Y → A.Y, IsFreeCircleAction act' univ ∧
      (∀ c, ∀ x ∉ L.carrier, act' c (incl x) = incl (rot c x)) ∧
        ∀ c, ∀ y ∉ incl '' T.exterior, act' c y = act c y := by
  classical
  set E := incl '' T.exterior
  have hL := exterior_subset T
  have hE : IsClosed E := by
    refine (T.isCompact_exterior.image_of_continuousOn fun x hx => ?_).isClosed
    exact (h.isLocalDiffeomorphAt x (hL hx)).contMDiffAt.continuousAt.continuousWithinAt
  let act' : Circle → A.Y → A.Y := fun c y =>
    if hy : y ∈ E then incl (rot c hy.choose) else act c y
  have hact : ∀ c, ∀ y ∉ E, act' c y = act c y := fun c y hy => dif_neg hy
  have hincl : ∀ c, ∀ x ∉ L.carrier, act' c (incl x) = incl (rot c x) := fun c x hx => by
    by_cases hxE : x ∈ T.exterior
    · have hy : incl x ∈ E := ⟨x, hxE, rfl⟩
      rw [show act' c (incl x) = incl (rot c hy.choose) from dif_pos hy,
        h.injOn (hL hy.choose_spec.1) hx hy.choose_spec.2]
    · obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 (not_not.1 hxE)
      rw [mem_ball_zero_iff] at hw
      have hw0 : w ≠ 0 := by
        rintro rfl
        exact hx (mem_iUnion.2 ⟨i, t, (T.core i t).symm⟩)
      rw [htube _ _ _ _ hw0 hw, hact, h.act_incl _ _ _ _ hw0 hw]
      rintro ⟨x', hx', he⟩
      exact hxE (h.injOn (hL hx') hx he ▸ hx')
  refine ⟨act', ⟨fun c => mapsTo_univ _ _, fun y _ => ?_, fun b c y _ => ?_, fun c y _ hc => ?_,
    ?_⟩, hincl, hact⟩
  · by_cases hy : y ∈ E
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [hincl _ _ (hL hx), hrot.one _ (hL hx)]
    · rw [hact _ _ hy, h.isFreeCircleAction.one _ hy]
  · by_cases hy : y ∈ E
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [hincl _ _ (hL hx), hincl _ _ (hL hx), hincl _ _ (hrot.mapsTo _ (hL hx)),
        hrot.mul _ _ _ (hL hx)]
    · rw [hact _ _ hy, hact _ _ hy, hact _ _ (h.isFreeCircleAction.mapsTo _ hy),
        h.isFreeCircleAction.mul _ _ _ hy]
  · by_cases hy : y ∈ E
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [hincl _ _ (hL hx)] at hc
      exact hrot.free _ _ (hL hx) (h.injOn (hrot.mapsTo _ (hL hx)) (hL hx) hc)
    · rw [hact _ _ hy] at hc
      exact h.isFreeCircleAction.free _ _ hy hc
  · rintro ⟨c, y⟩ -
    refine ContMDiffAt.contMDiffWithinAt ?_
    by_cases hy : y ∈ E
    · obtain ⟨x, hx, rfl⟩ := hy
      have hd := h.isLocalDiffeomorphAt x (hL hx)
      have hLo : IsOpen L.carrierᶜ := L.isClosed_carrier.isOpen_compl
      have hx0 : hd.localInverse (incl x) = x := hd.localInverse_eventuallyEq_left.self_of_nhds
      have hi := hd.localInverse_contMDiffAt
      have h1 : ContMDiffAt ((𝓡 1).prod (𝓡 3)) (𝓡 3) ∞
          (fun p : Circle × A.Y => incl (rot p.1 (hd.localInverse p.2))) (c, incl x) := by
        refine (h.isLocalDiffeomorphAt _ (hrot.mapsTo c (hL hx))).contMDiffAt.comp_of_eq ?_
          (congrArg (rot c) hx0)
        exact ContMDiffAt.comp_of_eq (hrot.contMDiffOn.contMDiffAt
          ((isOpen_univ.prod hLo).mem_nhds (x := (c, x)) ⟨mem_univ c, hL hx⟩))
          (contMDiffAt_fst.prodMk (hi.comp (c, incl x) contMDiffAt_snd)) (Prod.ext rfl hx0)
      refine h1.congr_of_eventuallyEq ?_
      have h2 : ∀ᶠ y in 𝓝 (incl x), incl (hd.localInverse y) = y ∧ hd.localInverse y ∈ L.carrierᶜ :=
        hd.localInverse_eventuallyEq_right.and
          (hi.continuousAt.eventually_mem (hx0.symm ▸ hLo.mem_nhds (hL hx)))
      filter_upwards [continuousAt_snd.eventually h2] with p hp
      rw [← hincl _ _ hp.2, hp.1]
    · have h1 := h.isFreeCircleAction.contMDiffOn.contMDiffAt
        ((isOpen_univ.prod hE.isOpen_compl).mem_nhds (x := (c, y)) ⟨mem_univ c, hy⟩)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_univ.prod hE.isOpen_compl).mem_nhds (x := (c, y))
        ⟨mem_univ c, hy⟩] with p hp
      exact hact _ _ hp.2

open SeibergWitten.TorsionSide.Unknot Knot.SphereTube

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

private theorem isFreeCircleAction_turnSphere :
    IsFreeCircleAction turnSphere Knot.unknot.toSphere.carrierᶜ := by
  have hw (x : S3) : x ∈ Knot.unknot.toSphere.carrierᶜ ↔
      wCoord (x : EuclideanSpace ℝ (Fin 4)) ≠ 0 := (mem_carrier_unknot_iff x).not
  refine ⟨fun c x hx => (hw _).2 ?_, fun x _ => turnSphere_one x, fun b c x _ =>
    turnSphere_mul b c x, fun c x hx h => ?_, contMDiff_turnSphere.contMDiffOn⟩
  · exact mul_ne_zero (Circle.coe_ne_zero c) ((hw x).1 hx)
  · have h1 : (c : ℂ) * wCoord x = wCoord x := congrArg (fun x : S3 => wCoord x) h
    exact Circle.ext (mul_right_cancel₀ ((hw x).1 hx) (h1.trans (one_mul _).symm))

/-- **A circle closure of the unknot is a product.** -/
theorem Marked.Closes.isProduct (h : A.Closes Knot.unknot.toSphere) : A.IsProduct := by
  obtain ⟨incl, act, hc⟩ := h.exists_isCircleClosure (Link.Equivalent.refl _) narrowTube
    preservesOrientation_narrowTube
  obtain ⟨act', h1, h2, h3⟩ := hc.exists_isFreeCircleAction isFreeCircleAction_turnSphere
    fun c i t w _ _ => turnSphere_narrowTube c i t w
  have hL := exterior_subset narrowTube
  refine ⟨act', h1, inferInstance, fun c y => ?_, hc.isConnected_surface, hc.genus, fun y => ?_⟩
  · by_cases hy : y ∈ incl '' narrowTube.exterior
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [h2 _ _ (hL hx), hc.surface_incl _ hx, hc.surface_incl]
      exact mapsTo_exterior isFreeCircleAction_turnSphere
        (fun c i t w _ _ => turnSphere_narrowTube c i t w) c hx
    · rw [h3 _ _ hy, hc.surface_act _ _ hy]
  · have hF : Continuous fun p : A.Y × Circle => A.grading (act' p.2 p.1) := by
      have h4 := contMDiffOn_univ.1 (univ_prod_univ ▸ h1.contMDiffOn)
      exact A.contMDiff_grading.continuous.comp (h4.continuous.comp continuous_swap)
    have hx : narrowTube 0 (0, 1 / 2) ∉ Knot.unknot.toSphere.carrier := fun hx => by
      obtain ⟨i, t, ht⟩ := mem_iUnion.1 hx
      rw [← narrowTube.core] at ht
      exact absurd (narrowTube.injective ht).2.1 (by norm_num)
    have h4 := SameClassOn.of_continuous (F := fun y c => A.grading (act' c y)) hF
      (fun _ _ => A.norm_grading _) (incl (narrowTube 0 (0, 1 / 2))) y
    refine ((SameClassOn.const_mul (A.norm_grading y) _ _).symm.trans (hc.grading_incl 0)).trans
      (h4.congr (fun c _ => ?_) fun _ _ => rfl)
    show A.grading (act' c _) = _
    rw [h2 _ _ hx, turnSphere_narrowTube, mul_one_div]

end FurtherProofs.InstantonKnot
