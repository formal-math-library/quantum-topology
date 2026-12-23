/-
The arcs of the dual circles of two handles on one band.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.LiftedDuals
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.StackedHandles

/-!
# The arcs of two handles on one band

The dual circle of the first handle meets the window of the band in its foot only. So it lifts to
the surface with both handles, off the round dual circle of the second handle there, and the arch of
the second handle meets it in the foot only.

## Main results

* `FurtherProofs.FloerNaturality.Cut.IsStacked.exists_isCarried`: the lifted dual circle;
* `FurtherProofs.FloerNaturality.Cut.IsStacked.disjoint_round`: the round dual circle;
* `FurtherProofs.FloerNaturality.Cut.IsStacked.arc_inter_arch`: the arch.
-/

noncomputable section

open Set Filter Topology Canon
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality.Cut

open BasedSurface

/-- In the window only the foot is on the arc. -/
theorem Dual.HasWindow.eq_foot {F : BasedSurface} {L : Cut F} {d : L.Dual} {B : ℝ × ℝ → L.base}
    (hd : d.HasWindow B) {q : ℝ × ℝ} (hq : q ∈ Icc 0 (1 / 2) ×ˢ Icc (-2 : ℝ) 0)
    (h : B q ∈ d.arc) : B q = L.cap.disc₂ 0 ∧ q.2 = 0 := by
  have h1 : B q = L.cap.disc₂ 0 := hd.arc_inter.subset ⟨h, q, hq, rfl⟩
  exact ⟨h1, (hd.isAnnularBand.injective_mod _ _ (h1.trans hd.apply_foot.symm)).1⟩

variable {F : BasedSurface} {K K' : Cut F} {L' : Cut K.base} {L : Cut K'.base}
  {h : Diffeo L'.base L.base} {B : ℝ × ℝ → L.base} {e : K.Dual} {d : L.Dual}

namespace IsStacked

variable (hS : K.IsStacked K' L' L h B)
include hS

/-- Off its core the band is off the feet of the first handle. -/
theorem apply_notMem {q : ℝ × ℝ} (hq : q.2 ≠ 0) : B q ∉ L.cap.centres :=
  band_notMem_centres hS.isAnnularBand hS.range_subset hS.apply_foot hq

/-- Off the height of its feet the band is off the feet of the second handle. -/
theorem symm_apply_notMem {q : ℝ × ℝ} (hq : q.2 ≠ -1) : h.symm (B q) ∉ L'.cap.centres := by
  rw [← L'.range_disc_zero]
  rintro ⟨b, hb⟩
  have h1 := (hS.eventually_disc' b).self_of_nhds
  rw [show L'.disc b 0 = h.symm (B q) from hb] at h1
  have h2 := (hS.isAnnularBand.injective_mod _ _
    ((h.toDiffeomorph.apply_symm_apply _).symm.trans h1)).1
  simp [foot] at h2
  exact hq h2

/-- The arc of a dual circle that is carried past the second handle, read on the surface without
handles. -/
theorem apply_toFun_mem_arc (he : e.IsCarried d) {y : K.base} (hy : y ∈ e.arc) :
    h (L'.cap.toFun y) ∈ d.arc := by
  rcases hy with hy | ⟨x, hx, rfl⟩
  · rw [← K.range_disc_zero] at hy
    obtain ⟨b, rfl⟩ := hy
    rw [(hS.eventually_disc b).self_of_nhds]
    exact .inl (L.range_disc_zero ▸ ⟨b, rfl⟩)
  · have hxK' : x ∉ K'.curve.range := fun h' => Set.disjoint_left.1 he.disjoint hx.1 h'
    have hxL : K'.cap.toFun x ∉ L.curve.range := by
      rw [← hS.isSquare.image_curve]
      rintro ⟨z, hz, h'⟩
      exact hx.2 (K'.cap.leftInvOn.injOn (fun h => Set.disjoint_left.1 hS.isSquare.disjoint hz h)
        hxK' h' ▸ hz)
    rw [hS.isSquare.apply_toFun x fun h' => h'.elim hx.2 hxK']
    exact (d.toFun_mem_arc_iff hxL).2 (he.image_curve ▸ mem_image_of_mem _ hx.1)

/-- The dual circle of the first handle lifts to the surface with both handles. -/
theorem exists_isCarried (hd : d.HasWindow B) : ∃ e : K.Dual, e.IsCarried d := by
  refine Dual.exists_isCarried_of_disjoint hS.isSquare.disjoint hS.isSquare.image_curve.symm d ?_
  refine Set.disjoint_left.2 fun z hz hz' => ?_
  rw [← K'.range_disc_zero] at hz
  obtain ⟨b, rfl⟩ := hz
  have hzL : K'.disc b 0 ∉ L.curve.range := fun h' =>
    Set.disjoint_left.1 hS.disjoint_centres' (K'.range_disc_zero ▸ ⟨b, rfl⟩) h'
  have h1 := (d.toFun_mem_arc_iff hzL).2 hz'
  rw [(hS.isBelow b).self_of_nhds, L.cap.rightInvOn (hS.apply_notMem (by simp [foot]))] at h1
  have h2 := (hd.eq_foot (by cases b <;> simp [foot]) h1).2
  simp [foot] at h2

/-- The round dual circle of the second handle in the window is disjoint from the dual circle of the
first handle. -/
theorem disjoint_round (hd : d.HasWindow B) (he : e.IsCarried d) {m : K'.Dual}
    (hm : m.arc = L.cap.invFun '' (B '' (Icc 0 (1 / 2) ×ˢ {-1}))) :
    Disjoint e.curve.range m.curve.range := by
  refine Set.disjoint_left.2 fun x hx hxm => ?_
  have hxK' : x ∉ K'.curve.range := fun h' => Set.disjoint_left.1 he.disjoint hx h'
  have h1 := (m.toFun_mem_arc_iff hxK').2 hxm
  rw [hm] at h1
  obtain ⟨_, ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩, hux⟩ := h1
  obtain rfl : s = -1 := hs
  have h2 := hS.apply_notMem (q := (u, -1)) (by simp)
  have h3 : K'.cap.toFun x ∉ L.curve.range := hux ▸ L.cap.mapsTo_invFun h2
  have h4 := (d.toFun_mem_arc_iff h3).2 (he.image_curve ▸ mem_image_of_mem _ hx)
  rw [← hux, L.cap.rightInvOn h2] at h4
  have h5 := (hd.eq_foot ⟨hu, by norm_num⟩ h4).2
  simp at h5

/-- The second foot of the first handle on the surface with the second handle. -/
theorem foot_eq : L'.cap.invFun (h.symm (B (1 / 4, 0))) = K.cap.disc₂ 0 := by
  have h1 : K.disc false 0 ∉ L'.curve.range := fun h' =>
    Set.disjoint_left.1 hS.disjoint_centres (K.range_disc_zero ▸ ⟨false, rfl⟩) h'
  have h2 : h.symm (L.disc false 0) = L'.cap.toFun (K.disc false 0) := by
    rw [← (hS.eventually_disc false).self_of_nhds]
    exact h.toDiffeomorph.symm_apply_apply _
  rw [hS.apply_foot]
  exact (congrArg L'.cap.invFun h2).trans (L'.cap.leftInvOn h1)

variable {a : ℝ → ℝ × ℝ} (hA : IsArch a) {m : L'.Dual} (hm0 : m.curve 0 ∈ L'.curve.range)
  (hm : ∀ t ∈ Ioo (0 : ℝ) 1, m.curve t = L'.cap.invFun (h.symm (B (a (2 * t - 1)))))
include hA hm0 hm

/-- The points of the arch on the surface with the second handle. -/
theorem exists_eq_of_mem_arch {y : K.base} (hy : y ∈ m.curve.range) (hyL : y ∉ L'.curve.range) :
    ∃ q ∈ Icc 0 (1 / 2) ×ˢ Ioc (-1 : ℝ) 0, L'.cap.toFun y = h.symm (B q) := by
  obtain ⟨t, rfl⟩ := hy
  obtain ⟨s, hs, hst⟩ := m.curve.periodic.exists_mem_Ico₀ one_pos t
  replace hst : m.curve t = m.curve s := hst
  rw [hst] at hyL ⊢
  have hs0 : 0 < s := hs.1.lt_of_ne fun h' => hyL (h' ▸ hm0)
  have h1 := hA.mem (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩
  exact ⟨_, h1, by rw [hm s ⟨hs0, hs.2⟩, L'.cap.rightInvOn (hS.symm_apply_notMem h1.2.1.ne')]⟩

/-- The arch is off the basepoint and the first foot. -/
theorem arch_subset : m.curve.range ⊆ K.offFoot := by
  refine fun y hy => ⟨fun h' => m.notMem (h' ▸ hy), fun h' => ?_⟩
  have hyL : y ∉ L'.curve.range := fun hyL =>
    Set.disjoint_left.1 hS.disjoint_centres (h' ▸ .inl rfl) hyL
  obtain ⟨q, -, hq⟩ := hS.exists_eq_of_mem_arch hA hm0 hm hy hyL
  refine (hS.range_subset ⟨q, rfl⟩).2 ?_
  have h1 : h (L'.cap.toFun (K.disc true 0)) = L.disc true 0 :=
    (hS.eventually_disc true).self_of_nhds
  rw [show K.disc true 0 = y from h'.symm, hq] at h1
  exact (h.toDiffeomorph.apply_symm_apply _).symm.trans h1

/-- The arch meets the arc of the dual circle of the first handle in the foot only. -/
theorem arc_inter_arch (hd : d.HasWindow B) (he : e.IsCarried d) :
    e.arc ∩ m.curve.range = {(K.cap.disc₂ 0 : K.base)} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨.inl (.inr rfl), 1 / 2, ?_⟩)
  · rintro y ⟨hy, hym⟩
    have hyL : y ∉ L'.curve.range := fun h' =>
      Set.disjoint_left.1 (he.disjoint_arc hS.isSquare hS.disjoint_centres) hy h'
    obtain ⟨q, hq, hyq⟩ := hS.exists_eq_of_mem_arch hA hm0 hm hym hyL
    have h1 := hS.apply_toFun_mem_arc he hy
    rw [hyq, show h (h.symm (B q)) = B q from h.toDiffeomorph.apply_symm_apply _] at h1
    have h2 := (hd.eq_foot ⟨hq.1, by linarith [hq.2.1], hq.2.2⟩ h1).1
    rw [← hS.apply_foot] at h2
    show y = K.cap.disc₂ 0
    rw [← hS.foot_eq, ← h2, ← hyq, L'.cap.leftInvOn hyL]
  · rw [← hS.foot_eq, ← hA.apply_zero]
    exact (hm (1 / 2) (by norm_num)).trans (by norm_num)

end IsStacked

end FurtherProofs.FloerNaturality.Cut

end
