/-
The birth along an arch is the birth along the band.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.FootMove
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.StackedArcs
import Canon.Lemmas.FurtherProofs.LightFloer.DiscEmbedding.Grope.TorusLoops

/-!
# Births along an arch

Two handles stand on one band. The arch joins the feet of the second handle through the foot of the
first one, and the round dual circle joins them along the band. Their arcs are homotopic in the
band, so they give the same birth.

## Main results

* `FurtherProofs.FloerNaturality.Cut.Dual.IsCarried.arc_eq`: the arc of a carried dual circle;
* `FurtherProofs.FloerNaturality.BendTheory.CommutesUpTo.birth_eq_of_arch`.
-/

noncomputable section

open CategoryTheory Set Filter Topology Canon
open scoped Manifold ContDiff unitInterval

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- Two homotopic paths form a closed curve that is trivial. -/
theorem fromPath_trans_symm_eq_one {X : Type*} [TopologicalSpace X] {x y z : X} (u : Path x y)
    {p q : Path y z} (h : p.Homotopic q) :
    FundamentalGroup.fromPath (.mk (((u.trans p).trans q.symm).trans u.symm)) = 1 := by
  have h1 : Path.Homotopic.Quotient.mk (((u.trans p).trans q.symm).trans u.symm) = .refl x := by
    simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.eq.2 h, Path.Homotopic.Quotient.trans_assoc]
  exact congrArg FundamentalGroup.fromPath h1

variable {F : BasedSurface} {K K' : Cut F} {L' : Cut K.base} {L : Cut K'.base}
  {h : Diffeo L'.base L.base} {B : ℝ × ℝ → L.base}

namespace Cut


/-- **The arc of a dual circle** that is carried past a second handle, read on the surface without
handles. -/
theorem Dual.IsCarried.arc_eq {m : K.Dual} {d : L.Dual} (hm : m.IsCarried d)
    (hs : K.IsSquare K' L' L h)
    (hd : ∀ b, h (L'.cap.toFun (K.disc b 0)) = L.disc b 0) :
    d.arc = (fun y => h (L'.cap.toFun y)) '' m.arc := by
  have hL : ∀ x ∉ K'.curve.range, K'.cap.toFun x ∈ L.curve.range ↔ x ∈ K.curve.range := by
    intro x hx
    rw [← hs.image_curve]
    refine ⟨fun ⟨z, hz, h⟩ => ?_, mem_image_of_mem _⟩
    exact K'.cap.leftInvOn.injOn (fun h => Set.disjoint_left.1 hs.disjoint hz h) hx h ▸ hz
  have hx' : ∀ x ∈ m.curve.range, x ∉ K'.curve.range := fun x hx h =>
    Set.disjoint_left.1 hm.disjoint hx h
  refine Subset.antisymm ?_ ?_
  · rintro _ (hy | ⟨z, hz, rfl⟩)
    · rw [← L.range_disc_zero] at hy
      obtain ⟨b, rfl⟩ := hy
      exact ⟨_, .inl (K.range_disc_zero ▸ ⟨b, rfl⟩), hd b⟩
    · obtain ⟨x, hx, rfl⟩ := hm.image_curve.symm.subset hz.1
      have hxK : x ∉ K.curve.range := fun h => hz.2 ((hL x (hx' x hx)).2 h)
      exact ⟨_, .inr ⟨x, ⟨hx, hxK⟩, rfl⟩, hs.apply_toFun x fun h => h.elim hxK (hx' x hx)⟩
  · rintro _ ⟨_, hy | ⟨x, hx, rfl⟩, rfl⟩
    · rw [← K.range_disc_zero] at hy
      obtain ⟨b, rfl⟩ := hy
      exact .inl (L.range_disc_zero ▸ ⟨b, (hd b).symm⟩)
    · have hxK' := hx' x hx.1
      exact .inr ⟨_, ⟨hm.image_curve.subset (mem_image_of_mem _ hx.1),
        fun h => hx.2 ((hL x hxK').1 h)⟩, (hs.apply_toFun x fun h => h.elim hx.2 hxK').symm⟩

variable {m : K'.Dual} {μ : L'.Dual}

/-- The arc of a dual circle of the second handle along the band. -/
theorem IsStacked.arc_round (hS : K.IsStacked K' L' L h B) (hm : m.IsCarried μ) {R : Set ℝ}
    (ha : m.arc = L.cap.invFun '' (B '' (R ×ˢ {-1}))) :
    μ.arc = (fun q => h.symm (B q)) '' (R ×ˢ {-1}) := by
  have hn : ∀ {q : ℝ × ℝ}, q.2 = -1 → L.cap.toFun (L.cap.invFun (B q)) = B q := fun {q} hq =>
    L.cap.rightInvOn (hS.apply_notMem (by rw [hq]; norm_num))
  have h1 := hm.arc_eq hS.isSquare.symm fun b => by
    rw [(hS.isBelow b).self_of_nhds, hn (by simp [foot]), ← (hS.eventually_disc' b).self_of_nhds]
    exact h.toDiffeomorph.symm_apply_apply _
  rw [h1, ha]
  refine (image_image _ _ _).trans ((image_image _ _ _).trans ?_)
  exact image_congr fun q hq => congrArg h.symm (hn hq.2)

/-- The ends of an arch. -/
theorem IsArch.apply_ends {a : ℝ → ℝ × ℝ} (hA : IsArch a) :
    a (-1) = (0, -1) ∧ a 1 = (1 / 2, -1) := by
  constructor
  · refine tendsto_nhds_unique (f := fun r : ℝ => a (r - 1)) (l := 𝓝[>] 0) (((hA.continuous.comp
      (continuous_id.sub continuous_const)).tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds)
      (((Continuous.tendsto' (f := fun r : ℝ => ((0 : ℝ), r - 1)) (by fun_prop) 0 _
        (by simp)).mono_left nhdsWithin_le_nhds).congr' (hA.left.mono fun r hr => hr.symm))
  · refine tendsto_nhds_unique (f := fun r : ℝ => a (1 - r)) (l := 𝓝[>] 0) (((hA.continuous.comp
      (continuous_const.sub continuous_id)).tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds)
      (((Continuous.tendsto' (f := fun r : ℝ => ((1 / 2 : ℝ), r - 1)) (by fun_prop) 0 _
        (by simp)).mono_left nhdsWithin_le_nhds).congr' (hA.right.mono fun r hr => hr.symm))

namespace IsStacked

variable (hS : K.IsStacked K' L' L h B) {a : ℝ → ℝ × ℝ} (hA : IsArch a) {e : L'.Dual}
  (he : e.curve 0 ∈ L'.curve.range)
  (hea : ∀ t ∈ Ioo (0 : ℝ) 1, e.curve t = L'.cap.invFun (h.symm (B (a (2 * t - 1)))))
include hS

/-- The feet of the second handle, read on the surface without handles. -/
theorem symm_apply_ends : h.symm (B (0, -1)) = L'.cap.disc₁ 0 ∧
    h.symm (B (1 / 2, -1)) = L'.cap.disc₂ 0 := by
  have h1 : ∀ b, h.symm (B (foot b (-1) 0)) = L'.disc b 0 := fun b => by
    rw [← (hS.eventually_disc' b).self_of_nhds]
    exact h.toDiffeomorph.symm_apply_apply _
  exact ⟨(congrArg (fun q => h.symm (B q)) (by simp [foot])).trans (h1 true),
    (congrArg (fun q => h.symm (B q)) (by simp [foot])).trans (h1 false)⟩

include hA hea

/-- The arch is on the arc of its dual circle. -/
theorem arch_mem_arc (t : I) : h.symm (B (a (2 * t - 1))) ∈ e.arc := by
  rcases t.2.1.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero, zero_sub, hA.apply_ends.1, hS.symm_apply_ends.1]
    exact .inl (.inl rfl)
  rcases t.2.2.eq_or_lt with h1 | h1
  · rw [h1, show (2 * 1 - 1 : ℝ) = 1 by norm_num, hA.apply_ends.2, hS.symm_apply_ends.2]
    exact .inl (.inr rfl)
  have h2 := hS.symm_apply_notMem (hA.mem (2 * t - 1) ⟨by linarith, by linarith⟩).2.1.ne'
  rw [← L'.cap.rightInvOn h2, ← hea t ⟨h0, h1⟩]
  exact .inr ⟨_, ⟨⟨_, rfl⟩, hea t ⟨h0, h1⟩ ▸ L'.cap.mapsTo_invFun h2⟩, rfl⟩

/-- **The arch is disjoint from the round dual circle** of the second handle. -/
theorem disjoint_arch (he : e.curve 0 ∈ L'.curve.range)
    (hμ : μ.arc = (fun q => h.symm (B q)) '' (Icc 0 (1 / 2) ×ˢ {-1})) :
    Disjoint e.curve.range μ.curve.range := by
  have hlt : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 / 2 := nhdsWithin_le_nhds (gt_mem_nhds one_half_pos)
  have hray : ∀ θ, ∀ᶠ r in 𝓝[>] 0, h.symm (B (foot true (-1) (turnPolar (θ, r)))) =
      L'.cap.disc₁ (turnPolar (θ, r)) := fun θ => by
    filter_upwards [((tendsto_turnPolar θ).mono_left nhdsWithin_le_nhds).eventually
      (hS.eventually_disc' true)] with r hr
    rw [← hr]
    exact h.toDiffeomorph.symm_apply_apply _
  have h1 : L'.curve.range ∩ e.curve.range = {L'.curve (1 / 4)} := e.inter_eq_of_ray (by
    filter_upwards [hray (1 / 4), hlt, self_mem_nhdsWithin, hA.left] with r hr hr1 (hr0 : 0 < r) hr2
    have h2 := hS.arch_mem_arc hA hea ⟨r / 2, by linarith, by linarith⟩
    rw [show 2 * (r / 2) - 1 = r - 1 by ring, hr2] at h2
    have h3 : foot true (-1) (turnPolar (1 / 4, r)) = (0, r - 1) := by
      rw [turnPolar_eq_cos_sin, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp [foot, sub_eq_neg_add]
    rwa [← hr, h3])
  have h2 : L'.curve.range ∩ μ.curve.range = {L'.curve 0} := μ.inter_eq_of_ray (by
    filter_upwards [hray 0, hlt, self_mem_nhdsWithin] with r hr hr1 (hr0 : 0 < r)
    rw [← hr, hμ]
    exact ⟨(r, -1), ⟨⟨hr0.le, hr1.le⟩, rfl⟩, congrArg (fun q => h.symm (B q))
      (by simp [foot, turnPolar_eq_cos_sin])⟩)
  refine Set.disjoint_left.2 fun x hx hxμ => ?_
  by_cases hxL : x ∈ L'.curve.range
  · have h3 : x ∈ L'.curve.range ∩ e.curve.range := ⟨hxL, hx⟩
    have h4 : x ∈ L'.curve.range ∩ μ.curve.range := ⟨hxL, hxμ⟩
    rw [h1, mem_singleton_iff] at h3
    rw [h2, mem_singleton_iff] at h4
    obtain ⟨j, hj⟩ := L'.curve.injective_mod _ _ (h4.symm.trans h3)
    have h5 : (4 * j : ℝ) = 1 := by linarith
    norm_cast at h5
    omega
  · obtain ⟨q, hq, hqx⟩ := hS.exists_eq_of_mem_arch hA he hea hx hxL
    have h3 := (μ.toFun_mem_arc_iff hxL).2 hxμ
    rw [hμ] at h3
    obtain ⟨q', hq', hqx'⟩ := h3
    have h4 := (hS.isAnnularBand.injective_mod _ _
      (h.symm.toDiffeomorph.injective (hqx'.trans hqx))).1
    exact hq.2.1.ne' (h4.symm.trans hq'.2)

/-- **The arch and the round dual circle** form a closed curve that dies. -/
theorem near_arch (hμ : μ.arc = (fun q => h.symm (B q)) '' (Icc 0 (1 / 2) ×ˢ {-1}))
    (X : Body L'.base) : e.Near X μ := by
  have hc : Continuous fun q => h.symm (B q) :=
    h.symm.toDiffeomorph.continuous.comp hS.isAnnularBand.contMDiff.continuous
  have hα : Continuous fun t : I => a (2 * t - 1) := hA.continuous.comp (by fun_prop)
  have hβ : Continuous fun t : I => ((t : ℝ) / 2, (-1 : ℝ)) := by fun_prop
  have e0 : a (2 * (0 : I) - 1) = (0, -1) := by simpa using hA.apply_ends.1
  have e1 : a (2 * (1 : I) - 1) = (1 / 2, -1) := by
    rw [← hA.apply_ends.2]
    norm_num
  let p : Path (L'.cap.disc₁ 0) (L'.cap.disc₂ 0) := {
    toFun := fun t => h.symm (B (a (2 * t - 1)))
    continuous_toFun := hc.comp hα
    source' := (congrArg (fun q => h.symm (B q)) e0).trans hS.symm_apply_ends.1
    target' := (congrArg (fun q => h.symm (B q)) e1).trans hS.symm_apply_ends.2 }
  let q : Path (L'.cap.disc₁ 0) (L'.cap.disc₂ 0) := {
    toFun := fun t => h.symm (B ((t : ℝ) / 2, -1))
    continuous_toFun := hc.comp hβ
    source' := (congrArg (fun q => h.symm (B q)) (by simp)).trans hS.symm_apply_ends.1
    target' := (congrArg (fun q => h.symm (B q)) (by simp)).trans hS.symm_apply_ends.2 }
  have hpq : p.Homotopic q := DiscEmbedding.homotopic_of_convex' convex_univ hc.continuousOn _ _ hα
    hβ (fun _ => trivial) (fun _ => trivial) (fun _ => rfl) (fun _ => rfl) (by simpa using e0)
    (by simpa using e1)
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) L'.base
  have : PathConnectedSpace L'.base := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let u : Path L'.base.point (L'.cap.disc₁ 0) := PathConnectedSpace.somePath _ _
  refine ⟨u, p, q, hS.arch_mem_arc hA hea, fun t => ?_, ?_⟩
  · rw [hμ]
    exact ⟨((t : ℝ) / 2, -1), ⟨⟨by linarith [t.2.1], by linarith [t.2.2]⟩, rfl⟩, rfl⟩
  · exact (fromPath_trans_symm_eq_one (X := L'.base) u hpq).symm ▸ X.one_mem

end IsStacked

end Cut

/-- **The arch gives the same birth** as the round dual circle of the second handle. -/
theorem BendTheory.CommutesUpTo.birth_eq_of_arch {C : Type u} [Category.{v} C] {T : BendTheory C}
    {ε : ∀ {F : BasedSurface} (P : T.Pair F), T.obj P ≅ T.obj P} (hT : T.CommutesUpTo ε)
    (hS : K.IsStacked K' L' L h B) {m : K'.Dual} {μ : L'.Dual} (hm : m.IsCarried μ)
    (ha : m.arc = L.cap.invFun '' (B '' (Icc 0 (1 / 2) ×ˢ {-1}))) {a : ℝ → ℝ × ℝ}
    (hA : Cut.IsArch a) {e : L'.Dual} (he : e.curve 0 ∈ L'.curve.range)
    (hea : ∀ t ∈ Ioo (0 : ℝ) 1, e.curve t = L'.cap.invFun (h.symm (B (a (2 * t - 1)))))
    (P : T.Pair L'.base) : T.birth L' e P = T.birth L' μ P :=
  hT.birth_eq_of_disjoint (hS.disjoint_arch hA hea he (hS.arc_round hm ha))
    (hS.near_arch hA hea (hS.arc_round hm ha) _)

end FurtherProofs.FloerNaturality

end
