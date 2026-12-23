/-
The dual circle of the second handle that runs through the first one.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CopiedHandle
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.DualOfArc
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.RoundRectangle
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SecondHandle

/-!
# The vertical dual circle

Two handles `K` and `L` stand on a band, one below the other. The vertical lines of the band from
the feet of `K` to those of `L` are joined through the handle `L` to the arc of a dual circle of
`K`. Half a turn of the band reverses this arc. Together with the arc of `K` along the band it
closes up to a curve that dies in every body in which the dual circle of `L` bounds.

## Main results

* `FurtherProofs.FloerNaturality.Cut.IsBelow.exists_vertical_dual`;
* `FurtherProofs.FloerNaturality.Cut.Dual.IsRound.halfTurn_vertical`;
* `FurtherProofs.FloerNaturality.Cut.IsBelow.near_vertical`.
-/

noncomputable section

open Set Filter Function Topology Canon
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F : BasedSurface}

/-- A line of a local chart is smooth with non-zero velocity. -/
theorem smooth_line {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    {f : ℝ × ℝ → M} {α : ℝ → M} {x v t : ℝ} (hv : v ≠ 0)
    (hf : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f (x, v * t))
    (hα : ∀ᶠ u in 𝓝 t, α u = f (x, v * u)) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ α t ∧ mfderiv 𝓘(ℝ, ℝ) (𝓡 2) α t ≠ 0 := by
  let c : ℝ → ℝ × ℝ := fun u => (x, v * u)
  have hc : HasFDerivAt c ((0 : ℝ →L[ℝ] ℝ).prod (v • ContinuousLinearMap.id ℝ ℝ)) t :=
    (hasFDerivAt_const x t).prodMk ((hasFDerivAt_id t).const_mul v)
  have hcs : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ c t :=
    (contDiff_const.prodMk (contDiff_const.mul contDiff_id)).contDiffAt.contMDiffAt
  refine ⟨(ContMDiffAt.comp t hf.contMDiffAt hcs).congr_of_eventuallyEq hα, fun h0 => hv ?_⟩
  have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) α t = mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (f ∘ c) t :=
    EventuallyEq.mfderiv_eq hα
  rw [h1, mfderiv_comp t (hf.contMDiffAt.mdifferentiableAt (by simp))
    (hcs.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, hc.fderiv] at h0
  have h2 := congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => A 1) h0
  have e : (0 : ℝ →L[ℝ] ℝ).prod (v • ContinuousLinearMap.id ℝ ℝ) 1 = ((0 : ℝ), v) := by simp
  let A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f (x, v * t)
  have hA : Injective A := by
    have h := (hf.mfderivToContinuousLinearEquiv (by simp)).injective
    rwa [← ContinuousLinearEquiv.coe_coe, hf.mfderivToContinuousLinearEquiv_coe] at h
  have h3 : A ((0 : ℝ), v) = A 0 := ((congrArg A e).symm.trans h2).trans (map_zero A).symm
  exact congrArg Prod.snd (hA h3)

namespace Cut

/-- The vertical lines below the two feet of a handle, joined through the handle. -/
def vertical (L : Cut F) (B : ℝ × ℝ → L.base) (t : ℝ) : F :=
  if t = 0 then L.curve (3 / 4) else L.cap.invFun (B (if t < 0 then 0 else 1 / 2, -|t|))

section

variable {L : Cut F} {B : ℝ × ℝ → L.base}

/-- The vertical line below the first foot. -/
theorem vertical_of_neg {t : ℝ} (ht : t < 0) : L.vertical B t = L.cap.invFun (B (0, t)) := by
  rw [vertical, if_neg ht.ne, if_pos ht, abs_of_neg ht, neg_neg]

/-- The vertical line below the second foot. -/
theorem vertical_of_pos {t : ℝ} (ht : 0 < t) : L.vertical B t = L.cap.invFun (B (1 / 2, -t)) := by
  rw [vertical, if_neg ht.ne', if_neg ht.not_gt, abs_of_pos ht]

/-- The middle of the line. -/
theorem vertical_zero : L.vertical B 0 = L.curve (3 / 4) :=
  if_pos rfl

namespace Dual.IsRound

variable {a a' : L.Dual} (h : a.IsRound a' B)
include h

/-- The line in the handle. -/
theorem eventually_vertical_eq : ∀ᶠ t in 𝓝 0, L.vertical B t = L.cap.band (3 / 4, -1 * t) := by
  have hT : ∀ s : ℝ, turnPolar (3 / 4, s) = !₂[0, -s] := fun s => by
    have h1 : 2 * Real.pi * (3 / 4) = Real.pi / 2 + Real.pi := by ring
    rw [turnPolar_eq_cos_sin, h1, Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    simp
  have hc : Tendsto (fun t : ℝ => turnPolar (3 / 4, |t|)) (𝓝 0) (𝓝 0) :=
    (tendsto_turnPolar _).comp (continuous_abs.tendsto' 0 0 abs_zero)
  filter_upwards [hc.eventually (h.eventually_disc true), hc.eventually (h.eventually_disc false)]
    with t h1 h2
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h3 := L.cap.toFun_band_pos (3 / 4, -1 * t) (by linarith)
    rw [vertical_of_neg ht, ← L.cap.leftInvOn (L.band_notMem (q := (3 / 4, -1 * t)) (by
      simpa using ht.ne)), h3]
    rw [abs_of_neg ht, hT] at h1
    rw [neg_one_mul, hT]
    exact congrArg L.cap.invFun ((congrArg B (by simp [foot])).trans h1.symm)
  · rw [vertical_zero, mul_zero, L.cap.band_core]
  · have h3 := L.cap.toFun_band_neg (3 / 4, -1 * t) (by linarith)
    rw [vertical_of_pos ht, ← L.cap.leftInvOn (L.band_notMem (q := (3 / 4, -1 * t)) (by
      simpa using ht.ne')), h3]
    rw [abs_of_pos ht, hT] at h2
    rw [neg_one_mul, neg_neg, hT]
    exact congrArg L.cap.invFun ((congrArg B (by simp [foot])).trans h2.symm)

/-- The line is smooth with non-zero velocity. -/
theorem smooth_vertical (t : ℝ) : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (L.vertical B) t ∧
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (L.vertical B) t ≠ 0 := by
  have hf : ∀ q : ℝ × ℝ, q.2 ≠ 0 →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (fun q => L.cap.invFun (B q)) q := fun q hq =>
    (h.isAnnularBand.isLocalDiffeomorph q).comp
      (hg := L.isLocalDiffeomorphAt_invFun (h.notMem_centres_of_ne hq))
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine smooth_line (f := fun q => L.cap.invFun (B q)) (x := 0) one_ne_zero
      (hf _ (by simpa using ht.ne)) ?_
    filter_upwards [gt_mem_nhds ht] with u hu
    rw [vertical_of_neg hu, one_mul]
  · exact smooth_line (f := L.cap.band) (x := 3 / 4) (by norm_num)
      (L.cap.isAnnularBand_band.isLocalDiffeomorph _) h.eventually_vertical_eq
  · refine smooth_line (f := fun q => L.cap.invFun (B q)) (x := 1 / 2) (v := -1) (by norm_num)
      (hf _ (by simpa using ht.ne')) ?_
    filter_upwards [lt_mem_nhds ht] with u hu
    rw [vertical_of_pos hu, neg_one_mul]

/-- The line is continuous. -/
theorem continuous_vertical : Continuous (L.vertical B) :=
  continuous_iff_continuousAt.2 fun t => (h.smooth_vertical t).1.continuousAt

/-- The line on the surface without the handle. -/
theorem toFun_vertical {t : ℝ} (ht : t ≠ 0) : L.vertical B t ∉ L.curve.range ∧
    L.cap.toFun (L.vertical B t) = B (if t < 0 then 0 else 1 / 2, -|t|) := by
  have h1 := h.notMem_centres_of_ne (q := (if t < 0 then 0 else 1 / 2, -|t|)) (by simpa using ht)
  rw [vertical, if_neg ht]
  exact ⟨L.cap.mapsTo_invFun h1, L.cap.rightInvOn h1⟩

/-- The line meets the circle of the handle once. -/
theorem vertical_mem_iff {t : ℝ} : L.vertical B t ∈ L.curve.range ↔ t = 0 := by
  refine ⟨fun h' => by_contra fun ht => (h.toFun_vertical ht).1 h', ?_⟩
  rintro rfl
  rw [vertical_zero]
  exact ⟨_, rfl⟩

/-- The line is embedded. -/
theorem injective_vertical : Injective (L.vertical B) := by
  intro t u htu
  by_cases ht : t = 0
  · subst ht
    exact (h.vertical_mem_iff.1 (htu ▸ h.vertical_mem_iff.2 rfl)).symm
  have hu : u ≠ 0 := fun hu => ht (h.vertical_mem_iff.1 (htu ▸ h.vertical_mem_iff.2 hu))
  have h1 := (h.toFun_vertical ht).2
  rw [htu, (h.toFun_vertical hu).2] at h1
  obtain ⟨h2, m, hm⟩ := h.isAnnularBand.injective_mod _ _ h1
  have h3 : |t| = |u| := by simpa using h2.symm
  rcases lt_or_gt_of_ne ht with ht | ht <;> rcases lt_or_gt_of_ne hu with hu | hu
  · rw [abs_of_neg ht, abs_of_neg hu] at h3
    exact neg_inj.1 h3
  · rw [if_pos ht, if_neg hu.not_gt] at hm
    have h4 : (2 * m : ℝ) = -1 := by linarith
    norm_cast at h4
    omega
  · rw [if_neg ht.not_gt, if_pos hu] at hm
    have h4 : (2 * m : ℝ) = 1 := by linarith
    norm_cast at h4
    omega
  · rwa [abs_of_pos ht, abs_of_pos hu] at h3

/-- **Half a turn reverses the line.** -/
theorem halfTurn_vertical {r₀ : Diffeo L.base L.base}
    (hr : ∀ x s, |s| ≤ 2 → r₀ (B (x, s)) = B (x + 1 / 2, s)) {r : Diffeo F F}
    (hrL : L.Induces L r r₀) {t : ℝ} (ht : |t| ≤ 1) : r (L.vertical B t) = L.vertical B (-t) := by
  have h1 : ∀ u : ℝ, u ≠ 0 → |u| ≤ 1 → r (L.vertical B u) = L.vertical B (-u) := fun u hu hu1 => by
    have h1 := h.notMem_centres_of_ne (q := (if u < 0 then 0 else 1 / 2, -|u|)) (by simpa using hu)
    rw [vertical, vertical, if_neg hu, if_neg (neg_ne_zero.2 hu), hrL.apply_invFun h1,
      hr _ _ (by rw [abs_neg, abs_abs]; linarith), abs_neg]
    rcases hu.lt_or_gt with hu | hu
    · rw [if_pos hu, if_neg (by linarith), zero_add]
    · have h2 := h.isAnnularBand.periodic 0 (-|u|)
      rw [zero_add] at h2
      rw [if_neg hu.not_gt, if_pos (by linarith), add_halves]
      exact congrArg L.cap.invFun h2
  by_cases h0 : t = 0
  · subst h0
    have hc := h.continuous_vertical
    have h2 : Tendsto (fun u => r (L.vertical B u)) (𝓝[≠] 0) (𝓝 (r (L.vertical B 0))) :=
      (r.toDiffeomorph.continuous.comp hc).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun u => L.vertical B (-u)) (𝓝[≠] 0) (𝓝 (L.vertical B (-0))) :=
      (hc.comp continuous_neg).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique h2 (h3.congr' ?_)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos)]
      with u hu hu1
    exact (h1 u hu (by simpa using (mem_ball_zero_iff.1 hu1).le)).symm
  · exact h1 t h0 ht

/-- Half a turn keeps the line. -/
theorem image_halfTurn_vertical {r₀ : Diffeo L.base L.base}
    (hr : ∀ x s, |s| ≤ 2 → r₀ (B (x, s)) = B (x + 1 / 2, s)) {r : Diffeo F F}
    (hrL : L.Induces L r r₀) :
    r '' (L.vertical B '' Icc (-1) 1) = L.vertical B '' Icc (-1) 1 := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨-u, ⟨by linarith [hu.2], by linarith [hu.1]⟩,
      (h.halfTurn_vertical hr hrL (abs_le.2 hu)).symm⟩
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨_, ⟨-u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, rfl⟩, ?_⟩
    rw [h.halfTurn_vertical hr hrL (by rw [abs_neg]; exact abs_le.2 hu), neg_neg]

end Dual.IsRound

end

namespace IsBelow

variable {K : Cut F} {L : Cut K.base} {B : ℝ × ℝ → L.base} {a a' : L.Dual} (hK : K.IsBelow L B)
  (h : a.IsRound a' B)
include hK

/-- The feet of the second handle are the ends of the vertical line. -/
theorem disc_zero (b : Bool) : K.disc b 0 = L.vertical B (if b then -1 else 1) := by
  rw [(hK b).self_of_nhds]
  cases b
  · rw [if_neg (by simp), vertical_of_pos one_pos]
    simp [foot]
  · rw [if_pos rfl, vertical_of_neg (by norm_num)]
    simp [foot]

include h

/-- **The vertical dual circle** of the second handle runs through the first one. -/
theorem exists_vertical_dual : ∃ n : K.Dual, n.arc = L.vertical B '' Icc (-1) 1 ∧
    K.curve.range ∩ n.curve.range = {K.curve (1 / 4)} := by
  have hT : ∀ s : ℝ, turnPolar (1 / 4, s) = !₂[0, s] := fun s => by
    rw [turnPolar_eq_cos_sin, show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hc : Tendsto (fun s : ℝ => turnPolar (1 / 4, s)) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_turnPolar _).mono_left nhdsWithin_le_nhds
  have hlt : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 := nhdsWithin_le_nhds (gt_mem_nhds one_pos)
  have h₁ : ∀ᶠ r in 𝓝[>] 0, L.vertical B (r - 1) = K.cap.disc₁ (turnPolar (1 / 4, r)) := by
    filter_upwards [hc.eventually (hK true), hlt] with r hr hr1
    refine (vertical_of_neg (by linarith)).trans (Eq.trans ?_ hr.symm)
    rw [hT]
    simp [foot, sub_eq_neg_add]
  have h₂ : ∀ᶠ r in 𝓝[>] 0, L.vertical B (1 - r) = K.cap.disc₂ (turnPolar (1 / 4, r)) := by
    filter_upwards [hc.eventually (hK false), hlt] with r hr hr1
    refine (vertical_of_pos (by linarith)).trans (Eq.trans ?_ hr.symm)
    rw [hT]
    simp [foot, sub_eq_neg_add]
  have hcen : K.cap.centres = {L.vertical B (-1), L.vertical B 1} := by
    have h1 := hK.disc_zero true
    have h2 := hK.disc_zero false
    rw [if_pos rfl] at h1
    rw [if_neg (by simp)] at h2
    rw [← h1, ← h2]
    rfl
  obtain ⟨n, hn⟩ := K.exists_dual_of_arc (α := L.vertical B) (θ := 1 / 4)
    (fun t _ => (h.smooth_vertical t).1.contMDiffWithinAt) (fun t _ => (h.smooth_vertical t).2)
    h.injective_vertical.injOn (fun t ht => by
      rintro (h' | h')
      · by_cases h0 : t = 0
        · exact L.notMem (h' ▸ h.vertical_mem_iff.2 h0)
        · refine h.notMem ⟨_, (h.toFun_vertical h0).2.symm.trans ?_⟩
          rw [h']
          rfl
      · rw [hcen] at h'
        rcases h' with h' | h'
        · exact ht.1.ne' (h.injective_vertical h')
        · exact ht.2.ne (h.injective_vertical h')) h₁ h₂
  have harc : n.arc = L.vertical B '' Icc (-1) 1 := by
    rw [hn, hcen, ← Ioo_union_both (by norm_num : (-1 : ℝ) ≤ 1), image_union, image_pair]
    exact union_comm _ _
  refine ⟨n, harc, n.inter_eq_of_ray ?_⟩
  filter_upwards [h₁, hlt, self_mem_nhdsWithin] with r hr hr1 (hr0 : 0 < r)
  rw [← hr, harc]
  exact mem_image_of_mem _ ⟨by linarith, by linarith⟩

variable {m n : K.Dual} (hmL : Disjoint m.arc L.curve.range)
  (hm : L.cap.toFun '' m.arc = B '' (Icc 0 (1 / 2) ×ˢ {-1}))
  (hn : n.arc = L.vertical B '' Icc (-1) 1)
include hmL hm hn

/-- **The vertical dual circle and the one along the band** form a closed curve that dies in every
body in which the dual circle of the first handle bounds. -/
theorem near_vertical {M : Body K.base} (hM : M.Normal) (ha : M.Bounds a.curve) : m.Near M n := by
  have h1 : K.cap.disc₁ 0 = L.vertical B (-1) := hK.disc_zero true
  have h2 : K.cap.disc₂ 0 = L.vertical B 1 := hK.disc_zero false
  have hoff : ∀ x, B (x, -1) ∉ L.cap.centres := fun x => h.notMem_centres_of_ne (by simp)
  have hline : Continuous fun t : unitInterval => B ((t : ℝ) / 2, -1) :=
    h.isAnnularBand.contMDiff.continuous.comp (by fun_prop :
      Continuous fun t : unitInterval => ((t : ℝ) / 2, (-1 : ℝ)))
  let p : Path (K.cap.disc₁ 0) (K.cap.disc₂ 0) := {
    toFun := fun t => L.cap.invFun (B ((t : ℝ) / 2, -1))
    continuous_toFun := L.cap.contMDiffOn_invFun.continuousOn.comp_continuous hline fun t => hoff _
    source' := (congrArg (fun x => L.cap.invFun (B (x, -1))) (by simp)).trans
      ((vertical_of_neg (by norm_num)).symm.trans h1.symm)
    target' := (congrArg (fun x => L.cap.invFun (B (x, -1))) (by simp)).trans
      ((vertical_of_pos one_pos).symm.trans h2.symm) }
  let q : Path (K.cap.disc₁ 0) (K.cap.disc₂ 0) := {
    toFun := fun t => L.vertical B (2 * t - 1)
    continuous_toFun := h.continuous_vertical.comp (by fun_prop)
    source' := (congrArg (L.vertical B) (by simp)).trans h1.symm
    target' := (congrArg (L.vertical B) (by norm_num)).trans h2.symm }
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) K.base
  have : PathConnectedSpace K.base := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let u : Path K.base.point (K.cap.disc₁ 0) := PathConnectedSpace.somePath _ _
  refine ⟨u, p, q, fun t => ?_, fun t => ?_, h.mem_of_rectangle hM ha p q (fun t => rfl)
    (fun t ht => vertical_of_neg (by linarith)) (fun t ht => ?_) u⟩
  · obtain ⟨y, hy, hyt⟩ : B ((t : ℝ) / 2, -1) ∈ L.cap.toFun '' m.arc := hm ▸
      ⟨((t : ℝ) / 2, -1), ⟨⟨by simp only; linarith [t.2.1], by simp only; linarith [t.2.2]⟩, rfl⟩,
        rfl⟩
    have h4 : p t = y := (congrArg L.cap.invFun hyt).symm.trans
      (L.cap.leftInvOn fun h' => Set.disjoint_left.1 hmL hy h')
    exact h4 ▸ hy
  · rw [hn]
    exact mem_image_of_mem _ ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
  · refine (vertical_of_pos (by linarith)).trans ?_
    rw [neg_sub]

/-- The vertical dual circle and the one along the band are disjoint. -/
theorem disjoint_vertical (hnK : K.curve.range ∩ n.curve.range = {K.curve (1 / 4)}) :
    Disjoint m.curve.range n.curve.range := by
  have hlt : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 / 2 := nhdsWithin_le_nhds (gt_mem_nhds one_half_pos)
  have hmK : K.curve.range ∩ m.curve.range = {K.curve 0} := m.inter_eq_of_ray (by
    filter_upwards [((tendsto_turnPolar 0).mono_left nhdsWithin_le_nhds).eventually (hK true), hlt,
      self_mem_nhdsWithin] with r hr hr1 (hr0 : 0 < r)
    obtain ⟨y, hy, hyr⟩ : B (r, -1) ∈ L.cap.toFun '' m.arc :=
      hm ▸ ⟨(r, -1), ⟨⟨hr0.le, hr1.le⟩, rfl⟩, rfl⟩
    have h1 : K.cap.disc₁ (turnPolar (0, r)) = y := by
      refine (Eq.trans hr ?_).trans (L.cap.leftInvOn fun h' => Set.disjoint_left.1 hmL hy h')
      rw [hyr]
      simp [foot, turnPolar_eq_cos_sin]
    exact h1 ▸ hy)
  refine Set.disjoint_left.2 fun x hxm hxn => ?_
  by_cases hxK : x ∈ K.curve.range
  · have h3 : x ∈ K.curve.range ∩ m.curve.range := ⟨hxK, hxm⟩
    have h4 : x ∈ K.curve.range ∩ n.curve.range := ⟨hxK, hxn⟩
    rw [hmK, mem_singleton_iff] at h3
    rw [hnK, mem_singleton_iff] at h4
    obtain ⟨j, hj⟩ := K.curve.injective_mod _ _ (h3.symm.trans h4)
    have h5 : (4 * j : ℝ) = 1 := by linarith
    norm_cast at h5
    omega
  · have h3 := (m.toFun_mem_arc_iff hxK).2 hxm
    have h4 := (n.toFun_mem_arc_iff hxK).2 hxn
    rw [hn] at h4
    obtain ⟨u, -, hu⟩ := h4
    have hu0 : u ≠ 0 := fun h0 => Set.disjoint_left.1 hmL h3 (hu ▸ h.vertical_mem_iff.2 h0)
    obtain ⟨q, hq, hqB⟩ : L.cap.toFun (K.cap.toFun x) ∈ B '' (Icc 0 (1 / 2) ×ˢ {-1}) :=
      hm ▸ mem_image_of_mem _ h3
    have h6 := (h.isAnnularBand.injective_mod _ _
      (hqB.trans ((congrArg L.cap.toFun hu.symm).trans (h.toFun_vertical hu0).2))).1
    rw [show q.2 = -1 from hq.2, neg_inj] at h6
    refine K.cap.mapsTo_toFun hxK ?_
    rcases hu0.lt_or_gt with hu1 | hu1
    · rw [abs_of_neg hu1] at h6
      obtain rfl : u = -1 := by linarith
      exact .inl (hu.symm.trans (hK.disc_zero true).symm)
    · rw [abs_of_pos hu1] at h6
      subst h6
      exact .inr (hu.symm.trans (hK.disc_zero false).symm)

end IsBelow

end Cut

end FurtherProofs.FloerNaturality

end
