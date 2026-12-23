/-
Extension of a homotopy of vector fields without zeros over a side cut along discs.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FieldHomotopy
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FieldOverDisc
import Mathlib.Topology.ExtendFrom

/-!
# Extension of a homotopy of vector fields over a side cut along discs

A homotopy of vector fields without zeros is given off an open set `U` and off finitely many discs
on which `U` abuts from both sides. If near the boundary of `U` and at the ends it never has the
direction of a given field `V` on `U`, which points away from the discs on both sides, then it
extends over the discs and over `U`.

## Main definitions

* `FurtherProofs.KuperbergFramed.IsOffRays`: a vector is off the rays of a field near a point.

## Main results

* `FurtherProofs.KuperbergFramed.exists_field_change_disc`: the change over one disc.
* `FurtherProofs.KuperbergFramed.exists_field_homotopy_discs`: the extension.
-/

open Set Metric Filter
open scoped Topology unitInterval

namespace FurtherProofs.KuperbergFramed

variable {M E : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The vector `u` and all vectors near it are no non-negative multiples of the values of `V` at the
points over `U` near `q`. -/
def IsOffRays (U : Set M) (V : I × M → E) (q : I × M) (u : E) : Prop :=
  u ≠ 0 ∧ ∀ᶠ w in 𝓝 u ×ˢ 𝓝 q, w.2.2 ∈ U → ∀ c : ℝ, 0 ≤ c → w.1 ≠ c • V w.2

variable {U : Set M} {V b : I × M → E}

/-- This is an open condition on the point. -/
theorem IsOffRays.eventually {q : I × M} (hb : Continuous b) (h : IsOffRays U V q (b q)) :
    ∀ᶠ q in 𝓝 q, IsOffRays U V q (b q) := by
  have h1 := eventually_eventually_nhds.2 (h.2.filter_mono (nhds_prod_eq (x := b q) (y := q)).le)
  have h2 : Tendsto (fun q => (b q, q)) (𝓝 q) (𝓝 (b q, q)) :=
    (hb.prodMk continuous_id).tendsto q
  filter_upwards [hb.continuousAt.eventually_ne h.1, h2.eventually h1] with q hq hq'
  exact ⟨hq, by rwa [nhds_prod_eq] at hq'⟩

/-- A homotopy with this value is near the point no non-negative multiple of the field. -/
theorem IsOffRays.eventually_ne {q : I × M} {u : E} (h : IsOffRays U V q u) {b : I × M → E}
    (hb : ContinuousAt b q) (hu : b q = u) :
    ∀ᶠ q in 𝓝 q, q.2 ∈ U → ∀ c : ℝ, 0 ≤ c → b q ≠ c • V q := by
  subst hu
  exact (hb.tendsto.prodMk tendsto_id).eventually h.2

/-- The vector is no non-negative multiple of a limit of the field. -/
theorem IsOffRays.ne_smul {q : I × M} {u v : E} (h : IsOffRays U V q u) {W : Set (I × M)}
    (hW : ∀ q ∈ W, q.2 ∈ U) [(𝓝[W] q).NeBot] (hv : Tendsto V (𝓝[W] q) (𝓝 v)) {c : ℝ}
    (hc : 0 ≤ c) : u ≠ c • v := by
  rintro rfl
  have h1 : Tendsto (fun q => (c • V q, q)) (𝓝[W] q) (𝓝 (c • v) ×ˢ 𝓝 q) :=
    (hv.const_smul c).prodMk (tendsto_id.mono_left nhdsWithin_le_nhds)
  obtain ⟨w, hw, hw'⟩ := ((h1.eventually h.2).and self_mem_nhdsWithin).exists
  exact hw (hW w hw') c hc rfl

/-- **The change over one disc.** A homotopy is changed near the disc, such that it is off the rays
of the field `V` there. -/
theorem exists_field_change_disc [T2Space M] [FiniteDimensional ℝ E]
    {e : OpenPartialHomeomorph (ℂ × ℝ) M} (he : closedBall 0 1 ×ˢ {0} ⊆ e.source)
    (hUd : Disjoint U (e '' (closedBall 0 1 ×ˢ {0})))
    (hUn : ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ z, ‖z‖ < 1 → e (z, s) ∈ U) {L : I × ℂ → E ≃L[ℝ] ℂ × ℝ}
    (hL : ContinuousOn (fun q => (L q : E →L[ℝ] ℂ × ℝ)) (univ ×ˢ closedBall 0 1))
    (hb : Continuous b)
    (hR : ∀ t z, ‖z‖ = 1 → IsOffRays U V (t, e (z, 0)) (b (t, e (z, 0))))
    (hD : ∀ t z, ‖z‖ < 1 → ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∃ v,
      Tendsto V (𝓝[{q | q.2 ∈ U ∧ 0 < ε * (e.symm q.2).2}] (t, e (z, 0))) (𝓝 v) ∧
      0 < ε * (L (t, z) v).2 ∧ (t = 0 ∨ t = 1 → ∀ c : ℝ, 0 ≤ c → b (t, e (z, 0)) ≠ c • v)) :
    ∃ (K : Set M) (δ : I × M → E), IsClosed K ∧ K ⊆ U ∪ e '' (closedBall 0 1 ×ˢ {0}) ∧
      Continuous δ ∧ (∀ t, ∀ p ∉ K, δ (t, p) = 0) ∧ (∀ t, t = 0 ∨ t = 1 → ∀ p, δ (t, p) = 0) ∧
      ∀ t, ∀ p ∈ e '' (closedBall 0 1 ×ˢ {0}), b (t, p) + δ (t, p) ≠ 0 ∧
        ∀ᶠ q in 𝓝 (t, p), q.2 ∈ U → ∀ c : ℝ, 0 ≤ c → b q + δ q ≠ c • V q := by
  have hsrc (z : ℂ) (hz : ‖z‖ ≤ 1) : (z, (0 : ℝ)) ∈ e.source :=
    he ⟨mem_closedBall_zero_iff.2 hz, rfl⟩
  have hdisc (z : ℂ) (hz : ‖z‖ ≤ 1) : e (z, 0) ∈ e '' (closedBall 0 1 ×ˢ {0}) :=
    mem_image_of_mem e ⟨mem_closedBall_zero_iff.2 hz, rfl⟩
  -- the limits of `V` on both sides
  let W : ℝ → Set (I × M) := fun ε => {q | q.2 ∈ U ∧ 0 < ε * (e.symm q.2).2}
  have hcl (t : I) (z : ℂ) (hz : ‖z‖ < 1) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
      (t, e (z, 0)) ∈ closure (W ε) := by
    have h1 : Tendsto (fun s : ℝ => ε * s) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h2 : Continuous fun s : ℝ => ε * s := by fun_prop
        simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        rcases hε with rfl | rfl <;> simp [(mem_Ioi.1 hs).ne']
    have h2 : Tendsto (fun s : ℝ => (z, ε * s)) (𝓝[>] 0) (𝓝 (z, 0)) := by
      exact tendsto_const_nhds.prodMk_nhds (h1.mono_right nhdsWithin_le_nhds)
    refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ)) (f := fun s => (t, e (z, ε * s)))
      (tendsto_const_nhds.prodMk_nhds ((e.continuousAt (hsrc z hz.le)).tendsto.comp h2)) ?_
    filter_upwards [h1.eventually hUn, h2.eventually (e.open_source.mem_nhds (hsrc z hz.le)),
      self_mem_nhdsWithin] with s h3 h4 hs
    refine ⟨h3 z hz, ?_⟩
    rw [e.left_inv h4]
    rcases hε with rfl | rfl <;> simpa using hs
  let f : ℝ → I × ℂ → E := fun ε q => extendFrom (W ε) V (q.1, e (q.2, 0))
  have hft (t : I) (z : ℂ) (hz : ‖z‖ < 1) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
      Tendsto V (𝓝[W ε] (t, e (z, 0))) (𝓝 (f ε (t, z))) ∧ 0 < ε * (L (t, z) (f ε (t, z))).2 ∧
        (t = 0 ∨ t = 1 → ∀ c : ℝ, 0 ≤ c → b (t, e (z, 0)) ≠ c • f ε (t, z)) := by
    obtain ⟨v, hv, h1⟩ := hD t z hz ε hε
    have h2 : f ε (t, z) = v := extendFrom_eq (hcl t z hz ε hε) hv
    rw [h2]
    exact ⟨hv, h1⟩
  have hec : ContinuousOn (fun q : I × ℂ => (q.1, e (q.2, 0))) (univ ×ˢ closedBall 0 1) :=
    continuousOn_fst.prodMk (e.continuousOn.comp (by fun_prop) fun q hq =>
      hsrc _ (mem_closedBall_zero_iff.1 hq.2))
  have hf (ε : ℝ) (hε : ε = 1 ∨ ε = -1) : ContinuousOn (f ε) (univ ×ˢ ball 0 1) := by
    refine (continuousOn_extendFrom (B := {q | ∃ z, ‖z‖ < 1 ∧ q.2 = e (z, 0)}) ?_ ?_).comp
      (hec.mono (prod_mono_right ball_subset_closedBall)) fun q hq =>
        ⟨q.2, mem_ball_zero_iff.1 hq.2, rfl⟩
    · rintro ⟨t, _⟩ ⟨z, hz, rfl⟩
      exact hcl t z hz ε hε
    · rintro ⟨t, _⟩ ⟨z, hz, rfl⟩
      exact ⟨_, (hft t z hz ε hε).1⟩
  -- near the rim nothing has to be changed
  obtain ⟨r, hr0, hr1, hr⟩ : ∃ r, 0 < r ∧ r < 1 ∧ ∀ t z, r ≤ ‖z‖ → ‖z‖ ≤ 1 →
      IsOffRays U V (t, e (z, 0)) (b (t, e (z, 0))) := by
    have h1 : ∀ᶠ r : ℝ in 𝓝 1, ∀ q ∈ (univ : Set I) ×ˢ sphere (0 : ℂ) 1,
        IsOffRays U V (q.1, e (r • q.2, 0)) (b (q.1, e (r • q.2, 0))) := by
      refine (isCompact_univ.prod (isCompact_sphere 0 1)).eventually_forall_of_forall_eventually
        fun q hq => ?_
      have hq1 : ‖q.2‖ = 1 := mem_sphere_zero_iff_norm.1 hq.2
      have h2 : ContinuousAt (fun x : ℝ × I × ℂ => (x.2.1, e (x.1 • x.2.2, 0))) (1, q) := by
        refine continuousAt_fst.comp continuousAt_snd |>.prodMk ?_
        refine ContinuousAt.comp_of_eq (g := e) (y := (q.2, 0)) (e.continuousAt (hsrc _ hq1.le))
          (by fun_prop) (by simp)
      have h3 := (hR q.1 q.2 hq1).eventually hb
      have h4 : (fun x : ℝ × I × ℂ => (x.2.1, e (x.1 • x.2.2, 0))) (1, q) = (q.1, e (q.2, 0)) := by
        simp
      exact h2.eventually (h4 ▸ h3)
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨max (1 / 2) (1 - ε / 2), by positivity, by simp [hε]; norm_num, fun t z h3 h4 => ?_⟩
    have h5 : 1 / 2 ≤ ‖z‖ ∧ 1 - ε / 2 ≤ ‖z‖ := max_le_iff.1 h3
    have h6 : ‖z‖ ≠ 0 := by linarith [h5.1]
    have h7 := h2 (y := ‖z‖) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [h5.2])
      (t, ‖z‖⁻¹ • z) ⟨mem_univ _, by simp [h6]⟩
    simpa only [smul_smul, mul_inv_cancel₀ h6, one_smul] using h7
  have hsign : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := .inl rfl
  have hsign' : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := .inr rfl
  let π : ℝ × ℂ → I × ℂ := fun q => (projIcc 0 1 zero_le_one q.1, q.2)
  have hπ : Continuous π := (continuous_projIcc.comp continuous_fst).prodMk continuous_snd
  have hball : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hπr : MapsTo π (Icc 0 1 ×ˢ closedBall 0 r) (univ ×ˢ ball 0 1) := fun q hq =>
    ⟨mem_univ _, hball hq.2⟩
  have hπr' : MapsTo π (Icc 0 1 ×ˢ closedBall 0 r) (univ ×ˢ closedBall 0 1) := fun q hq =>
    ⟨mem_univ _, ball_subset_closedBall (hball hq.2)⟩
  have hLf (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
      ContinuousOn (fun q => L (π q) (f ε (π q))) (Icc 0 1 ×ˢ closedBall 0 r) :=
    (hL.comp hπ.continuousOn hπr').clm_apply ((hf ε hε).comp hπ.continuousOn hπr)
  have hLb : ContinuousOn (fun q => L (π q) (b ((π q).1, e ((π q).2, 0))))
      (Icc 0 1 ×ˢ closedBall 0 r) :=
    (hL.comp hπ.continuousOn hπr').clm_apply
      (hb.comp_continuousOn (hec.comp hπ.continuousOn hπr'))
  obtain ⟨β, hβ, hβZ, hβV⟩ := exists_extension_between hr0 (hLf 1 hsign) (hLf (-1) hsign')
    (fun q hq => by simpa using (hft (π q).1 (π q).2 (mem_ball_zero_iff.1 (hπr hq).2) 1 hsign).2.1)
    (fun q hq => by
      simpa using (hft (π q).1 (π q).2 (mem_ball_zero_iff.1 (hπr hq).2) (-1) hsign').2.1) rfl
    (hLb.mono fun q hq => hq.1) fun q hq c hc => by
      have h1 : ‖(π q).2‖ < 1 := mem_ball_zero_iff.1 (hπr hq.1).2
      have key (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
          L (π q) (b ((π q).1, e ((π q).2, 0))) ≠ c • L (π q) (f ε (π q)) := by
        rw [← map_smul, (L (π q)).injective.ne_iff]
        rcases hq.2 with h2 | h2 | h2
        · exact (hft (π q).1 (π q).2 h1 ε hε).2.2 (.inl (by simp [π, h2])) c hc
        · exact (hft (π q).1 (π q).2 h1 ε hε).2.2 (.inr (by simp [π, h2])) c hc
        · have := mem_closure_iff_nhdsWithin_neBot.1 (hcl (π q).1 (π q).2 h1 ε hε)
          exact (hr (π q).1 (π q).2 h2.ge h1.le).ne_smul (fun q hq => hq.1)
            (hft (π q).1 (π q).2 h1 ε hε).1 hc
      exact ⟨key 1 hsign, key (-1) hsign'⟩
  -- the change over the disc
  have := FiniteDimensional.complete ℝ E
  let m : I × ℂ → E := fun q => (L q).symm (β (q.1, q.2)) - b (q.1, e (q.2, 0))
  have hr' : (univ : Set I) ×ˢ closedBall (0 : ℂ) r ⊆ univ ×ˢ closedBall 0 1 :=
    prod_mono_right (closedBall_subset_closedBall hr1.le)
  have hm : ContinuousOn m (univ ×ˢ closedBall 0 r) := by
    have h1 : ContinuousOn (fun q => ((L q).symm : ℂ × ℝ →L[ℝ] E)) (univ ×ˢ closedBall 0 r) := by
      have h2 : ContinuousOn (fun q => ContinuousLinearMap.inverse (L q : E →L[ℝ] ℂ × ℝ))
          (univ ×ˢ closedBall 0 r) := fun q hq =>
        (contDiffAt_map_inverse (n := 0) (L q)).continuousAt.comp_continuousWithinAt
          (f := fun q => (L q : E →L[ℝ] ℂ × ℝ)) (hL.mono hr' q hq)
      simpa only [ContinuousLinearMap.inverse_equiv] using h2
    exact (h1.clm_apply (hβ.comp (by fun_prop) fun q hq => ⟨q.1.2, hq.2⟩)).sub
      (hb.comp_continuousOn (hec.mono hr'))
  have hmZ (t : I) (z : ℂ) (hz : ‖z‖ ≤ r) (h : t = 0 ∨ t = 1 ∨ ‖z‖ = r) : m (t, z) = 0 := by
    have h1 : π (t, z) = (t, z) := by simp [π]
    have h2 := hβZ (t, z) ⟨⟨t.2, mem_closedBall_zero_iff.2 hz⟩, by
      rcases h with rfl | rfl | h
      exacts [.inl rfl, .inr (.inl rfl), .inr (.inr h)]⟩
    simp only [h1] at h2
    simp only [m]
    rw [h2, ContinuousLinearEquiv.symm_apply_apply, sub_self]
  let ρ : ℂ → ℂ := fun z => (max 1 (‖z‖ / r))⁻¹ • z
  have hρ : Continuous ρ := ((continuous_const.max (continuous_norm.div_const r)).inv₀ fun w =>
    (lt_max_of_lt_left one_pos).ne').smul continuous_id
  have hρr (z : ℂ) : ρ z ∈ closedBall 0 r := by
    have h1 : 0 < max 1 (‖z‖ / r) := lt_max_of_lt_left one_pos
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h1.le,
      inv_mul_le_iff₀ h1]
    exact (div_le_iff₀ hr0).1 (le_max_right 1 (‖z‖ / r))
  have hρ1 (z : ℂ) (hz : ‖z‖ ≤ r) : ρ z = z := by
    simp [ρ, max_eq_left ((div_le_one hr0).2 hz)]
  have hρ2 (z : ℂ) (hz : r ≤ ‖z‖) : ‖ρ z‖ = r := by
    have h1 : ‖z‖ ≠ 0 := (hr0.trans_le hz).ne'
    simp only [ρ]
    rw [max_eq_right ((one_le_div hr0).2 hz), norm_smul, norm_inv, norm_div, norm_norm,
      Real.norm_of_nonneg hr0.le, inv_div, div_mul_cancel₀ _ h1]
  have hmρ : Continuous fun q : I × ℂ => m (q.1, ρ q.2) :=
    hm.comp_continuous (by fun_prop) fun q => ⟨mem_univ _, hρr q.2⟩
  -- a box around the disc
  obtain ⟨s, hs, hbox, hboxU⟩ : ∃ s > 0, closedBall (0 : ℂ) r ×ˢ closedBall (0 : ℝ) s ⊆ e.source ∧
      ∀ z ∈ closedBall (0 : ℂ) r, ∀ x ∈ closedBall (0 : ℝ) s, x ≠ 0 → e (z, x) ∈ U := by
    have h1 : ∀ᶠ x : ℝ in 𝓝 0, ∀ z ∈ closedBall (0 : ℂ) r, (z, x) ∈ e.source :=
      (isCompact_closedBall 0 r).eventually_forall_of_forall_eventually fun z hz =>
        (continuous_snd.prodMk continuous_fst).continuousAt.eventually_mem (x := ((0 : ℝ), z))
          (e.open_source.mem_nhds (hsrc z (mem_ball_zero_iff.1 (hball hz)).le))
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 (h1.and (eventually_nhdsWithin_iff.1 hUn))
    refine ⟨ε / 2, half_pos hε, fun q hq => ?_, fun z hz x hx hx0 => ?_⟩
    · exact (h2 ((mem_closedBall.1 hq.2).trans_lt (half_lt_self hε))).1 q.1 hq.1
    · exact (h2 ((mem_closedBall.1 hx).trans_lt (half_lt_self hε))).2 hx0 z
        (mem_ball_zero_iff.1 (hball hz))
  have hK : IsCompact (e '' (closedBall (0 : ℂ) r ×ˢ closedBall (0 : ℝ) s)) :=
    ((isCompact_closedBall 0 r).prod (isCompact_closedBall 0 s)).image_of_continuousOn
      (e.continuousOn.mono hbox)
  classical
  let δ : I × M → E := fun q => if q.2 ∈ e.target then
    max 0 (1 - |(e.symm q.2).2| / s) • m (q.1, ρ (e.symm q.2).1) else 0
  have hδ0 (t : I) (p : M) (hp : p ∉ e '' (closedBall (0 : ℂ) r ×ˢ closedBall (0 : ℝ) s)) :
      δ (t, p) = 0 := by
    by_cases hpe : p ∈ e.target
    · simp only [δ, if_pos hpe]
      by_cases h1 : r ≤ ‖(e.symm p).1‖
      · rw [hmZ _ _ (mem_closedBall_zero_iff.1 (hρr _)) (.inr (.inr (hρ2 _ h1))), smul_zero]
      · rw [max_eq_left, zero_smul]
        by_contra! h2
        refine hp ⟨e.symm p, ⟨mem_closedBall_zero_iff.2 (not_le.1 h1).le,
          mem_closedBall_zero_iff.2 ?_⟩, e.right_inv hpe⟩
        rw [sub_pos, div_lt_one hs] at h2
        exact h2.le
    · simp only [δ, if_neg hpe]
  have hsymm (q : I × M) (hq : q.2 ∈ e.target) : ContinuousAt (fun q : I × M => e.symm q.2) q :=
    (e.continuousAt_symm hq).comp continuousAt_snd
  have hδ : Continuous δ := continuous_iff_continuousAt.2 fun q => by
    by_cases hq : q.2 ∈ e.target
    · have h1 := hsymm q hq
      have h2 : ContinuousAt (fun q : I × M => m (q.1, ρ (e.symm q.2).1)) q :=
        hmρ.continuousAt.comp (f := fun q : I × M => (q.1, (e.symm q.2).1))
          (continuousAt_fst.prodMk h1.fst)
      have h3 : ContinuousAt (fun q : I × M => max 0 (1 - |(e.symm q.2).2| / s)) q :=
        continuousAt_const.max (continuousAt_const.sub
          (h1.snd.abs.div_const s))
      refine (h3.smul h2).congr ?_
      filter_upwards [continuousAt_snd.eventually (e.open_target.mem_nhds hq)] with w hw using
        (if_pos hw).symm
    · refine (continuousAt_const (y := (0 : E))).congr ?_
      have h1 : q.2 ∉ e '' (closedBall (0 : ℂ) r ×ˢ closedBall (0 : ℝ) s) := fun h =>
        hq (by obtain ⟨x, hx, h⟩ := h; exact h ▸ e.map_source (hbox hx))
      filter_upwards [continuousAt_snd.eventually (hK.isClosed.isOpen_compl.mem_nhds h1)] with w hw
      exact (hδ0 w.1 w.2 hw).symm
  refine ⟨_, δ, hK.isClosed, ?_, hδ, hδ0, ?_, ?_⟩
  · rintro _ ⟨⟨z, x⟩, hx, rfl⟩
    by_cases h : x = 0
    · subst h
      exact .inr (hdisc z (mem_ball_zero_iff.1 (hball hx.1)).le)
    · exact .inl (hboxU z hx.1 x hx.2 h)
  · intro t ht p
    by_cases hpe : p ∈ e.target
    · simp only [δ, if_pos hpe]
      rw [hmZ _ _ (mem_closedBall_zero_iff.1 (hρr _)) (by tauto), smul_zero]
    · simp only [δ, if_neg hpe]
  · rintro t _ ⟨⟨z, x⟩, ⟨hz, hx⟩, rfl⟩
    obtain rfl : x = 0 := hx
    have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
    have hbδ : Continuous fun q => b q + δ q := hb.add hδ
    have hpe := e.map_source (hsrc z hz1)
    have h0 : δ (t, e (z, 0)) = m (t, ρ z) := by
      simp only [δ, if_pos hpe]
      rw [e.left_inv (hsrc z hz1)]
      simp
    rcases le_or_gt r ‖z‖ with h | h
    · have h1 := hr t z h hz1
      have h2 : b (t, e (z, 0)) + δ (t, e (z, 0)) = b (t, e (z, 0)) := by
        rw [h0, hmZ _ _ (mem_closedBall_zero_iff.1 (hρr _)) (.inr (.inr (hρ2 _ h))), add_zero]
      exact ⟨by rw [h2]; exact h1.1, h1.eventually_ne hbδ.continuousAt h2⟩
    · have h2 : b (t, e (z, 0)) + δ (t, e (z, 0)) = (L (t, z)).symm (β (t, z)) := by
        rw [h0, hρ1 z h.le]
        simp only [m]
        abel
      have h3 (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (c : ℝ) (hc : 0 ≤ c) :
          b (t, e (z, 0)) + δ (t, e (z, 0)) ≠ c • f ε (t, z) := fun h4 => by
        have h5 := hβV (t, z) ⟨t.2, mem_closedBall_zero_iff.2 h.le⟩ c hc
        have h6 : π (t, z) = (t, z) := by simp [π]
        rw [h2, ContinuousLinearEquiv.symm_apply_eq, map_smul] at h4
        rw [h6] at h5
        rcases hε with rfl | rfl
        exacts [h5.1 h4, h5.2 h4]
      refine ⟨fun h4 => h3 1 hsign 0 le_rfl (by rw [h4, zero_smul]), ?_⟩
      have h4 (ε : ℝ) (hε : ε = 1 ∨ ε = -1) : ∀ᶠ q in 𝓝 (t, e (z, 0)), q ∈ W ε →
          ∀ c : ℝ, 0 ≤ c → b q + δ q ≠ c • V q := by
        have h5 := (hft t z (h.trans hr1) ε hε)
        have h6 : f ε (t, z) ≠ 0 := fun h6 => by simpa [h6] using h5.2.1
        have h7 := (h5.1.norm.smul (hbδ.tendsto _ |>.mono_left nhdsWithin_le_nhds)).sub
          ((hbδ.norm.tendsto _ |>.mono_left nhdsWithin_le_nhds).smul h5.1)
        have h8 := eventually_nhdsWithin_iff.1 ((h7.eventually_ne
          ((forall_ne_smul_iff h6).1 (h3 ε hε))).and (h5.1.eventually_ne h6))
        filter_upwards [h8] with q hq hqW
        exact (forall_ne_smul_iff (hq hqW).2).2 (hq hqW).1
      have h5 : ∀ᶠ q : I × M in 𝓝 (t, e (z, 0)), q.2 ∈ e.target ∧ ‖(e.symm q.2).1‖ < 1 := by
        have h6 := hsymm (t, e (z, 0)) hpe
        refine (continuousAt_snd.eventually (e.open_target.mem_nhds hpe)).and
          (h6.fst.norm.eventually_lt continuousAt_const ?_)
        rw [e.left_inv (hsrc z hz1)]
        exact h.trans hr1
      filter_upwards [h4 1 hsign, h4 (-1) hsign', h5] with q h6 h7 h8 hqU
      rcases lt_trichotomy (e.symm q.2).2 0 with h9 | h9 | h9
      · exact h7 ⟨hqU, by linarith⟩
      · refine (disjoint_left.1 hUd hqU ?_).elim
        have h10 := hdisc _ h8.2.le
        rwa [show ((e.symm q.2).1, (0 : ℝ)) = e.symm q.2 from Prod.ext rfl h9.symm,
          e.right_inv h8.1] at h10
      · exact h6 ⟨hqU, by linarith⟩

/-- **Extension of a homotopy of vector fields without zeros over a side cut along
discs.** Off the discs the homotopy is given near the complement of `U`; over the discs it is
found. -/
theorem exists_field_homotopy_discs [CompactSpace M] [T2Space M] [FiniteDimensional ℝ E] {g : ℕ}
    {e : Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} (he : ∀ j, closedBall 0 1 ×ˢ {0} ⊆ (e j).source)
    (hd : Pairwise fun i j =>
      Disjoint (e i '' (closedBall 0 1 ×ˢ {0})) (e j '' (closedBall 0 1 ×ˢ {0})))
    (hU : IsOpen U) (hUd : ∀ j, Disjoint U (e j '' (closedBall 0 1 ×ˢ {0})))
    (hUn : ∀ j, ∀ᶠ s : ℝ in 𝓝[≠] 0, ∀ z, ‖z‖ < 1 → e j (z, s) ∈ U)
    {L : Fin g → I × ℂ → E ≃L[ℝ] ℂ × ℝ}
    (hL : ∀ j, ContinuousOn (fun q => (L j q : E →L[ℝ] ℂ × ℝ)) (univ ×ˢ closedBall 0 1))
    (hb : Continuous b) (hV : ContinuousOn V (univ ×ˢ U))
    (hV0 : ∀ t, ∀ p ∈ U, V (t, p) ≠ 0)
    (h01 : ∀ t, t = 0 ∨ t = 1 → ∀ p ∈ U, ∀ c : ℝ, 0 ≤ c → b (t, p) ≠ c • V (t, p))
    -- the points outside
    (hC : ∀ t, ∀ p ∉ U, (∀ j, p ∉ e j '' (closedBall 0 1 ×ˢ {0})) → b (t, p) ≠ 0 ∧
      ∀ᶠ q in 𝓝 (t, p), q.2 ∈ U → ∀ c : ℝ, 0 ≤ c → b q ≠ c • V q)
    -- the rims of the discs
    (hR : ∀ t j z, ‖z‖ = 1 → b (t, e j (z, 0)) ≠ 0 ∧
      ∀ᶠ q in 𝓝 (b (t, e j (z, 0))) ×ˢ 𝓝 (t, e j (z, 0)), q.2.2 ∈ U →
        ∀ c : ℝ, 0 ≤ c → q.1 ≠ c • V q.2)
    -- the inner points of the discs
    (hD : ∀ t j z, ‖z‖ < 1 → ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∃ v,
      Tendsto V (𝓝[{q | q.2 ∈ U ∧ 0 < ε * ((e j).symm q.2).2}] (t, e j (z, 0))) (𝓝 v) ∧
      0 < ε * (L j (t, z) v).2 ∧ (t = 0 ∨ t = 1 → ∀ c : ℝ, 0 ≤ c → b (t, e j (z, 0)) ≠ c • v)) :
    ∃ b' : I × M → E, Continuous b' ∧ (∀ q, b' q ≠ 0) ∧
      ∀ t, t = 0 ∨ t = 1 → ∀ p, b' (t, p) = b (t, p) := by
  choose K δ hK hKU hδ hδ0 hδ1 hδD using fun j =>
    exists_field_change_disc (he j) (hUd j) (hUn j) (hL j) hb (hR · j) (hD · j)
  have h1 (t : I) (ht : t = 0 ∨ t = 1) (p : M) : b (t, p) + ∑ j, δ j (t, p) = b (t, p) := by
    rw [Finset.sum_eq_zero fun j _ => hδ1 j t ht p, add_zero]
  have hnear (t : I) (p : M) : ∀ᶠ q in 𝓝 (t, p), ∀ j, p ∉ K j → δ j q = 0 :=
    eventually_all.2 fun j => by
      by_cases hp : p ∈ K j
      · exact .of_forall fun q h => (h hp).elim
      · filter_upwards [continuousAt_snd.eventually ((hK j).isOpen_compl.mem_nhds hp)] with q hq _
          using hδ0 j q.1 q.2 hq
  obtain ⟨b', hb', hb0, h2, h3, -⟩ := exists_field_homotopy hU (b := fun q => b q + ∑ j, δ j q)
    (hb.add (continuous_finsetSum _ fun j _ => hδ j)) hV hV0
    (fun p hp c hc => by rw [h1 0 (.inl rfl)]; exact h01 0 (.inl rfl) p hp c hc)
    (fun p hp c hc => by rw [h1 1 (.inr rfl)]; exact h01 1 (.inr rfl) p hp c hc) fun t p hp => by
      by_cases hpd : ∃ j, p ∈ e j '' (closedBall 0 1 ×ˢ {0})
      · obtain ⟨j, hj⟩ := hpd
        have h2 : ∀ᶠ q in 𝓝 (t, p), ∑ i, δ i q = δ j q := by
          filter_upwards [hnear t p] with q hq
          refine Finset.sum_eq_single j (fun i _ hi => hq i fun h => ?_) (by simp)
          exact (hKU i h).elim hp fun h => disjoint_left.1 (hd hi) h hj
        refine ⟨by rw [h2.self_of_nhds]; exact (hδD j t p hj).1, ?_⟩
        filter_upwards [h2, (hδD j t p hj).2] with q h3 h4
        rwa [h3]
      · push Not at hpd
        have h2 : ∀ᶠ q in 𝓝 (t, p), ∑ i, δ i q = 0 := by
          filter_upwards [hnear t p] with q hq
          exact Finset.sum_eq_zero fun i _ => hq i fun h => (hKU i h).elim hp (hpd i)
        refine ⟨by rw [h2.self_of_nhds, add_zero]; exact (hC t p hp hpd).1, ?_⟩
        filter_upwards [h2, (hC t p hp hpd).2] with q h3 h4
        rwa [h3, add_zero]
  refine ⟨b', hb', hb0, ?_⟩
  rintro t (rfl | rfl) p
  exacts [(h2 p).trans (h1 0 (.inl rfl) p), (h3 p).trans (h1 1 (.inr rfl) p)]

end FurtherProofs.KuperbergFramed
