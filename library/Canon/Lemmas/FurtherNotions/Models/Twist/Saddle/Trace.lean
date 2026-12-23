/-
The diagram of a level move.
-/
import Canon.Lemmas.Lasagna.Decomposition.LinkEuler
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Lemmas.Lasagna.Twist.Shells.Collar
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Steps
import Canon.Lemmas.FurtherNotions.Models.Twist.Saddle.LevelPatch

/-!
# The trace of a level move

Run over the radius, at rest in two collars, a level move gives a diagram with one centred ball
from the first link to the last one.  Its surface is the trace of the levels: off the chart and
where the levels stand still it is a cone, and elsewhere it has the coordinates of the levels.

## Main definitions and results

* `Lasagna.Saddle.profile`, `Lasagna.Saddle.traceFn`: the time and the level over a radius.
* `Lasagna.Saddle.IsTimeProfile`: the times a move may be run along.
* `Lasagna.Saddle.exists_timedDiagram`, `Lasagna.Saddle.exists_traceDiagram`: the diagrams.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Function Module Metric
open Lasagna.LevelSheet (Slice lift proj height)

noncomputable section

namespace Lasagna.Saddle

open SphereLink (IsLevelMove)

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere. -/
private abbrev S3 : Type := sphere (0 : E4) 1

/-- The tangent bundle of four-space. -/
private abbrev TE4 : Type := TangentBundle (𝓡 4) E4

/-- The time of the level over the radius `ρ`: `0` up to `(3r + 1)/4` and `1` from `(r + 3)/4`
on. -/
def profile (r : ℝ) : ℝ → ℝ := TwistModel.rise ((3 * r + 1) / 4) ((1 - r) / 2)

/-- The level over a radius. -/
def traceFn (r : ℝ) (G : ℝ × ℂ → ℝ) (s : Slice) : ℝ := G (profile r s.2, s.1)

variable {r : ℝ} {G : ℝ × ℂ → ℝ} {q : Slice → S3} {V : Set Slice} {K K' : SphereLink}

theorem profile_mem_Icc (ρ : ℝ) : profile r ρ ∈ Icc (0 : ℝ) 1 := TwistModel.rise_mem_Icc

theorem profile_eq_zero (hr1 : r < 1) {ρ : ℝ} (h : ρ ≤ (3 * r + 1) / 4) : profile r ρ = 0 :=
  TwistModel.rise_eq_zero (by linarith) h

theorem profile_eq_one (hr1 : r < 1) {ρ : ℝ} (h : (r + 3) / 4 ≤ ρ) : profile r ρ = 1 :=
  TwistModel.rise_eq_one (by linarith) (by linarith)

/-- A time over the radius: at rest at `0` near `r` and at `e` near `1`, it stands still only at
the ends of a move. -/
structure IsTimeProfile (r e : ℝ) (π : ℝ → ℝ) : Prop where
  /-- The time is smooth. -/
  contDiff : ContDiff ℝ ∞ π
  /-- It stays in the unit interval. -/
  mem_Icc : ∀ t, π t ∈ Icc (0 : ℝ) 1
  /-- It stands still only at the ends. -/
  flat : ∀ t, deriv π t = 0 → π t = 0 ∨ π t = 1
  /-- It rests in two collars. -/
  rest : ∃ a b, r < a ∧ b < 1 ∧ (∀ t ≤ a, π t = 0) ∧ ∀ t, b ≤ t → π t = e

theorem isTimeProfile_profile (hr1 : r < 1) : IsTimeProfile r 1 (profile r) where
  contDiff := TwistModel.contDiff_rise
  mem_Icc := profile_mem_Icc
  flat t hd := by
    by_contra hne
    push Not at hne
    have h1 : (3 * r + 1) / 4 < t := lt_of_not_ge fun h => hne.1 (profile_eq_zero hr1 h)
    have h2 : t < (r + 3) / 4 := lt_of_not_ge fun h => hne.2 (profile_eq_one hr1 h)
    exact (TwistModel.deriv_rise_pos (a := (3 * r + 1) / 4) (w := (1 - r) / 2) (by linarith) h1
      (by linarith)).ne' hd
  rest := ⟨(3 * r + 1) / 4, (r + 3) / 4, by linarith, by linarith,
    fun _ h => profile_eq_zero hr1 h, fun _ h => profile_eq_one hr1 h⟩

variable {π : ℝ → ℝ} {e : ℝ} {K'' : SphereLink}

theorem IsTimeProfile.contDiff_timed (hπ : IsTimeProfile r e π) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ fun s : Slice => G (π s.2, s.1) :=
  hG.comp ((hπ.contDiff.comp contDiff_snd).prodMk contDiff_fst)

/-- The differential of the level over a radius. -/
theorem IsTimeProfile.fderiv_timed (hπ : IsTimeProfile r e π) (hG : ContDiff ℝ ∞ G)
    (s v : Slice) : fderiv ℝ (fun s : Slice => G (π s.2, s.1)) s v =
      fderiv ℝ G (π s.2, s.1) (deriv π s.2 * v.2, v.1) := by
  have hp : HasDerivAt π (deriv π s.2) s.2 :=
    (hπ.contDiff.differentiable (by simp) s.2).hasDerivAt
  have h1 : HasFDerivAt (fun x : Slice => (π x.2, x.1))
      ((deriv π s.2 • ContinuousLinearMap.snd ℝ ℂ ℝ).prod
        (ContinuousLinearMap.fst ℝ ℂ ℝ)) s :=
    (hp.comp_hasFDerivAt s hasFDerivAt_snd).prodMk hasFDerivAt_fst
  rw [show fderiv ℝ (fun s : Slice => G (π s.2, s.1)) s = _ from
    (((hG.differentiable (by simp)) _).hasFDerivAt.comp s h1).fderiv]
  rfl

/-- The differential of a level in the plane. -/
theorem fderiv_level (hG : ContDiff ℝ ∞ G) (c : ℝ) (w u : ℂ) :
    fderiv ℝ (fun z => G (c, z)) w u = fderiv ℝ G (c, w) (0, u) := by
  rw [show fderiv ℝ (fun z => G (c, z)) w = _ from
    (((hG.differentiable (by simp)) (c, w)).hasFDerivAt.comp w
      ((hasFDerivAt_const c w).prodMk (hasFDerivAt_id w))).fderiv]
  rfl

/-- The level over the radius is regular at its zeros. -/
theorem IsTimeProfile.fderiv_timed_ne_zero (hπ : IsTimeProfile r e π)
    (h : IsLevelMove q V G K K') {s : Slice} (hs : ((s.1, 0) : Slice) ∈ V)
    (h0 : G (π s.2, s.1) = 0) : fderiv ℝ (fun s : Slice => G (π s.2, s.1)) s ≠ 0 := by
  intro he
  have key : ∀ v : Slice, fderiv ℝ G (π s.2, s.1) (deriv π s.2 * v.2, v.1) = 0 := fun v => by
    rw [← hπ.fderiv_timed h.contDiff, he]
    rfl
  rcases eq_or_ne (deriv π s.2) 0 with hd | hd
  · have hflat : fderiv ℝ (fun z => G (π s.2, z)) s.1 = 0 :=
      ContinuousLinearMap.ext fun u => by
        rw [fderiv_level h.contDiff]
        simpa using key (u, 0)
    rcases hπ.flat _ hd with e | e <;> rw [e] at h0 hflat
    exacts [h.source.fderiv_ne_zero h.injOn hs h0 hflat,
      h.target.fderiv_ne_zero h.injOn hs h0 hflat]
  · refine h.regular _ (hπ.mem_Icc _) _ hs h0 (ContinuousLinearMap.ext fun v => ?_)
    have := key (v.2, v.1 / deriv π s.2)
    simpa [mul_div_cancel₀ _ hd] using this

variable {H : Slice → ℝ} {L : SphereLink} {f : ℂ → ℝ}

/-- At a collar the frames of the trace contain the radial vector and the direction of the link. -/
theorem radial_mem_traceFrames (hV : IsOpen V) (hq : ContMDiffOn 𝓘(ℝ, Slice) (𝓡 3) ∞ q V)
    (hinj : InjOn q V) (hr : 0 < r) (hL : L.IsPlanarLevel q V f) (hf : ContDiff ℝ ∞ f)
    (hoff : ∀ v : TangentBundle (𝓡 3) S3, v.proj ∉ q '' V →
      (v ∈ L.tangents ↔ v ∈ K.tangents) ∧ (v ∈ L.framing ↔ v ∈ K.framing))
    {v : TangentBundle (𝓡 3) S3} (hv : v ∈ L.tangents) {t : ℝ} (ht : t ∈ Icc r 1)
    (hev : ∀ w, H =ᶠ[𝓝 (w, t)] fun x => f x.1) :
    ((⟨t • (v.proj : E4), (v.proj : E4)⟩ : TE4),
      (⟨t • (v.proj : E4), t • sphereVec v⟩ : TE4)) ∈ traceFrames K q V r H := by
  have hcone : ((⟨t • (v.proj : E4), (v.proj : E4)⟩ : TE4),
      (⟨t • (v.proj : E4), t • sphereVec v⟩ : TE4)) ∈ L.coneFrames r :=
    ⟨v, hv, t, ht, 1, 0, 0, t, by simpa using hr.trans_le ht.1, by simp⟩
  by_cases hpV : v.proj ∈ q '' V
  · obtain ⟨⟨w, z⟩, hw, hwp⟩ := hpV
    obtain ⟨hz, h0⟩ := (hL.mem_carrier _ hw).1 (hwp.symm ▸ mem_image_of_mem _ hv)
    obtain rfl : z = 0 := hz
    exact (traceFrames_iff hV hq hinj hr hL hf hw ht h0 (hev w) (by simp [hwp])).2 hcone
  · refine Or.inl ⟨?_, v.proj, ⟨v, (hoff v hpV).1.1 hv, rfl⟩, hpV, t, ht, rfl⟩
    exact ⟨v, (hoff v hpV).1.1 hv, t, ht, 1, 0, 0, t, by simpa using hr.trans_le ht.1, by simp⟩

/-- At a collar the framing of the trace is that of the link. -/
theorem smul_mem_traceNormal (hV : IsOpen V) (hq : ContMDiffOn 𝓘(ℝ, Slice) (𝓡 3) ∞ q V)
    (hr : 0 < r) (hL : L.IsPlanarLevel q V f)
    (hoff : ∀ v : TangentBundle (𝓡 3) S3, v.proj ∉ q '' V →
      (v ∈ L.tangents ↔ v ∈ K.tangents) ∧ (v ∈ L.framing ↔ v ∈ K.framing))
    {v : TangentBundle (𝓡 3) S3} (hv : v ∈ L.framing) {t : ℝ} (ht : t ∈ Icc r 1)
    (hev : ∀ w, H =ᶠ[𝓝 (w, t)] fun x => f x.1) :
    (⟨t • (v.proj : E4), t • sphereVec v⟩ : TE4) ∈ traceNormal K q V r H := by
  by_cases hpV : v.proj ∈ q '' V
  · obtain ⟨w, hw, h0, rfl⟩ := (hL.mem_framing v hpV).1 hv
    refine Or.inr ⟨LevelSheet.fieldVec (w, t),
      ⟨(w, t), ⟨hw, ht, (hev w).eq_of_nhds.trans h0⟩, rfl⟩, ?_⟩
    rw [tangentMap_coneChart_fieldVec hV hq (s := (w, t)) hw (hr.trans_le ht.1),
      sphereVec_tangentMap hV hq hw]
    rfl
  · obtain ⟨n, Kl, μ, -, -, hproj, -, htan, hfra⟩ := L.exists_parametrization'
    obtain ⟨i, s, hs⟩ : ∃ i s, v = μ i s := by rw [hfra] at hv; exact hv
    have hc : v.proj ∈ L.carrier :=
      ⟨⟨Kl i s, (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Kl i) s (1 : ℝ)⟩,
        htan ▸ ⟨i, s, 1, one_pos, rfl⟩, by rw [hs, hproj]⟩
    exact Or.inl ⟨⟨v, (hoff v hpV).2.1 hv, t, ht, rfl⟩, v.proj,
      (carrier_iff_off hoff hpV).1 hc, hpV, t, ht, rfl⟩

/-- Where the time rests the trace is the cone over that level. -/
theorem smul_mem_timed {c : ℝ} {L : SphereLink} (hr : 0 < r)
    (hL : L.IsPlanarLevel q V fun w => G (c, w))
    (hoff : ∀ v : TangentBundle (𝓡 3) S3, v.proj ∉ q '' V →
      (v ∈ L.tangents ↔ v ∈ K.tangents) ∧ (v ∈ L.framing ↔ v ∈ K.framing))
    {p : S3} {t : ℝ} (ht : t ∈ Icc r 1) (hc : π t = c) :
    t • (p : E4) ∈ traceCarrier K q V r (fun s => G (π s.2, s.1)) ↔ p ∈ L.carrier :=
  smul_mem_traceCarrier_iff hr hL hoff ht fun w _ _ => by rw [hc]

/-- In the lower collar the trace is the cone over the first link. -/
theorem smul_mem_trace_lower (h : IsLevelMove q V G K K') (hr : 0 < r) (hr1 : r < 1) {p : S3}
    {t : ℝ} (ht : t ∈ Icc r 1) (hta : t ≤ (3 * r + 1) / 4) :
    t • (p : E4) ∈ traceCarrier K q V r (traceFn r G) ↔ p ∈ K.carrier :=
  smul_mem_timed hr h.source (fun _ _ => ⟨Iff.rfl, Iff.rfl⟩) ht (profile_eq_zero hr1 hta)

/-- In the upper collar the trace is the cone over the last link. -/
theorem smul_mem_trace_upper (h : IsLevelMove q V G K K') (hr : 0 < r) (hr1 : r < 1) {p : S3}
    {t : ℝ} (ht : t ∈ Icc r 1) (htb : (r + 3) / 4 ≤ t) :
    t • (p : E4) ∈ traceCarrier K q V r (traceFn r G) ↔ p ∈ K'.carrier :=
  smul_mem_timed hr h.target (fun v hv => ⟨(h.mem_iff v hv).1.symm, (h.mem_iff v hv).2.symm⟩) ht
    (profile_eq_one hr1 htb)

/-- **The patches and the compactness of the trace.** -/
theorem exists_timedSurface (h : IsLevelMove q V G K K') (hr : 0 < r) (hr1 : r < 1)
    (hπ : IsTimeProfile r e π) (hK'' : K''.IsPlanarLevel q V fun w => G (e, w))
    (hoff'' : ∀ v : TangentBundle (𝓡 3) S3, v.proj ∉ q '' V →
      (v ∈ K''.tangents ↔ v ∈ K.tangents) ∧ (v ∈ K''.framing ↔ v ∈ K.framing)) :
    ∃ S : Surface (𝓡 4) E4, S.carrier = traceCarrier K q V r (fun s : Slice => G (π s.2, s.1)) ∧
      S.boundary = traceBoundary K q V r (fun s : Slice => G (π s.2, s.1)) ∧
      S.frames = traceFrames K q V r (fun s : Slice => G (π s.2, s.1)) ∧
      S.normal = traceNormal K q V r (fun s : Slice => G (π s.2, s.1)) := by
  obtain ⟨a, b, hra, hb1, hπa, hπb⟩ := hπ.rest
  set H : Slice → ℝ := fun s => G (π s.2, s.1)
  set C := traceCarrier K q V r H
  obtain ⟨D, hDc, hDV, hD⟩ := h.stationary
  have hH : ContDiff ℝ ∞ H := hπ.contDiff_timed h.contDiff
  set qD : Set E4 := (fun w : ℂ => (q (w, 0) : E4)) '' D
  have hqD : IsClosed qD := (hDc.image_of_continuousOn ((continuous_subtype_val.comp_continuousOn
    h.contMDiffOn.continuousOn).comp
      (continuous_id.prodMk continuous_const).continuousOn hDV)).isClosed
  set W : Set E4 := {x | x ≠ 0 ∧ ‖x‖⁻¹ • x ∉ qD}
  have hW : IsOpen W := (((continuous_norm.continuousOn.inv₀ fun x hx =>
    norm_ne_zero_iff.2 hx).smul continuousOn_id).isOpen_inter_preimage isOpen_ne hqD.isOpen_compl)
  have hWmem : ∀ (p : S3) (t : ℝ), 0 < t → (t • (p : E4) ∈ W ↔ (p : E4) ∉ qD) := fun p t ht => by
    simp [W, norm_smul, abs_of_pos ht, smul_smul, ht.ne', ne_zero_of_mem_unit_sphere p]
  have hWH : ∀ w t, ((w, 0) : Slice) ∈ V → t ∈ Icc r 1 → t • (q (w, 0) : E4) ∈ W →
      (H (w, t) = 0 ↔ G (0, w) = 0) ∧
        (G (0, w) = 0 → H =ᶠ[𝓝 (w, t)] fun x => G (0, x.1)) := by
    intro w t hw ht hxW
    have hwD : w ∉ D := fun hwD => (hWmem _ _ (hr.trans_le ht.1)).1 hxW ⟨w, hwD, rfl⟩
    have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    refine ⟨⟨fun h0 => ?_, fun h0 => ?_⟩, fun h0 => ?_⟩
    · exact ((h.eq_of_stationary hD hwD hw (hπ.mem_Icc t) h0).self_of_nhds 0 h01).trans h0
    · exact ((h.eq_of_stationary hD hwD hw h01 h0).self_of_nhds _ (hπ.mem_Icc t)).trans h0
    · filter_upwards [(continuous_fst.continuousAt (x := (w, t))).eventually
        (h.eq_of_stationary hD hwD hw h01 h0)] with x hx using hx _ (hπ.mem_Icc _)
  have hid : ∀ v : TangentBundle (𝓡 3) S3, v.proj ∉ q '' V →
      (v ∈ K.tangents ↔ v ∈ K.tangents) ∧ (v ∈ K.framing ↔ v ∈ K.framing) :=
    fun _ _ => ⟨Iff.rfl, Iff.rfl⟩
  have hKc : IsCompact K.carrier := by
    obtain ⟨n, ⟨e⟩⟩ := K.exists_homeomorph_carrier
    exact isCompact_iff_compactSpace.2 e.compactSpace
  have hCW : ∀ x ∈ W, x ∈ C ↔ x ∈ K.cone r := by
    intro x hxW
    constructor
    · intro hx
      obtain ⟨p, t, ht, rfl⟩ := exists_smul_of_mem_traceCarrier hx
      exact ⟨p, (smul_mem_traceCarrier_iff hr h.source hid ht
        fun w hw e => (hWH w t hw ht (e ▸ hxW)).1).1 hx, t, ht, rfl⟩
    · rintro ⟨p, hp, t, ht, rfl⟩
      exact (smul_mem_traceCarrier_iff hr h.source hid ht
        fun w hw e => (hWH w t hw ht (e ▸ hxW)).1).2 hp
  have hclosed : IsClosed C := by
    have hcone : IsClosed (K.cone r) := by
      refine (((hKc.prod (isCompact_Icc (a := r) (b := 1))).image
        (f := fun x : S3 × ℝ => x.2 • (x.1 : E4)) (by fun_prop)).of_isClosed_subset ?_ ?_).isClosed
      · rw [show K.cone r = (fun x : S3 × ℝ => x.2 • (x.1 : E4)) '' K.carrier ×ˢ Icc r 1 from ?_]
        · exact ((hKc.prod isCompact_Icc).image (by fun_prop)).isClosed
        ext x
        exact ⟨fun ⟨p, hp, t, ht, e⟩ => ⟨(p, t), ⟨hp, ht⟩, e.symm⟩,
          fun ⟨⟨p, t⟩, ⟨hp, ht⟩, e⟩ => ⟨p, hp, t, ht, e.symm⟩⟩
      · rintro x ⟨p, hp, t, ht, rfl⟩
        exact ⟨(p, t), ⟨hp, ht⟩, rfl⟩
    refine isClosed_of_closure_subset fun x hx => ?_
    by_cases hxW : x ∈ W
    · refine (hCW x hxW).2 (hcone.closure_subset_iff.2 ?_ (hW.inter_closure ⟨hxW, hx⟩))
      exact fun y hy => (hCW y hy.1).1 hy.2
    have hann : x ∈ {y : E4 | ‖y‖ ∈ Icc r 1} := by
      refine (isClosed_Icc.preimage continuous_norm).closure_subset_iff.2 (fun y hy => ?_) hx
      obtain ⟨p, t, ht, rfl⟩ := exists_smul_of_mem_traceCarrier hy
      simpa [norm_smul, abs_of_pos (hr.trans_le ht.1)] using ht
    have hx0 : x ≠ 0 := norm_ne_zero_iff.1 (hr.trans_le hann.1).ne'
    obtain ⟨w, hwD, hw⟩ : ‖x‖⁻¹ • x ∈ qD := not_not.1 fun h' => hxW ⟨hx0, h'⟩
    replace hw : (q (w, 0) : E4) = ‖x‖⁻¹ • x := hw
    have hxe : x = coneChart q (lift (w, ‖x‖)) := by
      rw [LevelSheet.lift_apply, coneChart_lift, hw, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 hx0), one_smul]
    obtain ⟨Ξ, hΞs, hΞ, hΞi⟩ :=
      exists_coneHomeomorph h.isOpen h.contMDiffOn h.mfderiv_injective h.injOn
    have hl : ∀ {s : Slice}, ((s.1, 0) : Slice) ∈ V → 0 < s.2 → lift s ∈ Ξ.source := fun hs ht =>
      hΞs ▸ ⟨by simpa [LevelSheet.lift_apply] using hs, by simpa [LevelSheet.lift_apply] using ht⟩
    have hls := hl (s := (w, ‖x‖)) (hDV w hwD) (hr.trans_le hann.1)
    have hxt : x ∈ Ξ.target := by rw [hxe, ← hΞ]; exact Ξ.map_source hls
    have hzero : IsClosed {p : ℂ × ℂ | H (proj p) = 0} :=
      isClosed_eq (hH.continuous.comp proj.continuous) continuous_const
    have hmaps : MapsTo Ξ.symm (C ∩ Ξ.target) {p | H (proj p) = 0} := by
      rintro y ⟨⟨p, -, hpV, t, ht, rfl⟩ | ⟨s, hs, rfl⟩, hy⟩
      · have := Ξ.right_inv hy
        rw [hΞ] at this
        have hp' := hΞs ▸ Ξ.map_target hy
        exact absurd ((smul_coe_inj hp'.2 (hr.trans_le ht.1) this).2 ▸ mem_image_of_mem q hp'.1)
          hpV
      · show H (proj (Ξ.symm (coneChart q (lift s)))) = 0
        rw [← hΞ, Ξ.left_inv (hl hs.1 (hr.trans_le hs.2.1.1)), LevelSheet.proj_lift]
        exact hs.2.2
    have hxcl : x ∈ closure (C ∩ Ξ.target) :=
      closure_mono (inter_comm _ _).subset (Ξ.open_target.inter_closure ⟨hxt, hx⟩)
    have h0 : Ξ.symm x ∈ {p : ℂ × ℂ | H (proj p) = 0} :=
      hzero.closure_subset_iff.2 hmaps.image_subset
        ((Ξ.continuousAt_symm hxt).continuousWithinAt.mem_closure_image hxcl)
    rw [mem_ofPred_eq, hxe, ← hΞ, Ξ.left_inv hls, LevelSheet.proj_lift] at h0
    rw [hxe]
    exact Or.inr ⟨(w, ‖x‖), ⟨hDV w hwD, hann, h0⟩, rfl⟩
  have hcompact : IsCompact C := (isCompact_closedBall (0 : E4) 1).of_isClosed_subset hclosed
    fun x hx => by
      obtain ⟨p, t, ht, rfl⟩ := exists_smul_of_mem_traceCarrier hx
      simpa [norm_smul, abs_of_pos (hr.trans_le ht.1)] using ht.2
  refine Surface.exists_of_patches hcompact (fun x hx => hx.1) ?_ ?_ fun x hx => ?_
  · rintro _ (⟨-, hp⟩ | ⟨_, ⟨s, u, v, hs, -, -, -, -, rfl⟩, rfl⟩)
    exacts [Or.inl hp, Or.inr ⟨s, hs, rfl⟩]
  · rintro _ (⟨-, hp⟩ | ⟨_, ⟨s, hs, rfl⟩, rfl⟩)
    exacts [Or.inl hp, Or.inr ⟨s, hs, rfl⟩]
  obtain ⟨p, t, ht, rfl⟩ := exists_smul_of_mem_traceCarrier hx
  have ht0 : 0 < t := hr.trans_le ht.1
  have hsmooth : ∀ c : ℝ, ContDiff ℝ ∞ fun w => G (c, w) := fun c =>
    h.contDiff.comp (contDiff_const.prodMk contDiff_id)
  by_cases hxW : t • (p : E4) ∈ W
  · obtain ⟨p', hp', t', ht', e⟩ := (hCW _ hxW).1 hx
    obtain ⟨rfl, rfl⟩ := smul_coe_inj ht0 (hr.trans_le ht'.1) e
    exact exists_stationaryPatch h.isOpen h.contMDiffOn h.injOn hr hr1 h.source (hsmooth 0) hid
      hW hWH hp' ht hxW
  obtain ⟨w, hwD, hw⟩ : (p : E4) ∈ qD := not_not.1 (mt (hWmem p t ht0).2 hxW)
  obtain rfl : q (w, 0) = p := Subtype.ext hw
  rcases lt_or_ge t (a) with hta | hta
  · refine exists_stationaryPatch h.isOpen h.contMDiffOn h.injOn hr hr1 h.source (hsmooth 0) hid
      (W := {y | ‖y‖ < a}) (isOpen_lt continuous_norm continuous_const)
      (fun w' t' _ ht' hy => ?_) ((smul_mem_timed hr h.source hid ht (hπa _ hta.le)).1 hx) ht
      (by simpa [norm_smul, abs_of_pos ht0] using hta)
    have hy' : t' < a := by
      simpa [norm_smul, abs_of_pos (hr.trans_le ht'.1)] using hy
    refine ⟨by simp [H, hπa _ hy'.le], fun _ => ?_⟩
    filter_upwards [(continuous_snd (X := ℂ)).continuousAt.preimage_mem_nhds (x := (w', t'))
      (Iio_mem_nhds hy')] with x hx'
    simp [H, hπa _ (mem_Iio.1 hx').le]
  rcases lt_or_ge (b) t with htb | htb
  · refine exists_stationaryPatch h.isOpen h.contMDiffOn h.injOn hr hr1 hK'' (hsmooth e) hoff''
      (W := {y | b < ‖y‖}) (isOpen_lt continuous_const continuous_norm)
      (fun w' t' _ ht' hy => ?_) ((smul_mem_timed hr hK'' hoff'' ht (hπb _ htb.le)).1 hx) ht
      (by simpa [norm_smul, abs_of_pos ht0] using htb)
    have hy' : b < t' := by
      simpa [norm_smul, abs_of_pos (hr.trans_le ht'.1)] using hy
    refine ⟨by simp [H, hπb _ hy'.le], fun _ => ?_⟩
    filter_upwards [(continuous_snd (X := ℂ)).continuousAt.preimage_mem_nhds (x := (w', t'))
      (Ioi_mem_nhds hy')] with x hx'
    simp [H, hπb _ (mem_Ioi.1 hx').le]
  have h0 : H (w, t) = 0 := by
    rcases hx with ⟨p, -, hpV, t', ht', e⟩ | ⟨⟨w', t'⟩, ⟨hw', ht', h0⟩, e⟩
    · exact absurd ((smul_coe_inj ht0 (hr.trans_le ht'.1) e).2 ▸ mem_image_of_mem q (hDV w hwD))
        hpV
    · simp only [LevelSheet.lift_apply, coneChart_lift] at e
      obtain ⟨rfl, e'⟩ := smul_coe_inj (hr.trans_le ht'.1) ht0 e
      obtain rfl : w' = w := (congrArg Prod.fst (h.injOn hw' (hDV w hwD) e') :)
      exact h0
  obtain ⟨U, Φ, n, hU, hP⟩ := exists_levelPatch (K := K) h.isOpen h.contMDiffOn
    h.mfderiv_injective h.injOn hr hH (s₀ := (w, t)) (hDV w hwD)
    ⟨by linarith, by linarith⟩ (hπ.fderiv_timed_ne_zero h (hDV w hwD) h0)
  exact ⟨U, Φ, n, by simpa [LevelSheet.lift_apply, coneChart_lift] using hU, hP⟩

/-- **The diagram of a level move run along a time**, from the first link to the level at the
last time. -/
theorem exists_timedDiagram (h : IsLevelMove q V G K K') (hr : 0 < r) (hr1 : r < 1)
    (hπ : IsTimeProfile r e π) (hK'' : K''.IsPlanarLevel q V fun w => G (e, w))
    (hoff : ∀ v : TangentBundle (𝓡 3) S3, v.proj ∉ q '' V →
      (v ∈ K''.tangents ↔ v ∈ K.tangents) ∧ (v ∈ K''.framing ↔ v ∈ K.framing)) :
    ∃ D : Diagram (fun _ : Unit => K) K'',
      (∀ p : E4, (D.ball ()).toFun p = r • p) ∧
      D.surface.carrier = traceCarrier K q V r (fun s : Slice => G (π s.2, s.1)) ∧
      D.surface.frames = traceFrames K q V r (fun s : Slice => G (π s.2, s.1)) ∧
      D.surface.normal = traceNormal K q V r (fun s : Slice => G (π s.2, s.1)) := by
  obtain ⟨a, b, hra, hb1, hπa, hπb⟩ := hπ.rest
  obtain ⟨S, hS, hSb, hSf, hSn⟩ := exists_timedSurface h hr hr1 hπ hK'' hoff
  have hsmooth : ∀ c : ℝ, ContDiff ℝ ∞ fun w => G (c, w) := fun c =>
    h.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hlow : ∀ {p : S3} {t : ℝ}, t ∈ Icc r 1 → t ≤ a →
      (t • (p : E4) ∈ traceCarrier K q V r (fun s : Slice => G (π s.2, s.1)) ↔ p ∈ K.carrier) :=
    fun ht hta => smul_mem_timed hr h.source (fun _ _ => ⟨Iff.rfl, Iff.rfl⟩) ht (hπa _ hta)
  have hupp : ∀ {p : S3} {t : ℝ}, t ∈ Icc r 1 → b ≤ t →
      (t • (p : E4) ∈ traceCarrier K q V r (fun s : Slice => G (π s.2, s.1)) ↔ p ∈ K''.carrier) :=
    fun ht htb => smul_mem_timed hr hK'' hoff ht (hπb _ htb)
  have hb : ∀ p, (Ball.affine 0 r hr).toFun p = r • p := fun p => by simp [Ball.affine]
  have hev0 : ∀ w : ℂ, (fun s : Slice => G (π s.2, s.1)) =ᶠ[𝓝 ((w, r) : Slice)]
      fun x => G (0, x.1) := fun w => by
    filter_upwards [(continuous_snd (X := ℂ)).continuousAt.preimage_mem_nhds (x := (w, r))
      (Iio_mem_nhds (show r < a from hra))] with x hx
    simp [hπa _ (mem_Iio.1 hx).le]
  have hev1 : ∀ w : ℂ, (fun s : Slice => G (π s.2, s.1)) =ᶠ[𝓝 ((w, (1 : ℝ)) : Slice)]
      fun x => G (e, x.1) := fun w => by
    filter_upwards [(continuous_snd (X := ℂ)).continuousAt.preimage_mem_nhds (x := (w, (1 : ℝ)))
      (Ioi_mem_nhds (show b < 1 from hb1))] with x hx
    simp [hπb _ (mem_Ioi.1 hx).le]
  have hin : S.Crosses (Ball.affine 0 r hr) K := Surface.crosses_centred hr
    (fun p => by rw [hS]; exact hlow ⟨le_rfl, hr1.le⟩ (by linarith))
    (fun v hv => hSf ▸ radial_mem_traceFrames h.isOpen h.contMDiffOn h.injOn hr h.source
      (hsmooth 0) (fun _ _ => ⟨Iff.rfl, Iff.rfl⟩) hv ⟨le_rfl, hr1.le⟩ hev0)
    fun v hv => hSn ▸ smul_mem_traceNormal h.isOpen h.contMDiffOn hr h.source
      (fun _ _ => ⟨Iff.rfl, Iff.rfl⟩) hv ⟨le_rfl, hr1.le⟩ hev0
  have hout : S.Crosses Ball.standard K'' := by
    rw [show Ball.standard = Ball.affine 0 1 one_pos by simp [Ball.standard, Ball.affine]; rfl]
    exact Surface.crosses_centred one_pos
      (fun p => by rw [hS]; exact hupp ⟨hr1.le, le_rfl⟩ (by linarith))
      (fun v hv => hSf ▸ radial_mem_traceFrames h.isOpen h.contMDiffOn h.injOn hr hK''
        (hsmooth e) hoff hv ⟨hr1.le, le_rfl⟩ hev1)
      fun v hv => hSn ▸ smul_mem_traceNormal h.isOpen h.contMDiffOn hr hK'' hoff hv
        ⟨hr1.le, le_rfl⟩ hev1
  have hnorm : ∀ {p : S3} {t : ℝ}, t ∈ Icc r 1 → ‖t • (p : E4)‖ = t := fun ht => by
    simp [norm_smul, abs_of_pos (hr.trans_le ht.1)]
  have himg : (Ball.affine 0 r hr).image = closedBall 0 r := by
    rw [Ball.image, image_congr fun p _ => hb p, image_smul,
      smul_closedBall r (0 : E4) zero_le_one]
    simp [abs_of_pos hr]
  have hbs : (Ball.affine 0 r hr).sphereMap = fun p : S3 => r • (p : E4) := funext fun p => hb p
  refine ⟨{
    ball := fun _ => Ball.affine 0 r hr
    surface := S
    disjoint' := fun i j hij => absurd (Subsingleton.elim i j) hij
    inter_image' := fun _ => ?_
    crosses' := fun _ => hin
    image_subset' := fun _ => himg ▸ closedBall_subset_ball hr1
    carrier_subset' := ?_
    crosses_standard' := hout
    boundary_eq' := ?_ }, hb, hS, hSf, hSn⟩
  · rw [hS, himg, hbs]
    ext x
    constructor
    · rintro ⟨hx, hxr⟩
      obtain ⟨p, t, ht, rfl⟩ := exists_smul_of_mem_traceCarrier hx
      rw [mem_closedBall_zero_iff, hnorm ht] at hxr
      obtain rfl : t = r := le_antisymm hxr ht.1
      exact ⟨p, (hlow ht (by linarith)).1 hx, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(hlow ⟨le_rfl, hr1.le⟩ (by linarith)).2 hp,
        by rw [mem_closedBall_zero_iff, hnorm ⟨le_rfl, hr1.le⟩]⟩
  · rw [hS]
    intro x hx
    obtain ⟨p, t, ht, rfl⟩ := exists_smul_of_mem_traceCarrier hx
    rw [mem_closedBall_zero_iff, hnorm ht]
    exact ht.2
  · rw [hSb]
    show _ = _ ∪ ⋃ _ : Unit, (Ball.affine 0 r hr).sphereMap '' K.carrier
    rw [iUnion_const, hbs]
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      obtain ⟨p, t, ht, rfl⟩ := exists_smul_of_mem_traceCarrier hx
      rw [hnorm ht] at hx'
      rcases hx' with rfl | rfl
      · exact Or.inr ⟨p, (hlow ht (by linarith)).1 hx, rfl⟩
      · exact Or.inl ⟨p, (hupp ht (by linarith)).1 hx,
          (one_smul _ _).symm⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · have e : Ball.standard.sphereMap p = (1 : ℝ) • (p : E4) := (one_smul _ _).symm
        rw [e]
        exact ⟨(hupp ⟨hr1.le, le_rfl⟩ (by linarith)).2 hp,
          Or.inr (hnorm ⟨hr1.le, le_rfl⟩)⟩
      · exact ⟨(hlow ⟨le_rfl, hr1.le⟩ (by linarith)).2 hp,
          Or.inl (hnorm ⟨le_rfl, hr1.le⟩)⟩

/-- **The diagram of a level move.** -/
theorem exists_traceDiagram (h : IsLevelMove q V G K K') (hr : 0 < r) (hr1 : r < 1) :
    ∃ D : Diagram (fun _ : Unit => K) K',
      (∀ p : E4, (D.ball ()).toFun p = r • p) ∧
      D.surface.carrier = traceCarrier K q V r (traceFn r G) ∧
      D.surface.frames = traceFrames K q V r (traceFn r G) := by
  obtain ⟨D, hb, hc, hf, -⟩ := exists_timedDiagram h hr hr1 (isTimeProfile_profile hr1) h.target
    fun v hv => ⟨(h.mem_iff v hv).1.symm, (h.mem_iff v hv).2.symm⟩
  exact ⟨D, hb, hc, hf⟩

end Lasagna.Saddle

end
