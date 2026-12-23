/-
The orientation of the standard handle along the neck.
-/
import Canon.Lemmas.Lasagna.Twist.Handle.BandField
import Canon.Lemmas.Lasagna.Twist.Handle.NeckChart
import Canon.Lemmas.Lasagna.Twist.Shells.Collar

/-!
# The orientation along the neck

Two surfaces with a common positive basis have the same positive bases at its point.  A band of
the long barrel slightly longer than the tube is connected, so the coordinates about the neck may
be turned, if needed, to carry the positive bases of the barrel along it to positive bases of a
surface on the standard handle.

## Main results

* `Lasagna.Surface.mem_frames_iff_of_mem`: surfaces with a common positive basis.
* `Lasagna.StandardHandle.exists_positiveChart`: the coordinates.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Metric Filter

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The tangent bundle of four-space. -/
private abbrev TE4 : Type := TangentBundle (𝓡 4) E4

/-- Surfaces with a common positive basis have the same positive bases at its point. -/
theorem Surface.mem_frames_iff_of_mem {S T : Surface (𝓡 4) E4} {q₀ : TE4 × TE4}
    (hS : q₀ ∈ S.frames) (hT : q₀ ∈ T.frames) {q : TE4 × TE4} (hq : q.1.proj = q₀.1.proj) :
    q ∈ S.frames ↔ q ∈ T.frames := by
  suffices key : ∀ {S T : Surface (𝓡 4) E4}, q₀ ∈ S.frames → q₀ ∈ T.frames →
      q ∈ S.frames → q ∈ T.frames from ⟨key hS hT, key hT hS⟩
  intro S T hS hT hqS
  obtain ⟨α, β, γ, δ, hdet, e1, e2⟩ := S.frames_rel hS hqS hq.symm
  have h0 := S.proj_snd_of_mem_frames hS
  have h1 := S.proj_snd_of_mem_frames hqS
  obtain ⟨⟨x, a⟩, ⟨y, b⟩⟩ := q₀
  obtain ⟨⟨x', a'⟩, ⟨y', b'⟩⟩ := q
  obtain rfl : y = x := h0
  obtain rfl : y' = x' := h1
  obtain rfl : y' = y := hq
  have h := T.mem_frames_of_combination hT hdet
  change a' = α • a + β • b at e1
  change b' = γ • a + δ • b at e2
  rw [e1, e2]
  exact h

namespace StandardHandle

open Lasagna.TubeNeck (tubeSet discsSet barrel barrelFrames IsBarrelBasis outward profile triple)

/-- A positive basis of a surface inside the handle is in the tangent planes of a surface on the
handle, with nonzero determinant. -/
theorem mem_span_and_vol_ne_zero {S T : Surface (𝓡 4) E4} (hS : S.carrier = carrier)
    {m : E4 → E4} (hm : S.IsPartner sliceField m) {q q' : TE4 × TE4} (hq : q ∈ S.frames)
    (hq' : q' ∈ T.frames) (hp : q'.1.proj = q.1.proj)
    (hT : ∀ᶠ z in 𝓝 q'.1.proj, z ∈ T.carrier → z ∈ carrier) :
    fibreVec q'.1 ∈ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4) ∧
      fibreVec q'.2 ∈ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4) ∧
      vol (fibreVec q'.1) (fibreVec q'.2) (sliceField q.1.proj) (m q.1.proj) ≠ 0 := by
  have hx : q.1.proj ∈ carrier := hS ▸ (S.proj_mem_carrier_of_mem_frames hq).1
  obtain ⟨h0, -, -⟩ := mem_carrier_iff.1 hx
  set f : E4 → ℝ := torusEq ∘ uninvert
  have hf : DifferentiableAt ℝ f q'.1.proj :=
    hp ▸ (contDiff_torusEq.contDiffAt.comp _ (contDiffAt_uninvert h0)).differentiableAt (by simp)
  have hkf := T.fderiv_frames_eq_zero hq' hf (c := 0)
    (hT.mono fun z hz hzT => (mem_carrier_iff.1 (hz hzT)).2.2.2)
  have hk3 := T.fderiv_frames_eq_zero hq' (f := fun z : E4 => z 3) (c := 0)
    ((contDiff_coord 3).contDiffAt.differentiableAt (by simp))
    (hT.mono fun z hz hzT => by
      obtain ⟨z0, -, hz'⟩ := mem_carrier_iff.1 (hz hzT)
      have := hz'.1
      simp [uninvert, spot, z0] at this
      exact this)
  rw [(show HasFDerivAt (fun z : E4 => z 3) (EuclideanSpace.proj 3 : E4 →L[ℝ] ℝ) q'.1.proj from
    (EuclideanSpace.proj 3 : E4 →L[ℝ] ℝ).hasFDerivAt).fderiv] at hk3
  rw [hp] at hkf
  obtain ⟨⟨ha, hb⟩, hfa, hfb⟩ := frames_of_carrier hS hq
  replace hfa : fderiv ℝ f q.1.proj (fibreVec q.1) = 0 := hfa
  replace hfb : fderiv ℝ f q.1.proj (fibreVec q.2) = 0 := hfb
  -- the tangent plane is cut out by the two functions
  have key : ∀ v : E4, v 3 = 0 → fderiv ℝ f q.1.proj v = 0 →
      v ∈ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4) := by
    intro v h3 hfv
    have hne : vol (fibreVec q.1) (fibreVec q.2) (sliceField q.1.proj)
        (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) ≠ 0 := by
      obtain ⟨x, y, e⟩ := exists_coefficients (hm q hq).ne'
        (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))
      set c := vol (fibreVec q.1) (fibreVec q.2) (sliceField q.1.proj) (m q.1.proj)
      set d := vol (fibreVec q.1) (fibreVec q.2) (sliceField q.1.proj)
        (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) with hd
      intro hd0
      rw [hd0, zero_div, zero_smul, add_zero] at e
      set g := vol (fibreVec q.1) (fibreVec q.2) (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))
        (m q.1.proj) / c
      refine one_ne_zero (linearIndependent_sliceField hS hq (x := -g) (y := 1) ?_).2
      refine Submodule.mem_span_pair.2 ⟨x, y, ?_⟩
      rw [e]
      module
    obtain ⟨x, y, e⟩ := exists_coefficients hne v
    set s := vol (fibreVec q.1) (fibreVec q.2) v (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) /
      vol (fibreVec q.1) (fibreVec q.2) (sliceField q.1.proj)
        (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))
    set t := vol (fibreVec q.1) (fibreVec q.2) (sliceField q.1.proj) v /
      vol (fibreVec q.1) (fibreVec q.2) (sliceField q.1.proj)
        (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))
    have e3 := congrArg (fun w : E4 => w 3) e
    simp [h3, ha, hb, sliceField_three hx] at e3
    have ef := congrArg (fderiv ℝ f q.1.proj) e
    replace e3 : t = 0 := e3.symm
    simp [hfv, hfa, hfb, e3] at ef
    rw [e, ef.resolve_right (fderiv_torusEq_uninvert_sliceField_pos hx).ne', e3, zero_smul,
      zero_smul, add_zero, add_zero]
    exact Submodule.mem_span_pair.2 ⟨x, y, rfl⟩
  refine ⟨key _ hk3.1 hkf.1, key _ hk3.2 hkf.2,
    vol_ne_zero_of_mem_span (hm q hq).ne' (key _ hk3.1 hkf.1) (key _ hk3.2 hkf.2) fun α β e => ?_⟩
  obtain ⟨X, _, _, _, _, _, oX, j, ν, -, -, hjd, -, -, -, -, -, hfr, -⟩ :=
    T.exists_parametrization'
  rw [hfr] at hq'
  obtain ⟨r, b, -, rfl⟩ := hq'
  have hz : α • b 0 + β • b 1 = 0 := hjd r <| by
    rw [map_add, map_smul, map_smul]
    exact e.trans (ContinuousLinearMap.map_zero _).symm
  have hr := fun k => DFunLike.congr_fun (congrArg b.repr hz) k
  exact ⟨by simpa using hr 0, by simpa using hr 1⟩

/-- The band of the long barrel which is `δ` longer than the tube. -/
def band (δ : ℝ) : Set E4 := {x | x ∈ barrel (4 / 5) ∧ |x 0| ≤ 4 / 5 + δ}

theorem isCompact_band (δ : ℝ) : IsCompact (band δ) := by
  refine isCompact_of_isClosed_isBounded ?_ (isBounded_closedBall (x := (0 : E4)) (r :=
    4 / 5 + |δ| + 1) |>.subset fun x hx => ?_)
  · have h := fun i => (contDiff_coord i).continuous
    refine IsClosed.inter ?_ (isClosed_le (h 0).abs continuous_const)
    exact (isClosed_eq (h 3) continuous_const).inter
      (isClosed_eq (((h 1).pow 2).add ((h 2).pow 2))
        ((TubeNeck.contDiff_profile _).continuous.comp (h 0)))
  · obtain ⟨⟨h3, h⟩, h0⟩ := hx
    rw [mem_closedBall_zero_iff]
    have hn : ‖x‖ ^ 2 = x 0 ^ 2 + profile (4 / 5) (x 0) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs, h3]
      linarith [h]
    rw [← sq_abs (x 0)] at hn
    nlinarith [norm_nonneg x, abs_nonneg (x 0), TubeNeck.profile_le (4 / 5) (x 0), le_abs_self δ,
      abs_nonneg δ]

/-- The band as the image of a strip. -/
theorem band_eq_image {δ : ℝ} (hδ : δ < 1 / 2) : band δ =
    (fun p : ℝ × ℝ => (!₂[p.1, √(profile (4 / 5) p.1) * Real.cos p.2,
      √(profile (4 / 5) p.1) * Real.sin p.2, 0] : E4)) ''
      (Icc (-(4 / 5 + δ)) (4 / 5 + δ) ×ˢ univ) := by
  ext x
  constructor
  · rintro ⟨⟨h3, h⟩, h0⟩
    have hp : 0 < profile (4 / 5) (x 0) :=
      TubeNeck.profile_pos (by norm_num) (by linarith [h0])
    set z : ℂ := ⟨x 1, x 2⟩
    have hz : ‖z‖ = √(profile (4 / 5) (x 0)) := by
      rw [Complex.norm_def, Complex.normSq_mk, ← h, sq, sq]
    refine ⟨(x 0, z.arg), ⟨abs_le.1 h0, trivial⟩, ?_⟩
    ext i
    fin_cases i
    · simp
    · have := Complex.norm_mul_cos_arg z
      simpa [hz] using this
    · have := Complex.norm_mul_sin_arg z
      simpa [hz] using this
    · simp [h3]
  · rintro ⟨⟨t, θ⟩, ⟨ht, -⟩, rfl⟩
    have habs := abs_le.2 ⟨ht.1, ht.2⟩
    have hp : 0 < profile (4 / 5) t := TubeNeck.profile_pos (by norm_num) (by linarith)
    refine ⟨⟨by simp, ?_⟩, by simpa using habs⟩
    simp [mul_pow, Real.sq_sqrt hp.le]
    linear_combination profile (4 / 5) t * Real.cos_sq_add_sin_sq θ

theorem isPreconnected_band {δ : ℝ} (hδ : δ < 1 / 2) : IsPreconnected (band δ) := by
  rw [band_eq_image hδ]
  refine (isPreconnected_Icc.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  have := (TubeNeck.contDiff_profile (4 / 5)).continuous
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The longitudinal vector of the positive basis of the barrel. -/
def alongVec (x : E4) : E4 :=
  !₂[-2 * (x 1 ^ 2 + x 2 ^ 2), -(deriv (profile (4 / 5)) (x 0) * x 1),
    -(deriv (profile (4 / 5)) (x 0) * x 2), 0]

/-- The vector along the circle. -/
def circleVec (x : E4) : E4 := !₂[0, -x 2, x 1, 0]

theorem isBarrelBasis_band {δ : ℝ} (hδ : δ < 1 / 2) {x : E4} (hx : x ∈ band δ) :
    IsBarrelBasis (4 / 5) x (alongVec x) (circleVec x) := by
  obtain ⟨⟨-, h⟩, h0⟩ := hx
  have hp : 0 < x 1 ^ 2 + x 2 ^ 2 := h ▸ TubeNeck.profile_pos (by norm_num) (by linarith [h0])
  refine ⟨by simp [alongVec], by simp [circleVec], ?_, ?_, ?_⟩
  · simp [outward, alongVec, PiLp.inner_apply, Fin.sum_univ_four]
    ring
  · simp [outward, circleVec, PiLp.inner_apply, Fin.sum_univ_four]
    ring
  · have e : triple (outward (4 / 5) x) (alongVec x) (circleVec x) =
        (x 1 ^ 2 + x 2 ^ 2) * (deriv (profile (4 / 5)) (x 0) ^ 2 + 4 * (x 1 ^ 2 + x 2 ^ 2)) := by
      simp [triple, outward, alongVec, circleVec]
      ring
    rw [e]
    exact mul_pos hp (by positivity)

/-- **Positive coordinates about the neck.**  They carry the positive bases of the long barrel
along a band longer than the tube to positive bases of the surface on the handle. -/
theorem exists_positiveChart {S : Surface (𝓡 4) E4} (hS : S.carrier = carrier) {m : E4 → E4}
    (hm : S.IsPartner sliceField m) (hmc : ContinuousOn m S.carrier) :
    ∃ φ L G N δ, IsNeckChart φ L G N ∧ 0 < δ ∧ δ ≤ 1 / 10 ∧ band δ ⊆ N ∧
      ∀ q ∈ barrelFrames (4 / 5) 0 1, q.1.proj ∈ band δ →
        Prod.map (tangentMap (𝓡 4) (𝓡 4) G) (tangentMap (𝓡 4) (𝓡 4) G) q ∈ S.frames := by
  obtain ⟨Q, hQc, -, -, hQf⟩ := TubeNeck.exists_barrelSurface (l := 4 / 5) (by norm_num) 0
    (s := 1) one_pos (κ := 1) one_ne_zero
  simp only [one_smul, zero_add, image_id'] at hQc
  have hband : ∀ {φ L} {G : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4} {N}, IsNeckChart φ L G N →
      ∃ δ, 0 < δ ∧ δ ≤ 1 / 10 ∧ band δ ⊆ N := by
    intro φ L G N hc
    obtain ⟨-, -, -, hNo, hsub, -⟩ := hc
    have hbad : IsCompact ((fun x : E4 => |x 0|) '' (band (1 / 10) \ N)) :=
      ((isCompact_band _).diff hNo).image (contDiff_coord 0).continuous.abs
    have hgt : ∀ r ∈ (fun x : E4 => |x 0|) '' (band (1 / 10) \ N), 4 / 5 < r := by
      rintro _ ⟨x, ⟨hx, hxN⟩, rfl⟩
      exact not_le.1 fun hle => hxN (hsub (Or.inl ⟨hx.1, hle⟩))
    rcases ((fun x : E4 => |x 0|) '' (band (1 / 10) \ N)).eq_empty_or_nonempty with he | hne
    · refine ⟨1 / 10, by norm_num, le_rfl, fun x hx => by_contra fun hxN => ?_⟩
      exact (he ▸ mem_image_of_mem _ ⟨hx, hxN⟩ : |x 0| ∈ (∅ : Set ℝ))
    · obtain ⟨r, hr, hmin⟩ := hbad.exists_isLeast hne
      have hr' := hgt r hr
      refine ⟨min (1 / 10) ((r - 4 / 5) / 2), lt_min (by norm_num) (by linarith),
        min_le_left _ _, fun x hx => by_contra fun hxN => ?_⟩
      have h1 := hx.2
      have hle := min_le_left (1 / 10 : ℝ) ((r - 4 / 5) / 2)
      have := hmin ⟨x, ⟨⟨hx.1, show |x 0| ≤ 4 / 5 + 1 / 10 by linarith⟩, hxN⟩, rfl⟩
      linarith [min_le_right (1 / 10 : ℝ) ((r - 4 / 5) / 2)]
  -- the determinant along a band
  let o : (E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4) → E4 → ℝ := fun G x =>
    vol (fderiv ℝ G x (alongVec x)) (fderiv ℝ G x (circleVec x)) (sliceField (G x)) (m (G x))
  have hfacts : ∀ {φ L} {G : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4} {N}, IsNeckChart φ L G N → ∀ δ ≤ 1 / 10,
      band δ ⊆ N → ∀ x ∈ band δ, o G x ≠ 0 ∧ G x ∈ carrier ∧ ∀ q ∈ S.frames, q.1.proj = G x →
        fderiv ℝ G x (alongVec x) ∈ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4) ∧
        fderiv ℝ G x (circleVec x) ∈ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4) := by
    intro φ L G N hc δ hδ hsub x hx
    have hxc : G x ∈ carrier := (hc.mem_carrier_iff (hsub hx)).2 hx.1
    have hq' : Prod.map (tangentMap (𝓡 4) (𝓡 4) G) (tangentMap (𝓡 4) (𝓡 4) G)
        ((⟨x, alongVec x⟩ : TE4), (⟨x, circleVec x⟩ : TE4)) ∈ (Q.push G).frames :=
      mem_image_of_mem _ (hQf ▸ ⟨rfl, x, hx.1, by simp,
        isBarrelBasis_band (by linarith) hx⟩)
    have hev : ∀ᶠ z in 𝓝 (G x), z ∈ (Q.push G).carrier → z ∈ carrier := by
      filter_upwards [(hc.2.2.2.1.preimage G.symm.contMDiff.continuous).mem_nhds
        (show G.symm (G x) ∈ N by rw [G.symm_apply_apply]; exact hsub hx)] with z hz hzQ
      obtain ⟨y, hy, rfl⟩ := hzQ
      have hyN : y ∈ N := by simpa using hz
      exact (hc.mem_carrier_iff hyN).2 (hQc ▸ hy)
    obtain ⟨P, T₁, T₂, hP, -, -, hT⟩ := S.exists_local_frames (hS.symm ▸ hxc)
    have hq := hT _ ⟨hS.symm ▸ hxc, mem_of_mem_nhds hP⟩
    have h : ∀ q ∈ S.frames, q.1.proj = G x →
        fderiv ℝ G x (alongVec x) ∈ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4) ∧
        fderiv ℝ G x (circleVec x) ∈ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4) ∧
        o G x ≠ 0 := fun q hq hqx => by
      have := mem_span_and_vol_ne_zero hS hm hq hq' (by simp [hqx]) (by simpa using hev)
      simp only [Prod.map_apply, tangentMap_euclidean_apply, hqx] at this
      exact this
    exact ⟨(h _ hq rfl).2.2, hxc, fun q hq hqx => ⟨(h q hq hqx).1, (h q hq hqx).2.1⟩⟩
  -- the reference point, turned if needed
  set p : E4 := !₂[0, 3 / 5, 0, 0] with hp
  have hp0 : ∀ δ : ℝ, 0 ≤ δ → p ∈ band δ := fun δ hδ => by
    have h0 : |p 0| ≤ 4 / 5 := by norm_num [hp]
    refine ⟨⟨by simp [hp], ?_⟩, h0.trans (by linarith)⟩
    rw [TubeNeck.profile_of_abs_le (by norm_num) h0]
    simp [hp]
    norm_num
  obtain ⟨φ, L, G, N, hc, hpos⟩ : ∃ φ L G N, IsNeckChart φ L G N ∧ 0 < o G p := by
    obtain ⟨φ, L, G, N, hc⟩ := exists_neckChart
    obtain ⟨δ, hδ, hδ1, hsub⟩ := hband hc
    rcases (hfacts hc δ hδ1 hsub p (hp0 δ hδ.le)).1.lt_or_gt with h | h
    · obtain ⟨φ', L', G', N', hc', hG'⟩ := hc.exists_turned
      refine ⟨φ', L', G', N', hc', ?_⟩
      have hd : deriv (profile (4 / 5)) (p 0) = 0 :=
        TubeNeck.deriv_profile_eq_zero (by norm_num) (by norm_num [hp])
      have e1 := hG' p (alongVec p) (by simp [hp]) (by simp [hp])
      have e2 := hG' p (circleVec p) (by simp [hp]) (by simp [hp])
      have a1 : (!₂[alongVec p 0, alongVec p 1, -alongVec p 2, -alongVec p 3] : E4) =
          alongVec p := by
        ext i; fin_cases i <;> simp [alongVec, hp]
      have a2 : (!₂[circleVec p 0, circleVec p 1, -circleVec p 2, -circleVec p 3] : E4) =
          -circleVec p := by
        ext i; fin_cases i <;> simp [circleVec, hp]
      rw [a1] at e1
      rw [a2, map_neg] at e2
      show 0 < vol _ _ _ _
      rw [e1.2, e2.2, e1.1]
      have e : ∀ a b c d : E4, vol a (-b) c d = -vol a b c d := fun a b c d => by
        simp only [vol_eq, PiLp.neg_apply]; ring
      rw [e]
      linarith [show o G p < 0 from h]
    · exact ⟨φ, L, G, N, hc, h⟩
  obtain ⟨δ, hδ, hδ1, hsub⟩ := hband hc
  refine ⟨φ, L, G, N, δ, hc, hδ, hδ1, hsub, fun q hq hqb => ?_⟩
  have hGs : ContDiff ℝ ∞ G := G.contMDiff.contDiff
  have hoc : ContinuousOn (o G) (band δ) := by
    have hprof : Continuous (deriv (profile (4 / 5))) :=
      (TubeNeck.contDiff_profile (4 / 5)).continuous_deriv (by simp)
    have ha : Continuous alongVec := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i <;> simp <;> fun_prop
    have hb : Continuous circleVec := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
      fin_cases i <;> simp <;> fun_prop
    have hdc := hGs.continuous_fderiv (by simp)
    exact continuousOn_vol (hdc.clm_apply ha).continuousOn (hdc.clm_apply hb).continuousOn
      (continuousOn_sliceField.comp hGs.continuous.continuousOn
        fun x hx => (hfacts hc δ hδ1 hsub x hx).2.1)
      (hmc.comp hGs.continuous.continuousOn
        fun x hx => hS.symm ▸ (hfacts hc δ hδ1 hsub x hx).2.1)
  set x := q.1.proj
  have hox : 0 < o G x := pos_of_mul_pos_right (mul_pos_of_isPreconnected
    (isPreconnected_band (by linarith)) hoc (fun y hy => (hfacts hc δ hδ1 hsub y hy).1)
    (hp0 δ hδ.le) hqb) hpos.le
  obtain ⟨P, T₁, T₂, hP, -, -, hT⟩ :=
    S.exists_local_frames (hS.symm ▸ (hfacts hc δ hδ1 hsub x hqb).2.1)
  have hqS := hT _ ⟨hS.symm ▸ (hfacts hc δ hδ1 hsub x hqb).2.1, mem_of_mem_nhds hP⟩
  obtain ⟨s1, s2⟩ := (hfacts hc δ hδ1 hsub x hqb).2.2 _ hqS rfl
  have h1 := Surface.mem_frames_of_vol_pos hm hqS rfl s1 s2 hox
  have h2 : Prod.map (tangentMap (𝓡 4) (𝓡 4) G) (tangentMap (𝓡 4) (𝓡 4) G)
      ((⟨x, alongVec x⟩ : TE4), (⟨x, circleVec x⟩ : TE4)) ∈ (Q.push G).frames :=
    mem_image_of_mem _ (hQf ▸ ⟨rfl, x, hqb.1, by simp, isBarrelBasis_band (by linarith) hqb⟩)
  have e : Prod.map (tangentMap (𝓡 4) (𝓡 4) G) (tangentMap (𝓡 4) (𝓡 4) G)
      ((⟨x, alongVec x⟩ : TE4), (⟨x, circleVec x⟩ : TE4)) =
      ((⟨G x, fderiv ℝ G x (alongVec x)⟩ : TE4), (⟨G x, fderiv ℝ G x (circleVec x)⟩ : TE4)) := by
    simp only [Prod.map_apply, tangentMap_euclidean_apply]
  have h3 : Prod.map (tangentMap (𝓡 4) (𝓡 4) G) (tangentMap (𝓡 4) (𝓡 4) G) q ∈
      (Q.push G).frames := mem_image_of_mem _ (hQf ▸ hq)
  refine (Surface.mem_frames_iff_of_mem h1 (e ▸ h2) ?_).2 h3
  simp [tangentMap_euclidean_apply, x]

end StandardHandle

end Lasagna

end
