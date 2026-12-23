/-
The band along a strand of the lower circles in twisted coordinates of the torus.
-/
import Canon.Lemmas.Analysis.SmoothClamp
import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.StrandSmooth
import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.Twisted.StepSlope
import Canon.Lemmas.FloerAnalysis.SURG.BandTriangle
import Canon.Lemmas.FloerAnalysis.SURG.BandVelocity
import Canon.Lemmas.FloerAnalysis.SURG.TriangleFrame

/-!
# The band along a strand

The lower circles near the longitude of a frame are finitely many strands `x.1 = γ p x.2`.  The
band `B (s, r) = A (γ p (w r) + s / 2π, w r)` has the strand `p` as the radius at every whole
number of turns, and coordinates twisted by `σ` are those of `B` moved by
`T u = c + σ u - γ p (- u)`, which falls where many turns outdo the slope of the strand.

## Main results

* `FloerTheory.NegativeDefinite.exists_antitoneOn_twist`: many negative turns fall.
* `FloerTheory.NegativeDefinite.exists_strandBand`: the band with what a spiral needs.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily Manifold Manifold3 FloerAnalysis
  FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand cutTriangle bandDeriv)

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- **Many negative turns fall.** -/
theorem exists_antitoneOn_twist {W b : ℝ} (hW : 0 < W) (hW2 : W < 1 / 2) (hb : 0 < b) (hbW : b < W)
    (L : ℝ) : ∃ N₀ : ℕ, ∀ N : ℤ, N ≤ -(N₀ : ℤ) → ∀ (c : ℝ) (γ : ℝ → ℝ),
      (∀ y ∈ Ioo (-W) W, DifferentiableAt ℝ γ y ∧ |deriv γ y| ≤ L) →
      AntitoneOn (fun u => c + N * Real.periodicStep 0 (2 * W) id u - γ (-u)) (Icc (-b) b) := by
  set P := Real.periodicStep 0 (2 * W) id
  have hP : ContDiff ℝ ∞ P := contDiff_periodicStep_id hW hW2
  obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by linarith : -b ≤ b))
    (hP.continuous_deriv (by simp)).continuousOn
  have hpos : 0 < deriv P u₀ := by
    have hr : round u₀ = 0 := by
      rw [round_eq_zero_iff]
      exact ⟨by linarith [hu₀.1], by linarith [hu₀.2]⟩
    have hev := periodicStep_id_eventuallyEq hW hW2 u₀
    rw [hr] at hev
    simp only [Int.cast_zero, zero_add, sub_zero] at hev
    rw [hev.deriv_eq]
    exact Real.deriv_smoothStep_pos (by linarith [hu₀.1]) (by linarith [hu₀.2])
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (L / deriv P u₀)
  refine ⟨N₀, fun N hN c γ hγ => ?_⟩
  have hd : ∀ u ∈ Icc (-b) b, HasDerivAt (fun u => c + N * P u - γ (-u))
      (N * deriv P u + deriv γ (-u)) u := fun u hu => by
    have h1 := (hγ (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).1.hasDerivAt.comp u
      (hasDerivAt_neg u)
    exact (((((hP.differentiable (by simp)) u).hasDerivAt.const_mul (N : ℝ)).const_add c).sub
      h1).congr_deriv (by ring)
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt) fun u hu => ?_
  have hu' := interior_subset hu
  rw [(hd u hu').deriv]
  have hNR : (N : ℝ) ≤ -(N₀ : ℝ) := by exact_mod_cast hN
  have hmin' : deriv P u₀ ≤ deriv P u := hmin hu'
  have hLN := (div_lt_iff₀ hpos).1 hN₀
  nlinarith [(abs_le.1 (hγ (-u) ⟨by linarith [hu'.2], by linarith [hu'.1]⟩).2).2,
    mul_le_mul_of_nonneg_left hmin' (Nat.cast_nonneg (α := ℝ) N₀),
    mul_le_mul_of_nonneg_right hNR (hpos.le.trans hmin')]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {t : ℕ}
  {F G : TriangleFrame S t} {ι : Type*} [Finite ι] {circ : ι → Fin (t + 1)} {gam : ι → ℝ → ℝ}
  {W Ls c : ℝ} {σ : ℝ → ℝ}

omit [RiemannSurface S] in
/-- Twisted coordinates agree only modulo the lattice where their twists lie in the cross. -/
theorem eq_mod_int_of_twist (htor : G.torus = fun x => F.torus (x.2 + c + σ x.1, -x.1))
    (hσ : ∀ (u : ℝ) (m : ℤ), ∃ n : ℤ, σ (u + m) = σ u + n) {x y : ℝ × ℝ}
    (hx : (x.2 + c + σ x.1, -x.1) ∈ cross F.radius) (hy : (y.2 + c + σ y.1, -y.1) ∈ cross F.radius)
    (e : G.torus x = G.torus y) : (∃ m : ℤ, x.1 - y.1 = m) ∧ ∃ n : ℤ, x.2 - y.2 = n := by
  rw [htor] at e
  obtain ⟨⟨a, ha⟩, b, hb⟩ := F.torus_injective _ hx _ hy e
  refine ⟨⟨-b, by push_cast; linarith⟩, ?_⟩
  obtain ⟨n, hn⟩ := hσ y.1 (-b)
  rw [show y.1 + ((-b : ℤ) : ℝ) = x.1 by push_cast; linarith] at hn
  exact ⟨a - n, by push_cast; linarith⟩

omit [RiemannSurface S] in
/-- Twisted coordinates over heights in the width miss the tunnels. -/
theorem band_ne_twist (htor : G.torus = fun x => F.torus (x.2 + c + σ x.1, -x.1))
    (hband : G.band = F.band) {i : Fin t} {z x : ℝ × ℝ} (hz : |z.2| < 1) (hx : |x.1| < F.radius) :
    G.band i z ≠ G.torus x := by
  rw [htor, hband]
  exact F.band_ne_torus i z hz _ (mem_cross.2 (Or.inr ⟨0, by simpa using hx⟩))

/-- **The band along a strand.**  It has the strand as radius at the whole turns, the other
strands meet each cut triangle in a closed set, and the twisted coordinates are its own moved
by a falling function. -/
theorem exists_strandBand (hWF : W ≤ F.radius) {w b : ℝ} (hw : 0 < w) (hwb : w < b) (hbW : b < W)
    (hstrand : ∀ p, ∃ η, IsStrand F.torus F.lower (circ p) (gam p 0) η W Ls (gam p))
    (hlines : ∀ x : ℝ × ℝ, |x.2| < W → F.torus x ∈ circleSet F.lower →
      ∃! p, ∃ j : ℤ, x.1 = gam p x.2 + j)
    (hlow : G.lower = F.lower) (hσ : ContDiff ℝ ∞ σ)
    (htor : ∀ u v : ℝ, |u| ≤ w → G.torus (u, v) = F.torus (v + c + σ u, -u)) (p : ι)
    (hfall : AntitoneOn (fun u => c + σ u - gam p (-u)) (Icc (-b) b)) :
    ∃ (B : ℝ × ℝ → S) (T : ℝ → ℝ), IsBand B ∧ ContDiff ℝ ∞ T ∧ Antitone T ∧
      (∀ u, |u| ≤ w → T u = c + σ u - gam p (-u)) ∧
      (∀ x : ℝ × ℝ, |x.2| ≤ 1 → B x = F.torus (gam p (w * x.2) + x.1 / (2 * π), w * x.2)) ∧
      (∀ r v : ℝ, |r| < 1 → G.torus (-(w * r), v) = B (2 * π * (v + T (-(w * r))), r)) ∧
      (∀ (j : ℤ) (r : ℝ), |r| < 1 → ∃ (u : Circle) (a : ℝ), a ≠ 0 ∧
        G.lower (circ p) u = B (2 * π * j, r) ∧
        velocity (G.lower (circ p)) u = a * bandDeriv B (2 * π * j, r) (0, 1)) ∧
      ∀ C : ℝ → ℝ, Continuous C → ∀ (j : ℤ) (θ : ℝ), |θ| < 1 →
        IsClosed ((circleSet G.lower ∩ B '' cutTriangle C (2 * π * j) θ) \
          B '' {x | |x.2| ≤ |θ| ∧ ∃ k : ℤ, x.1 = 2 * π * j + k * (2 * π)}) := by
  obtain ⟨ψ, hψ, hψd, hψid, hψb⟩ := SmoothReparam.exists_clamp hw hwb
  have hψmem : ∀ u, ψ u ∈ Ioo (-W) W := fun u =>
    abs_lt.1 ((hψb u).trans hbW)
  have hstrip : ∀ x : ℝ × ℝ, |x.2| < W → x ∈ cross F.radius := fun x hx =>
    mem_cross.2 (Or.inr ⟨0, by simpa using hx.trans_le hWF⟩)
  have hper : ∀ (x : ℝ × ℝ) (m : ℤ), F.torus (x.1 + m, x.2) = F.torus x := fun x m => by
    simpa using F.torus_periodic x m 0
  have hinj : ∀ x y : ℝ × ℝ, |x.2| < W → |y.2| < W → F.torus x = F.torus y →
      x.2 = y.2 ∧ ∃ m : ℤ, x.1 - y.1 = m := fun x y hx hy e => by
    obtain ⟨h1, n, hn⟩ := F.torus_injective x (hstrip x hx) y (hstrip y hy) e
    have hlt : |((n : ℤ) : ℝ)| < 1 := by
      rw [← hn]
      calc |x.2 - y.2| ≤ |x.2| + |y.2| := abs_sub _ _
        _ < 1 := by linarith [F.radius_lt]
    have h0 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    rw [h0, Int.cast_zero, sub_eq_zero] at hn
    exact ⟨hn, h1⟩
  have hsm : ∀ q, ∀ y ∈ Ioo (-W) W, ContDiffAt ℝ ∞ (gam q) y := fun q y hy =>
    contDiffAt_strand (hstrand q).choose_spec
      ((F.lower_isSmoothEmbedding _).contMDiff.comp contMDiff_circleExp) hy
      (F.torus_isLocalDiffeomorphAt _ (hstrip _ (abs_lt.2 hy)))
  -- the band and the twist
  set κ : ℝ → ℝ := fun r => ψ (w * r) with hκ
  have hκs : ContDiff ℝ ∞ κ := hψ.comp (contDiff_const.mul contDiff_id)
  have hκid : ∀ r, |r| ≤ 1 → κ r = w * r := fun r hr => hψid _ (by
    rw [abs_mul, abs_of_pos hw]; exact mul_le_of_le_one_right hw.le hr)
  set M : ℝ × ℝ → ℝ × ℝ := fun x => (gam p (κ x.2) + x.1 / (2 * π), κ x.2) with hM
  have hMs : ContDiff ℝ ∞ M := by
    refine ((contDiff_iff_contDiffAt.2 fun x => ?_).add (contDiff_fst.div_const _)).prodMk
      (hκs.comp contDiff_snd)
    exact (hsm p _ (hψmem _)).comp x (hκs.comp contDiff_snd).contDiffAt
  set B : ℝ × ℝ → S := fun x => F.torus (M x) with hB
  have hMstrip : ∀ x, |(M x).2| < W := fun x => abs_lt.2 (hψmem _)
  have hband : IsBand B := by
    refine ⟨fun x => (F.torus_isLocalDiffeomorphAt _ (hstrip _ (hMstrip x))).contMDiffAt.comp x
      hMs.contMDiff.contMDiffAt, fun s r => ?_, fun x hx => ?_, fun x y hx hy e => ?_⟩
    · show F.torus (gam p (κ r) + (s + 2 * π) / (2 * π), κ r) = _
      rw [add_div, div_self Real.two_pi_pos.ne', ← add_assoc]
      simpa [hB, hM] using hper (gam p (κ r) + s / (2 * π), κ r) 1
    · have hγ : HasDerivAt (fun r => gam p (w * r)) (deriv (gam p) (w * x.2) * w) x.2 :=
        (((hsm p _ (hκid _ hx.le ▸ hψmem _)).differentiableAt (by simp)).hasDerivAt.comp x.2
          (((hasDerivAt_id' x.2).const_mul w).congr_deriv (mul_one w)))
      set D : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
        ((deriv (gam p) (w * x.2) * w) • ContinuousLinearMap.snd ℝ ℝ ℝ +
          (2 * π)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (w • ContinuousLinearMap.snd ℝ ℝ ℝ)
      have hev : M =ᶠ[𝓝 x] fun y => (gam p (w * y.2) + y.1 / (2 * π), w * y.2) := by
        filter_upwards [(continuous_snd.abs.tendsto x).eventually (eventually_lt_nhds hx)] with y hy
        simp only [hM, hκid _ hy.le]
      have hd : HasFDerivAt M D x := by
        refine (HasFDerivAt.congr_of_eventuallyEq ?_ hev)
        refine HasFDerivAt.prodMk ((hγ.comp_hasFDerivAt x hasFDerivAt_snd).add ?_)
          (hasFDerivAt_snd.const_mul w)
        simpa [div_eq_inv_mul] using (hasFDerivAt_fst (p := x)).const_mul (2 * π)⁻¹
      have hb' : Bijective D := by
        refine ⟨fun y z e => ?_, fun v => ⟨(2 * π * (v.1 - deriv (gam p) (w * x.2) * v.2), v.2 / w),
          ?_⟩⟩
        · simp [D, Prod.ext_iff, hw.ne'] at e
          refine Prod.ext ?_ e.2
          have h1 := e.1
          rw [e.2] at h1
          simpa [Real.pi_ne_zero] using h1
        · simp [D, Prod.ext_iff]
          constructor <;> field_simp
          ring
      exact (isLocalDiffeomorphAt_of_hasFDerivAt_bijective
        (Eventually.of_forall fun y => hMs.contDiffAt) hd hb').comp _ _
          (F.torus_isLocalDiffeomorphAt _ (hstrip _ (hMstrip x)))
    · obtain ⟨h2, m, hm⟩ := hinj _ _ (hMstrip x) (hMstrip y) e
      simp only [hM, hκid _ hx.le, hκid _ hy.le] at h2 hm
      have hxy : x.2 = y.2 := mul_left_cancel₀ hw.ne' h2
      refine ⟨hxy, m, ?_⟩
      rw [hxy, add_sub_add_left_eq_sub, ← sub_div, div_eq_iff Real.two_pi_pos.ne'] at hm
      exact hm
  have hBeq : ∀ x : ℝ × ℝ, |x.2| ≤ 1 → B x = F.torus (gam p (w * x.2) + x.1 / (2 * π), w * x.2) :=
    fun x hx => by simp only [hB, hM, hκid _ hx]
  set T : ℝ → ℝ := fun u => c + σ (ψ u) - gam p (-ψ u) with hT
  have hTeq : ∀ u, |u| ≤ w → T u = c + σ u - gam p (-u) := fun u hu => by
    simp only [hT, hψid u hu]
  have hneg : ∀ u, -ψ u ∈ Ioo (-W) W := fun u =>
    ⟨by linarith [(hψmem u).2], by linarith [(hψmem u).1]⟩
  have hTs : ContDiff ℝ ∞ T := (contDiff_const.add (hσ.comp hψ)).sub
    (contDiff_iff_contDiffAt.2 fun u => (hsm p _ (hneg u)).comp u hψ.neg.contDiffAt)
  refine ⟨B, T, hband, hTs, fun u v huv => hfall (abs_le.1 (hψb u).le) (abs_le.1 (hψb v).le)
    ((strictMono_of_deriv_pos hψd).monotone huv), hTeq, hBeq, fun r v hr => ?_, fun j r hr => ?_,
    fun C hC j θ hθ => ?_⟩
  · have hu : |-(w * r)| ≤ w := by
      rw [abs_neg, abs_mul, abs_of_pos hw]; exact mul_le_of_le_one_right hw.le hr.le
    rw [htor _ _ hu, hBeq _ hr.le, hTeq _ hu, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
    simp only [neg_neg]
    congr 2
    ring
  · obtain ⟨η, h⟩ := hstrand p
    have hy : w * r ∈ Ioo (-W) W := hκid r hr.le ▸ hψmem _
    obtain ⟨u, hu⟩ := h.mem _ hy
    obtain ⟨φ₀, rfl⟩ := Circle.exp_surjective u
    obtain ⟨q, μ, hμ, hq, hq0, hqe⟩ := h.velocity _ hy _ hu
    have hB0 : B (2 * π * j, r) = F.torus (gam p (w * r), w * r) := by
      rw [hBeq _ hr.le, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
      exact hper (gam p (w * r), w * r) j
    refine ⟨Circle.exp φ₀, μ / w, div_ne_zero hμ hw.ne', by rw [hlow, hB0]; exact hu, ?_⟩
    set q' : ℝ → ℝ × ℝ :=
      fun φ => (2 * π * ((q φ).1 - gam p (q φ).2 + j), (q φ).2 / w) with hq'
    have h1 : HasDerivAt (fun φ => (q φ).1) (μ * deriv (gam p) (w * r)) 0 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hq
    have h2 : HasDerivAt (fun φ => (q φ).2) μ 0 :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hq
    have h3 : HasDerivAt (fun φ => gam p (q φ).2) (deriv (gam p) (w * r) * μ) 0 :=
      ((hsm p _ hy).differentiableAt (by simp)).hasDerivAt.comp_of_eq 0 h2 (by rw [hq0])
    have hd : HasDerivAt q' ((μ / w) • ((0 : ℝ), (1 : ℝ))) 0 := by
      refine ((((h1.sub h3).add_const (j : ℝ)).const_mul (2 * π)).prodMk
        (h2.div_const w)).congr_deriv ?_
      simp [mul_comm]
    have hq'0 : q' 0 = (2 * π * j, r) := by
      simp [hq', hq0, hw.ne']
    have hsm1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun φ : ℝ => F.lower (circ p) (Circle.exp φ) :=
      ((F.lower_isSmoothEmbedding _).contMDiff.comp contMDiff_circleExp).of_le (by simp)
    have hv := hband.velocity_eq hsm1 (q := fun φ => q' (φ - φ₀)) (θ := φ₀)
      (HasDerivAt.comp_sub_const φ₀ φ₀ (by rwa [sub_self])) (by
        have hlim : Tendsto (fun φ => φ - φ₀) (𝓝 φ₀) (𝓝 0) := by
          exact ((continuous_id'.sub (continuous_const (y := φ₀))).tendsto' φ₀ 0 (sub_self φ₀))
        have hsmall : ∀ᶠ φ in 𝓝 (0 : ℝ), |(q φ).2 / w| < 1 := by
          refine (((h2.continuousAt.div_const w).abs).tendsto).eventually (eventually_lt_nhds ?_)
          simpa [hq0, hw.ne'] using hr
        filter_upwards [hlim.eventually hqe, hlim.eventually hsmall] with φ e hs
        rw [← Circle.exp_add, add_sub_cancel] at e
        rw [e, hBeq _ hs.le]
        simp only [hq', comp_apply, mul_div_cancel_left₀ _ Real.two_pi_pos.ne',
          mul_div_cancel₀ _ hw.ne']
        refine (hper (q (φ - φ₀)) j).symm.trans (congrArg F.torus (Prod.ext ?_ rfl))
        simp only
        ring)
    rw [hlow, hv, sub_self, hq'0]
    rw [map_smul, Complex.real_smul]
  · -- the other strands in the image of the triangle
    have hθ1 : ∀ z ∈ cutTriangle C (2 * π * j) θ, |z.2| ≤ |θ| := fun z hz => by
      simpa using abs_sub_left_of_mem_uIcc hz.1
    have hT' : IsCompact (cutTriangle C (2 * π * j) θ) := by
      refine (((isCompact_uIcc (a := (0 : ℝ)) (b := θ)).prod (isCompact_Icc (a := (0 : ℝ))
        (b := 1))).image (f := fun z : ℝ × ℝ =>
          ((1 - z.2) * (2 * π * j) + z.2 * C z.1, z.1)) (by fun_prop)).of_isClosed_subset
        (FloerAnalysis.Isotopy.isClosed_cutTriangle hC _ _) fun z hz => ?_
      have h1 := hz.2
      rw [← segment_eq_uIcc, segment_eq_image] at h1
      obtain ⟨l, hl, e⟩ := h1
      exact ⟨(z.2, l), ⟨hz.1, hl⟩, Prod.ext (by simpa using e) rfl⟩
    set Z : ι → Set (ℝ × ℝ) := fun q => cutTriangle C (2 * π * j) θ ∩
      (fun z : ℝ × ℝ => z.1 / (2 * π) + gam p (κ z.2) - gam q (κ z.2)) ⁻¹' range ((↑) : ℤ → ℝ)
      with hZ
    have hset : (circleSet G.lower ∩ B '' cutTriangle C (2 * π * j) θ) \
        B '' {x | |x.2| ≤ |θ| ∧ ∃ k : ℤ, x.1 = 2 * π * j + k * (2 * π)} =
          ⋃ q ∈ {q | q ≠ p}, B '' Z q := by
      refine Subset.antisymm ?_ (iUnion₂_subset fun q hq => ?_)
      · rintro _ ⟨⟨hl, z, hz, rfl⟩, hR⟩
        obtain ⟨q, ⟨m, hm⟩, -⟩ := hlines (M z) (hMstrip z) (hlow ▸ hl)
        simp only [hM] at hm
        refine mem_iUnion₂.2 ⟨q, fun hqp : q = p => hR ⟨z, ⟨hθ1 z hz, m - j, ?_⟩, rfl⟩,
          z, ⟨hz, m, ?_⟩, rfl⟩
        · rw [hqp, add_right_inj, div_eq_iff Real.two_pi_pos.ne'] at hm
          push_cast
          linarith
        · show (m : ℝ) = _
          linarith
      · rintro _ ⟨z, ⟨hz, m, hm⟩, rfl⟩
        simp only at hm
        have hmem : B z ∈ circleSet F.lower := by
          obtain ⟨η, h⟩ := hstrand q
          have hMz : M z = (gam q (κ z.2) + m, κ z.2) := Prod.ext (by simp only [hM]; linarith) rfl
          show F.torus (M z) ∈ _
          rw [hMz, hper (gam q (κ z.2), κ z.2) m]
          exact mem_iUnion.2 ⟨_, h.mem _ (hψmem _)⟩
        refine ⟨⟨hlow.symm ▸ hmem, z, hz, rfl⟩, ?_⟩
        rintro ⟨x, ⟨hx, k, hk⟩, e⟩
        obtain ⟨hh, l, hl⟩ := hband.injective x z (hx.trans_lt hθ) ((hθ1 z hz).trans_lt hθ) e
        obtain ⟨q', -, huniq⟩ := hlines (M z) (hMstrip z) hmem
        refine hq ((huniq q ⟨m, by simp only [hM]; linarith⟩).trans
          (huniq p ⟨j + k - l, ?_⟩).symm)
        simp only [hM]
        push_cast
        rw [add_right_inj, div_eq_iff Real.two_pi_pos.ne']
        linarith
    rw [hset]
    refine (Set.toFinite {q | q ≠ p}).isClosed_biUnion fun q _ => ((IsCompact.image ?_
      hband.contMDiff.continuous).isClosed)
    refine hT'.of_isClosed_subset ?_ inter_subset_left
    refine (FloerAnalysis.Isotopy.isClosed_cutTriangle hC _ _).inter
      (Int.isClosedEmbedding_coe_real.isClosed_range.preimage ?_)
    have hγc : ∀ q, Continuous fun z : ℝ × ℝ => gam q (κ z.2) := fun q =>
      continuous_iff_continuousAt.2 fun z => (hsm q (κ z.2) (hψmem _)).continuousAt.comp
        (x := z) (f := fun z : ℝ × ℝ => κ z.2) (hκs.continuous.comp continuous_snd).continuousAt
    exact ((continuous_fst.div_const _).add (hγc p)).sub (hγc q)

end FloerTheory.NegativeDefinite

end
