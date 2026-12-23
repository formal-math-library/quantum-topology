/-
A tube pushed across a square in a window of its angle.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Periodic
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Crossing
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.TubeSystem
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.IsotopicTubes

/-!
# Pushing a tube across a square

In a set containing an embedded thickened square, a tube which runs in the square over the line
`y = -3`, and meets it nowhere else, is isotopic to the tube which runs there over the graph of
`slideGraph`.

## Main definitions

* `HandleCalculus.slideArc v`: the arc over the graph pushed to the height `v`.

## Main results

* `HandleCalculus.two_le_norm_slideArc`: the last arc keeps the distance two from the axis.
* `HandleCalculus.areIsotopicTubes_of_square`: the isotopy.
-/

noncomputable section

open Set Filter Function HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus

/-- The arc over the graph of `slideGraph` pushed to the part `v` of its height, at the angle
`x / 16` and the normal coordinate `w`. -/
def slideArc (v : ℝ) (p : ℝ × ℂ) : ℂ × ℝ :=
  (((16 * p.1 : ℝ) : ℂ) + ((-3 + v * (slideGraph (16 * p.1) + 3) + p.2.re / 8 : ℝ) : ℂ) * Complex.I,
    p.2.im / 8)

/-- The thickened square is open. -/
theorem isOpen_crossingDomain : IsOpen crossingDomain := by
  have hre : Continuous fun p : ℂ × ℝ => |p.1.re| := by fun_prop
  have him : Continuous fun p : ℂ × ℝ => |p.1.im| := by fun_prop
  have hq : Continuous fun p : ℂ × ℝ => |p.2| := by fun_prop
  exact (isOpen_lt hre continuous_const).inter
    ((isOpen_lt him continuous_const).inter (isOpen_lt hq continuous_const))

/-- The abscissa of the arc. -/
theorem slideArc_re (v : ℝ) (p : ℝ × ℂ) : (slideArc v p).1.re = 16 * p.1 := by
  simp [slideArc]

/-- The ordinate of the arc. -/
theorem slideArc_im (v : ℝ) (p : ℝ × ℂ) :
    (slideArc v p).1.im = -3 + v * (slideGraph (16 * p.1) + 3) + p.2.re / 8 := by
  simp [slideArc]

/-- At time zero the arc is the straight piece. -/
theorem slideArc_zero (p : ℝ × ℂ) :
    slideArc 0 p = ((⟨16 * p.1, -3 + p.2.re / 8⟩ : ℂ), p.2.im / 8) :=
  Prod.ext (Complex.ext (by simp [slideArc]) (by simp [slideArc])) rfl

/-- At time one the arc runs over the graph of the detour. -/
theorem slideArc_one (p : ℝ × ℂ) :
    slideArc 1 p = ((⟨16 * p.1, slideGraph (16 * p.1) + p.2.re / 8⟩ : ℂ), p.2.im / 8) :=
  Prod.ext (Complex.ext (by simp [slideArc]) (by simp [slideArc])) rfl

/-- The detour keeps within height three. -/
theorem abs_slideGraph_le (x : ℝ) : |slideGraph x| ≤ 3 := by
  have h0 := Real.smoothTransition.nonneg ((9 - x ^ 2) / 5)
  have h1 := Real.smoothTransition.le_one ((9 - x ^ 2) / 5)
  rw [slideGraph, abs_le]
  constructor <;> linarith

/-- Beyond three the detour is the straight line. -/
theorem slideGraph_of_three_le {x : ℝ} (h : 3 ≤ |x|) : slideGraph x = -3 := by
  rw [slideGraph, Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs x]),
    mul_zero, add_zero]

/-- The arcs lie in the square. -/
theorem slideArc_mem {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : |t| < 1 / 2) {w : ℂ}
    (hw : ‖w‖ ≤ 1) : slideArc v (t, w) ∈ crossingDomain := by
  have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  have him := abs_le.1 ((Complex.abs_im_le_norm w).trans hw)
  have hg := abs_le.1 (abs_slideGraph_le (16 * t))
  refine ⟨?_, ?_, ?_⟩
  · rw [slideArc_re, abs_mul]
    norm_num
    linarith
  · rw [slideArc_im, abs_lt]
    constructor <;> nlinarith [hv.1, hv.2]
  · show |w.im / 8| < 1
    rw [abs_lt]
    constructor <;> linarith

/-- The last arc keeps the distance two from the axis. -/
theorem two_le_norm_slideArc (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) : 2 ≤ ‖(slideArc 1 (t, w)).1‖ := by
  rcases le_or_gt 2 |16 * t| with h | h
  · exact h.trans (by simpa [slideArc_re] using Complex.abs_re_le_norm (slideArc 1 (t, w)).1)
  · have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
    refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    rw [slideArc_im, slideGraph,
      Real.smoothTransition.one_of_one_le (by nlinarith [abs_lt.1 h] : 1 ≤ (9 - (16 * t) ^ 2) / 5)]
    linarith

/-- The arcs are smooth in the height and the point together. -/
theorem contDiff_slideArc : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℂ => slideArc z.1 z.2 := by
  have hx : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℂ => 16 * z.2.1 :=
    contDiff_const.mul (contDiff_fst.comp contDiff_snd)
  have hg : ContDiff ℝ ∞ slideGraph := contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const 5)))
  have hw : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℂ => z.2.2 := contDiff_snd.comp contDiff_snd
  exact ((Complex.ofRealCLM.contDiff.comp hx).add ((Complex.ofRealCLM.contDiff.comp
    ((contDiff_const.add (contDiff_fst.mul ((hg.comp hx).add contDiff_const))).add
      ((Complex.reCLM.contDiff.comp hw).div_const 8))).mul contDiff_const)).prodMk
    ((Complex.imCLM.contDiff.comp hw).div_const 8)

/-- The point and the normal coordinate are read from the arc. -/
theorem exists_slideArc_leftInverse (v : ℝ) :
    ∃ K : ℂ × ℝ → ℝ × ℂ, ContDiff ℝ ∞ K ∧ ∀ p, K (slideArc v p) = p := by
  refine ⟨fun z => (z.1.re / 16,
    ((8 * (z.1.im - (-3 + v * (slideGraph z.1.re + 3))) : ℝ) : ℂ) +
      ((8 * z.2 : ℝ) : ℂ) * Complex.I), ?_, fun p => ?_⟩
  · have hg : ContDiff ℝ ∞ slideGraph := contDiff_const.add (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const 5)))
    have hr : ContDiff ℝ ∞ fun z : ℂ × ℝ => z.1.re := Complex.reCLM.contDiff.comp contDiff_fst
    exact (hr.div_const 16).prodMk ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
      ((Complex.imCLM.contDiff.comp contDiff_fst).sub (contDiff_const.add
        (contDiff_const.mul ((hg.comp hr).add contDiff_const)))))).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)).mul contDiff_const))
  · refine Prod.ext (by simp [slideArc_re]) (Complex.ext ?_ ?_)
    · simp [slideArc_re, slideArc_im]
      ring
    · simp [slideArc]
      ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {S : Set M}

omit [IsManifold (𝓡 4) ∞ M] in
/-- A tube over the line in an embedded square, and elsewhere off it, is isotopic to the tube over
the graph. -/
theorem areIsotopicTubes_of_square {Ξ : ℂ × ℝ → M}
    (hs : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞ Ξ crossingDomain) (hinj : InjOn Ξ crossingDomain)
    (himm : ∀ p ∈ crossingDomain, Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) Ξ p))
    (hmem : MapsTo Ξ crossingDomain S) {T T' : ℝ × ℂ → M}
    (hT : IsTubeSystem S fun _ : Fin 1 => T) (hper : ∀ t w, T' (t + 2 * Real.pi, w) = T' (t, w))
    {g : ℂ → ℂ} (hg : ContDiff ℝ ∞ g) (hgi : Injective g)
    (hgd : ∀ w, Injective (fderiv ℝ g w)) (hg1 : ∀ w, ‖g w‖ ≤ 1)
    (hwin : ∀ s w, T (s, w) ∈ Ξ '' crossingDomain →
      ∃ (x : ℝ) (k : ℤ), |x| < 8 ∧ s = x / 16 + k * (2 * Real.pi))
    (hline : ∀ t w, |t| < 1 / 2 → T (t, w) = Ξ (slideArc 0 (t, g w)))
    (hgraph : ∀ t w, |t| < 1 / 2 → T' (t, w) = Ξ (slideArc 1 (t, g w)))
    (hout : ∀ s w, (∀ k : ℤ, 4 / 16 ≤ |s - k * (2 * Real.pi)|) → T' (s, w) = T (s, w)) :
    AreIsotopicTubes S (fun _ : Fin 1 => T) (fun _ : Fin 1 => T') := by
  have hπ := Real.pi_gt_three
  have hTper : ∀ t w, T (t + 2 * Real.pi, w) = T (t, w) := hT.periodic 0
  set σ := Real.smoothTransition
  have hσ : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  set F : ℝ → ℝ × ℂ → M :=
    fun u p => if |p.1| < 1 / 2 then Ξ (slideArc (σ u) (p.1, g p.2)) else T p with hF
  set H : ℝ → ℝ × ℂ → M := fun u => periodize (F u) with hH
  have hrep : ∀ {t : ℝ}, t ∈ Ioc (-Real.pi) Real.pi → ∀ (n : ℤ) u w,
      H u (t + n * (2 * Real.pi), w) = F u (t, w) := fun ht n u w => periodize_eq _ n ht w
  have hlt : ∀ {t : ℝ}, |t| < 1 / 2 → t ∈ Ioc (-Real.pi) Real.pi := fun {t} ht =>
    ⟨by linarith [(abs_lt.1 ht).1], by linarith [(abs_lt.1 ht).2]⟩
  have hfar : ∀ {t : ℝ}, t ∈ Ioc (-Real.pi) Real.pi → 1 / 4 ≤ |t| → ∀ (n k : ℤ),
      4 / 16 ≤ |t + n * (2 * Real.pi) - k * (2 * Real.pi)| := by
    intro t ht h n k
    rcases eq_or_ne n k with rfl | hne
    · rw [add_sub_cancel_right]
      linarith
    · have h1 : (1 : ℝ) ≤ |((n - k : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne)
      have h2 := abs_sub_abs_le_abs_sub (((n - k : ℤ) : ℝ) * (2 * Real.pi)) (-t)
      rw [abs_mul, abs_of_pos Real.two_pi_pos, abs_neg] at h2
      have h3 : |t| ≤ Real.pi := abs_le.2 ⟨ht.1.le, ht.2⟩
      have h4 : ((n - k : ℤ) : ℝ) * (2 * Real.pi) - -t =
          t + n * (2 * Real.pi) - k * (2 * Real.pi) := by push_cast; ring
      rw [h4] at h2
      nlinarith [mul_le_mul_of_nonneg_right h1 Real.two_pi_pos.le]
  -- off the middle of the window nothing moves
  have houtH : ∀ u (q : ℝ × ℂ), Real.cos q.1 < Real.cos (1 / 4) → H u q = T q := by
    intro u q hq
    obtain ⟨t, n, ht, e⟩ := exists_eq_add_int q.1
    obtain ⟨s, w⟩ := q
    obtain rfl : s = t + n * (2 * Real.pi) := e
    rw [hrep ht, apply_add_int hTper n t w]
    by_cases hw : |t| < 1 / 2
    · have h4 : 1 / 4 < |t| := by
        by_contra! hle
        have := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg t) (by linarith) hle
        rw [Real.cos_abs] at this
        rw [Real.cos_add_int_mul_two_pi] at hq
        linarith
      rw [hF, hline t w hw]
      simp only [if_pos hw]
      congr 1
      refine Prod.ext (Complex.ext ?_ ?_) rfl
      · rw [slideArc_re, slideArc_re]
      · rw [slideArc_im, slideArc_im,
          slideGraph_of_three_le (show 3 ≤ |16 * t| by rw [abs_mul]; norm_num; linarith)]
        ring
    · rw [hF]
      simp only [if_neg hw]
  -- about a point of the window
  have hinH : ∀ {s t : ℝ} {n : ℤ}, s = t + n * (2 * Real.pi) → |t| < 1 / 2 →
      ∀ᶠ s' in 𝓝 s, |s' - n * (2 * Real.pi)| < 1 / 2 ∧ ∀ u w,
        H u (s', w) = Ξ (slideArc (σ u) (s' - n * (2 * Real.pi), g w)) := by
    intro s t n hs ht
    have hc : ContinuousAt (fun s' : ℝ => |s' - n * (2 * Real.pi)|) s :=
      ((continuous_id.sub continuous_const).abs).continuousAt
    filter_upwards [hc.eventually_lt continuousAt_const
      (by rw [hs, add_sub_cancel_right]; exact ht)] with s' h'
    refine ⟨h', fun u w => ?_⟩
    have e := hrep (hlt h') n u w
    rw [sub_add_cancel] at e
    rw [e, hF]
    simp only [if_pos h']
  have hcd := isOpen_crossingDomain
  have hsplit : ∀ q : ℝ × ℂ, (∃ t, ∃ n : ℤ, q.1 = t + n * (2 * Real.pi) ∧ |t| < 1 / 2) ∨
      Real.cos q.1 < Real.cos (1 / 4) := by
    intro q
    obtain ⟨t, n, ht, e⟩ := exists_eq_add_int q.1
    by_cases hw : |t| < 1 / 2
    · exact .inl ⟨t, n, e, hw⟩
    · rw [e, Real.cos_add_int_mul_two_pi, ← Real.cos_abs t]
      exact .inr (Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num) (abs_le.2 ⟨ht.1.le, ht.2⟩)
        (by linarith [not_lt.1 hw]))
  have hsmooth : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞
      fun q : ℝ × ℝ × ℂ => H q.1 q.2 := fun q => by
    rcases hsplit q.2 with ⟨t, n, e, ht⟩ | hc
    · set L : ℝ × ℝ × ℂ → ℂ × ℝ :=
        fun z => slideArc (σ z.1) (z.2.1 - n * (2 * Real.pi), g z.2.2)
      have h0 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℝ × ℝ × ℂ) ∞
          fun z : ℝ × ℝ × ℂ => (σ z.1, z.2.1 - n * (2 * Real.pi), g z.2.2) :=
        (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk_space
          (((contMDiff_fst.comp contMDiff_snd).sub contMDiff_const).prodMk_space
            (hg.contMDiff.comp (contMDiff_snd.comp contMDiff_snd)))
      have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℂ × ℝ) ∞ L :=
        contDiff_slideArc.contMDiff.comp h0
      have hm : L q ∈ crossingDomain :=
        slideArc_mem (hσ _) (by rw [e, add_sub_cancel_right]; exact ht) (hg1 _)
      refine ((hs.contMDiffAt (hcd.mem_nhds hm)).comp q (h1 q)).congr_of_eventuallyEq ?_
      filter_upwards [((continuous_fst.comp continuous_snd).tendsto q).eventually (hinH e ht)]
        with z hz
      exact hz.2 z.1 z.2.2
    · refine ((hT.contMDiff 0).comp contMDiff_snd q).congr_of_eventuallyEq ?_
      filter_upwards [((Real.continuous_cos.comp (continuous_fst.comp continuous_snd)).tendsto
        q).eventually (eventually_lt_nhds hc)] with z hz
      exact houtH z.1 z.2 hz
  have himmH : ∀ u p, Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (H u) p) := by
    intro u p
    rcases hsplit p with ⟨t, n, e, ht⟩ | hc
    · set L : ℝ × ℂ → ℂ × ℝ := fun z => slideArc (σ u) (z.1 - n * (2 * Real.pi), g z.2)
      have hev : H u =ᶠ[𝓝 p] Ξ ∘ L := by
        filter_upwards [(continuous_fst.tendsto p).eventually (hinH e ht)] with z hz
        exact hz.2 u z.2
      have hm : L p ∈ crossingDomain :=
        slideArc_mem (hσ _) (by rw [e, add_sub_cancel_right]; exact ht) (hg1 _)
      have hL : ContDiff ℝ ∞ L := contDiff_slideArc.comp (contDiff_const.prodMk
        ((contDiff_fst.sub contDiff_const).prodMk (hg.comp contDiff_snd)))
      have hLi : Injective (fderiv ℝ L p) := by
        obtain ⟨K, hK, hKL⟩ := exists_slideArc_leftInverse (σ u)
        have h2 : HasFDerivAt (K ∘ L)
            ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ g p.2)) p := by
          rw [show K ∘ L = fun z => (z.1 - n * (2 * Real.pi), g z.2) from funext fun z => hKL _]
          exact ((hasFDerivAt_id (𝕜 := ℝ) p.1).sub_const _).prodMap p
            (hg.differentiable (by simp) p.2).hasFDerivAt
        have h3 := ((hK.differentiable (by simp) (L p)).hasFDerivAt.comp p
          (hL.differentiable (by simp) p).hasFDerivAt).unique h2
        intro a b hab
        refine ((injective_id (α := ℝ)).prodMap (hgd p.2)) ?_
        have := congrArg (fderiv ℝ K (L p)) hab
        rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, h3] at this
      have h : Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 4) (Ξ ∘ L) p) := by
        rw [mfderiv_comp p ((hs.contMDiffAt (hcd.mem_nhds hm)).mdifferentiableAt (by simp))
          (hL.contMDiff.mdifferentiableAt (n := ∞) (by simp)), mfderiv_eq_fderiv]
        exact (himm _ hm).comp hLi
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
      rw [hev.mfderiv_eq]
      exact h
    · have hev : H u =ᶠ[𝓝 p] T := by
        filter_upwards [((Real.continuous_cos.comp continuous_fst).tendsto p).eventually
          (eventually_lt_nhds hc)] with z hz
        exact houtH u z hz
      rw [hev.mfderiv_eq]
      exact hT.mfderiv_injective 0 p
  have hwint : ∀ {t : ℝ}, t ∈ Ioc (-Real.pi) Real.pi → ∀ w,
      T (t, w) ∈ Ξ '' crossingDomain → |t| < 1 / 2 := by
    intro t ht w h
    obtain ⟨x, k, hx, e⟩ := hwin t w h
    have hx' : |x / 16| < 1 / 2 := by rw [abs_div]; norm_num; linarith
    obtain rfl : k = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hne
      have h2 : |(k : ℝ) * (2 * Real.pi)| ≤ |t| + |x / 16| := by
        rw [show (k : ℝ) * (2 * Real.pi) = t - x / 16 by linarith]
        exact abs_sub _ _
      rw [abs_mul, abs_of_pos Real.two_pi_pos] at h2
      have h3 : |t| ≤ Real.pi := abs_le.2 ⟨ht.1.le, ht.2⟩
      nlinarith [mul_le_mul_of_nonneg_right h1 Real.two_pi_pos.le]
    rw [e]
    simpa using hx'
  refine ⟨fun u _ => H u, fun _ => hsmooth, fun u => ?_, ?_, ?_⟩
  · refine ⟨fun _ => ?_, fun _ t w => periodize_add _ t w, fun _ => himmH u, ?_, ?_⟩
    · exact hsmooth.comp (contMDiff_const.prodMk contMDiff_id)
    · intro i j s s' w w' heq
      refine ⟨Subsingleton.elim _ _, ?_⟩
      obtain ⟨t, n, ht, rfl⟩ := exists_eq_add_int s
      obtain ⟨t', n', ht', rfl⟩ := exists_eq_add_int s'
      simp only [hrep ht, hrep ht'] at heq
      simp only [hF] at heq
      by_cases hw : |t| < 1 / 2 <;> by_cases hw' : |t'| < 1 / 2 <;>
        simp only [hw, hw', if_true, if_false] at heq
      · obtain ⟨K, -, hK⟩ := exists_slideArc_leftInverse (σ u)
        have e := congrArg K
          (hinj (slideArc_mem (hσ u) hw (hg1 w)) (slideArc_mem (hσ u) hw' (hg1 w')) heq)
        rw [hK, hK, Prod.mk.injEq] at e
        exact ⟨hgi e.2, n - n', by rw [e.1]; push_cast; ring⟩
      · exact absurd (hwint ht' w' ⟨_, slideArc_mem (hσ u) hw (hg1 w), heq⟩) hw'
      · exact absurd (hwint ht w ⟨_, slideArc_mem (hσ u) hw' (hg1 w'), heq.symm⟩) hw
      · obtain ⟨-, e, k, hk⟩ := hT.injective 0 0 t t' w w' heq
        exact ⟨e, k + (n - n'), by push_cast; linarith⟩
    · rintro i ⟨s, w⟩
      obtain ⟨t, n, ht, rfl⟩ := exists_eq_add_int s
      show H u _ ∈ S
      rw [hrep ht]
      simp only [hF]
      split_ifs with hw
      exacts [hmem (slideArc_mem (hσ u) hw (hg1 w)), hT.mem 0 _]
  · refine funext fun _ => funext fun ⟨s, w⟩ => ?_
    obtain ⟨t, n, ht, rfl⟩ := exists_eq_add_int s
    show H 0 _ = _
    rw [hrep ht, apply_add_int hTper n t w]
    simp only [hF, σ, Real.smoothTransition.zero]
    split_ifs with hw
    exacts [(hline t w hw).symm, rfl]
  · refine funext fun _ => funext fun ⟨s, w⟩ => ?_
    obtain ⟨t, n, ht, rfl⟩ := exists_eq_add_int s
    show H 1 _ = _
    rw [hrep ht]
    simp only [hF, σ, Real.smoothTransition.one]
    split_ifs with hw
    · rw [apply_add_int hper n t w, hgraph t w hw]
    · rw [hout _ w (hfar ht (by linarith [not_lt.1 hw]) n), apply_add_int hTper n t w]

end HandleCalculus

end
