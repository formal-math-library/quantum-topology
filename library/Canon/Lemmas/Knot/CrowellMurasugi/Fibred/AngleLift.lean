/-
A circle-valued function outside a solid torus that turns once around the meridian, written as
the meridian angle plus a periodic function.
-/
import Canon.Lemmas.Knot.CrowellMurasugi.Fibred.AngleBlend
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The angle outside a solid torus

Let `G` be a function on `ℝ × ℂ`, `2π`-periodic in the first variable, of modulus one and
continuous for `‖w‖ ≥ 1`, that turns once along the meridian.  Outside the solid torus it is
`e ^ (i (k t + U)) w / ‖w‖` for an integer `k` and a periodic function `U`.  If in the coordinates
`(t, log w)` it is smooth up to the boundary and its angle has non-zero differential along the
boundary torus, then this is so on all tori near the boundary.

## Main results

* `Knot.exists_angle_lift`: the function `U`.
* `Knot.exists_angleBound`: the thickness of the collar.
* `Knot.exists_angleCap`: the extension of `G` over the solid torus.
-/

open scoped ContDiff ComplexConjugate Topology
open Set Filter

noncomputable section

namespace Knot

variable {G : ℝ × ℂ → ℂ}

/-- The angle of a real exponent is the exponent, in the principal range. -/
theorem eq_im_log_exp {x : ℝ} (h : -Real.pi < x) (h' : x < Real.pi) :
    x = (Complex.log (Complex.exp (x * Complex.I))).im := by
  rw [Complex.log_exp (by simpa using h) (by simpa using h'.le)]
  simp

/-- **The angle outside a solid torus.**  The function `U` with
`G = e ^ (i (k t + U)) w / ‖w‖`. -/
theorem exists_angle_lift (hper : ∀ t w, G (t + 2 * Real.pi, w) = G (t, w))
    (hc : ContinuousOn G {p | 1 ≤ ‖p.2‖}) (h1 : ∀ p : ℝ × ℂ, 1 ≤ ‖p.2‖ → ‖G p‖ = 1)
    (hs : ContDiffOn ℝ ∞ G {p | 1 < ‖p.2‖})
    (hdeg : ∃ θ : ℝ → ℝ, Continuous θ ∧ θ (2 * Real.pi) = θ 0 + 2 * Real.pi ∧
      ∀ s : ℝ, G (0, Complex.exp (s * Complex.I)) = Complex.exp (θ s * Complex.I)) :
    ∃ (k : ℤ) (U : ℝ × ℂ → ℝ), ContDiffOn ℝ ∞ U {p | 1 < ‖p.2‖} ∧
      (∀ t w, 1 < ‖w‖ → U (t + 2 * Real.pi, w) = U (t, w)) ∧
      ∀ p : ℝ × ℂ, 1 < ‖p.2‖ →
        G p = Complex.exp ((k * p.1 + U p : ℝ) * Complex.I) * (‖p.2‖⁻¹ • p.2) := by
  -- the lift in logarithmic coordinates
  set π' : ℝ × ℂ → ℝ × ℂ := fun x =>
    (x.1, Complex.exp ((max x.2.re 0 : ℝ) + x.2.im * Complex.I)) with hπ
  have hπn : ∀ x, 1 ≤ ‖(π' x).2‖ := fun x => by
    simp [hπ, Complex.norm_exp]
  have hπe : ∀ x : ℝ × ℂ, 0 ≤ x.2.re → π' x = (x.1, Complex.exp x.2) := fun x hx => by
    simp only [hπ, max_eq_left hx, Complex.re_add_im]
  have hπc : Continuous π' := by fun_prop
  set g : C(ℝ × ℂ, Circle) := ⟨fun x => ⟨G (π' x), mem_sphere_zero_iff_norm.2 (h1 _ (hπn x))⟩,
    (hc.comp_continuous hπc hπn).subtype_mk _⟩ with hg
  obtain ⟨ψ, ⟨-, hψ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g (0, 0)
    (Complex.arg (g (0, 0))) (Circle.exp_arg _)
  have hlift : ∀ x, Circle.exp (ψ x) = g x := congrFun hψ
  have hlift' : ∀ x : ℝ × ℂ, 0 ≤ x.2.re →
      G (x.1, Complex.exp x.2) = Complex.exp (ψ x * Complex.I) := fun x hx => by
    rw [← hπe x hx, ← Circle.coe_exp, hlift x]
    rfl
  -- the periods
  have hshift : ∀ c : ℝ × ℂ, (∀ x, g (x + c) = g x) →
      ∃ D : ℝ, (∃ k : ℤ, D = k * (2 * Real.pi)) ∧ ∀ x, ψ (x + c) = ψ x + D := fun c hgc => by
    have h0 : Circle.exp (ψ c - ψ 0) = 1 := by
      have h := hlift c
      rw [show g c = g 0 by simpa using hgc 0, ← hlift 0] at h
      rw [Circle.exp_sub, h, div_self']
    refine ⟨ψ c - ψ 0, Circle.exp_eq_one.1 h0, fun x => ?_⟩
    have h := Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun x => ψ (x + c))
      (g₂ := fun x => ψ x + (ψ c - ψ 0)) (by fun_prop) (by fun_prop) (funext fun x => by
        simp only [Function.comp_apply, Circle.exp_add, h0, mul_one, hlift, hgc]) 0 (by simp)
    exact congrFun h x
  have hπt : ∀ x, g (x + (2 * Real.pi, 0)) = g x := fun x => Circle.ext (by
    change G (π' (x + (2 * Real.pi, 0))) = G (π' x)
    simp only [hπ, Prod.fst_add, Prod.snd_add, add_zero]
    exact hper _ _)
  have hπz : ∀ x, g (x + (0, 2 * Real.pi * Complex.I)) = g x := fun x => Circle.ext (by
    have he : π' (x + (0, 2 * Real.pi * Complex.I)) = π' x := by
      simp only [hπ, Prod.fst_add, add_zero, Prod.snd_add]
      refine Prod.ext rfl (Complex.exp_eq_exp_iff_exists_int.2 ⟨1, ?_⟩)
      simp
      ring
    change G (π' (x + (0, 2 * Real.pi * Complex.I))) = G (π' x)
    rw [he])
  obtain ⟨D₁, ⟨k, hk⟩, hD₁⟩ := hshift _ hπt
  obtain ⟨D₂, -, hD₂⟩ := hshift _ hπz
  have hD₂' : D₂ = 2 * Real.pi := by
    obtain ⟨θ, hθ, hθd, hθe⟩ := hdeg
    have hmer : ∀ s : ℝ, Circle.exp (ψ (0, s * Complex.I)) = Circle.exp (θ s) := fun s => by
      refine Circle.ext ?_
      rw [Circle.coe_exp, Circle.coe_exp, ← hlift' (0, s * Complex.I) (by simp), ← hθe]
    have h0 : Circle.exp (θ 0 - ψ (0, 0)) = 1 := by
      have := hmer 0
      simp only [Complex.ofReal_zero, zero_mul] at this
      rw [Circle.exp_sub, this, div_self']
    have h := congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := θ)
      (g₂ := fun s => ψ (0, s * Complex.I) + (θ 0 - ψ (0, 0))) hθ (by fun_prop) (funext fun s => by
        simp only [Function.comp_apply, Circle.exp_add, h0, mul_one, hmer]) 0 (by simp))
      (2 * Real.pi)
    have h2 := hD₂ (0, 0)
    simp only [Prod.mk_add_mk, zero_add] at h2
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat] at h
    linarith
  -- the periodic part
  set U₀ : ℝ × ℂ → ℝ := fun x => ψ x - x.2.im - k * x.1 with hU₀
  have hU₀z : ∀ (t : ℝ) (ζ : ℂ) (m : ℤ),
      U₀ (t, ζ + m * (2 * Real.pi * Complex.I)) = U₀ (t, ζ) := fun t ζ m => by
    have hp : Function.Periodic (fun z : ℂ => U₀ (t, z)) (2 * Real.pi * Complex.I) := fun z => by
      have := hD₂ (t, z)
      simp only [Prod.mk_add_mk, add_zero] at this
      simp [hU₀, this, hD₂']
    exact hp.int_mul m ζ
  set U : ℝ × ℂ → ℝ := fun p => U₀ (p.1, Complex.log p.2) with hU
  have hGU : ∀ p : ℝ × ℂ, 1 < ‖p.2‖ →
      G p = Complex.exp ((k * p.1 + U p : ℝ) * Complex.I) * (‖p.2‖⁻¹ • p.2) := fun p hp => by
    have hne : p.2 ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hp)
    have hre : 0 ≤ (Complex.log p.2).re := by
      rw [Complex.log_re]
      exact Real.log_nonneg hp.le
    have h := hlift' (p.1, Complex.log p.2) hre
    rw [Complex.exp_log hne] at h
    have hdir : ((‖p.2‖⁻¹ : ℝ) • p.2) = Complex.exp ((Complex.log p.2).im * Complex.I) := by
      rw [Complex.log_im, inv_smul_eq_iff₀ (norm_ne_zero_iff.2 hne), Complex.real_smul,
        Complex.norm_mul_exp_arg_mul_I]
    rw [hdir, ← Complex.exp_add, h]
    congr 1
    simp [hU, hU₀]
    ring
  refine ⟨k, U, ?_, fun t w _ => ?_, hGU⟩
  · intro p₀ hp₀
    have hp₀' : (1 : ℝ) < ‖p₀.2‖ := hp₀
    have hne : p₀.2 ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hp₀')
    have hopen : IsOpen {p : ℝ × ℂ | 1 < ‖p.2‖} := isOpen_lt continuous_const continuous_snd.norm
    -- continuity
    have hcU : ContinuousAt U p₀ := by
      have hcont : ContinuousAt (fun p : ℝ × ℂ =>
          U₀ (p.1, Complex.log (p.2 / p₀.2) + Complex.log p₀.2)) p₀ := by
        refine Continuous.continuousAt (by fun_prop : Continuous U₀) |>.comp
          (continuousAt_fst.prodMk ((ContinuousAt.comp (g := Complex.log) ?_
            (continuousAt_snd.div_const _)).add continuousAt_const))
        simpa [hne] using continuousAt_clog Complex.one_mem_slitPlane
      refine hcont.congr ?_
      filter_upwards [hopen.mem_nhds hp₀] with p hp
      have hpne : p.2 ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans (show (1 : ℝ) < ‖p.2‖ from hp))
      have he : Complex.exp (Complex.log (p.2 / p₀.2) + Complex.log p₀.2) =
          Complex.exp (Complex.log p.2) := by
        rw [Complex.exp_add, Complex.exp_log (div_ne_zero hpne hne), Complex.exp_log hne,
          Complex.exp_log hpne, div_mul_cancel₀ _ hne]
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
      rw [hm]
      exact hU₀z _ _ _
    set H : ℝ × ℂ → ℂ := fun p =>
      G p * Complex.exp (-(k * p.1 : ℝ) * Complex.I) * ((‖p.2‖ : ℂ) * p.2⁻¹) with hH
    have hHU : ∀ p : ℝ × ℂ, 1 < ‖p.2‖ → H p = Complex.exp (U p * Complex.I) := fun p hp => by
      have hpn : (‖p.2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (zero_lt_one.trans hp).ne'
      have hpne : p.2 ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hp)
      have he : Complex.exp ((k * p.1 + U p : ℝ) * Complex.I) *
          Complex.exp (-(k * p.1 : ℝ) * Complex.I) = Complex.exp (U p * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [hH, ← he]
      simp only [hGU p hp, Complex.real_smul, Complex.ofReal_inv]
      field_simp
    have hHs : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => Complex.log (H p / H p₀)) p₀ := by
      have hH1 : ContDiffAt ℝ ∞ H p₀ := by
        refine ((hs.contDiffAt (hopen.mem_nhds hp₀)).mul ?_).mul ?_
        · exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).neg.mul
            contDiff_const).cexp.contDiffAt
        · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p₀
            ((contDiffAt_norm ℝ hne).comp p₀ contDiffAt_snd)).mul (contDiffAt_snd.inv hne)
      refine ((Complex.contDiffAt_log (n := ∞) ?_).restrict_scalars ℝ).comp p₀ (hH1.div_const _)
      rw [div_self (by rw [hHU p₀ hp₀]; exact Complex.exp_ne_zero _)]
      exact Complex.one_mem_slitPlane
    refine ContDiffAt.contDiffWithinAt ((((contDiffAt_const (c := U p₀))).add
      (Complex.imCLM.contDiff.contDiffAt.comp p₀ hHs)).congr_of_eventuallyEq ?_)
    filter_upwards [hopen.mem_nhds hp₀,
      hcU (Metric.ball_mem_nhds _ Real.pi_pos)] with p hp hclose
    have hclose' : |U p - U p₀| < Real.pi := by simpa [Real.dist_eq] using hclose
    rw [Function.comp_apply, hHU p hp, hHU p₀ hp₀, ← Complex.exp_sub, ← sub_mul,
      ← Complex.ofReal_sub, Complex.imCLM_apply,
      ← eq_im_log_exp (abs_lt.1 hclose').1 (abs_lt.1 hclose').2]
    ring
  · have := hD₁ (t, Complex.log w)
    simp only [Prod.mk_add_mk, add_zero] at this
    simp [hU, hU₀, this, hk]
    ring

/-- **The thickness of the collar.**  If along the boundary torus the angle of `G` has non-zero
differential, it has on all tori of radius at most some `c > 1`. -/
theorem exists_angleBound (hper : ∀ t w, G (t + 2 * Real.pi, w) = G (t, w))
    (hb : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => G (q.1, Complex.exp q.2)) {q | 0 ≤ q.2.re})
    (hs : ContDiffOn ℝ ∞ G {p | 1 < ‖p.2‖})
    (htan : ∀ q : ℝ × ℂ, q.2.re = 0 → ∃ v : ℝ × ℂ, v.2.re = 0 ∧
      (conj (G (q.1, Complex.exp q.2)) *
        fderivWithin ℝ (fun q : ℝ × ℂ => G (q.1, Complex.exp q.2)) {q | 0 ≤ q.2.re} q v).im ≠ 0) :
    ∃ c : ℝ, 1 < c ∧ ∀ p : ℝ × ℂ, 1 < ‖p.2‖ → ‖p.2‖ ≤ c →
      (conj (G p) * fderiv ℝ G p (1, 0)).im ≠ 0 ∨
        (conj (G p) * fderiv ℝ G p (0, Complex.I * p.2)).im ≠ 0 := by
  set C : Set (ℝ × ℂ) := {q | 0 ≤ q.2.re} with hC
  set Ĝ : ℝ × ℂ → ℂ := fun q => G (q.1, Complex.exp q.2) with hĜ
  have hCu : UniqueDiffOn ℝ C := by
    refine uniqueDiffOn_convex ?_ ?_
    · exact convex_halfSpace_ge (Complex.reLm.comp (LinearMap.snd ℝ ℝ ℂ)).isLinear 0
    · have hsub : {q : ℝ × ℂ | 0 < q.2.re} ⊆ C := fun q (hq : 0 < q.2.re) =>
        show 0 ≤ q.2.re from hq.le
      refine ⟨(0, 1), interior_maximal hsub
        (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)) ?_⟩
      simp
  set a : ℝ × ℂ → ℝ × ℂ → ℝ := fun v q => (conj (Ĝ q) * fderivWithin ℝ Ĝ C q v).im with ha
  have hac : ∀ v, ContinuousOn (a v) C := fun v =>
    Complex.continuous_im.comp_continuousOn ((Complex.continuous_conj.comp_continuousOn
      hb.continuousOn).mul ((hb.continuousOn_fderivWithin hCu (by simp)).clm_apply
        continuousOn_const))
  set K : Set (ℝ × ℂ) := Icc (0 : ℝ) (2 * Real.pi) ×ˢ (Icc (0 : ℝ) 1 ×ℂ Icc (-Real.pi) Real.pi)
    with hK
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_Icc.reProdIm isCompact_Icc)
  have hKC : K ⊆ C := fun q hq => hq.2.1.1
  set Z : Set (ℝ × ℂ) := K ∩ {q | a (1, 0) q = 0 ∧ a (0, Complex.I) q = 0} with hZ
  have hZc : IsCompact Z := by
    refine hKc.of_isClosed_subset ?_ inter_subset_left
    have h1 := ((hac (1, 0)).mono hKC).preimage_isClosed_of_isClosed hKc.isClosed isClosed_singleton
      (t := {(0 : ℝ)})
    have h2 := ((hac (0, Complex.I)).mono hKC).preimage_isClosed_of_isClosed hKc.isClosed
      isClosed_singleton (t := {(0 : ℝ)})
    convert h1.inter h2 using 1
    ext p
    simp only [hZ, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
    tauto
  have h0 : (0 : ℝ) ∉ (fun q : ℝ × ℂ => q.2.re) '' Z := by
    rintro ⟨q, ⟨-, h1, h2⟩, hq⟩
    obtain ⟨v, hv, hne⟩ := htan q hq
    refine hne ?_
    have hv' : v = v.1 • ((1, 0) : ℝ × ℂ) + v.2.im • ((0, Complex.I) : ℝ × ℂ) := by
      refine Prod.ext (by simp) (Complex.ext ?_ ?_) <;> simp [hv]
    simp only [ha] at h1 h2
    rw [hv', map_add, map_smul, map_smul, mul_add, Complex.add_im, mul_smul_comm, mul_smul_comm,
      Complex.smul_im, Complex.smul_im, h1, h2]
    simp
  obtain ⟨ε, hε, hεZ⟩ := Metric.mem_nhds_iff.1
    ((hZc.image (Complex.continuous_re.comp continuous_snd)).isClosed.isOpen_compl.mem_nhds h0)
  refine ⟨Real.exp (min (ε / 2) 1), Real.one_lt_exp_iff.2 (by positivity), ?_⟩
  rintro ⟨t, w⟩ hw hwc
  obtain ⟨t', ht', hGt, hGdt⟩ := exists_periodic_representative hper t w
  simp only [hGt, hGdt]
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hne : w ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hw)
  set q : ℝ × ℂ := (t', Complex.log w) with hq
  have hre : q.2.re = Real.log ‖w‖ := Complex.log_re w
  have hpos : 0 < q.2.re := hre ▸ Real.log_pos hw
  have hle : q.2.re ≤ min (ε / 2) 1 :=
    hre ▸ (Real.log_le_iff_le_exp (zero_lt_one.trans hw)).2 hwc
  have hqK : q ∈ K := ⟨ht', ⟨⟨hpos.le, hle.trans (min_le_right _ _)⟩,
    ⟨(Complex.neg_pi_lt_log_im w).le, Complex.log_im_le_pi w⟩⟩⟩
  have hd : ∀ v : ℝ × ℂ, fderivWithin ℝ Ĝ C q v = fderiv ℝ G (t', w) (v.1, w * v.2) := fun v => by
    have hn : C ∈ 𝓝 q := mem_of_superset
      ((isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)).mem_nhds hpos)
      fun x hx => le_of_lt (show (0 : ℝ) < x.2.re from hx)
    have he : HasFDerivAt (fun q : ℝ × ℂ => (q.1, Complex.exp q.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod (w • ContinuousLinearMap.snd ℝ ℝ ℂ)) q := by
      refine hasFDerivAt_fst.prodMk ?_
      have := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ) (p := q)).cexp
      rwa [show Complex.exp q.2 = w from Complex.exp_log hne] at this
    have hG' : HasFDerivAt G (fderiv ℝ G (t', w)) (q.1, Complex.exp q.2) := by
      rw [show (q.1, Complex.exp q.2) = (t', w) by simp [hq, Complex.exp_log hne]]
      exact ((hs.contDiffAt ((isOpen_lt continuous_const continuous_snd.norm).mem_nhds
        (show 1 < ‖((t', w) : ℝ × ℂ).2‖ from hw))).differentiableAt (by simp)).hasFDerivAt
    rw [fderivWithin_of_mem_nhds hn, (show HasFDerivAt Ĝ _ q from hG'.comp q he).fderiv]
    simp
  have hqZ : q ∈ Z := by
    refine ⟨hqK, ?_, ?_⟩
    · change (conj (Ĝ q) * fderivWithin ℝ Ĝ C q (1, 0)).im = 0
      rw [hd]
      simpa [hĜ, hq, Complex.exp_log hne] using h1
    · change (conj (Ĝ q) * fderivWithin ℝ Ĝ C q (0, Complex.I)).im = 0
      rw [hd]
      simpa [hĜ, hq, Complex.exp_log hne, mul_comm Complex.I] using h2
  refine hεZ (show q.2.re ∈ Metric.ball 0 ε from ?_) ⟨q, hqZ, rfl⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hpos]
  linarith [min_le_left (ε / 2) 1]

/-- **Capping off.**  A periodic circle-valued function outside a solid torus that turns once
along the meridian, smooth up to the boundary with non-zero angular differential along it, agrees
from some radius `b` on with a smooth function of `ℝ × ℂ` that vanishes exactly on the core,
regularly, and whose angle has no critical point within the radius `c > b`. -/
theorem exists_angleCap (hper : ∀ t w, G (t + 2 * Real.pi, w) = G (t, w))
    (hc : ContinuousOn G {p | 1 ≤ ‖p.2‖}) (h1 : ∀ p : ℝ × ℂ, 1 ≤ ‖p.2‖ → ‖G p‖ = 1)
    (hs : ContDiffOn ℝ ∞ G {p | 1 < ‖p.2‖})
    (hdeg : ∃ θ : ℝ → ℝ, Continuous θ ∧ θ (2 * Real.pi) = θ 0 + 2 * Real.pi ∧
      ∀ s : ℝ, G (0, Complex.exp (s * Complex.I)) = Complex.exp (θ s * Complex.I))
    (hb : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => G (q.1, Complex.exp q.2)) {q | 0 ≤ q.2.re})
    (htan : ∀ q : ℝ × ℂ, q.2.re = 0 → ∃ v : ℝ × ℂ, v.2.re = 0 ∧
      (conj (G (q.1, Complex.exp q.2)) *
        fderivWithin ℝ (fun q : ℝ × ℂ => G (q.1, Complex.exp q.2)) {q | 0 ≤ q.2.re} q v).im ≠ 0) :
    ∃ (k : ℤ) (b c : ℝ) (F : ℝ × ℂ → ℂ), 1 < b ∧ b < c ∧ ContDiff ℝ ∞ F ∧
      (∀ t w, F (t + 2 * Real.pi, w) = F (t, w)) ∧ (∀ p, F p = 0 ↔ p.2 = 0) ∧
      (∀ t v, fderiv ℝ F (t, 0) v = Complex.exp ((k * t : ℝ) * Complex.I) * v.2) ∧
      (∀ p : ℝ × ℂ, b ≤ ‖p.2‖ → F p = G p) ∧
      ∀ p : ℝ × ℂ, p.2 ≠ 0 → ‖p.2‖ ≤ c → ∃ v, (conj (F p) * fderiv ℝ F p v).im ≠ 0 := by
  obtain ⟨k, U, hU, hUper, hGU⟩ := exists_angle_lift hper hc h1 hs hdeg
  obtain ⟨c, hc1, htan'⟩ := exists_angleBound hper hb hs htan
  have hopen : IsOpen {p : ℝ × ℂ | 1 < ‖p.2‖} := isOpen_lt continuous_const continuous_snd.norm
  have hdG : ∀ p : ℝ × ℂ, 1 < ‖p.2‖ → ∀ v, (conj (G p) * fderiv ℝ G p v).im =
      (k : ℝ) * v.1 + fderiv ℝ U p v + (conj p.2 * v.2).im / ‖p.2‖ ^ 2 := fun p hp v => by
    have hne : p.2 ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hp)
    have hev : G =ᶠ[𝓝 p] fun q =>
        Complex.exp ((k * q.1 + U q : ℝ) * Complex.I) * ((‖q.2‖⁻¹ : ℝ) * q.2) :=
      (hopen.eventually_mem hp).mono fun q hq => by rw [hGU q hq, Complex.real_smul]
    have hUd : DifferentiableAt ℝ U p :=
      (hU.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by simp)
    rw [hev.fderiv_eq, hev.self_of_nhds, im_conj_mul_fderiv_exp_mul (E := fun q => k * q.1 + U q)
      (s := fun w => ‖w‖⁻¹) ((differentiableAt_fst.const_mul (k : ℝ)).add hUd)
      (((contDiffAt_norm ℝ hne).differentiableAt (n := 1) one_ne_zero).inv
        (norm_ne_zero_iff.2 hne)) v]
    have h2 : HasFDerivAt (fun q : ℝ × ℂ => (k : ℝ) * q.1 + U q)
        ((k : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℂ + fderiv ℝ U p) p :=
      (hasFDerivAt_fst.const_mul (k : ℝ)).add hUd.hasFDerivAt
    rw [h2.fderiv]
    simp
    field_simp
  obtain ⟨b, F, hb1, hbc, hF, hFper, hF0, hFd, hFG, hFreg⟩ :=
    exists_angleBlend hc1 hU hUper fun p hp hpc => by
      refine (htan' p hp hpc).imp (fun h h' => h ?_) fun h h' => h ?_
      · rw [hdG p hp]
        simpa using h'
      · rw [hdG p hp]
        simp only [mul_zero, zero_add]
        have hI : (conj p.2 * (Complex.I * p.2)).im = ‖p.2‖ ^ 2 := by
          rw [mul_left_comm, Complex.conj_mul']
          simp [← Complex.ofReal_pow]
        rw [hI, div_self (pow_ne_zero 2 (zero_lt_one.trans hp).ne')]
        linarith
  exact ⟨k, b, c, F, hb1, hbc, hF, hFper, hF0, hFd,
    fun p hp => (hFG p hp).trans (hGU p (hb1.trans_le hp)).symm, hFreg⟩

end Knot
