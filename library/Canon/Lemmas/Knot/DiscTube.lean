/-
A tube of a knot extends over a disc that the knot bounds in the four-ball.
-/
import Canon.Lemmas.Analysis.CircleReparametrisation
import Canon.Lemmas.Analysis.DiscFrameExtension
import Canon.Lemmas.Analysis.DiscNormalFrame
import Canon.Lemmas.Knot.TubeCone
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Separation.Hausdorff

/-!
# Tubes over discs

A tube `T` of a knot extends, after some number of twists, to a tube of a disc that the knot
bounds in the four-ball and that leaves the ball transversally.

## Main result

* `Knot.Tube.exists_discTube`: the extended tube.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology InnerProductSpace Real

namespace Knot.Tube

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- An open set around the closed disc in the first factor of a product contains a thin
neighbourhood of it. -/
theorem exists_closedBall_prod_subset {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (h : ∀ z ∈ closedBall (0 : ℂ) 1, (z, (0 : ℂ)) ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) ε ⊆ U := by
  obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma (isCompact_closedBall (0 : ℂ) 1)
    isCompact_singleton hU (by rintro ⟨z, w⟩ ⟨hz, (rfl : w = 0)⟩; exact h z hz)
  obtain ⟨ε, hε, hεv⟩ := nhds_basis_closedBall.mem_iff.1 (hv.mem_nhds (h0 rfl))
  refine ⟨min ε 1, lt_min hε one_pos, min_le_right _ _, fun q hq => huv ⟨hu hq.1, hεv ?_⟩⟩
  exact closedBall_subset_closedBall (min_le_left _ _) hq.2

/-- The maps of `ℂ × ℂ` into four-space that are injective form an open set. -/
theorem isOpen_setOf_injective :
    IsOpen {A : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) | Injective A} :=
  ContinuousLinearMap.isOpen_injective

/-- Some twist of the framing of the tube extends to a normal frame of the disc. -/
theorem exists_twistedFrame (T : Tube K) {d : ℂ → EuclideanSpace ℝ (Fin 4)} (hd : ContDiff ℝ ∞ d)
    (hdd : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ d z))
    (hdK : ∀ θ : ℝ, d (Complex.exp (θ * Complex.I)) = K 0 θ)
    (hdout : ∀ z, ‖z‖ = 1 → 0 < ⟪d z, fderiv ℝ d z z⟫_ℝ) :
    ∃ (n : ℤ) (ν : ℂ → ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)), ContDiff ℝ ∞ ν ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Injective ((fderiv ℝ d z).coprod (ν z))) ∧
      ∀ (θ : ℝ) (b : ℂ), ∃ a : ℂ,
        fderiv ℝ (fun p => (T 0 p : EuclideanSpace ℝ (Fin 4))) (θ, 0)
            (0, Complex.exp (((n : ℝ) * θ : ℝ) * Complex.I) * b) =
          fderiv ℝ d (Complex.exp (θ * Complex.I)) a + ν (Complex.exp (θ * Complex.I)) b := by
  set f : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) := fun p => T 0 p with hf
  have hfs : ContDiff ℝ ∞ f := T.contDiff_coe 0
  have hfp : ∀ w, Periodic (fun t => f (t, w)) (2 * π) := fun w t =>
    congrArg Subtype.val (T.periodic 0 t w)
  have hf0 : ∀ θ, f (θ, 0) = d (Complex.exp (θ * Complex.I)) := fun θ => by
    rw [hdK]; exact congrArg Subtype.val (T.core 0 θ)
  have hdat : ∀ z, HasFDerivAt d (fderiv ℝ d z) z := fun z =>
    (hd.differentiable (by simp) z).hasFDerivAt
  have hfat : ∀ p, HasFDerivAt f (fderiv ℝ f p) p := fun p =>
    (hfs.differentiable (by simp) p).hasFDerivAt
  obtain ⟨ν, hν, hνi⟩ := PairPerp.exists_normalFrame_closedBall hd hdd
  -- the frame `(Dd, ν)`
  set J : ℂ → (ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)) := fun z => (fderiv ℝ d z).coprod (ν z) with hJ
  have hJi : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (J z) := hνi
  have hfin : Module.finrank ℝ (ℂ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    simp [Complex.finrank_real_complex]
  have hJinv : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ e : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4),
      (e : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)) = J z := fun z hz =>
    ⟨(LinearEquiv.ofInjectiveOfFinrankEq (J z : _ →ₗ[ℝ] _) (hJi z hz) hfin).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ => rfl⟩
  have hexp : ContDiff ℝ ∞ fun θ : ℝ => Complex.exp (θ * Complex.I) :=
    (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  have hcirc : ∀ θ : ℝ, Complex.exp (θ * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun θ =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I θ).le
  -- the differential of the tube in the disc direction, read in the normal frame
  set D₂ : ℝ → ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    fun θ => (fderiv ℝ f (θ, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ) with hD₂
  set M : ℝ → ℂ →L[ℝ] ℂ := fun θ => (ContinuousLinearMap.snd ℝ ℂ ℂ).comp
    ((ContinuousLinearMap.inverse (J (Complex.exp (θ * Complex.I)))).comp (D₂ θ)) with hM
  have hJM : ∀ θ b, ∃ a : ℂ, D₂ θ b = fderiv ℝ d (Complex.exp (θ * Complex.I)) a +
      ν (Complex.exp (θ * Complex.I)) (M θ b) := by
    intro θ b
    obtain ⟨e, he⟩ := hJinv _ (hcirc θ)
    refine ⟨(e.symm (D₂ θ b)).1, ?_⟩
    have h : J (Complex.exp (θ * Complex.I)) (e.symm (D₂ θ b)) = D₂ θ b := by
      rw [← he]; exact e.apply_symm_apply _
    have hM' : M θ b = (e.symm (D₂ θ b)).2 := by
      simp [M, ← he]
    rw [hM']
    exact h.symm
  have hMs : ContDiff ℝ ∞ M := by
    refine contDiff_const.clm_comp (ContDiff.clm_comp ?_ ?_)
    · refine contDiff_iff_contDiffAt.2 fun θ => ?_
      obtain ⟨e, he⟩ := hJinv _ (hcirc θ)
      refine ContDiffAt.comp (g := ContinuousLinearMap.inverse)
        (f := fun θ : ℝ => J (Complex.exp (θ * Complex.I))) θ ?_ ?_
      · rw [← he]; exact contDiffAt_map_inverse e
      · have e1 : (fun θ : ℝ => J (Complex.exp (θ * Complex.I))) = fun θ : ℝ =>
            (fderiv ℝ d (Complex.exp (θ * Complex.I))).comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
              (ν (Complex.exp (θ * Complex.I))).comp (ContinuousLinearMap.snd ℝ ℂ ℂ) :=
          funext fun θ => ContinuousLinearMap.ext fun p => by simp [J]
        rw [e1]
        exact ((((hd.fderiv_right (by simp)).comp hexp).clm_comp contDiff_const).add
          ((hν.comp hexp).clm_comp contDiff_const)).contDiffAt
    · exact ((hfs.fderiv_right (by simp)).comp (contDiff_id.prodMk contDiff_const)).clm_comp
        contDiff_const
  have hMp : Periodic M (2 * π) := by
    intro θ
    have h1 : Complex.exp ((θ + 2 * π : ℝ) * Complex.I) = Complex.exp (θ * Complex.I) := by
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have h2 : fderiv ℝ f (θ + 2 * π, 0) = fderiv ℝ f (θ, 0) := by
      have he : f = fun p => f (p + (2 * π, 0)) := funext fun p => by
        obtain ⟨t, w⟩ := p
        simpa using (hfp w t).symm
      conv_rhs => rw [he]
      rw [fderiv_comp_add_right]
      simp
    simp only [M, D₂, h1, h2]
  have hMi : ∀ θ, Injective (M θ) := by
    intro θ
    rw [injective_iff_map_eq_zero]
    intro b hb
    obtain ⟨a, ha⟩ := hJM θ b
    rw [hb, map_zero, add_zero] at ha
    set z := Complex.exp (θ * Complex.I)
    have hz1 : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hzne : z ≠ 0 := Complex.exp_ne_zero _
    have hfd : ∀ v, fderiv ℝ f (θ, 0) (v, 0) = v • fderiv ℝ d z (z * Complex.I) := by
      intro v
      have hl : HasDerivAt (fun s : ℝ => ((s, 0) : ℝ × ℂ)) (1, 0) θ :=
        (hasDerivAt_id θ).prodMk (hasDerivAt_const θ 0)
      have h1 := (hfat (θ, 0)).comp_hasDerivAt θ hl
      have h2 : HasDerivAt (fun s : ℝ => d (Complex.exp (s * Complex.I)))
          (fderiv ℝ d z (z * Complex.I)) θ := by
        refine (hdat z).comp_hasDerivAt θ ?_
        simpa [z] using ((hasDerivAt_id θ).ofReal_comp.mul_const Complex.I).cexp
      rw [show (f ∘ fun s : ℝ => ((s, 0) : ℝ × ℂ)) = fun s : ℝ => d (Complex.exp (s * Complex.I))
          from
        funext hf0] at h1
      rw [← h1.unique h2, ← map_smul]
      simp
    have hx : f (θ, 0) = d z := hf0 θ
    have htan : ⟪d z, fderiv ℝ d z (z * Complex.I)⟫_ℝ = 0 := by
      rw [← one_smul ℝ (fderiv ℝ d z (z * Complex.I)), ← hfd, ← hx]
      exact T.inner_coe_fderiv_coe 0 (θ, 0) (1, 0)
    -- the vector `a` is tangent to the circle
    set c := a / z
    have hac : a = c.re • z + c.im • (z * Complex.I) := by
      rw [Complex.real_smul, Complex.real_smul]
      calc a = c * z := (div_mul_cancel₀ a hzne).symm
        _ = ((c.re : ℂ) + c.im * Complex.I) * z := by rw [Complex.re_add_im]
        _ = _ := by ring
    have hre : c.re = 0 := by
      have h0 : ⟪d z, D₂ θ b⟫_ℝ = 0 := by
        rw [← hx]; exact T.inner_coe_fderiv_coe 0 (θ, 0) (0, b)
      rw [ha, hac, map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, htan, mul_zero, add_zero, mul_eq_zero] at h0
      exact h0.resolve_right (hdout z hz1).ne'
    have h3 : fderiv ℝ f (θ, 0) (0, b) = fderiv ℝ f (θ, 0) (c.im, 0) := by
      rw [hfd]
      show D₂ θ b = _
      rw [ha, hac, hre, zero_smul, zero_add, map_smul]
    exact congrArg Prod.snd (T.fderiv_coe_injective 0 (θ, 0) h3)
  obtain ⟨n, N, hN, hNi, hNM⟩ := Complex.exists_twisted_extension hMs hMp hMi
  refine ⟨n, fun z => (ν z).comp (N z), hν.clm_comp hN, fun z hz => ?_, fun θ b => ?_⟩
  · rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    have h := (injective_iff_map_eq_zero _).1 (hJi z hz) (a, N z b) hab
    rw [Prod.mk_eq_zero] at h
    rw [h.1, hNi z (h.2.trans (map_zero _).symm), Prod.mk_zero_zero]
  · obtain ⟨a, ha⟩ := hJM θ (Complex.exp (((n : ℝ) * θ : ℝ) * Complex.I) * b)
    refine ⟨a, ?_⟩
    rw [ContinuousLinearMap.comp_apply, hNM θ b, Circle.coe_exp]
    exact ha

/-- **A tube over a disc.**  Let the knot bound the disc `d` in the ball, leaving it
transversally.  For some `n` the tube `T`, twisted `n` times, extends to a smooth map of the
bidisc of a small radius `ε` in the second factor, an injective immersion that maps the open part
into the open ball and leaves the ball transversally. -/
theorem exists_discTube (T : Tube K) {d : ℂ → EuclideanSpace ℝ (Fin 4)} (hd : ContDiff ℝ ∞ d)
    (hdi : InjOn d (closedBall 0 1)) (hdd : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ d z))
    (hdin : ∀ z, ‖z‖ < 1 → ‖d z‖ < 1) (hdK : ∀ θ : ℝ, d (Complex.exp (θ * Complex.I)) = K 0 θ)
    (hdout : ∀ z, ‖z‖ = 1 → 0 < ⟪d z, fderiv ℝ d z z⟫_ℝ) :
    ∃ (n : ℤ) (Δ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (ε : ℝ), 0 < ε ∧ ε ≤ 1 ∧
      ContDiff ℝ ∞ Δ ∧ InjOn Δ (closedBall 0 1 ×ˢ closedBall 0 ε) ∧
      (∀ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) ε, Bijective (fderiv ℝ Δ q)) ∧
      (∀ z w, ‖z‖ < 1 → ‖w‖ ≤ ε → ‖Δ (z, w)‖ < 1) ∧
      (∀ (θ : ℝ) (w : ℂ), ‖w‖ ≤ ε →
        Δ ((Circle.exp θ : ℂ), w) = T 0 (θ, (Circle.exp (n * θ) : ℂ) * w)) ∧
      (∀ a w, ‖a‖ = 1 → ‖w‖ ≤ ε → 0 < ⟪Δ (a, w), fderiv ℝ Δ (a, w) (a, 0)⟫_ℝ) ∧
      ∀ z, Δ (z, 0) = d z := by
  set f : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) := fun p => T 0 p with hf
  have hfs : ContDiff ℝ ∞ f := T.contDiff_coe 0
  have hfp : ∀ w, Periodic (fun t => f (t, w)) (2 * π) := fun w t =>
    congrArg Subtype.val (T.periodic 0 t w)
  have hf0 : ∀ θ, f (θ, 0) = d (Complex.exp (θ * Complex.I)) := fun θ => by
    rw [hdK]; exact congrArg Subtype.val (T.core 0 θ)
  have hdat : ∀ z, HasFDerivAt d (fderiv ℝ d z) z := fun z =>
    (hd.differentiable (by simp) z).hasFDerivAt
  have hfat : ∀ p, HasFDerivAt f (fderiv ℝ f p) p := fun p =>
    (hfs.differentiable (by simp) p).hasFDerivAt
  obtain ⟨n, ν, hν, hJi, hνa⟩ := exists_twistedFrame T hd hdd hdK hdout
  have hfin : Module.finrank ℝ (ℂ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    simp [Complex.finrank_real_complex]
  have hcirc : ∀ θ : ℝ, Complex.exp (θ * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun θ =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I θ).le
  -- the twisted tube and the cut-off
  set P : ℂ × ℂ → EuclideanSpace ℝ (Fin 4) := fun q =>
    f (Complex.arg q.1, Complex.exp (((n : ℝ) * Complex.arg q.1 : ℝ) * Complex.I) * q.2) with hP
  have hPat : ∀ q : ℂ × ℂ, q.1 ≠ 0 → ContDiffAt ℝ ∞ P q := fun q hq => by
    refine Complex.contDiffAt_periodic_arg_prod (P := fun p : ℝ × ℂ =>
      f (p.1, Complex.exp (((n : ℝ) * p.1 : ℝ) * Complex.I) * p.2)) ?_ ?_ hq
    · exact hfs.comp (contDiff_fst.prodMk
        (((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).mul
          contDiff_const).cexp.mul contDiff_snd))
    · intro w t
      have h : Complex.exp (((n : ℝ) * (t + 2 * π) : ℝ) * Complex.I) =
          Complex.exp (((n : ℝ) * t : ℝ) * Complex.I) := by
        rw [Complex.exp_eq_exp_iff_exists_int]
        exact ⟨n, by push_cast; ring⟩
      simp only [h]
      exact hfp _ t
  have hPe : ∀ (θ : ℝ) (w : ℂ), P (Complex.exp (θ * Complex.I), w) =
      f (θ, Complex.exp (((n : ℝ) * θ : ℝ) * Complex.I) * w) := by
    intro θ w
    obtain ⟨k, hk⟩ : ∃ k : ℤ, Complex.arg (Complex.exp (θ * Complex.I)) = θ + k * (2 * π) := by
      rw [Complex.arg_exp_mul_I, toIocMod]
      exact ⟨-toIocDiv Real.two_pi_pos (-π) θ, by rw [zsmul_eq_mul]; push_cast; ring⟩
    have he : Complex.exp (((n : ℝ) * (θ + k * (2 * π)) : ℝ) * Complex.I) =
        Complex.exp (((n : ℝ) * θ : ℝ) * Complex.I) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨n * k, by push_cast; ring⟩
    simp only [P, hk, he]
    exact (hfp _).int_mul k θ
  -- near the circle the blended frames are injective
  set B : ℂ → ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    fun z => (fderiv ℝ P (z, 0)).comp (ContinuousLinearMap.inr ℝ ℂ ℂ) with hB
  set G : ℂ × ℝ → (ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)) := fun p =>
    (fderiv ℝ d p.1).coprod ((1 - p.2) • ν p.1 + p.2 • B p.1) with hG
  have hBat : ∀ z : ℂ, z ≠ 0 → ContinuousAt B z := fun z hz => by
    have h1 : ContinuousAt (fderiv ℝ P) (z, 0) :=
      ((hPat (z, 0) hz).fderiv_right (m := 0) (by simp)).continuousAt
    exact ((h1.comp (f := fun z : ℂ => ((z, 0) : ℂ × ℂ))
      (continuous_id.prodMk continuous_const).continuousAt).clm_comp continuousAt_const)
  have hGcirc : ∀ z : ℂ, ‖z‖ = 1 → ∀ s, Injective (G (z, s)) := by
    intro z hz s
    obtain ⟨θ, rfl⟩ := (Complex.norm_eq_one_iff z).1 hz
    set z := Complex.exp (θ * Complex.I)
    have hBz : ∀ b, B z b =
        fderiv ℝ f (θ, 0) (0, Complex.exp (((n : ℝ) * θ : ℝ) * Complex.I) * b) := by
      intro b
      have hl : HasDerivAt (fun t : ℝ => ((z, t • b) : ℂ × ℂ)) (0, b) 0 :=
        (hasDerivAt_const (0 : ℝ) z).prodMk
          (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const b)
      have h1 := ((hPat (z, 0) (Complex.exp_ne_zero _)).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
      set u := Complex.exp (((n : ℝ) * θ : ℝ) * Complex.I)
      have hl2 : HasDerivAt (fun t : ℝ => ((θ, u * t • b) : ℝ × ℂ)) (0, u * b) 0 :=
        (hasDerivAt_const (0 : ℝ) θ).prodMk
          (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_mul u)
      have h2 := (hfat (θ, 0)).comp_hasDerivAt_of_eq 0 hl2 (by simp)
      refine h1.unique (h2.congr_of_eventuallyEq (.of_eq (funext fun t => ?_)))
      exact hPe θ (t • b)
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    obtain ⟨a', ha'⟩ := hνa θ b
    have hB' : B z b = fderiv ℝ d z a' + ν z b := by rw [hBz]; exact ha'
    have h : (fderiv ℝ d z).coprod (ν z) (a + s • a', b) = 0 := by
      rw [← hab]
      show fderiv ℝ d z (a + s • a') + ν z b = fderiv ℝ d z a + ((1 - s) • ν z b + s • B z b)
      rw [hB', map_add, map_smul, smul_add, sub_smul, one_smul]
      abel
    have h0 := (injective_iff_map_eq_zero _).1 (hJi z (hcirc θ)) _ h
    rw [Prod.mk_eq_zero] at h0
    obtain ⟨h1, rfl⟩ := h0
    have h5 : (fderiv ℝ d z).coprod (ν z) (a', 0) = 0 := by
      show fderiv ℝ d z a' + ν z 0 = 0
      rw [← hB', map_zero]
    have ha0 : a' = 0 :=
      congrArg Prod.fst ((injective_iff_map_eq_zero _).1 (hJi z (hcirc θ)) _ h5)
    rw [ha0, smul_zero, add_zero] at h1
    rw [h1, Prod.mk_zero_zero]
  obtain ⟨u, v, hu, -, hcu, hIv, huv⟩ := generalized_tube_lemma (isCompact_sphere (0 : ℂ) 1)
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    (n := {p : ℂ × ℝ | p.1 ≠ 0} ∩ G ⁻¹' {A | Injective A})
    (ContinuousOn.isOpen_inter_preimage (fun p hp => ContinuousAt.continuousWithinAt (by
      refine ContinuousAt.comp (g := fun A : (ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)) ×
          (ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)) => A.1.coprod A.2)
        (f := fun p : ℂ × ℝ => (fderiv ℝ d p.1, (1 - p.2) • ν p.1 + p.2 • B p.1))
        (by fun_prop) (ContinuousAt.prodMk
          ((hd.continuous_fderiv (by simp)).comp continuous_fst).continuousAt ?_)
      exact ((continuous_const.sub continuous_snd).smul
        (hν.continuous.comp continuous_fst)).continuousAt.add
          (continuousAt_snd.smul ((hBat p.1 hp).comp continuousAt_fst))))
      (isOpen_ne_fun continuous_fst continuous_const) isOpen_setOf_injective)
    (fun p hp => ⟨fun h0 => by simpa [h0] using hp.1, hGcirc p.1 (mem_sphere_zero_iff_norm.1
        hp.1) p.2⟩)
  obtain ⟨δ, hδ, hδu⟩ := (isCompact_sphere (0 : ℂ) 1).exists_cthickening_subset_open hu hcu
  set δ' := min δ (1 / 2)
  have hδ' : 0 < δ' := lt_min hδ (by norm_num)
  set χ : ℂ → ℝ := fun z =>
    Real.smoothTransition ((‖z‖ ^ 2 - (1 - δ') ^ 2) / (1 - (1 - δ') ^ 2)) with hχ
  have hden : 0 < 1 - (1 - δ') ^ 2 := by
    nlinarith [min_le_right δ (1 / 2 : ℝ)]
  have hχs : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)
  have hχ1 : ∀ z : ℂ, ‖z‖ = 1 → χ z = 1 := fun z hz =>
    Real.smoothTransition.one_of_one_le (by rw [hz, one_pow, div_self hden.ne'])
  have hχ0 : ∀ z : ℂ, ‖z‖ ≤ 1 - δ' → χ z = 0 := fun z hz =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg z]) hden.le)
  have hχu : ∀ z ∈ closedBall (0 : ℂ) 1, χ z ≠ 0 → z ∈ u ∧ z ≠ 0 := by
    intro z hz hne
    have hlt : 1 - δ' < ‖z‖ := not_le.1 fun h => hne (hχ0 z h)
    rw [mem_closedBall_zero_iff] at hz
    have hd2 := min_le_right δ (1 / 2 : ℝ)
    have hz0 : 0 < ‖z‖ := lt_of_le_of_lt (by linarith) hlt
    refine ⟨hδu ?_, norm_pos_iff.1 hz0⟩
    refine mem_cthickening_of_dist_le z ((‖z‖⁻¹ : ℝ) • z) δ _
      (mem_sphere_zero_iff_norm.2 (by simp [hz0.ne'])) ?_
    rw [dist_eq_norm, show z - (‖z‖⁻¹ : ℝ) • z = (1 - ‖z‖⁻¹) • z by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs, abs_of_nonpos (by simp [one_le_inv₀ hz0, hz])]
    have : (-(1 - ‖z‖⁻¹)) * ‖z‖ = 1 - ‖z‖ := by field_simp; ring
    rw [this]
    linarith [min_le_left δ (1 / 2 : ℝ)]
  set Δ : ℂ × ℂ → EuclideanSpace ℝ (Fin 4) := fun q =>
    d q.1 + ν q.1 q.2 + χ q.1 • (P q - P (q.1, 0) - ν q.1 q.2) with hΔdef
  have hνN : ContDiff ℝ ∞ fun q : ℂ × ℂ => ν q.1 q.2 :=
    (hν.comp contDiff_fst).clm_apply contDiff_snd
  have hlin : ContDiff ℝ ∞ fun q : ℂ × ℂ => d q.1 + ν q.1 q.2 :=
    (hd.comp contDiff_fst).add hνN
  have hΔ : ContDiff ℝ ∞ Δ := contDiff_iff_contDiffAt.2 fun q => by
    rcases eq_or_ne q.1 0 with h0 | h0
    · refine hlin.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_fst.norm continuous_const).mem_nhds
        (show q ∈ {q : ℂ × ℂ | ‖q.1‖ < 1 - δ'} by
          show ‖q.1‖ < 1 - δ'
          rw [h0, norm_zero]
          linarith [min_le_right δ (1 / 2 : ℝ)])] with p hp
      simp [Δ, hχ0 _ (le_of_lt hp)]
    · have hP1 : ContDiffAt ℝ ∞ (fun r : ℂ × ℂ => P (r.1, 0)) q :=
        ContDiffAt.comp (f := fun r : ℂ × ℂ => (r.1, (0 : ℂ))) (g := P) q (hPat (q.1, 0) h0)
          (contDiffAt_fst.prodMk contDiffAt_const)
      exact hlin.contDiffAt.add ((hχs.contDiffAt.comp q contDiffAt_fst).smul
        (((hPat q h0).sub hP1).sub hνN.contDiffAt))
  have hΔat : ∀ q, HasFDerivAt Δ (fderiv ℝ Δ q) q := fun q =>
    (hΔ.differentiable (by simp) q).hasFDerivAt
  have hd0 : ∀ z, Δ (z, 0) = d z := fun z => by simp [Δ]
  have hΔcirc : ∀ (θ : ℝ) (w : ℂ),
      Δ ((Circle.exp θ : ℂ), w) = T 0 (θ, (Circle.exp (n * θ) : ℂ) * w) := by
    intro θ w
    simp only [Δ, Circle.coe_exp, hχ1 _ (Complex.norm_exp_ofReal_mul_I θ), hPe, mul_zero, hf0,
      one_smul, f]
    abel
  -- the differential on the disc
  have hΔd : ∀ (z : ℂ) (a b : ℂ), fderiv ℝ Δ (z, 0) (a, b) =
      fderiv ℝ d z a + ((1 - χ z) • ν z b + χ z • B z b) := by
    intro z a b
    have hla : HasDerivAt (fun t : ℝ => ((z + t • a, 0) : ℂ × ℂ)) (a, 0) 0 :=
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add z :
        HasDerivAt (fun t : ℝ => z + t • a) a 0).prodMk (hasDerivAt_const 0 0)
    have h1 : fderiv ℝ Δ (z, 0) (a, 0) = fderiv ℝ d z a := by
      have h := (hΔat (z, 0)).comp_hasDerivAt_of_eq 0 hla (by simp)
      have h' : HasDerivAt (fun t : ℝ => d (z + t • a)) (fderiv ℝ d z a) 0 :=
        (hdat z).comp_hasDerivAt_of_eq 0
          (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add z) (by simp)
      exact h.unique (h'.congr_of_eventuallyEq (.of_eq (funext fun t => hd0 _)))
    have hlb : HasDerivAt (fun t : ℝ => ((z, t • b) : ℂ × ℂ)) (0, b) 0 :=
      (hasDerivAt_const (0 : ℝ) z).prodMk (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const b)
    have h2 : fderiv ℝ Δ (z, 0) (0, b) = (1 - χ z) • ν z b + χ z • B z b := by
      have h := (hΔat (z, 0)).comp_hasDerivAt_of_eq 0 hlb (by simp)
      have hl : HasDerivAt (fun t : ℝ => ν z (t • b)) (ν z b) 0 :=
        (ν z).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const b)
      rcases eq_or_ne (χ z) 0 with hc | hc
      · rw [hc, sub_zero, one_smul, zero_smul, add_zero]
        exact h.unique ((hl.const_add (d z)).congr_of_eventuallyEq
          (.of_eq (funext fun t => by simp [Δ, hc])))
      · have hz : z ≠ 0 := fun h0 => hc (hχ0 z (by
          rw [h0, norm_zero]; linarith [min_le_right δ (1 / 2 : ℝ)]))
        have hPb : HasDerivAt (fun t : ℝ => P (z, t • b)) (B z b) 0 :=
          ((hPat (z, 0) hz).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hlb
            (by simp)
        refine (h.unique (((hl.const_add (d z)).fun_add
          (((hPb.sub_const (P (z, 0))).fun_sub hl).const_smul (χ z))).congr_of_eventuallyEq
            (.of_eq (funext fun t => rfl)))).trans ?_
        rw [smul_sub, sub_smul, one_smul]
        abel
    rw [show ((a, b) : ℂ × ℂ) = (a, 0) + (0, b) by simp, map_add, h1, h2]
  have hbij : ∀ q, Injective (fderiv ℝ Δ q) → Bijective (fderiv ℝ Δ q) := fun q h =>
    ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1
      (show Injective ((fderiv ℝ Δ q : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)) :
        ℂ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) from h)⟩
  have hΔi : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (fderiv ℝ Δ (z, 0)) := by
    intro z hz
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ hab
    rw [hΔd] at hab
    rcases eq_or_ne (χ z) 0 with hc | hc
    · rw [hc, sub_zero, one_smul, zero_smul, add_zero] at hab
      exact (injective_iff_map_eq_zero _).1 (hJi z hz) (a, b) hab
    · obtain ⟨hzu, hz0⟩ := hχu z hz hc
      refine (injective_iff_map_eq_zero _).1 (huv (show (z, χ z) ∈ u ×ˢ v from
        ⟨hzu, hIv ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩)).2 (a, b) ?_
      exact hab
  have hfd : Continuous fun q => fderiv ℝ Δ q := hΔ.continuous_fderiv (by simp)
  -- injective near the disc
  have hcomp : IsCompact (closedBall (0 : ℂ) 1 ×ˢ ({0} : Set ℂ)) :=
    (isCompact_closedBall 0 1).prod isCompact_singleton
  obtain ⟨O, hO, hOinj⟩ := InjOn.exists_mem_nhdsSet (f := Δ)
    (s := closedBall (0 : ℂ) 1 ×ˢ ({0} : Set ℂ)) (by
      rintro ⟨z, w⟩ ⟨hz, (rfl : w = 0)⟩ ⟨z', w'⟩ ⟨hz', (rfl : w' = 0)⟩ e
      rw [hd0, hd0] at e
      exact Prod.ext (hdi hz hz' e) rfl)
    hcomp (fun q _ => hΔ.continuous.continuousAt) (by
      rintro ⟨z, w⟩ ⟨hz, (rfl : w = 0)⟩
      let e : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
        (LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ Δ (z, 0) : _ →ₗ[ℝ] _) (hΔi z hz)
          hfin).toContinuousLinearEquiv
      have hs : HasStrictFDerivAt Δ (e : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)) (z, 0) :=
        hΔ.contDiffAt.hasStrictFDerivAt' ((hΔat (z, 0)).congr_fderiv
          (ContinuousLinearMap.ext fun _ => rfl)) (by simp)
      refine ⟨(hs.toOpenPartialHomeomorph Δ).source, (hs.toOpenPartialHomeomorph
          Δ).open_source.mem_nhds
        hs.mem_toOpenPartialHomeomorph_source, ?_⟩
      have h := (hs.toOpenPartialHomeomorph Δ).injOn
      rwa [hs.toOpenPartialHomeomorph_coe] at h)
  obtain ⟨O', hO'o, hsO', hO'O⟩ := mem_nhdsSet_iff_exists.1 hO
  -- the radial derivative near the circle
  have hout0 : ∀ z, ‖z‖ = 1 → 0 < ⟪Δ (z, 0), fderiv ℝ Δ (z, 0) (z, 0)⟫_ℝ := fun z hz => by
    simp only [hΔd, map_zero, smul_zero, add_zero, hd0]
    exact hdout z hz
  obtain ⟨u₂, v₂, hu₂, hv₂, hcu₂, h0v₂, huv₂⟩ := generalized_tube_lemma
    (isCompact_sphere (0 : ℂ) 1) (isCompact_singleton (x := (0 : ℂ)))
    (isOpen_lt continuous_const (hΔ.continuous.inner
      (hfd.clm_apply (continuous_fst.prodMk continuous_const))) :
        IsOpen {q : ℂ × ℂ | 0 < ⟪Δ q, fderiv ℝ Δ q (q.1, 0)⟫_ℝ})
    (by rintro ⟨z, w⟩ ⟨hz, (rfl : w = 0)⟩; exact hout0 z (mem_sphere_zero_iff_norm.1 hz))
  obtain ⟨δ₂, hδ₂, hδ₂u⟩ := (isCompact_sphere (0 : ℂ) 1).exists_cthickening_subset_open hu₂ hcu₂
  set δ₃ := min δ₂ (1 / 2)
  have hδ₃ : 0 < δ₃ := lt_min hδ₂ (by norm_num)
  obtain ⟨ε, hε, hε1, hεU⟩ := exists_closedBall_prod_subset
    (U := O' ∩ (fun q => fderiv ℝ Δ q) ⁻¹' {A | Injective A} ∩ Prod.snd ⁻¹' v₂ ∩
      ({q | ‖Δ q‖ < 1} ∪ {q | 1 - δ₃ < ‖q.1‖}))
    (((hO'o.inter (isOpen_setOf_injective.preimage hfd)).inter (hv₂.preimage continuous_snd)).inter
      ((isOpen_lt hΔ.continuous.norm continuous_const).union
        (isOpen_lt continuous_const continuous_fst.norm)))
    (fun z hz => ⟨⟨⟨hsO' ⟨hz, rfl⟩, hΔi z hz⟩, h0v₂ rfl⟩, by
      rcases le_or_gt ‖z‖ (1 - δ₃) with h | h
      · refine Or.inl ?_
        show ‖Δ (z, 0)‖ < 1
        rw [hd0]
        exact hdin z (by linarith)
      · exact Or.inr h⟩)
  refine ⟨n, Δ, ε, hε, hε1, hΔ, hOinj.mono fun q hq => hO'O (hεU hq).1.1.1,
    fun q hq => hbij q (hεU hq).1.1.2, fun z w hz hw => ?_, fun θ w _ => hΔcirc θ w,
    fun a w ha hw => huv₂ (show (a, w) ∈ u₂ ×ˢ v₂ from ⟨hcu₂ (mem_sphere_zero_iff_norm.2 ha),
      (hεU (show (a, w) ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) ε from
        ⟨mem_closedBall_zero_iff.2 ha.le, mem_closedBall_zero_iff.2 hw⟩)).1.2⟩), hd0⟩
  obtain ⟨⟨-, hwv⟩, hz'⟩ := hεU (show (z, w) ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) ε from
    ⟨mem_closedBall_zero_iff.2 hz.le, mem_closedBall_zero_iff.2 hw⟩)
  rcases hz' with hlt | (hgt : 1 - δ₃ < ‖z‖)
  · exact hlt
  -- the norm increases along the ray up to the circle
  have hz0 : 0 < ‖z‖ := by linarith [min_le_right δ₂ (1 / 2 : ℝ)]
  set g : ℝ → ℝ := fun s => ‖Δ (s • z, w)‖ ^ 2 with hg
  have hgd : ∀ s, HasDerivAt g (2 * ⟪Δ (s • z, w), fderiv ℝ Δ (s • z, w) (z, 0)⟫_ℝ) s := fun s => by
    have hl : HasDerivAt (fun s : ℝ => ((s • z, w) : ℂ × ℂ)) (z, 0) s :=
      (by simpa using (hasDerivAt_id s).smul_const z :
        HasDerivAt (fun s : ℝ => s • z) z s).prodMk (hasDerivAt_const s w)
    exact ((hΔat _).comp_hasDerivAt s hl).norm_sq
  have hmono : StrictMonoOn g (Icc 1 ‖z‖⁻¹) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s _ => (hgd s).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hgd s).deriv]
    have hs0 : 0 < s := one_pos.trans hs.1
    have hsz : s • z ∈ u₂ := by
      refine hδ₂u (mem_cthickening_of_dist_le _ ((‖z‖⁻¹ : ℝ) • z) δ₂ _
        (mem_sphere_zero_iff_norm.2 (by simp [hz0.ne'])) ?_)
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
        abs_of_nonpos (by linarith [hs.2])]
      have h1 : (‖z‖⁻¹ - s) * ‖z‖ ≤ 1 - ‖z‖ := by
        rw [sub_mul, inv_mul_cancel₀ hz0.ne']
        nlinarith [hs.1]
      linarith [min_le_left δ₂ (1 / 2 : ℝ)]
    have h := huv₂ (show (s • z, w) ∈ u₂ ×ˢ v₂ from ⟨hsz, hwv⟩)
    simp only [mem_ofPred_eq] at h
    rw [show ((s • z, 0) : ℂ × ℂ) = s • (z, 0) by simp, map_smul, real_inner_smul_right] at h
    exact mul_pos two_pos (pos_of_mul_pos_right h hs0.le)
  have h1 : 1 < ‖z‖⁻¹ := (one_lt_inv₀ hz0).2 hz
  have h2 := hmono (left_mem_Icc.2 h1.le) (right_mem_Icc.2 h1.le) h1
  have h3 : g ‖z‖⁻¹ = 1 := by
    obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff ((‖z‖⁻¹ : ℝ) • z)).1 (by simp [hz0.ne'])
    simp only [g]
    rw [← hθ, ← Circle.coe_exp, hΔcirc, norm_eq_of_mem_sphere, one_pow]
  rw [h3] at h2
  simp only [g, one_smul] at h2
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

end Knot.Tube
