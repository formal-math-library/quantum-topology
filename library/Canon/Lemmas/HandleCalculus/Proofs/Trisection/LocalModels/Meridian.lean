/-
Steep pair walls of the four-sphere depend only on their restriction to the equator.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Follow.Carried
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.LocalModels.PairWalls
import Canon.Lemmas.Manifold.RadialCollar
import Canon.Lemmas.Trisection.SphereTrisection

/-!
# Steep walls of the four-sphere

Let `H` be the last coordinate of the four-sphere.  For a large slope `b` the pair walls of a
function `F` and `H` are regular once zero is a regular value of `F` on the equator `{H = 0}`,
and their pieces are carried to those of the spun function, which is the restriction of `F` to
the equator, constant along the meridians near the equator and zero near the poles.

## Main definitions and results

* `HandleCalculus.Trisect.meridian`, `HandleCalculus.Trisect.sphereRay`: meridians of the sphere.
* `HandleCalculus.Trisect.spun`: the spun function.
* `HandleCalculus.Trisect.exists_isCarried_spun`: steep walls are carried to spun ones.
-/

noncomputable section

open Set Filter Metric Canon Trisection.SphereTrisection
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

/-- The point at height `h` over the direction `v`. -/
def meridian (v : EuclideanSpace ℝ (Fin 4)) (h : ℝ) : S4 :=
  Schoenflies.sphereRetraction 4
    !₂[√(1 - h ^ 2) * v 0, √(1 - h ^ 2) * v 1, √(1 - h ^ 2) * v 2, √(1 - h ^ 2) * v 3, h]

/-- The direction of a point off the poles. -/
def sphereRay (p : S4) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Schoenflies.sphereRetraction 3
    !₂[(p : EuclideanSpace ℝ (Fin 5)) 0, (p : EuclideanSpace ℝ (Fin 5)) 1,
      (p : EuclideanSpace ℝ (Fin 5)) 2, (p : EuclideanSpace ℝ (Fin 5)) 3]

/-- One on the heights up to `1 / 2`, zero from the height `3 / 4`. -/
def heightCutoff (h : ℝ) : ℝ := Real.smoothTransition ((9 - 16 * h ^ 2) / 5)

/-- A function of the equator made constant along the meridians and cut off near the poles. -/
def spun (A : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ) (p : S4) : ℝ :=
  heightCutoff ((p : EuclideanSpace ℝ (Fin 5)) 4) * A (sphereRay p)

variable {v : EuclideanSpace ℝ (Fin 4)} {h : ℝ}

theorem heightCutoff_eq_one (hh : |h| ≤ 1 / 2) : heightCutoff h = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs h, abs_nonneg h])

theorem sum_sq_eq_one (q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (q : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (q : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 +
      (q : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (q : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq (q : EuclideanSpace ℝ (Fin 4))
  rw [mem_sphere_zero_iff_norm.1 q.2, Fin.sum_univ_four] at h
  linarith

theorem coe_meridian (hv : ‖v‖ = 1) (hh : |h| ≤ 1) :
    (meridian v h : EuclideanSpace ℝ (Fin 5)) =
      !₂[√(1 - h ^ 2) * v 0, √(1 - h ^ 2) * v 1, √(1 - h ^ 2) * v 2, √(1 - h ^ 2) * v 3, h] := by
  set w : EuclideanSpace ℝ (Fin 5) :=
    !₂[√(1 - h ^ 2) * v 0, √(1 - h ^ 2) * v 1, √(1 - h ^ 2) * v 2, √(1 - h ^ 2) * v 3, h] with hw
  have hn : ‖w‖ ^ 2 = 1 := by
    have hs := Real.sq_sqrt (show 0 ≤ 1 - h ^ 2 by nlinarith [sq_abs h, abs_nonneg h])
    have hv' := sum_sq_eq_one ⟨v, mem_sphere_zero_iff_norm.2 hv⟩
    simp only at hv'
    rw [hw, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_five]
    simp [mul_pow, hs]
    linear_combination (1 - h ^ 2) * hv'
  have hn' : ‖w‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hn
  rw [meridian, ← hw, Schoenflies.coe_sphereRetraction (fun e => by simp [e] at hn'), hn',
    inv_one, one_smul]

theorem meridian_four (q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hh : |h| ≤ 1) :
    (meridian q h : EuclideanSpace ℝ (Fin 5)) 4 = h := by
  rw [coe_meridian (mem_sphere_zero_iff_norm.1 q.2) hh]; simp

theorem sphereRay_meridian (q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hh : |h| < 1) :
    sphereRay (meridian q h) = q := by
  have hs : 0 < √(1 - h ^ 2) := Real.sqrt_pos.2 (by nlinarith [sq_abs h, abs_nonneg h])
  have hq := mem_sphere_zero_iff_norm.1 q.2
  rw [sphereRay, coe_meridian hq hh.le]
  have he : (!₂[√(1 - h ^ 2) * (q : EuclideanSpace ℝ (Fin 4)) 0,
      √(1 - h ^ 2) * (q : EuclideanSpace ℝ (Fin 4)) 1,
          √(1 - h ^ 2) * (q : EuclideanSpace ℝ (Fin 4)) 2,
      √(1 - h ^ 2) * (q : EuclideanSpace ℝ (Fin 4)) 3] : EuclideanSpace ℝ (Fin 4)) =
        √(1 - h ^ 2) • (q : EuclideanSpace ℝ (Fin 4)) := by
    ext i; fin_cases i <;> simp
  have hne : √(1 - h ^ 2) • (q : EuclideanSpace ℝ (Fin 4)) ≠ 0 :=
    smul_ne_zero hs.ne' fun e => by simp [e] at hq
  refine Subtype.ext ?_
  show (Schoenflies.sphereRetraction 3 !₂[√(1 - h ^ 2) * (q : EuclideanSpace ℝ (Fin 4)) 0,
      √(1 - h ^ 2) * (q : EuclideanSpace ℝ (Fin 4)) 1,
          √(1 - h ^ 2) * (q : EuclideanSpace ℝ (Fin 4)) 2,
      √(1 - h ^ 2) * (q : EuclideanSpace ℝ (Fin 4)) 3] : EuclideanSpace ℝ (Fin 4)) = q
  rw [he]
  rw [Schoenflies.coe_sphereRetraction hne, norm_smul, hq, mul_one,
    Real.norm_of_nonneg hs.le, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]

theorem equatorPart_ne_zero {p : S4} (hp : |(p : EuclideanSpace ℝ (Fin 5)) 4| < 1) :
    (!₂[(p : EuclideanSpace ℝ (Fin 5)) 0, (p : EuclideanSpace ℝ (Fin 5)) 1,
      (p : EuclideanSpace ℝ (Fin 5)) 2, (p : EuclideanSpace ℝ (Fin 5)) 3] :
        EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun e => by
  have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => ‖w‖ ^ 2) e
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four] at h0
  have := norm_eq_one p
  nlinarith [sq_abs ((p : EuclideanSpace ℝ (Fin 5)) 4),
    abs_nonneg ((p : EuclideanSpace ℝ (Fin 5)) 4)]

theorem meridian_sphereRay {p : S4} (hp : |(p : EuclideanSpace ℝ (Fin 5)) 4| < 1) :
    meridian (sphereRay p) ((p : EuclideanSpace ℝ (Fin 5)) 4) = p := by
  have hne := equatorPart_ne_zero hp
  set w : EuclideanSpace ℝ (Fin 4) := !₂[(p : EuclideanSpace ℝ (Fin 5)) 0,
    (p : EuclideanSpace ℝ (Fin 5)) 1, (p : EuclideanSpace ℝ (Fin 5)) 2,
    (p : EuclideanSpace ℝ (Fin 5)) 3] with hw
  have hs : √(1 - (p : EuclideanSpace ℝ (Fin 5)) 4 ^ 2) = ‖w‖ := by
    rw [← Real.sqrt_sq (norm_nonneg w), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    congr 1
    simp [hw]
    linarith [norm_eq_one p]
  refine Subtype.ext ?_
  rw [coe_meridian (mem_sphere_zero_iff_norm.1 (sphereRay p).2) hp.le, hs, sphereRay, ← hw,
    Schoenflies.coe_sphereRetraction hne]
  ext i
  fin_cases i <;> simp [mul_inv_cancel_left₀ (norm_ne_zero_iff.2 hne)] <;> simp [hw]

/-- The meridians are smooth in direction and height away from the poles. -/
theorem contMDiffAt_meridian (hv : v ≠ 0) (hh : |h| < 1) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × ℝ) (𝓡 4) ∞
      (fun z : EuclideanSpace ℝ (Fin 4) × ℝ => meridian z.1 z.2) (v, h) := by
  have hpos : (0 : ℝ) < 1 - h ^ 2 := by nlinarith [sq_abs h, abs_nonneg h]
  have hs : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) × ℝ => √(1 - z.2 ^ 2)) (v, h) :=
    (contDiffAt_const.sub (contDiffAt_snd.pow 2)).sqrt hpos.ne'
  have hw : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) × ℝ =>
      (!₂[√(1 - z.2 ^ 2) * z.1 0, √(1 - z.2 ^ 2) * z.1 1, √(1 - z.2 ^ 2) * z.1 2,
        √(1 - z.2 ^ 2) * z.1 3, z.2] : EuclideanSpace ℝ (Fin 5))) (v, h) := by
    refine contDiffAt_piLp' 2 fun i => ?_
    have hp : ∀ j : Fin 4, ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 4) × ℝ => z.1 j) (v, h) :=
      fun j => ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.comp
        contDiff_fst).contDiffAt
    fin_cases i <;> simp <;>
      first | exact hs.mul (hp _) | exact contDiffAt_snd
  refine (Manifold.contMDiffAt_sphereRetraction (fun e => hv ?_)).comp (v, h) hw.contMDiffAt
  have hi := fun j => congrFun (congrArg WithLp.ofLp e) j
  have hs0 := (Real.sqrt_pos.2 hpos).ne'
  ext i
  fin_cases i
  · simpa [hs0] using hi 0
  · simpa [hs0] using hi 1
  · simpa [hs0] using hi 2
  · simpa [hs0] using hi 3

theorem contMDiffAt_meridian_equator (q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hh : |h| < 1) :
    ContMDiffAt (𝓡 3) (𝓡 4) ∞
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => meridian q h) q := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact ContMDiffAt.comp (g := fun z : EuclideanSpace ℝ (Fin 4) × ℝ => meridian z.1 z.2)
    (f := fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => ((y : EuclideanSpace ℝ (Fin 4)), h)) q
    (contMDiffAt_meridian (fun e => by simpa [e] using mem_sphere_zero_iff_norm.1 q.2) hh)
    ((contMDiff_coe_sphere q).prodMk_space (contMDiffAt_const (c := h)))

/-- The direction is smooth off the poles. -/
theorem contMDiffAt_sphereRay {p : S4} (hp : |(p : EuclideanSpace ℝ (Fin 5)) 4| < 1) :
    ContMDiffAt (𝓡 4) (𝓡 3) ∞ sphereRay p := by
  have hw : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 5) =>
      (!₂[v 0, v 1, v 2, v 3] : EuclideanSpace ℝ (Fin 4)) :=
    contDiff_piLp' 2 fun i => by fin_cases i <;> simp <;> fun_prop
  exact (Manifold.contMDiffAt_sphereRetraction (equatorPart_ne_zero hp)).comp p
    (hw.contMDiff.comp contMDiff_coe_sphere p)

theorem contMDiff_spun {A : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ}
    (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ A) : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (spun A) := fun p => by
  have hH : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ fun p : S4 => (p : EuclideanSpace ℝ (Fin 5)) 4 :=
    (EuclideanSpace.proj 4 : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).contDiff.contMDiff.comp
      contMDiff_coe_sphere
  have hc : ContDiff ℝ ∞ heightCutoff :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2))).div_const 5)
  by_cases hp : |(p : EuclideanSpace ℝ (Fin 5)) 4| < 1
  · exact (hc.contMDiff.comp hH p).mul ((hA _).comp p (contMDiffAt_sphereRay hp))
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(hH.continuous.abs.tendsto p).eventually
      (eventually_gt_nhds (show (3 / 4 : ℝ) < _ from lt_of_lt_of_le (by norm_num) (not_lt.1 hp)))]
      with y hy
    rw [spun, heightCutoff, Real.smoothTransition.zero_of_nonpos
      (by nlinarith [sq_abs ((y : EuclideanSpace ℝ (Fin 5)) 4)]), zero_mul]

theorem spun_meridian (A : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ)
    (q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hh : |h| ≤ 1 / 2) :
    spun A (meridian q h) = A q := by
  rw [spun, meridian_four q (by linarith), sphereRay_meridian q (by linarith),
    heightCutoff_eq_one hh, one_mul]

/-- A curve along which a function has nonzero derivative shows that its differential is not
zero. -/
theorem differential_ne_zero_of_hasDerivAt {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] {f : M → ℝ}
    (hf : MDifferentiable (𝓡 4) 𝓘(ℝ, ℝ) f) {γ : ℝ → M} {t d : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 4) γ t) (h : HasDerivAt (fun s => f (γ s)) d t)
    (hd : d ≠ 0) : differential (𝓡 4) 𝓘(ℝ, ℝ) f (γ t) ≠ 0 := fun e => by
  have h₁ : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f ∘ γ) t =
      (differential (𝓡 4) 𝓘(ℝ, ℝ) f (γ t)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡 4) γ t) :=
    mfderiv_comp t (hf _) hγ
  rw [e] at h₁
  have h₂ : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f ∘ γ) t (1 : ℝ) = (0 : ℝ) :=
    (DFunLike.congr_fun h₁ (1 : ℝ)).trans (zero_apply _)
  rw [mfderiv_eq_fderiv, show f ∘ γ = fun s => f (γ s) from rfl, h.hasFDerivAt.fderiv] at h₂
  have h₃ : (1 : ℝ) • d = 0 := h₂
  exact hd (by simpa using h₃)

/-- Where a function is critical, so are its compositions, up to a constant. -/
theorem mfderiv_eq_zero_of_comp {E F H K M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace K N] {G : N → ℝ} {g : M → N} {A : M → ℝ}
    {c : ℝ} {q : M} (hG : MDifferentiableAt J 𝓘(ℝ, ℝ) G (g q)) (hg : MDifferentiableAt I J g q)
    (hA : ∀ y, G (g y) = A y + c) (h : mfderiv J 𝓘(ℝ, ℝ) G (g q) = 0) :
    mfderiv I 𝓘(ℝ, ℝ) A q = 0 := by
  obtain rfl : A = (G ∘ g) + fun _ => -c := funext fun y => eq_sub_of_add_eq (hA y).symm
  exact (((h ▸ hG.hasMFDerivAt).comp q hg.hasMFDerivAt).add
    (hasMFDerivAt_const (-c) q)).mfderiv.trans
      ((add_zero _).trans (ContinuousLinearMap.zero_comp _))

theorem hasDerivAt_meridian {F : S4 → ℝ} (hF : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ F)
    (q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (hh : |h| < 1) :
    MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 4) (fun s => meridian q s) h ∧
      HasDerivAt (fun s => F (meridian q s)) (deriv (fun s => F (meridian q s)) h) h := by
  have h₁ := (contMDiffAt_meridian (v := q)
    (fun e => by simpa [e] using mem_sphere_zero_iff_norm.1 q.2) hh).comp h
      ((contMDiffAt_const (c := (q : EuclideanSpace ℝ (Fin 4)))).prodMk_space contMDiffAt_id)
  exact ⟨h₁.mdifferentiableAt (by simp),
    ((((hF _).comp h h₁).contDiffAt).differentiableAt (by simp)).hasDerivAt⟩

/-- Steep pair walls with regular restriction to the equator are regular. -/
theorem isRegular_steep {F : S4 → ℝ} (hF : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ F) {b K : ℝ}
    (hK : ∀ p, |F p| ≤ K) (hb : 2 * K < b)
    (hd : ∀ q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ∀ h : ℝ, |h| ≤ 1 / 2 →
      |deriv (fun s => F (meridian q s)) h| < b)
    (heq : ∀ q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, F (meridian q 0) = 0 →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ)
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => F (meridian q 0)) q ≠ 0) :
    (pairWalls b F fun p => (p : EuclideanSpace ℝ (Fin 5)) 4).IsRegular := by
  set H := fun p : S4 => (p : EuclideanSpace ℝ (Fin 5)) 4 with hHdef
  have hH : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ H :=
    (EuclideanSpace.proj 4 : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).contDiff.contMDiff.comp
      contMDiff_coe_sphere
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK (meridian 0 0))
  have hb0 : 0 < b := by linarith
  -- near the equator the height has derivative one along the meridians
  have hlin : ∀ q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ∀ t : ℝ, |t| < 1 →
      HasDerivAt (fun y => H (meridian q y)) 1 t := fun q t ht =>
    (hasDerivAt_id t).congr_of_eventuallyEq (((continuous_abs.tendsto t).eventually
      (eventually_lt_nhds ht)).mono fun y hy => meridian_four q hy.le)
  have hdH : ∀ p : S4, H p = 0 → differential (𝓡 4) 𝓘(ℝ, ℝ) H p ≠ 0 := fun p h0 => by
    have := differential_ne_zero_of_hasDerivAt (hH.mdifferentiable (by simp))
      (hasDerivAt_meridian hH (sphereRay p) (h := 0) (by norm_num)).1
      (hlin (sphereRay p) 0 (by norm_num)) one_ne_zero
    rwa [show meridian (sphereRay p) 0 = p from h0 ▸ meridian_sphereRay (by simp [hHdef ▸ h0])]
      at this
  have hlevel : ∀ p, ∀ s : ℝ, |s| = b → F p + s * H p = 0 →
      differential (𝓡 4) 𝓘(ℝ, ℝ) F p + s • differential (𝓡 4) 𝓘(ℝ, ℝ) H p ≠ 0 := fun p s hs h0 => by
    have hp : |H p| < 1 / 2 := by
      have : |s * H p| ≤ K := by
        rw [show s * H p = -F p by linarith, abs_neg]; exact hK p
      rw [abs_mul, hs] at this
      nlinarith [abs_nonneg (H p)]
    set q := sphereRay p
    obtain ⟨hγ, hdF⟩ := hasDerivAt_meridian hF q (h := H p) (by linarith)
    have h1 := differential_ne_zero_of_hasDerivAt (f := fun y => F y + s * H y)
      ((hF.add (contMDiff_const.mul hH)).mdifferentiable (by simp)) hγ
      (hdF.add ((hlin q (H p) (by linarith)).const_mul s)) fun e => by
        have h2 : |s| < b := by
          rw [show s = -deriv (fun y => F (meridian q y)) (H p) by linarith, abs_neg]
          exact hd q _ hp.le
        linarith
    rw [show meridian q (H p) = p from meridian_sphereRay (by linarith)] at h1
    rwa [← differential_add_const_mul hF hH s p]
  refine isRegular_pairWalls hF hH hb0 (fun p h0 _ => hlevel p b (abs_of_pos hb0) h0)
    (fun p h0 _ => ?_) (fun p h0 _ => ?_) fun p h0 h0' => ?_
  · have := hlevel p (-b) (by rw [abs_neg, abs_of_pos hb0]) (by linarith)
    rwa [neg_smul, ← sub_eq_add_neg] at this
  · exact hdH p h0
  · set q := sphereRay p
    have he : meridian q 0 = p := h0' ▸ meridian_sphereRay (by simp [hHdef ▸ h0'])
    have hι := (contMDiffAt_meridian_equator q (h := 0) (by norm_num)).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hcomp : ∀ {f : S4 → ℝ}, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f → (differential (𝓡 4) 𝓘(ℝ, ℝ) f p).comp
        (mfderiv (𝓡 3) (𝓡 4) (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => meridian q 0) q) =
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ)
            (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => f (meridian q 0)) q := by
      intro f hf
      rw [← he]
      exact (mfderiv_comp q ((hf _).mdifferentiableAt (by simp)) hι).symm
    have hH0 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ)
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => H (meridian q 0)) q = 0 := by
      rw [show (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => H (meridian q 0)) = fun _ => 0
        from funext fun y => meridian_four y (by norm_num), mfderiv_const]
      rfl
    rw [LinearIndependent.pair_iff]
    intro s t hst
    obtain rfl : s = 0 := by
      by_contra hs
      refine heq q (he ▸ h0) (ContinuousLinearMap.ext fun v => ?_)
      have h1 := DFunLike.congr_fun hst (mfderiv (𝓡 3) (𝓡 4)
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => meridian q 0) q v)
      have e₁ := DFunLike.congr_fun (hcomp hF) v
      have e₂ := DFunLike.congr_fun ((hcomp hH).trans hH0) v
      obtain ⟨dF, hdF⟩ : ∃ r : ℝ, mfderiv (𝓡 3) 𝓘(ℝ, ℝ)
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => F (meridian q 0)) q v = r := ⟨_, rfl⟩
      set w : EuclideanSpace ℝ (Fin 4) := mfderiv (𝓡 3) (𝓡 4)
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => meridian q 0) q v
      have e₁' : differential (𝓡 4) 𝓘(ℝ, ℝ) F p w = dF := e₁.trans hdF
      have e₂' : differential (𝓡 4) 𝓘(ℝ, ℝ) H p w = (0 : ℝ) := e₂
      have h1' : s * differential (𝓡 4) 𝓘(ℝ, ℝ) F p w +
          t * differential (𝓡 4) 𝓘(ℝ, ℝ) H p w = 0 := h1
      rw [e₁', e₂', mul_zero, add_zero] at h1'
      exact hdF.trans ((mul_eq_zero.1 h1').resolve_left hs)
    rw [zero_smul, zero_add] at hst
    exact ⟨rfl, (smul_eq_zero.1 hst).resolve_right (hdH p h0')⟩

/-- Steep walls of a function with regular restriction to the equator are regular, and their
pieces are carried to those of the spun walls. -/
theorem exists_isCarried_spun {F : S4 → ℝ} (hF : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ F)
    {A : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ}
    (hA : ∀ q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, F (meridian q 0) = A q)
    (hreg : ∀ q, A q = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) A q ≠ 0) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b, b₀ ≤ b → ∀ o : Manifold.Orientation (𝓡 4) S4,
      (pairWalls b F fun p => (p : EuclideanSpace ℝ (Fin 5)) 4).IsRegular ∧
      (pairWalls b (spun A) fun p => (p : EuclideanSpace ℝ (Fin 5)) 4).IsRegular ∧
      IsCarried o (pairWalls b F fun p => (p : EuclideanSpace ℝ (Fin 5)) 4).piece
        (pairWalls b (spun A) fun p => (p : EuclideanSpace ℝ (Fin 5)) 4).piece := by
  have hA' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ A := by
    rw [show A = fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => F (meridian q 0) from
      funext fun q => (hA q).symm]
    exact fun q => (hF _).comp q (contMDiffAt_meridian_equator q (by norm_num))
  have hG := contMDiff_spun hA'
  set g : EuclideanSpace ℝ (Fin 4) × ℝ → ℝ := fun z => F (meridian z.1 z.2) with hgdef
  set O : Set (EuclideanSpace ℝ (Fin 4) × ℝ) := {z | z.1 ≠ 0 ∧ |z.2| < 1}
  have hO : IsOpen O := (isOpen_ne.preimage continuous_fst).inter
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const)
  have hg : ContDiffOn ℝ ∞ g O := fun z hz =>
    ((hF _).comp z
        (contMDiffAt_meridian (v := z.1) (h := z.2) hz.1 hz.2)).contDiffAt.contDiffWithinAt
  set C : Set (EuclideanSpace ℝ (Fin 4) × ℝ) := sphere 0 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)
  have hCO : C ⊆ O := fun z hz => ⟨fun e => by simpa [e] using hz.1,
    (abs_le.2 ⟨hz.2.1, hz.2.2⟩).trans_lt (by norm_num)⟩
  obtain ⟨L, hL⟩ := ((isCompact_sphere _ _).prod isCompact_Icc).exists_bound_of_continuousOn
    (((hg.fderiv_of_isOpen hO (m := ∞) (by simp)).continuousOn.clm_apply
      (continuousOn_const (c := ((0, 1) : EuclideanSpace ℝ (Fin 4) × ℝ)))).mono hCO)
  obtain ⟨K₁, hK₁⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuous.continuousOn
  obtain ⟨K₂, hK₂⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuous.continuousOn
  set K := max (max K₁ K₂) 0
  refine ⟨2 * K + |L| + 1, by positivity, fun b hb o => ?_⟩
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hdF : ∀ (q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (h : ℝ), |h| ≤ 1 / 2 →
      |deriv (fun s => F (meridian q s)) h| ≤ |L| := fun q h hh => by
    have hz : ((q : EuclideanSpace ℝ (Fin 4)), h) ∈ C := ⟨q.2, abs_le.1 hh⟩
    have hd := (((hg.contDiffAt (hO.mem_nhds (hCO hz))).differentiableAt
      (by simp)).hasFDerivAt).comp_hasDerivAt h
        ((hasDerivAt_const h (q : EuclideanSpace ℝ (Fin 4))).prodMk (hasDerivAt_id h))
    rw [show deriv (fun s => F (meridian q s)) h = _ from hd.deriv]
    exact (hL _ hz).trans (le_abs_self L)
  have hall : ∀ u ∈ Icc (0 : ℝ) 1, (pairWalls b (fun p => (1 - u) * F p + u * spun A p)
      fun p => (p : EuclideanSpace ℝ (Fin 5)) 4).IsRegular := fun u hu => by
    refine isRegular_steep ((contMDiff_const.mul hF).add (contMDiff_const.mul hG)) (K := K)
      (fun p => ?_) (by linarith [abs_nonneg L]) (fun q h hh => ?_) fun q h0 => ?_
    · have h₁ : ‖F p‖ ≤ K := (hK₁ p trivial).trans (le_trans (le_max_left _ _) (le_max_left _ _))
      have h₂ : ‖spun A p‖ ≤ K :=
        (hK₂ p trivial).trans (le_trans (le_max_right _ _) (le_max_left _ _))
      rw [Real.norm_eq_abs] at h₁ h₂
      refine (abs_add_le ((1 - u) * F p) (u * spun A p)).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hu.2), abs_of_nonneg hu.1]
      nlinarith [hu.1, hu.2]
    · obtain ⟨-, h₁⟩ := hasDerivAt_meridian hF q (h := h) (by linarith)
      obtain ⟨-, h₂⟩ := hasDerivAt_meridian hG q (h := h) (by linarith)
      have h₃ : deriv (fun s => spun A (meridian q s)) h = 0 := by
        rcases hh.lt_or_eq with hh' | hh'
        · have hev : (fun s => spun A (meridian q s)) =ᶠ[𝓝 h] fun _ => A q :=
            ((continuous_abs.tendsto h).eventually (eventually_lt_nhds hh')).mono fun s hs =>
              spun_meridian A q hs.le
          rw [hev.deriv_eq, deriv_const]
        · have hle : h ∈ closure (Ioo (-(1 / 2) : ℝ) (1 / 2)) := by
            rw [closure_Ioo (by norm_num)]
            exact abs_le.1 hh'.le
          have hne : (𝓝[Ioo (-(1 / 2) : ℝ) (1 / 2)] h).NeBot :=
            mem_closure_iff_nhdsWithin_neBot.1 hle
          have hd : HasDerivWithinAt (fun s => spun A (meridian q s)) 0
              (Ioo (-(1 / 2) : ℝ) (1 / 2)) h :=
            (hasDerivWithinAt_const h _ (A q)).congr
              (fun s hs => spun_meridian A q (abs_le.2 ⟨hs.1.le, hs.2.le⟩)) (spun_meridian A q hh)
          exact (uniqueDiffWithinAt_convex (convex_Ioo _ _)
            (by rw [interior_Ioo]; exact nonempty_Ioo.2 (by norm_num)) hle).eq_deriv _
              h₂.hasDerivWithinAt hd
      show |deriv (fun s => (1 - u) * F (meridian q s) + u * spun A (meridian q s)) h| < b
      rw [show deriv (fun s => (1 - u) * F (meridian q s) + u * spun A (meridian q s)) h = _ from
        ((h₁.const_mul (1 - u)).add (h₂.const_mul u)).deriv, h₃, mul_zero, add_zero, abs_mul,
        abs_of_nonneg (sub_nonneg.2 hu.2)]
      have := hdF q h hh
      have : 0 ≤ K := le_max_right _ _
      nlinarith [hu.1, abs_nonneg (deriv (fun s => F (meridian q s)) h)]
    · have he : (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          (1 - u) * F (meridian q 0) + u * spun A (meridian q 0)) = A := funext fun y => by
        rw [hA, spun_meridian A y (by norm_num)]; ring
      show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (1 - u) * F (meridian q 0) + u * spun A (meridian q 0)) q ≠ 0
      rw [he]
      exact hreg q (by rw [← congrFun he q]; exact h0)
  have hH : ContMDiff (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞
      fun z : ℝ × S4 => (z.2 : EuclideanSpace ℝ (Fin 5)) 4 :=
    (((EuclideanSpace.proj 4 : EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ).contDiff.contMDiff.comp
      contMDiff_coe_sphere).comp contMDiff_snd)
  have hu : ContMDiff (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun z : ℝ × S4 => z.1 := contMDiff_fst
  have hFu := ((contMDiff_const (c := (1 : ℝ))).sub hu).mul (hF.comp contMDiff_snd) |>.add
    (hu.mul (hG.comp contMDiff_snd))
  have hfam : WallTriple.IsSmoothFamily fun u : ℝ =>
      pairWalls b (fun p => (1 - u) * F p + u * spun A p)
        fun p : S4 => (p : EuclideanSpace ℝ (Fin 5)) 4 :=
    ⟨hFu.add (contMDiff_const.mul hH), hFu.sub (contMDiff_const.mul hH),
      contMDiff_const.mul hH⟩
  exact ⟨by simpa using hall 0 (left_mem_Icc.2 zero_le_one),
    by simpa using hall 1 (right_mem_Icc.2 zero_le_one), by simpa using hfam.isCarried hall o⟩

end HandleCalculus.Trisect

end
