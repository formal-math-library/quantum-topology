/-
The projective plane is a double cover of the symmetric matrices, branched along the matrices of
rank one.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RootChange
import Canon.Lemmas.FurtherProofs.SkeinTriangle.ConeModel

/-!
# The branch set of the double cover of the symmetric matrices

Off the real points the double cover is a local diffeomorphism.  Along their images, the matrices of
rank one, it is branched: these have local equations of which the cover contains square roots.

## Main results

* `FurtherProofs.SkeinTriangle.isLocalDiffeomorphAt_coneMap`: off the real points.
* `FurtherProofs.SkeinTriangle.exists_isEquationSystem_cone`: the equations and their roots.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Manifold
open Kirby (ProjectivePlane toR4)
open Kirby.ProjectivePlane
open FurtherProofs.InstantonKnot.Circuit
open FurtherProofs.Orbifold (IsRootAt)

noncomputable section

namespace FurtherProofs.SkeinTriangle

/-! ### The points which are not real -/

namespace ConeModel

/-- The double cover is quadratic. -/
theorem vectorMap_add_mul (z d : Fin 3 → ℂ) (t : ℝ) : vectorMap (fun i => z i + t * d i) =
    vectorMap z + t • (vectorMap (z + d) - vectorMap z - vectorMap d) + t ^ 2 • vectorMap d := by
  refine Prod.ext ?_ (PiLp.ext fun i => ?_)
  · have h (i) : ‖z i + t * d i‖ ^ 2 = ‖z i‖ ^ 2 + t * (‖z i + d i‖ ^ 2 - ‖z i‖ ^ 2 - ‖d i‖ ^ 2) +
        t ^ 2 * ‖d i‖ ^ 2 := by
      simp [Complex.sq_norm, Complex.normSq_apply]
      ring
    simp only [vectorMap, h, Fin.sum_univ_three]
    simp
    ring
  · simp [vectorMap]
    ring

/-- Off the real vectors the double cover is an immersion of the vectors with one coordinate `1` and
their multiples. -/
theorem eq_zero_of_hasDerivAt {z d : Fin 3 → ℂ} {s r : ℝ} {k : Fin 3} (hs : s ≠ 0) (hk : z k = 1)
    (hd : d k = 0) (hz : ∃ i, (z i).im ≠ 0)
    (h : HasDerivAt (fun t : ℝ => (s + t * r) • vectorMap (fun i => z i + t * d i)) 0 0) :
    r = 0 ∧ d = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => s + t * r) r 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const r).const_add s
  have h2 := (((hasDerivAt_id (0 : ℝ)).smul_const
    (vectorMap (z + d) - vectorMap z - vectorMap d)).const_add (vectorMap z)).fun_add
      (((hasDerivAt_id (0 : ℝ)).fun_pow 2).smul_const (vectorMap d))
  have h3 := (h1.fun_smul h2).unique (h.congr_of_eventuallyEq (.of_forall fun t => by
    simp only [vectorMap_add_mul, id]))
  simp at h3
  obtain ⟨e1, e2, e3, e4⟩ := (by decide : ∀ k : Fin 3,
    k + 1 + 1 = k + 2 ∧ k + 1 + 2 = k ∧ k + 2 + 1 = k ∧ k + 2 + 2 = k + 1) k
  have h4 (i : Fin 3) := congrArg (fun A : ℂ × EuclideanSpace ℝ (Fin 3) => A.2 i) h3
  have h5 : ∑ i, ((s * (‖z i + d i‖ ^ 2 - ‖z i‖ ^ 2 - ‖d i‖ ^ 2) + r * ‖z i‖ ^ 2 : ℝ) : ℂ) *
      root i = 0 := by
    refine Eq.trans ?_ (congrArg Prod.fst h3)
    simp [vectorMap, Fin.sum_univ_three]
    ring
  have h6 (i : Fin 3) : s * (‖z i + d i‖ ^ 2 - ‖z i‖ ^ 2 - ‖d i‖ ^ 2) + r * ‖z i‖ ^ 2 = r := by
    have h7 (i : Fin 3) := re_sum_mul_conj_root
      (fun i => s * (‖z i + d i‖ ^ 2 - ‖z i‖ ^ 2 - ‖d i‖ ^ 2) + r * ‖z i‖ ^ 2) i
    rw [h5] at h7
    have h8 := h7 k
    have h9 := h7 i
    simp only [hk, hd] at h8
    simp at h8 h9
    linear_combination 2 / 3 * (h8 - h9)
  have h7 := h4 k
  have h8 := h4 (k + 1)
  have h9 := h4 (k + 2)
  simp [vectorMap, e1, e2, e3, e4, hk, hd] at h7 h8 h9
  have h10 := h6 (k + 1)
  have h11 := h6 (k + 2)
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im] at h10 h11
  have h12 : r * ((z (k + 1)).im ^ 2 + (z (k + 2)).im ^ 2 +
      ((z (k + 1)).re * (z (k + 2)).im - (z (k + 2)).re * (z (k + 1)).im) ^ 2) = 0 := by
    linear_combination -(z (k + 2)).im ^ 2 * h10 - (z (k + 1)).im ^ 2 * h11 +
      2 * (z (k + 1)).im * (z (k + 2)).im * h7 +
      (2 * (z (k + 1)).re * (z (k + 2)).im ^ 2 -
        2 * (z (k + 1)).im * (z (k + 2)).im * (z (k + 2)).re) * h9 +
      (2 * (z (k + 2)).re * (z (k + 1)).im ^ 2 -
        2 * (z (k + 1)).im * (z (k + 2)).im * (z (k + 1)).re) * h8
  obtain ⟨i, hi⟩ := hz
  obtain rfl : r = 0 := by
    refine (mul_eq_zero.1 h12).resolve_right (ne_of_gt ?_)
    rcases eq_or k i with rfl | rfl | rfl
    · exact absurd (by rw [hk, Complex.one_im]) hi
    · positivity
    · positivity
  have h13 : (d (k + 1)).re = 0 := by simpa [hs] using h9
  have h14 : (d (k + 2)).re = 0 := by simpa [hs] using h8
  rw [h13] at h7 h10
  rw [h14] at h7 h11
  have h15 : (z (k + 1)).im * (d (k + 1)).im = 0 :=
    mul_left_cancel₀ hs (by linear_combination h10 / 2)
  have h16 : (z (k + 2)).im * (d (k + 2)).im = 0 :=
    mul_left_cancel₀ hs (by linear_combination h11 / 2)
  have h17 : (z (k + 1)).im * (d (k + 2)).im + (z (k + 2)).im * (d (k + 1)).im = 0 :=
    mul_left_cancel₀ hs (by linear_combination h7)
  have h18 : (d (k + 1)).im = 0 ∧ (d (k + 2)).im = 0 := by
    rcases eq_or k i with rfl | rfl | rfl
    · exact absurd (by rw [hk, Complex.one_im]) hi
    · have h19 := (mul_eq_zero.1 h15).resolve_left hi
      simpa [h19, hi] using h17
    · have h19 := (mul_eq_zero.1 h16).resolve_left hi
      simpa [h19, hi] using h17
  refine ⟨rfl, funext fun j => ?_⟩
  rcases eq_or k j with rfl | rfl | rfl
  exacts [hd, Complex.ext h13 h18.1, Complex.ext h14 h18.2]

/-- The points in an affine chart.  The number is the squared length of the coordinate `k`. -/
def affinePoint (k : Fin 3) (y : ℝ × EuclideanSpace ℝ (Fin 4)) : ℝ × ProjectivePlane :=
  (y.1 * (1 + ‖y.2‖ ^ 2), chartInv k y.2)

theorem coneMap_affinePoint (k : Fin 3) (y : ℝ × EuclideanSpace ℝ (Fin 4)) :
    coneMap (affinePoint k y) = y.1 • vectorMap (vec k (toR4.symm y.2)) := by
  have h1 : ∑ j, ‖vec k (toR4.symm y.2) j‖ ^ 2 = 1 + ‖y.2‖ ^ 2 := by
    have h2 := Kirby.norm_toR4_sq (toR4.symm y.2)
    rw [toR4.apply_symm_apply] at h2
    rw [Fin.sum_univ_succAbove _ k, Fin.sum_univ_two, vec_self, vec_succAbove, vec_succAbove, h2]
    simp
  rw [← coneMap_mk (vec_ne_zero k _), h1]
  exact mul_smul _ _ _

/-- The derivative of the double cover in an affine chart is injective off the real points. -/
theorem eq_zero_of_hasDerivAt_affinePoint {k : Fin 3} {y v : ℝ × EuclideanSpace ℝ (Fin 4)}
    (hy : y.1 ≠ 0) (hy' : conjugate (chartInv k y.2) ≠ chartInv k y.2)
    (h : HasDerivAt (fun t : ℝ => coneMap (affinePoint k (y + t • v))) 0 0) : v = 0 := by
  obtain ⟨⟨s, u⟩, r, w⟩ := y, v
  have h1 (t : ℝ) (i : Fin 3) : vec k (toR4.symm (u + t • w)) i = vec k (toR4.symm u) i +
      t * (vec k (toR4.symm (u + w)) i - vec k (toR4.symm u) i) := by
    rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨j, rfl⟩
    · simp [vec_self]
    · simp only [vec_succAbove, map_add, map_smul]
      fin_cases j <;> simp
  have h2 := eq_zero_of_hasDerivAt (r := r) hy (vec_self k (toR4.symm u))
    (d := fun i => vec k (toR4.symm (u + w)) i - vec k (toR4.symm u) i)
    (by rw [vec_self, vec_self, sub_self]) ?_ (h.congr_of_eventuallyEq (.of_forall fun t => ?_))
  · refine Prod.ext h2.1 ?_
    have h3 : chartInv k (u + w) = chartInv k u := congrArg mk (Subtype.ext (funext fun i =>
      sub_eq_zero.1 (congrFun h2.2 i)))
    have h4 := congrArg (chartFun k) h3
    rwa [chartFun_chartInv, chartFun_chartInv, add_eq_left] at h4
  · by_contra! h3
    exact hy' ((conjugate_mk _).trans (congrArg mk (Subtype.ext (funext fun i =>
      Complex.conj_eq_iff_im.2 (h3 i)))))
  · refine ((coneMap_affinePoint k _).trans ?_).symm
    exact congrArg ((s + t * r) • vectorMap ·) (funext (h1 t))

end ConeModel

open ConeModel

/-- Off the real points the double cover is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_coneMap {x : ℝ × ProjectivePlane} (hx : 0 < x.1)
    (hx' : conjugate x.2 ≠ x.2) : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 4))
      𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) ∞ coneMap x := by
  obtain ⟨k, hk⟩ := exists_mem_affine x.2
  have h1 : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 4)) (𝓘(ℝ, ℝ).prod (𝓡 4)) ∞ (affinePoint k) :=
    (contDiff_fst.mul (contDiff_const.add (contDiff_snd.norm_sq ℝ))).contMDiff.prodMk
      ((contMDiff_chartInv k).comp contDiff_snd.contMDiff)
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ × ProjectivePlane → ℝ × EuclideanSpace ℝ (Fin 4),
      φ = fun y => (y.1 • share k y.2, chartFun k y.2) := ⟨_, rfl⟩
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 4)) ∞ φ x :=
    hφ ▸ (contMDiff_fst.smul ((contMDiff_share k).comp contMDiff_snd)).contMDiffAt.prodMk_space
      ((contMDiffAt_chartFun hk).comp x contMDiffAt_snd)
  have h3 : affinePoint k ∘ φ =ᶠ[𝓝 x] id := by
    filter_upwards [continuous_snd.continuousAt.eventually ((isOpen_affine k).mem_nhds hk)]
      with y hy
    have h4 := share_chartInv k (chartFun k y.2)
    rw [chartInv_chartFun hy] at h4
    rw [hφ]
    refine Prod.ext ?_ (chartInv_chartFun hy)
    change y.1 * share k y.2 * (1 + ‖chartFun k y.2‖ ^ 2) = y.1
    rw [h4, inv_mul_cancel_right₀ (by positivity)]
  have h4 := (h2.mdifferentiableAt (by simp)).hasMFDerivAt
  have h5 := contMDiff_coneMap.comp h1
  refine isLocalDiffeomorphAt_of_forall_eq_zero (by simp) contMDiff_coneMap fun v hv => ?_
  have h6 : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) coneMap x _ :=
    ((h5.mdifferentiable (by simp) _).hasMFDerivAt.comp x h4).congr_of_eventuallyEq
      (h3.mono fun y hy => congrArg coneMap hy.symm)
  have h7 := ((h1.mdifferentiable (by simp) _).hasMFDerivAt.comp x h4).congr_of_eventuallyEq h3.symm
  rw [h6.mfderiv] at hv
  have h8 : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 4)) φ x v = 0 := by
    refine eq_zero_of_hasDerivAt_affinePoint (k := k) (y := φ x) ?_ ?_
      (((h5.contDiff.differentiable (by simp) _).hasFDerivAt.hasLineDerivAt _).congr_deriv ?_)
    · rw [hφ]
      exact mul_ne_zero hx.ne' (share_ne_zero_iff.2 hk)
    · rw [hφ]
      exact (chartInv_chartFun hk).symm ▸ hx'
    · rw [← mfderiv_eq_fderiv]
      exact hv
  exact (congrArg (fun D => D v) (hasMFDerivAt_unique h7 (hasMFDerivAt_id x))).symm.trans
    ((congrArg (mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 4)) (𝓘(ℝ, ℝ).prod (𝓡 4)) (affinePoint k)
      (φ x)) h8).trans (map_zero _))

/-! ### Local equations -/

namespace ConeModel

/-- The map `g` is an inverse of the model on the open set `U`. -/
structure IsInverse (U : Set (ℂ × EuclideanSpace ℝ (Fin 3)))
    (g : ℂ × EuclideanSpace ℝ (Fin 3) → ℝ × ℂ × ℂ) : Prop where
  isOpen : IsOpen U
  contDiffOn : ContDiffOn ℝ ∞ g U
  pos {A : ℂ × EuclideanSpace ℝ (Fin 3)} : A ∈ U → 0 < (g A).1
  right_inv {A : ℂ × EuclideanSpace ℝ (Fin 3)} : A ∈ U → frame (model (g A)) = A
  left_inv {A : ℂ × EuclideanSpace ℝ (Fin 3)} : A ∈ U → ∀ᶠ x in 𝓝 (g A), g (frame (model x)) = x

theorem exists_isInverse {l : ℝ} (hl : 0 < l) (m : ℂ) :
    ∃ U g, IsInverse U g ∧ frame (model (l, m, 0)) ∈ U := by
  have h := isLocalDiffeomorphAt_frame_model hl.ne' m
  have h1 := h.localInverse_contMDiffOn.contDiffOn
  refine ⟨h.localInverse.source ∩ h.localInverse ⁻¹' {x | 0 < x.1}, h.localInverse,
    ⟨h1.continuousOn.isOpen_inter_preimage h.localInverse_open_source
      (isOpen_lt continuous_const continuous_fst), h1.mono inter_subset_left, fun hA => hA.2,
      fun hA => h.localInverse_right_inv hA.1, fun hA => ?_⟩, h.localInverse_mem_source, ?_⟩
  · filter_upwards [h.localInverse.open_target.mem_nhds (h.localInverse.map_source hA.1)] with x hx
      using h.localInverse_left_inv hx
  · change 0 < (h.localInverse (frame (model (l, m, 0)))).1
    rwa [h.localInverse_left_inv h.localInverse_mem_target]

namespace IsInverse

variable {U U' : Set (ℂ × EuclideanSpace ℝ (Fin 3))}
  {g g' : ℂ × EuclideanSpace ℝ (Fin 3) → ℝ × ℂ × ℂ} (hg : IsInverse U g) (hg' : IsInverse U' g')
  {A : ℂ × EuclideanSpace ℝ (Fin 3)}
include hg

theorem eq_zero_iff (hA : A ∈ U) : (g A).2.2 = 0 ↔ A ∈ cone :=
  (frame_model_mem_cone_iff (hg.pos hA)).symm.trans (iff_of_eq (congrArg (· ∈ cone)
    (hg.right_inv hA)))

theorem contDiffAt (hA : A ∈ U) : ContDiffAt ℝ ∞ g A :=
  hg.contDiffOn.contDiffAt (hg.isOpen.mem_nhds hA)

theorem eventually_contMDiffAt (hA : A ∈ U) : ∀ᶠ B in 𝓝 A,
    ContMDiffAt 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ) ∞ (fun B => (g B).2.2) B := by
  filter_upwards [hg.isOpen.mem_nhds hA] with B hB using (hg.contDiffAt hB).snd.snd.contMDiffAt

theorem surjective (hA : A ∈ U) : Function.Surjective
    (mfderiv 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ) (fun B => (g B).2.2) A) := by
  rw [mfderiv_eq_fderiv]
  obtain ⟨f', hf'⟩ := (hg.contDiffAt hA).snd.snd.differentiableAt (by simp)
  rw [hf'.fderiv]
  rw [← hg.right_inv hA] at hf'
  have h1 := hf'.comp (g A) (frame.hasFDerivAt.comp (g A)
    (contDiff_model.differentiable (by simp) (g A)).hasFDerivAt)
  have h2 := h1.unique ((hasFDerivAt_id (g A)).snd.snd.congr_of_eventuallyEq
    ((hg.left_inv hA).mono fun x hx => congrArg (fun x : ℝ × ℂ × ℂ => x.2.2) hx))
  exact fun c => ⟨_, congrArg (fun D : ℝ × ℂ × ℂ →L[ℝ] ℂ => D (0, 0, c)) h2⟩

include hg' in
theorem eventually_eq (hA : A ∈ U) (hA' : A ∈ U') {c : ℝ × ℂ × ℂ → ℝ × ℂ × ℂ}
    (hc : ContinuousAt c (g A)) (h : ∀ᶠ x in 𝓝 (g A), model (c x) = model x)
    (h' : g' A = c (g A)) : ∀ᶠ B in 𝓝 A, g' B = c (g B) := by
  have h1 := (hg.contDiffAt hA).continuousAt
  filter_upwards [hg.isOpen.mem_nhds hA, h1.eventually h,
    (hc.comp h1).eventually (h' ▸ hg'.left_inv hA')] with B h2 h3 h4
  rwa [Function.comp_apply, h3, hg.right_inv h2] at h4

include hg' in
theorem isConformalAt (hA : A ∈ U) (hA' : A ∈ U') :
    IsConformalAt 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) (fun B => (g B).2.2) (fun B => (g' B).2.2)
      A := by
  by_cases h : A ∈ cone
  · have h1 := (hg.eq_zero_iff hA).2 h
    have h2 := (hg'.eq_zero_iff hA').2 h
    have h3 := frame.injective ((hg.right_inv hA).trans (hg'.right_inv hA').symm)
    rcases eq_or_eq_opposite (hg.pos hA) (hg'.pos hA') h1 h2 h3 with h4 | ⟨h4, h5⟩
    · refine ⟨fun _ => 1, .of_forall fun _ => contMDiffAt_const, one_ne_zero, .inl ?_⟩
      filter_upwards [hg.eventually_eq hg' hA hA' continuousAt_id (.of_forall fun _ => rfl) h4]
        with B hB
      rw [hB, one_mul]
      rfl
    · have h6 : conj (g A).2.1 ^ 2 - conj (g A).2.2 ≠ 0 := by
        rw [h1, map_zero, sub_zero]
        exact pow_ne_zero _ ((map_ne_zero _).2 h4)
      have h7 : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℂ => conj x.2.1 ^ 2 - conj x.2.2 :=
        ((Complex.conjCLE.contDiff.comp contDiff_snd.fst).pow 2).sub
          (Complex.conjCLE.contDiff.comp contDiff_snd.snd)
      have h8 := h7.continuous.continuousAt.eventually_ne h6
      refine IsConformalAt.symm ⟨fun B => ((conj (g B).2.1 ^ 2 - conj (g B).2.2) ^ 2)⁻¹, ?_,
        inv_ne_zero (pow_ne_zero _ h6), .inr ?_⟩
      · filter_upwards [hg.isOpen.mem_nhds hA, (hg.contDiffAt hA).continuousAt.eventually h8] with
          B hB hB' using (((h7.contDiffAt.comp B (hg.contDiffAt hB)).pow 2).inv
            (pow_ne_zero _ hB')).contMDiffAt
      · filter_upwards [hg.eventually_eq hg' hA hA' (continuousAt_opposite h6)
          (h8.mono fun x => model_opposite) h5] with B hB
        rw [hB, inv_mul_eq_div]
        rfl
  · exact .of_ne_zero (hg.eventually_contMDiffAt hA) (hg'.eventually_contMDiffAt hA')
      ((hg.eq_zero_iff hA).not.2 h) ((hg'.eq_zero_iff hA').not.2 h)

/-- Over the matrices of rank one there are square roots. -/
theorem exists_isRootAt {x : ℝ × ProjectivePlane} (hx : 0 < x.1) (hA : coneMap x ∈ U)
    (h : coneMap x ∈ cone) : ∃ w, IsRootAt (𝓘(ℝ, ℝ).prod (𝓡 4))
      𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) coneMap (fun B => (g B).2.2) w x := by
  have h1 := (hg.eq_zero_iff hA).2 h
  obtain ⟨l, m, hl, h2, rfl⟩ : ∃ l m, 0 < l ∧ g (coneMap x) = (l, m, 0) ∧ lift (l, m, 0) = x := by
    refine ⟨(g (coneMap x)).1, (g (coneMap x)).2.1, hg.pos hA, Prod.ext rfl (Prod.ext rfl h1), ?_⟩
    have h2 : coneMap (lift ((g (coneMap x)).1, (g (coneMap x)).2.1, 0)) = coneMap x := by
      rw [coneMap_lift, zero_pow two_ne_zero, ← h1]
      exact hg.right_inv hA
    obtain ⟨h3, h4⟩ := (coneMap_eq_iff (lift_fst_pos (hg.pos hA) _ _) hx).1 h2
    rw [(coneMap_mem_cone_iff hx).1 h, or_self] at h4
    exact Prod.ext h3 h4
  have h3 := isLocalDiffeomorphAt_lift hl.ne' m
  have h4 : IsRootAt 𝓘(ℝ, ℝ × ℂ × ℂ) 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) (coneMap ∘ lift)
      (fun B => (g B).2.2) (fun x => x.2.2) (l, m, 0) := by
    have h5 := contMDiff_coneMap.comp contMDiff_lift
    refine ⟨.of_forall h5, .of_forall fun y => contDiff_snd.snd.contMDiff y, ?_, fun v hv hv' => ?_⟩
    · have h6 : Continuous fun x : ℝ × ℂ × ℂ => (x.1, x.2.1, x.2.2 ^ 2) := by fun_prop
      have h7 : ∀ᶠ x in 𝓝 (l, m, (0 : ℂ) ^ 2), g (frame (model x)) = x := by
        rw [zero_pow two_ne_zero, ← h2]
        exact hg.left_inv hA
      filter_upwards [(h6.tendsto (l, m, 0)).eventually h7] with y hy
      rw [Function.comp_apply, coneMap_lift, hy]
    · rw [mfderiv_eq_fderiv] at hv hv'
      have h6 := eq_zero_of_hasDerivAt_coneMap_lift hl.ne' ((((h5.contDiff.differentiable (by simp))
        (l, m, 0)).hasFDerivAt.hasLineDerivAt v).congr_deriv hv)
      rw [(hasFDerivAt_id (l, m, (0 : ℂ))).snd.snd.fderiv] at hv'
      exact Prod.ext h6.1 (Prod.ext h6.2 hv')
  refine ⟨_, (IsRootAt.comp (φ := h3.localInverse) (z := lift (l, m, 0))
    ((h3.localInverse_left_inv h3.localInverse_mem_target).symm ▸ h4)
      h3.localInverse_isLocalDiffeomorphAt).congr ?_⟩
  filter_upwards [h3.localInverse_eventuallyEq_right] with y hy using congrArg coneMap hy.symm

end IsInverse

end ConeModel

/-- **The double cover is branched along the matrices of rank one.**  These have local equations of
which the cover contains square roots. -/
theorem exists_isEquationSystem_cone : ∃ (ι : Type) (U : ι → Set (ℂ × EuclideanSpace ℝ (Fin 3)))
    (f : ι → ℂ × EuclideanSpace ℝ (Fin 3) → ℂ),
    IsEquationSystem 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) cone U f ∧ cone ⊆ ⋃ i, U i ∧
      ∀ i, ∀ x : ℝ × ProjectivePlane, 0 < x.1 → coneMap x ∈ U i → ∃ w,
        IsRootAt (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) coneMap (f i) w x := by
  refine ⟨{q : Set (ℂ × EuclideanSpace ℝ (Fin 3)) × (ℂ × EuclideanSpace ℝ (Fin 3) → ℝ × ℂ × ℂ) //
    IsInverse q.1 q.2}, fun i => i.1.1, fun i A => (i.1.2 A).2.2, ⟨fun i => i.2.isOpen,
      fun i => i.2.contDiffOn.snd.snd.contMDiffOn, fun {i} _ hA => i.2.eq_zero_iff hA,
      fun {i} _ hA _ => i.2.surjective hA, fun {i j} _ hA hA' => i.2.isConformalAt j.2 hA hA'⟩,
    fun A hA => ?_, fun i x hx hA => ?_⟩
  · obtain ⟨l, m, hl, rfl⟩ := exists_frame_model_eq hA
    obtain ⟨U, g, hg, hA'⟩ := exists_isInverse hl m
    exact mem_iUnion.2 ⟨⟨(U, g), hg⟩, hA'⟩
  · by_cases h : coneMap x ∈ cone
    · exact i.2.exists_isRootAt hx hA h
    · exact FurtherProofs.Orbifold.exists_isRootAt_of_ne_zero
        (isLocalDiffeomorphAt_coneMap hx ((coneMap_mem_cone_iff hx).not.1 h))
        (i.2.eventually_contMDiffAt hA) ((i.2.eq_zero_iff hA).not.2 h)

end FurtherProofs.SkeinTriangle
