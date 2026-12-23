/-
Closed surfaces in the unit sphere.
-/
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.InteriorDerivative
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.LineCoordinate
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Closed surfaces in the unit sphere

An injective holomorphic map of a closed Riemann surface to the unit sphere of `ℝ³` is an
immersion, and immersions of closed surfaces are onto.

## Main results

* `FurtherProofs.OoguriVafa.injective_mvfderiv_of_cross`: injective holomorphic maps.
* `FurtherProofs.OoguriVafa.range_eq_sphere`: immersions are onto.
-/

open Filter Function Set SkeinCount Topology
open scoped Manifold ContDiff Matrix

noncomputable section

namespace FurtherProofs.OoguriVafa

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {n : S → Fin 3 → ℝ}

/-- The derivative of a map to the unit sphere is tangent to it. -/
theorem dotProduct_mvfderiv (hn : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℝ) ∞ n)
    (h1 : ∀ p, n p ⬝ᵥ n p = 1) (p : S) (v : EuclideanSpace ℝ (Fin 2)) :
    n p ⬝ᵥ mvfderiv (𝓡∂ 2) n p v = 0 := by
  have hf : HasFDerivAt (fun a : Fin 3 → ℝ => a ⬝ᵥ a) (∑ i, (n p i • ContinuousLinearMap.proj i +
      n p i • ContinuousLinearMap.proj i) : (Fin 3 → ℝ) →L[ℝ] ℝ) (n p) :=
    HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_apply i _).mul (hasFDerivAt_apply i _)
  have h2 := (hf.hasMFDerivAt.comp p ((hn p).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  rw [show (fun a : Fin 3 → ℝ => a ⬝ᵥ a) ∘ n = fun _ => (1 : ℝ) from funext h1, mfderiv_const] at h2
  generalize hw : (mvfderiv (𝓡∂ 2) n p v : Fin 3 → ℝ) = w
  have h3 : (∑ i, (n p i • ContinuousLinearMap.proj i +
      n p i • ContinuousLinearMap.proj i) : (Fin 3 → ℝ) →L[ℝ] ℝ) w = 0 :=
    hw ▸ (DFunLike.congr_fun h2 v).symm
  simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Finset.sum_add_distrib] at h3
  exact self_eq_neg.1 (eq_neg_of_add_eq_zero_left h3)

/-- The half turn about the first axis. -/
def halfTurn : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => ![a 0, -a 1, -a 2]
      map_add' := fun a b => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c a => by ext i; fin_cases i <;> simp }

/-- The values of the half turn. -/
theorem halfTurn_apply (a : Fin 3 → ℝ) : halfTurn a = ![a 0, -a 1, -a 2] := rfl

/-- The half turn is its own inverse. -/
theorem involutive_halfTurn : Involutive halfTurn := fun a => by
  ext i
  fin_cases i <;> simp [halfTurn_apply]

/-- The half turn preserves lengths. -/
theorem halfTurn_dotProduct_self (a : Fin 3 → ℝ) : halfTurn a ⬝ᵥ halfTurn a = a ⬝ᵥ a := by
  simp [halfTurn_apply, dotProduct, Fin.sum_univ_three]

/-- The derivative of a map to the sphere after the half turn. -/
theorem mvfderiv_halfTurn_comp (hn : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (p : S)
    (v : EuclideanSpace ℝ (Fin 2)) :
    mvfderiv (𝓡∂ 2) (halfTurn ∘ n) p v = halfTurn (mvfderiv (𝓡∂ 2) n p v) :=
  DFunLike.congr_fun ((halfTurn.hasFDerivAt.hasMFDerivAt).comp p
    ((hn p).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv v

/-- The coordinate of a map to the sphere. -/
theorem mvfderiv_lineCoord_comp {p : S} (hn : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℝ) n p)
    (hp : n p 2 ≠ -1) (v : EuclideanSpace ℝ (Fin 2)) :
    MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (fun q => lineCoord (n q)) p ∧
    mvfderiv (𝓡∂ 2) (fun q => lineCoord (n q)) p v =
      fderiv ℝ lineCoord (n p) (mvfderiv (𝓡∂ 2) n p v) := by
  have h := (((contDiffAt_lineCoord hp).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt).comp p
    hn.hasMFDerivAt
  exact ⟨h.mdifferentiableAt, DFunLike.congr_fun h.mfderiv v⟩

variable [BorderedRiemannSurface S]

/-- An injective holomorphic map of a closed surface to the sphere is an immersion off the south
pole. -/
theorem injective_mvfderiv_of_cross_of_ne (hS : (𝓡∂ 2).boundary S = ∅)
    (hn : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (h1 : ∀ p, n p ⬝ᵥ n p = 1)
    (ht : ∀ p v, mvfderiv (𝓡∂ 2) n p (turn v) = n p ⨯₃ mvfderiv (𝓡∂ 2) n p v)
    (hi : Injective n) {p : S} (hp : n p 2 ≠ -1) : Injective (mvfderiv (𝓡∂ 2) n p) := by
  have hd : ∀ q, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℝ) n q := hn.mdifferentiable (by simp)
  have h := injective_mvfderiv_of_injOn (f := fun q => lineCoord (n q)) hS
    (isOpen_ne_fun ((continuous_apply 2).comp hn.continuous) continuous_const) hp
    (fun q hq => (mvfderiv_lineCoord_comp (hd q) hq 0).1) (fun q hq v => by
      rw [(mvfderiv_lineCoord_comp (hd q) hq _).2, (mvfderiv_lineCoord_comp (hd q) hq _).2, ht]
      exact fderiv_lineCoord_cross (h1 q) hq (dotProduct_mvfderiv hn h1 q v))
    fun q hq q' hq' h => hi (by
      rw [← linePoint_lineCoord (h1 q) hq, ← linePoint_lineCoord (h1 q') hq']
      exact congrArg linePoint h)
  exact fun v v' hv => h ((mvfderiv_lineCoord_comp (hd p) hp v).2.trans
    ((congrArg (fderiv ℝ lineCoord (n p)) hv).trans (mvfderiv_lineCoord_comp (hd p) hp v').2.symm))

/-- An injective holomorphic map of a closed surface to the sphere is an immersion. -/
theorem injective_mvfderiv_of_cross (hS : (𝓡∂ 2).boundary S = ∅)
    (hn : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (h1 : ∀ p, n p ⬝ᵥ n p = 1)
    (ht : ∀ p v, mvfderiv (𝓡∂ 2) n p (turn v) = n p ⨯₃ mvfderiv (𝓡∂ 2) n p v)
    (hi : Injective n) (p : S) : Injective (mvfderiv (𝓡∂ 2) n p) := by
  rcases ne_or_eq (n p 2) (-1) with hp | hp
  · exact injective_mvfderiv_of_cross_of_ne hS hn h1 ht hi hp
  have h := injective_mvfderiv_of_cross_of_ne (n := halfTurn ∘ n) (p := p) hS
    (halfTurn.contDiff.contMDiff.comp hn) (fun q => (halfTurn_dotProduct_self _).trans (h1 q))
    (fun q v => ?_) (involutive_halfTurn.injective.comp hi) ?_
  · exact fun v v' hv => h ((mvfderiv_halfTurn_comp hn p v).trans ((congrArg halfTurn hv).trans
      (mvfderiv_halfTurn_comp hn p v').symm))
  · rw [mvfderiv_halfTurn_comp hn, mvfderiv_halfTurn_comp hn, ht, comp_apply]
    generalize (mvfderiv (𝓡∂ 2) n q v : Fin 3 → ℝ) = w
    ext i
    fin_cases i <;> simp [halfTurn_apply, cross_apply] <;> ring
  · simp [halfTurn_apply, hp]
    norm_num

omit [BorderedRiemannSurface S] in
/-- The derivative of the coordinate is injective on tangent vectors of the sphere. -/
theorem eq_zero_of_fderiv_lineCoord_eq_zero {n a : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (h : n 2 ≠ -1)
    (ha : n ⬝ᵥ a = 0) (h0 : fderiv ℝ lineCoord n a = 0) : a = 0 := by
  have h2 : 1 + n 2 ≠ 0 := fun h2 => h (by linarith)
  rw [fderiv_lineCoord h, Complex.ext_iff] at h0
  simp only [Complex.zero_re, Complex.zero_im, div_eq_zero_iff, pow_eq_zero_iff (two_ne_zero), h2,
    or_false] at h0
  simp only [dotProduct, Fin.sum_univ_three] at hn ha
  have h3 : a 2 = 0 := by
    refine (mul_eq_zero.1 (?_ : (1 + n 2) * a 2 = 0)).resolve_left h2
    linear_combination -n 0 * h0.1 - n 1 * h0.2 + (1 + n 2) * ha - a 2 * hn
  ext i
  fin_cases i
  · simpa [h3, h2] using h0.1
  · simpa [h3, h2] using h0.2
  · exact h3

omit [BorderedRiemannSurface S] in
/-- The image of an immersion in the sphere contains a neighbourhood of each of its points off the
south pole. -/
theorem eventually_mem_range_of_ne (hS : (𝓡∂ 2).boundary S = ∅)
    (hn : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (h1 : ∀ p, n p ⬝ᵥ n p = 1) {p : S}
    (hd : Injective (mvfderiv (𝓡∂ 2) n p)) (hp : n p 2 ≠ -1) :
    ∀ᶠ y in 𝓝[{a | a ⬝ᵥ a = 1}] n p, y ∈ range n := by
  set φ := extChartAt (𝓡∂ 2) p
  have hφ : φ.symm (φ p) = p := extChartAt_to_inv p
  have hq : p ∈ (𝓡∂ 2).interior S := by
    rw [← ModelWithCorners.compl_boundary, hS]
    exact notMem_empty p
  have hr : range (𝓡∂ 2) ∈ 𝓝 (φ p) := mem_interior_iff_mem_nhds.1 hq
  have h2 : ContDiffAt ℝ ∞ (n ∘ φ.symm) (φ p) := (contMDiffAt_iff.1 (hn p)).2.contDiffAt hr
  have h3 := hasFDerivAt_comp_extChartAt hq ((hn p).mdifferentiableAt (by simp))
  have hL : ContDiffAt ℝ ∞ lineCoord ((n ∘ φ.symm) (φ p)) :=
    contDiffAt_lineCoord (by rwa [comp_apply, hφ])
  have hG : ContDiffAt ℝ ∞ (lineCoord ∘ n ∘ φ.symm) (φ p) := hL.comp (φ p) h2
  have hG' : fderiv ℝ (lineCoord ∘ n ∘ φ.symm) (φ p) = (fderiv ℝ lineCoord (n p)).comp
      (show EuclideanSpace ℝ (Fin 2) →L[ℝ] Fin 3 → ℝ from mvfderiv (𝓡∂ 2) n p) := by
    rw [((hL.differentiableAt (by simp)).hasFDerivAt.comp (φ p) h3).fderiv, comp_apply, hφ]
  have hsurj : (fderiv ℝ (lineCoord ∘ n ∘ φ.symm) (φ p)).range = ⊤ := by
    refine LinearMap.range_eq_top.2 ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp)).1 ((injective_iff_map_eq_zero _).2 fun v hv => hd (Eq.trans ?_ (map_zero _).symm)))
    exact eq_zero_of_fderiv_lineCoord_eq_zero (h1 p) hp (dotProduct_mvfderiv hn h1 p v)
      ((DFunLike.congr_fun hG' v).symm.trans hv)
  have hmap := (hG.hasStrictFDerivAt (by simp)).map_nhds_eq_of_surj hsurj
  have hN : {x | n (φ.symm x) 2 ≠ -1} ∈ 𝓝 (φ p) := by
    refine ((continuous_apply 2).continuousAt.comp h2.continuousAt).eventually_ne ?_
    rwa [comp_apply, comp_apply, hφ]
  have h4 := image_mem_map (m := lineCoord ∘ n ∘ φ.symm) hN
  rw [hmap] at h4
  have h5 := hL.continuousAt.eventually_mem h4
  rw [comp_apply, hφ] at h5
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h5,
    nhdsWithin_le_nhds ((continuous_apply 2).continuousAt.eventually_ne hp)] with y hy hy' hy2
  obtain ⟨x, hx, hxy⟩ := hy'
  refine ⟨φ.symm x, ?_⟩
  rw [← linePoint_lineCoord hy hy2, ← linePoint_lineCoord (h1 _) hx]
  exact congrArg linePoint hxy

omit [BorderedRiemannSurface S] in
/-- The image of an immersion in the sphere contains a neighbourhood of each of its points. -/
theorem eventually_mem_range (hS : (𝓡∂ 2).boundary S = ∅)
    (hn : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (h1 : ∀ p, n p ⬝ᵥ n p = 1) {p : S}
    (hd : Injective (mvfderiv (𝓡∂ 2) n p)) : ∀ᶠ y in 𝓝[{a | a ⬝ᵥ a = 1}] n p, y ∈ range n := by
  rcases ne_or_eq (n p 2) (-1) with hp | hp
  · exact eventually_mem_range_of_ne hS hn h1 hd hp
  have h := eventually_mem_range_of_ne (n := halfTurn ∘ n) (p := p) hS
    (halfTurn.contDiff.contMDiff.comp hn) (fun q => (halfTurn_dotProduct_self _).trans (h1 q))
    (fun v v' hv => hd (involutive_halfTurn.injective ((mvfderiv_halfTurn_comp hn p v).symm.trans
      (hv.trans (mvfderiv_halfTurn_comp hn p v'))))) (by simp [halfTurn_apply, hp]; norm_num)
  have ht : Tendsto halfTurn (𝓝[{a | a ⬝ᵥ a = 1}] n p) (𝓝[{a | a ⬝ᵥ a = 1}] (halfTurn ∘ n) p) :=
    halfTurn.continuous.continuousWithinAt.tendsto_nhdsWithin fun a ha =>
      (halfTurn_dotProduct_self a).trans ha
  filter_upwards [ht.eventually h] with y hy
  obtain ⟨q, hq⟩ := hy
  exact ⟨q, involutive_halfTurn.injective hq⟩

omit [BorderedRiemannSurface S] in
/-- An immersion of a closed surface in the sphere is onto. -/
theorem range_eq_sphere [CompactSpace S] [Nonempty S] (hS : (𝓡∂ 2).boundary S = ∅)
    (hn : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (h1 : ∀ p, n p ⬝ᵥ n p = 1)
    (hd : ∀ p, Injective (mvfderiv (𝓡∂ 2) n p)) : range n = {a | a ⬝ᵥ a = 1} := by
  have hc : IsPreconnected {a : Fin 3 → ℝ | a ⬝ᵥ a = 1} := by
    have hr : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by norm_num : 1 < 3)
    convert! (isPreconnected_sphere hr 0 1).image _
      (PiLp.continuous_ofLp 2 _).continuousOn using 1
    have h2 : ∀ x : EuclideanSpace ℝ (Fin 3), x ∈ Metric.sphere 0 1 ↔ x.ofLp ⬝ᵥ x.ofLp = 1 :=
      fun x => by
        rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
          EuclideanSpace.real_norm_sq_eq, one_pow]
        simp only [dotProduct, sq]
    exact Subset.antisymm (fun a ha => ⟨WithLp.toLp 2 a, (h2 _).2 ha, rfl⟩)
      (image_subset_iff.2 fun x hx => (h2 x).1 hx)
  have : PreconnectedSpace {a : Fin 3 → ℝ | a ⬝ᵥ a = 1} := Subtype.preconnectedSpace hc
  have h2 : IsClopen (Subtype.val ⁻¹' range n : Set {a : Fin 3 → ℝ | a ⬝ᵥ a = 1}) := by
    refine ⟨(isCompact_range hn.continuous).isClosed.preimage continuous_subtype_val,
      isOpen_iff_mem_nhds.2 ?_⟩
    rintro ⟨_, hy⟩ ⟨p, rfl⟩
    exact preimage_coe_mem_nhds_subtype.2 (eventually_mem_range hS hn h1 (hd p))
  obtain ⟨p⟩ := ‹Nonempty S›
  have h3 := h2.eq_univ ⟨⟨n p, h1 p⟩, p, rfl⟩
  exact Subset.antisymm (range_subset_iff.2 h1) fun y hy => h3.ge (mem_univ ⟨y, hy⟩)

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
