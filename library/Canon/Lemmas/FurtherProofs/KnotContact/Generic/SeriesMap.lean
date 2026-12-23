/-
Series with absolutely summable coefficients as bounded linear maps of the coefficients.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.UniformBounds
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Series

/-!
# Series as maps of their coefficients

The sums `∑ t i • f i` with absolutely summable coefficients `t` and bounded terms `f i` are the
values of one bounded linear map at `t`.  If the terms depend smoothly on a parameter, with bounds
for the derivatives that do not depend on `i`, then this map does, too, in the norm of operators.

## Main definition

* `KnotContact.seriesMap f`: the linear map `t ↦ ∑ t i • f i`.

## Main result

* `KnotContact.hasUniformDerivBounds_seriesMap`: it depends smoothly on parameters.
-/

open Set Metric
open scoped ContDiff Topology

noncomputable section

namespace KnotContact

universe u

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : ℕ → F} {C : ℝ}

/-- Series with absolutely summable coefficients and bounded terms converge. -/
theorem hasSum_smul_lp (t : lp (fun _ : ℕ => ℝ) 1) (hf : ∀ i, ‖f i‖ ≤ C) :
    HasSum (fun i => t i • f i) (∑' i, t i • f i) ∧ ‖∑' i, t i • f i‖ ≤ C * ‖t‖ := by
  have h1 := (summable_norm_lp t).hasSum.mul_right C
  have h2 (i : ℕ) : ‖t i • f i‖ ≤ ‖t i‖ * C := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hf i) (norm_nonneg _)
  rw [tsum_norm_lp, mul_comm] at h1
  exact ⟨(Summable.of_norm_bounded h1.summable h2).hasSum, tsum_of_norm_bounded h1 h2⟩

open Classical in
/-- The sum of the series `∑ t i • f i` as a linear map of the coefficients; zero if the terms `f i`
are not bounded. -/
def seriesMap (f : ℕ → F) : lp (fun _ : ℕ => ℝ) 1 →L[ℝ] F :=
  if h : ∃ C : ℝ, ∀ i, ‖f i‖ ≤ C then
    LinearMap.mkContinuous
      { toFun := fun t => ∑' i, t i • f i
        map_add' := fun s t => by
          refine HasSum.unique (hasSum_smul_lp (s + t) h.choose_spec).1 ?_
          refine ((hasSum_smul_lp s h.choose_spec).1.add
            (hasSum_smul_lp t h.choose_spec).1).congr_fun fun i => ?_
          exact add_smul (s i : ℝ) (t i) (f i)
        map_smul' := fun c t => by
          simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
          exact tsum_const_smul'' c }
      h.choose fun t => (hasSum_smul_lp t h.choose_spec).2
  else 0

theorem seriesMap_apply (hf : ∀ i, ‖f i‖ ≤ C) (t : lp (fun _ : ℕ => ℝ) 1) :
    seriesMap f t = ∑' i, t i • f i := by
  rw [seriesMap, dif_pos ⟨C, hf⟩]
  rfl

theorem norm_seriesMap_le (hf : ∀ i, ‖f i‖ ≤ C) : ‖seriesMap f‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hf 0)) fun t => by
    rw [seriesMap_apply hf]
    exact (hasSum_smul_lp t hf).2

end

/-- The remainder of Taylor's formula along a segment where the derivative varies little. -/
theorem norm_sub_sub_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E → E →L[ℝ] F} {x y : E} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ z ∈ segment ℝ x y, HasFDerivAt f (f' z) z)
    (hf' : ∀ z ∈ segment ℝ x y, ‖f' z - f' x‖ ≤ C * ‖z - x‖) :
    ‖f y - f x - f' x (y - x)‖ ≤ C * ‖y - x‖ * ‖y - x‖ := by
  refine (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun z hz => (hf z hz).hasFDerivWithinAt) (fun z hz => (hf' z hz).trans ?_)
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  gcongr
  exact norm_sub_le_of_mem_segment hz

/-- If the derivatives of the terms are uniformly Lipschitz, then the linear map depends
differentiably on the parameter. -/
theorem hasFDerivAt_seriesMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {f : ℕ → E → F}
    {f' : ℕ → E → E →L[ℝ] F} {s : Set E} (hs : IsOpen s) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ j, ∀ x ∈ s, HasFDerivAt (f j) (f' j x) x ∧ ‖f j x‖ ≤ C ∧ ‖f' j x‖ ≤ C)
    (hf' : ∀ j x y, segment ℝ x y ⊆ s → ‖f' j y - f' j x‖ ≤ C * ‖y - x‖) {x : E} (hx : x ∈ s) :
    HasFDerivAt (fun x => seriesMap fun j => f j x) (seriesMap fun j => f' j x).flip x := by
  set L := (seriesMap fun j => f' j x).flip
  have h : HasFDerivAt (𝕜 := ℝ) (fun y => (seriesMap fun j => f j y) - (seriesMap fun j => f j x) -
      L (y - x)) 0 x := by
    refine Asymptotics.IsBigO.hasFDerivAt (n := 2) (.of_bound C ?_) one_lt_two
    obtain ⟨ε, hε, hεs⟩ := isOpen_iff.1 hs x hx
    filter_upwards [ball_mem_nhds x hε] with y hy
    have hxy : segment ℝ x y ⊆ s :=
      ((convex_ball x ε).segment_subset (mem_ball_self hε) hy).trans hεs
    have hys := hxy (right_mem_segment ℝ x y)
    rw [norm_pow, norm_norm]
    have h1 (j : ℕ) : ‖f j y - f j x - f' j x (y - x)‖ ≤ C * ‖y - x‖ ^ 2 := by
      rw [pow_two, ← mul_assoc]
      exact norm_sub_sub_le hC (fun z hz => (hf j z (hxy hz)).1) fun z hz =>
        hf' j x z (((convex_segment x y).segment_subset (left_mem_segment ℝ x y) hz).trans hxy)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun t => ?_
    have h2 := ((hasSum_smul_lp t fun j => (hf j y hys).2.1).1.sub
      (hasSum_smul_lp t fun j => (hf j x hx).2.1).1).sub
        ((hasSum_smul_lp t fun j => (hf j x hx).2.2).1.mapL (.apply ℝ F (y - x)))
    have h3 := hasSum_smul_lp t h1
    have h4 := h2.unique (h3.1.congr_fun fun j => by simp [smul_sub])
    have h5 : L (y - x) t = (∑' j, t j • f' j x) (y - x) :=
      congrArg (fun A : E →L[ℝ] F => A (y - x)) (seriesMap_apply (fun j => (hf j x hx).2.2) t)
    rw [sub_apply, sub_apply, h5, seriesMap_apply fun j => (hf j y hys).2.1,
      seriesMap_apply fun j => (hf j x hx).2.1]
    exact (congrArg norm h4).trans_le h3.2
  have h6 := (h.add_const (seriesMap fun j => f j x)).add
    (L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x))
  rw [zero_add, ContinuousLinearMap.comp_id] at h6
  refine h6.congr_of_eventuallyEq (.of_forall fun y => ?_)
  simp only [Pi.add_apply, Function.comp_apply, id]
  abel

open FloerAnalysis (HasUniformDerivBounds)

private theorem hasUniformDerivBounds_seriesMap_nat {ι : Type*} {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set E} (hs : IsOpen s) (n : ℕ) :
    ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {f : ι × ℕ → E → F}, HasUniformDerivBounds ⊤ f s →
        HasUniformDerivBounds n (fun i x => seriesMap fun j => f (i, j) x) s := by
  have key {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      {f : ι × ℕ → E → F} (hf : HasUniformDerivBounds ⊤ f s) :
      (∃ C : ℝ, ∀ i, ∀ x ∈ s, ‖seriesMap fun j => f (i, j) x‖ ≤ C) ∧ ∀ i, ∀ x ∈ s,
        HasFDerivAt (fun x => seriesMap fun j => f (i, j) x)
          (seriesMap fun j => fderivWithin ℝ (f (i, j)) s x).flip x := by
    obtain ⟨C₀, hC₀, h0⟩ := hf.exists_norm_le
    have hf' := hf.fderivWithin (m := ⊤) hs.uniqueDiffOn le_top
    obtain ⟨C₁, hC₁, h1⟩ := hf'.exists_norm_le
    obtain ⟨C₂, hC₂, h2⟩ := (hf'.of_le le_top).exists_norm_sub_le hs
    refine ⟨⟨C₀, fun i x hx => norm_seriesMap_le fun j => h0 (i, j) x hx⟩, fun i x hx => ?_⟩
    refine hasFDerivAt_seriesMap (f := fun j => f (i, j))
      (f' := fun j => fderivWithin ℝ (f (i, j)) s) hs (C := max C₀ (max C₁ C₂))
      (le_max_of_le_left hC₀) (fun j x hx => ⟨?_, (h0 _ x hx).trans (le_max_left _ _),
        (h1 _ x hx).trans (le_max_of_le_right (le_max_left _ _))⟩)
      (fun j x y hxy => (h2 _ x y hxy).trans ?_) hx
    · exact (((hf.1 (i, j)).differentiableOn (by simp)) x hx).hasFDerivWithinAt.hasFDerivAt
        (hs.mem_nhds hx)
    · gcongr
      exact le_max_of_le_right (le_max_right _ _)
  induction n with
  | zero =>
    intro F _ _ _ f hf
    obtain ⟨⟨C, hC⟩, h⟩ := key hf
    refine ⟨fun i => contDiffOn_zero.2 fun x hx => (h i x hx).continuousAt.continuousWithinAt,
      fun k hk => ⟨C, fun i x hx => ?_⟩⟩
    obtain rfl : k = 0 := by simpa using hk
    rw [norm_iteratedFDerivWithin_zero]
    exact hC i x hx
  | succ n ih =>
    intro F _ _ _ f hf
    obtain ⟨⟨C, hC⟩, h⟩ := key hf
    have h1 := (ih (hf.fderivWithin (m := ⊤) hs.uniqueDiffOn le_top)).clm_comp
      (Z := E →L[ℝ] lp (fun _ : ℕ => ℝ) 1 →L[ℝ] F)
      (ContinuousLinearMap.flipₗᵢ ℝ (lp (fun _ : ℕ => ℝ) 1) E F).toContinuousLinearEquiv
      hs.uniqueDiffOn
    push_cast
    refine .of_fderivWithin hs.uniqueDiffOn hC (fun i x hx =>
      (h i x hx).differentiableAt.differentiableWithinAt) (h1.congr fun i x hx => ?_)
    exact (h i x hx).hasFDerivWithinAt.fderivWithin (hs.uniqueDiffOn x hx)

/-- **The linear maps depend smoothly on parameters**, with uniform bounds for the derivatives, if
the terms do. -/
theorem hasUniformDerivBounds_seriesMap {ι : Type*} {E F : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {s : Set E}
    (hs : IsOpen s) {f : ι × ℕ → E → F} (hf : HasUniformDerivBounds ⊤ f s) :
    HasUniformDerivBounds ⊤ (fun i x => seriesMap fun j => f (i, j) x) s :=
  ⟨fun i => contDiffOn_infty.2 fun n => (hasUniformDerivBounds_seriesMap_nat hs n hf).1 i,
    fun k _ => (hasUniformDerivBounds_seriesMap_nat hs k hf).2 k le_rfl⟩

end KnotContact

end
