/-
A uniform Lipschitz estimate for the velocity field of a smooth family of links.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Algebra.Ring.Periodic

/-!
# The velocity of an isotopy is Lipschitz on its track

For a family `F u i t` of closed curves (`i` in a finite type, period `P` in `t`) that is twice
continuously differentiable in `(u, t)` and, for each `u ∈ [0, 1]`, consists of immersed curves
without self-intersections and with pairwise disjoint images, the velocity `∂F/∂u`, regarded as a
function on the image of `F u`, is Lipschitz for the distance of the ambient space, with a
constant that does not depend on `u ∈ [0, 1]`: `IsotopyTrack.exists_lipschitz_on_track`.

This is the estimate that lets the velocity be extended to a Lipschitz vector field on the
ambient space, whose flow then carries the curves along.
-/

open Set Metric Filter Topology
open scoped NNReal

namespace IsotopyTrack

/-- A real function on a finite type is bounded above by a nonnegative constant. -/
theorem exists_forall_le_of_finite {ι : Type*} [Finite ι] (f : ι → ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ i, f i ≤ M := by
  obtain ⟨M, hM⟩ := Set.finite_range f |>.bddAbove
  exact ⟨max M 0, le_max_right _ _, fun i => (hM ⟨i, rfl⟩).trans (le_max_left _ _)⟩

/-- A positive real function on a finite type is bounded below by a positive constant. -/
theorem exists_pos_forall_ge_of_finite {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ m, 0 < m ∧ ∀ i, m ≤ f i := by
  obtain ⟨M, hM0, hM⟩ := exists_forall_le_of_finite fun i => (f i)⁻¹
  refine ⟨(M + 1)⁻¹, by positivity, fun i => ?_⟩
  rw [inv_le_comm₀ (by positivity) (hf i)]
  linarith [hM i]

/-- A continuous function that is positive on a compact set is bounded below there by a
positive constant. -/
theorem exists_pos_forall_ge_of_isCompact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {f : X → ℝ} (hf : ContinuousOn f K) (hpos : ∀ x ∈ K, 0 < f x) :
    ∃ c, 0 < c ∧ ∀ x ∈ K, c ≤ f x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x hx => (notMem_empty x hx).elim⟩
  · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hf
    exact ⟨f x, hpos x hx, fun y hy => hmin hy⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}

/-- The velocity of a family of curves `F u i t` in the deformation parameter `u`. -/
noncomputable def velU (F : ℝ → ι → ℝ → E) (u : ℝ) (i : ι) (t : ℝ) : E :=
  fderiv ℝ (fun p : ℝ × ℝ => F p.1 i p.2) (u, t) (1, 0)

/-- The velocity of a family of curves `F u i t` in the curve parameter `t`. -/
noncomputable def velT (F : ℝ → ι → ℝ → E) (u : ℝ) (i : ι) (t : ℝ) : E :=
  fderiv ℝ (fun p : ℝ × ℝ => F p.1 i p.2) (u, t) (0, 1)

variable {F : ℝ → ι → ℝ → E}

/-- The velocity `velU` is the derivative of the family in the deformation parameter. -/
theorem hasDerivAt_velU (hF : ∀ i, ContDiff ℝ 2 fun p : ℝ × ℝ => F p.1 i p.2) (u : ℝ) (i : ι)
    (t : ℝ) : HasDerivAt (fun u' => F u' i t) (velU F u i t) u := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => F p.1 i p.2)
      (fderiv ℝ (fun p : ℝ × ℝ => F p.1 i p.2) (u, t)) (u, t) :=
    ((hF i).differentiable (by norm_num)).differentiableAt.hasFDerivAt
  have h2 : HasDerivAt (fun u' : ℝ => (u', t)) ((1 : ℝ), (0 : ℝ)) u :=
    (hasDerivAt_id u).prodMk (hasDerivAt_const u t)
  exact h1.comp_hasDerivAt u h2

/-- The velocity `velT` is the derivative of the family in the curve parameter. -/
theorem hasDerivAt_velT (hF : ∀ i, ContDiff ℝ 2 fun p : ℝ × ℝ => F p.1 i p.2) (u : ℝ) (i : ι)
    (t : ℝ) : HasDerivAt (fun t' => F u i t') (velT F u i t) t := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => F p.1 i p.2)
      (fderiv ℝ (fun p : ℝ × ℝ => F p.1 i p.2) (u, t)) (u, t) :=
    ((hF i).differentiable (by norm_num)).differentiableAt.hasFDerivAt
  have h2 : HasDerivAt (fun t' : ℝ => (u, t')) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t u).prodMk (hasDerivAt_id t)
  exact h1.comp_hasDerivAt t h2

/-- The velocity in the deformation parameter of a twice continuously differentiable family is continuously differentiable. -/
theorem contDiff_velU (hF : ∀ i, ContDiff ℝ 2 fun p : ℝ × ℝ => F p.1 i p.2) (i : ι) :
    ContDiff ℝ 1 fun p : ℝ × ℝ => velU F p.1 i p.2 := by
  have h := (hF i).fderiv_right (m := 1) (by norm_num)
  exact h.clm_apply contDiff_const

/-- The velocity in the curve parameter of a twice continuously differentiable family is continuously differentiable. -/
theorem contDiff_velT (hF : ∀ i, ContDiff ℝ 2 fun p : ℝ × ℝ => F p.1 i p.2) (i : ι) :
    ContDiff ℝ 1 fun p : ℝ × ℝ => velT F p.1 i p.2 := by
  have h := (hF i).fderiv_right (m := 1) (by norm_num)
  exact h.clm_apply contDiff_const

/-- The velocity in the deformation parameter of a family of periodic curves is periodic. -/
theorem velU_add_period (hF : ∀ i, ContDiff ℝ 2 fun p : ℝ × ℝ => F p.1 i p.2) {P : ℝ}
    (hper : ∀ u i t, F u i (t + P) = F u i t) (u : ℝ) (i : ι) (t : ℝ) :
    velU F u i (t + P) = velU F u i t := by
  have h1 := hasDerivAt_velU hF u i (t + P)
  have h2 := hasDerivAt_velU hF u i t
  have : (fun u' => F u' i (t + P)) = fun u' => F u' i t := funext fun u' => hper u' i t
  rw [this] at h1
  exact h1.unique h2


/-- The velocity in the deformation parameter of a family of periodic curves is periodic. -/
theorem velU_periodic (hF : ∀ i, ContDiff ℝ 2 fun p : ℝ × ℝ => F p.1 i p.2) {P : ℝ}
    (hper : ∀ u i t, F u i (t + P) = F u i t) (u : ℝ) (i : ι) :
    Function.Periodic (velU F u i) P :=
  fun t => velU_add_period hF hper u i t

/-- A family that is continuously differentiable in both variables is Lipschitz in the second
variable, uniformly over a box and over finitely many indices. -/
theorem exists_lipschitz_time [Finite ι] (f : ℝ → ι → ℝ → E)
    (hf : ∀ i, ContDiff ℝ 1 fun p : ℝ × ℝ => f p.1 i p.2) (a b : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      ‖f u i s - f u i t‖ ≤ M * |s - t| := by
  have h : ∀ i, ∃ M : ℝ≥0,
      LipschitzOnWith M (fun p : ℝ × ℝ => f p.1 i p.2) (Icc 0 1 ×ˢ Icc a b) := fun i =>
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_Icc.prod isCompact_Icc)
      (hf i).locallyLipschitz.locallyLipschitzOn
  choose M hM using h
  obtain ⟨M', hM'0, hM'⟩ := exists_forall_le_of_finite fun i => (M i : ℝ)
  refine ⟨M', hM'0, fun i u hu s hs t ht => ?_⟩
  have := (hM i).dist_le_mul (u, s) ⟨hu, hs⟩ (u, t) ⟨hu, ht⟩
  rw [dist_eq_norm, Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)] at this
  exact this.trans (mul_le_mul_of_nonneg_right (hM' i) (abs_nonneg _))

omit [NormedSpace ℝ E] in
/-- A continuous nowhere-zero family is bounded below in norm on a box. -/
theorem exists_pos_le_norm [Finite ι] (f : ℝ → ι → ℝ → E)
    (hf : ∀ i, Continuous fun p : ℝ × ℝ => f p.1 i p.2) (a b : ℝ)
    (hne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ Icc a b, f u i t ≠ 0) :
    ∃ m, 0 < m ∧ ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc a b, m ≤ ‖f u i t‖ := by
  have h : ∀ i, ∃ c, 0 < c ∧ ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b, c ≤ ‖f p.1 i p.2‖ := fun i =>
    exists_pos_forall_ge_of_isCompact (isCompact_Icc.prod isCompact_Icc)
      (hf i).norm.continuousOn fun p hp => norm_pos_iff.2 (hne p.1 hp.1 i p.2 hp.2)
  choose c hc0 hc using h
  obtain ⟨m, hm0, hm⟩ := exists_pos_forall_ge_of_finite c hc0
  exact ⟨m, hm0, fun i u hu t ht => (hm i).trans (hc i (u, t) ⟨hu, ht⟩)⟩

omit [NormedSpace ℝ E] in
/-- A continuous family is bounded in norm on a box. -/
theorem exists_norm_le [Finite ι] (f : ℝ → ι → ℝ → E)
    (hf : ∀ i, Continuous fun p : ℝ × ℝ => f p.1 i p.2) (a b : ℝ) :
    ∃ G, 0 ≤ G ∧ ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc a b, ‖f u i t‖ ≤ G := by
  have h : ∀ i, ∃ c, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b, ‖f p.1 i p.2‖ ≤ c := fun i =>
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hf i).continuousOn
  choose c hc using h
  obtain ⟨G, hG0, hG⟩ := exists_forall_le_of_finite c
  exact ⟨G, hG0, fun i u hu t ht => (hc i (u, t) ⟨hu, ht⟩).trans (hG i)⟩

/-- Chord–arc estimate for nearby parameters: a curve whose velocity has norm at least `m` and
varies slowly moves at least `m / 2 * |h|` when the parameter moves by `h`. -/
theorem near_lower_bound (hF : ∀ i, ContDiff ℝ 2 fun p : ℝ × ℝ => F p.1 i p.2) {P m M₂ δ : ℝ}
    (hm : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 P, m ≤ ‖velT F u i t‖) (hM₂0 : 0 ≤ M₂)
    (hM₂ : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-P) (2 * P), ∀ t ∈ Icc (-P) (2 * P),
      ‖velT F u i s - velT F u i t‖ ≤ M₂ * |s - t|)
    (hδP : δ ≤ P) (hδm : M₂ * δ ≤ m / 2) (i : ι) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Icc 0 P) {h : ℝ} (hh : |h| ≤ δ) :
    m / 2 * |h| ≤ ‖F u i (t + h) - F u i t‖ := by
  have hδ0 : 0 ≤ δ := (abs_nonneg h).trans hh
  set c := velT F u i t with hc_def
  have hψ : ∀ σ ∈ Icc (t - δ) (t + δ), HasDerivWithinAt (fun σ => F u i σ - (σ - t) • c)
      (velT F u i σ - c) (Icc (t - δ) (t + δ)) σ := by
    intro σ _
    have h1 := hasDerivAt_velT hF u i σ
    have h2 : HasDerivAt (fun σ : ℝ => (σ - t) • c) c σ := by
      simpa using ((hasDerivAt_id σ).sub_const t).smul_const c
    exact (h1.sub h2).hasDerivWithinAt
  have hbound : ∀ σ ∈ Icc (t - δ) (t + δ), ‖velT F u i σ - c‖ ≤ m / 2 := by
    intro σ hσ
    have hσ' : σ ∈ Icc (-P) (2 * P) := ⟨by linarith [hσ.1, ht.1], by linarith [hσ.2, ht.2]⟩
    have ht' : t ∈ Icc (-P) (2 * P) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h3 : |σ - t| ≤ δ := abs_le.2 ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    calc ‖velT F u i σ - c‖ ≤ M₂ * |σ - t| := hM₂ i u hu σ hσ' t ht'
      _ ≤ M₂ * δ := mul_le_mul_of_nonneg_left h3 hM₂0
      _ ≤ m / 2 := hδm
  have hmem1 : t ∈ Icc (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have hmem2 : t + h ∈ Icc (t - δ) (t + δ) := by
    have := abs_le.1 hh
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have key := (convex_Icc (t - δ) (t + δ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hψ hbound hmem1 hmem2
  have e1 : (F u i (t + h) - (t + h - t) • c) - (F u i t - (t - t) • c) =
      (F u i (t + h) - F u i t) - h • c := by
    simp only [add_sub_cancel_left, sub_self, zero_smul, sub_zero]
    abel
  have e2 : ‖t + h - t‖ = |h| := by simp
  rw [e1, e2] at key
  have hc : m ≤ ‖c‖ := hm i u hu t ht
  have h4 : ‖h • c‖ ≤ ‖F u i (t + h) - F u i t‖ + ‖(F u i (t + h) - F u i t) - h • c‖ := by
    have := norm_sub_le (F u i (t + h) - F u i t) ((F u i (t + h) - F u i t) - h • c)
    simpa using this
  rw [norm_smul, Real.norm_eq_abs] at h4
  nlinarith [abs_nonneg h, mul_le_mul_of_nonneg_left hc (abs_nonneg h)]


/-- Points of the track of a family of links stay uniformly apart when they lie on different
components or their parameters are far apart modulo the period. -/
theorem exists_far_lower_bound [Finite ι] (hF : ∀ i, ContDiff ℝ 2 fun p : ℝ × ℝ => F p.1 i p.2)
    {P δ : ℝ} (hδ : 0 < δ)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, F u i s = F u j t → i = j ∧ ∃ k : ℤ, s - t = k * P) :
    ∃ d, 0 < d ∧ ∀ i j, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 P, ∀ s ∈ Icc t (t + P),
      (i ≠ j ∨ (δ ≤ s - t ∧ s - t ≤ P - δ)) → d ≤ ‖F u i s - F u j t‖ := by
  have h : ∀ q : ι × ι, ∃ c, 0 < c ∧ ∀ p ∈ {p : ℝ × ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1 ∧
      p.2.2 ∈ Icc 0 P ∧ p.2.1 ∈ Icc p.2.2 (p.2.2 + P) ∧
      (q.1 ≠ q.2 ∨ (δ ≤ p.2.1 - p.2.2 ∧ p.2.1 - p.2.2 ≤ P - δ))},
      c ≤ ‖F p.1 q.1 p.2.1 - F p.1 q.2 p.2.2‖ := by
    rintro ⟨i, j⟩
    refine exists_pos_forall_ge_of_isCompact ?_ ?_ ?_
    · refine IsCompact.of_isClosed_subset (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc) :
        IsCompact (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) (2 * P) ×ˢ Icc (0 : ℝ) P))) ?_ ?_
      · have h1 : IsClosed {p : ℝ × ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1} :=
          isClosed_Icc.preimage continuous_fst
        have h2 : IsClosed {p : ℝ × ℝ × ℝ | p.2.2 ∈ Icc (0 : ℝ) P} :=
          isClosed_Icc.preimage (continuous_snd.comp continuous_snd)
        have h3 : IsClosed {p : ℝ × ℝ × ℝ | p.2.1 ∈ Icc p.2.2 (p.2.2 + P)} := by
          have : {p : ℝ × ℝ × ℝ | p.2.1 ∈ Icc p.2.2 (p.2.2 + P)} =
              {p | p.2.2 ≤ p.2.1} ∩ {p | p.2.1 ≤ p.2.2 + P} := by
            ext p
            simp
          rw [this]
          exact (isClosed_le (by fun_prop) (by fun_prop)).inter
            (isClosed_le (by fun_prop) (by fun_prop))
        have h4 : IsClosed {p : ℝ × ℝ × ℝ | i ≠ j ∨ (δ ≤ p.2.1 - p.2.2 ∧ p.2.1 - p.2.2 ≤ P - δ)} := by
          by_cases hij : i = j
          · have : {p : ℝ × ℝ × ℝ | i ≠ j ∨ (δ ≤ p.2.1 - p.2.2 ∧ p.2.1 - p.2.2 ≤ P - δ)} =
                {p | δ ≤ p.2.1 - p.2.2} ∩ {p | p.2.1 - p.2.2 ≤ P - δ} := by
              ext p
              simp [hij]
            rw [this]
            exact (isClosed_le (by fun_prop) (by fun_prop)).inter
              (isClosed_le (by fun_prop) (by fun_prop))
          · have : {p : ℝ × ℝ × ℝ | i ≠ j ∨ (δ ≤ p.2.1 - p.2.2 ∧ p.2.1 - p.2.2 ≤ P - δ)} = univ := by
              ext p
              simp [hij]
            rw [this]
            exact isClosed_univ
        exact h1.inter (h2.inter (h3.inter h4))
      · rintro ⟨u, s, t⟩ ⟨hu, ht, hs, -⟩
        exact ⟨hu, ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩, ht⟩
    · have c1 : Continuous fun p : ℝ × ℝ × ℝ => F p.1 i p.2.1 :=
        (hF i).continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
      have c2 : Continuous fun p : ℝ × ℝ × ℝ => F p.1 j p.2.2 :=
        (hF j).continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
      exact (c1.sub c2).norm.continuousOn
    · rintro ⟨u, s, t⟩ ⟨hu, ht, hs, hfar⟩
      simp only
      rw [norm_pos_iff, sub_ne_zero]
      intro heq
      obtain ⟨hij, k, hk⟩ := hinj u hu i j s t heq
      rcases hfar with hne | ⟨h1, h2⟩
      · exact hne hij
      · simp only at h1 h2 ht
        have hP : 0 < P := by linarith
        have hkP : (0 : ℝ) < k * P := by linarith
        have hk0 : (0 : ℝ) < k := by
          by_contra hneg
          rw [not_lt] at hneg
          nlinarith
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Int.cast_pos.1 hk0
        nlinarith
  choose c hc0 hc using h
  obtain ⟨d, hd0, hd⟩ := exists_pos_forall_ge_of_finite c hc0
  exact ⟨d, hd0, fun i j u hu t ht s hs hfar =>
    (hd (i, j)).trans (hc (i, j) (u, s, t) ⟨hu, ht, hs, hfar⟩)⟩

/-- **Uniform Lipschitz estimate on the track of an isotopy.** For a twice continuously
differentiable family `F u i t` of periodic curves which, for each `u ∈ [0, 1]`, are immersed and
pairwise non-intersecting without self-intersections, the velocity `∂F/∂u` is, as a function on
the image of `F u`, Lipschitz for the distance of the ambient space, uniformly in `u ∈ [0, 1]`. -/
theorem exists_lipschitz_on_track [Finite ι] {P : ℝ} (hP : 0 < P)
    (hF : ∀ i, ContDiff ℝ 2 fun p : ℝ × ℝ => F p.1 i p.2)
    (hper : ∀ u i t, F u i (t + P) = F u i t)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, F u i s = F u j t → i = j ∧ ∃ k : ℤ, s - t = k * P)
    (himm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, velT F u i t ≠ 0) :
    ∃ L : ℝ≥0, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t,
      ‖velU F u i s - velU F u j t‖ ≤ L * ‖F u i s - F u j t‖ := by
  obtain ⟨M₁, hM₁0, hM₁⟩ := exists_lipschitz_time (velU F) (contDiff_velU hF) (-P) (2 * P)
  obtain ⟨M₂, hM₂0, hM₂⟩ := exists_lipschitz_time (velT F) (contDiff_velT hF) (-P) (2 * P)
  obtain ⟨m, hm0, hm⟩ := exists_pos_le_norm (velT F) (fun i => (contDiff_velT hF i).continuous)
    0 P (fun u hu i t _ => himm u hu i t)
  obtain ⟨G, hG0, hG⟩ := exists_norm_le (velU F) (fun i => (contDiff_velU hF i).continuous)
    0 (2 * P)
  set δ := min (m / (2 * (M₂ + 1))) (P / 2) with hδ_def
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδP2 : δ ≤ P / 2 := min_le_right _ _
  have hδm : M₂ * δ ≤ m / 2 := by
    have h1 : δ ≤ m / (2 * (M₂ + 1)) := min_le_left _ _
    calc M₂ * δ ≤ M₂ * (m / (2 * (M₂ + 1))) := mul_le_mul_of_nonneg_left h1 hM₂0
      _ = (M₂ / (M₂ + 1)) * (m / 2) := by field_simp
      _ ≤ 1 * (m / 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [div_le_one (by positivity)]
        linarith
      _ = m / 2 := one_mul _
  obtain ⟨d, hd0, hd⟩ := exists_far_lower_bound hF hδ0 hinj
  refine ⟨Real.toNNReal (max (2 * M₁ / m) (2 * G / d)), fun u hu i j s t => ?_⟩
  rw [Real.coe_toNNReal _ (le_max_of_le_left (by positivity))]
  have hperF : ∀ i, Function.Periodic (F u i) P := fun i t => hper u i t
  have hperV : ∀ i, Function.Periodic (velU F u i) P := fun i => velU_periodic hF hper u i
  set t₀ := toIcoMod hP 0 t with ht₀
  set s₀ := toIcoMod hP t₀ s with hs₀
  have ht₀m : t₀ ∈ Ico 0 P := by simpa using toIcoMod_mem_Ico hP 0 t
  have hs₀m : s₀ ∈ Ico t₀ (t₀ + P) := toIcoMod_mem_Ico hP t₀ s
  have eF_t : F u j t = F u j t₀ := by
    rw [ht₀, ← self_sub_toIcoDiv_zsmul, (hperF j).sub_zsmul_eq]
  have eF_s : F u i s = F u i s₀ := by
    rw [hs₀, ← self_sub_toIcoDiv_zsmul, (hperF i).sub_zsmul_eq]
  have eV_t : velU F u j t = velU F u j t₀ := by
    rw [ht₀, ← self_sub_toIcoDiv_zsmul, (hperV j).sub_zsmul_eq]
  have eV_s : velU F u i s = velU F u i s₀ := by
    rw [hs₀, ← self_sub_toIcoDiv_zsmul, (hperV i).sub_zsmul_eq]
  rw [eF_t, eF_s, eV_t, eV_s]
  have ht₀I : t₀ ∈ Icc 0 P := ⟨ht₀m.1, ht₀m.2.le⟩
  have hs₀I : s₀ ∈ Icc t₀ (t₀ + P) := ⟨hs₀m.1, hs₀m.2.le⟩
  by_cases hfar : i ≠ j ∨ (δ ≤ s₀ - t₀ ∧ s₀ - t₀ ≤ P - δ)
  · have h1 := hd i j u hu t₀ ht₀I s₀ hs₀I hfar
    have h2 : ‖velU F u i s₀ - velU F u j t₀‖ ≤ 2 * G := by
      have a1 := hG i u hu s₀ ⟨by linarith [hs₀m.1, ht₀m.1], by linarith [hs₀m.2, ht₀m.2]⟩
      have a2 := hG j u hu t₀ ⟨ht₀m.1, by linarith [ht₀m.2]⟩
      calc _ ≤ ‖velU F u i s₀‖ + ‖velU F u j t₀‖ := norm_sub_le _ _
        _ ≤ 2 * G := by linarith
    calc ‖velU F u i s₀ - velU F u j t₀‖ ≤ 2 * G := h2
      _ = (2 * G / d) * d := by field_simp
      _ ≤ (2 * G / d) * ‖F u i s₀ - F u j t₀‖ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ max (2 * M₁ / m) (2 * G / d) * ‖F u i s₀ - F u j t₀‖ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  · rw [not_or, not_not, not_and, not_le] at hfar
    obtain ⟨hij, hnear⟩ := hfar
    subst hij
    have key : ∀ h : ℝ, |h| ≤ δ → ‖velU F u i (t₀ + h) - velU F u i t₀‖ ≤
        max (2 * M₁ / m) (2 * G / d) * ‖F u i (t₀ + h) - F u i t₀‖ := by
      intro h hh
      have hh' := abs_le.1 hh
      have b1 := hM₁ i u hu (t₀ + h) ⟨by linarith [ht₀m.1, hh'.1], by linarith [ht₀m.2, hh'.2]⟩
        t₀ ⟨by linarith [ht₀m.1], by linarith [ht₀m.2]⟩
      have b2 := near_lower_bound hF hm hM₂0 hM₂ (by linarith : δ ≤ P) hδm i hu ht₀I hh
      have e : t₀ + h - t₀ = h := by ring
      rw [e] at b1
      calc ‖velU F u i (t₀ + h) - velU F u i t₀‖ ≤ M₁ * |h| := b1
        _ = (2 * M₁ / m) * (m / 2 * |h|) := by field_simp
        _ ≤ (2 * M₁ / m) * ‖F u i (t₀ + h) - F u i t₀‖ :=
          mul_le_mul_of_nonneg_left b2 (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    by_cases hlt : s₀ - t₀ < δ
    · have := key (s₀ - t₀) (by rw [abs_of_nonneg (by linarith [hs₀m.1])]; exact hlt.le)
      simpa using this
    · have hgt : P - δ < s₀ - t₀ := hnear (not_lt.1 hlt)
      have := key (s₀ - P - t₀) (by rw [abs_of_nonpos (by linarith [hs₀m.2])]; linarith)
      have e : t₀ + (s₀ - P - t₀) = s₀ - P := by ring
      rw [e] at this
      have e1 : F u i (s₀ - P) = F u i s₀ := (hperF i).sub_eq s₀
      have e2 : velU F u i (s₀ - P) = velU F u i s₀ := (hperV i).sub_eq s₀
      rwa [e1, e2] at this

end IsotopyTrack
