/-
Almost every perturbation of a family of links makes two critical values of the height cross
each other at nonzero relative speed, also at the two ends of the family.
-/
import Canon.Lemmas.Kontsevich.Link.PertHeight
import Canon.Lemmas.Kontsevich.Invariance.PertEnds
import Canon.Lemmas.Analysis.FamilyCrossLevelTimes
import Canon.Lemmas.Reidemeister.Smooth.Generic

/-!
# Two critical values of a perturbed family of links cross at nonzero relative speed

In a family of links perturbed by a polynomial field, damped in the time, two critical points of
the height at one time, at two different points of the circles of the link (on one component or
on two) and at one height, are the zeros of the system `Reidemeister.Smooth.critLevelCritSys` of
three linear equations on the jets of the perturbed plane curves at two points.  The system is
onto and has as many equations as unknowns, so that for almost every perturbation all its zeros
at the times strictly between `0` and `1` are nondegenerate, and at a nondegenerate zero the two
critical values move at different speeds
(`Analysis.deriv_ne_deriv_of_injective_fderiv_crossPairMap`).

At the times `0` and `1` the damping function vanishes and the perturbed heights are the heights
of the link itself; there the derivative in the time of the perturbed height contains the second
coordinate of the field, and its values at two different points of space differ by a nonzero
linear functional of the coefficients (`Kontsevich.Invariance.ae_pertDiffL_ne`).  A Morse link
has finitely many critical parameters in a period on each component, hence for almost every
perturbation the heights of two critical points of the end link at different places move at
different speeds.

## Main results

* `Kontsevich.LinkInvariance.ae_pertHeight_pair`: two critical values that meet at a time
  strictly between `0` and `1` cross at nonzero relative speed.
* `Kontsevich.LinkInvariance.ae_pertHeight_pair_end`: the same at the time `0` or `1`, where the
  link is a Morse link.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Reidemeister.Smooth

noncomputable section

namespace Kontsevich

namespace LinkInvariance

open Invariance

variable {k : ℕ} {F : ℝ → Link3 k}

/-- **Almost every perturbation makes critical values cross at nonzero relative speed.**  For a
jointly smooth family `F` of links and almost every coefficient vector `p` of the polynomial
field, at every time strictly between `0` and `1` two critical points of the perturbed heights
at different points of the circles of the link and at one height have critical values that move
at different speeds: the derivatives in the time of the perturbed heights at the two parameters
are different. -/
theorem ae_pertHeight_pair (hF : IsSmoothFamily F) {S D : ℕ} (hS : 42 < S) (hD : 23 ≤ D)
    (μ : Measure (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ i j s s',
      deriv (pertHeight S D p (fun v => (F v).component i) u) s = 0 →
      deriv (pertHeight S D p (fun v => (F v).component j) u) s' = 0 →
      pertHeight S D p (fun v => (F v).component i) u s =
        pertHeight S D p (fun v => (F v).component j) u s' →
      (¬ (i = j ∧ ∃ n : ℤ, s - s' = n * (2 * Real.pi))) →
      deriv (fun v => pertHeight S D p (fun w => (F w).component i) v s) u ≠
        deriv (fun v => pertHeight S D p (fun w => (F w).component j) v s') u := by
  have hS2 : 2 * ((2 : ℕ).choose 2 + 2) < S := by norm_num [Nat.choose]; omega
  have hD2 : 4 * 2 ≤ D + 1 := by omega
  have hθ : ∀ _ : Fin k, ContDiff ℝ ∞ fun q : ℝ × ℝ => timeCut q.1 := fun _ =>
    contDiff_timeCut.comp contDiff_fst
  filter_upwards [ae_nondegenerate_linSystem (θ := fun u (_ : Fin k) (_ : ℝ) => timeCut u)
    (F := fun u i t => F u i t) (c := fun u i t => vert (F u i t 2)) hS2 hD2 hθ hF
    (contDiff_vert_linkFamily hF) (by simp) critLevelCritSys surjective_critLevelCritSys μ]
    with p hp u hu i j s s' h1 h2 h3 hne
  have hval : ∀ x : ℝ × (Fin 2 → ℝ),
      critLevelCritSys (jets (pertCurve S D (fun u (_ : Fin k) (_ : ℝ) => timeCut u)
        (fun u i t => F u i t) (fun u i t => vert (F u i t 2)) p) ![i, j] x) =
      (deriv (pertHeight S D p (fun v => (F v).component i) x.1) (x.2 0),
        deriv (pertHeight S D p (fun v => (F v).component j) x.1) (x.2 1),
        pertHeight S D p (fun v => (F v).component i) x.1 (x.2 0) -
          pertHeight S D p (fun v => (F v).component j) x.1 (x.2 1)) := by
    intro x
    have e0 : ((0 : Fin 4) : ℕ) = 0 := rfl
    have e1 : ((1 : Fin 4) : ℕ) = 1 := rfl
    have e : ∀ J : Fin 2 → Fin 4 → EuclideanSpace ℝ (Fin 2),
        critLevelCritSys J = (hgtL (J 0 1), hgtL (J 1 1), hgtL (J 0 0) - hgtL (J 1 0)) :=
      fun J => by simp [critLevelCritSys, jetCoord_apply]
    rw [e, hgtL_jets_pair_zero hF, hgtL_jets_pair_one hF, hgtL_jets_pair_zero hF,
      hgtL_jets_pair_one hF, e0, e1]
    simp only [iteratedDeriv_one, iteratedDeriv_zero]
  have hinj := hp ![i, j] (u, ![s, s']) ⟨goodPts_pair F hu hne, mem_univ _⟩
    (by rw [hval]; simp [h1, h2, h3])
  refine Analysis.deriv_ne_deriv_of_injective_fderiv_crossPairMap
    (contDiff_pertHeight (F := fun v => (F v).component i) (hF i) S D p)
    (contDiff_pertHeight (F := fun v => (F v).component j) (hF j) S D p) h1 h2 ?_
  refine injective_fderiv_of_forall_eq
    (g := fun x => critLevelCritSys (jets (pertCurve S D (fun u (_ : Fin k) (_ : ℝ) => timeCut u)
      (fun u i t => F u i t) (fun u i t => vert (F u i t 2)) p) ![i, j] x))
    (ContinuousLinearMap.id ℝ _) timeParamsTwo Function.injective_id injective_timeParamsTwo
    (u, s, s') ?_ ?_ ?_
  · have hj : ContDiff ℝ ∞ fun x : ℝ × (Fin 2 → ℝ) =>
        jets (pertCurve S D (fun u (_ : Fin k) (_ : ℝ) => timeCut u) (fun u i t => F u i t)
          (fun u i t => vert (F u i t 2)) p) ![i, j] x :=
      (contDiff_jets_pertCurve S D (F := fun u i t => F u i t) hθ hF
        (contDiff_vert_linkFamily hF) ![i, j]).comp (contDiff_const.prodMk contDiff_id)
    exact (critLevelCritSys.contDiff.comp hj).differentiable (by simp) _
  · intro z
    rw [timeParamsTwo_apply, hval]
    simp [Analysis.crossPairMap]
  · rw [timeParamsTwo_apply]
    exact hinj

/-- At a time where the damping function vanishes the perturbed height of a component is the
height of the link on that component. -/
theorem pertHeight_eq_height (S D : ℕ) (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))
    {a : ℝ} (ha : timeCut a = 0) (i : Fin k) :
    pertHeight S D p (fun v => (F v).component i) a = (F a).height i :=
  Invariance.pertHeight_eq_height (F := fun v => (F v).component i) S D p ha

/-- The derivative in the time of the perturbed height of a component, at a time where the
damping function vanishes: the derivative of the height of the family plus the derivative of the
damping function times the second coordinate of the perturbation field. -/
theorem deriv_pertHeight_time (hF : IsSmoothFamily F) (S D : ℕ)
    (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) {a : ℝ} (ha : timeCut a = 0)
    (i : Fin k) (s : ℝ) :
    deriv (fun v => pertHeight S D p (fun w => (F w).component i) v s) a =
      deriv (fun v => F v i s 2) a + deriv timeCut a * (pertField S D p (F a i s)) 1 :=
  Invariance.deriv_pertHeight_time (F := fun v => (F v).component i) (hF i) S D p ha s

/-- **Separation of the critical values of the end links.**  At the time `0` or `1`, where the
link of the family is a Morse link, for almost every perturbation the heights of two critical
points at different places of the circles of the link move at different speeds. -/
theorem ae_pertHeight_pair_end (hF : IsSmoothFamily F) {S D : ℕ} (hS : 42 < S) (hD : 23 ≤ D)
    (μ : Measure (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))) [μ.IsAddHaarMeasure]
    {a : ℝ} (ha : a = 0 ∨ a = 1) (hM : (F a).IsMorse) :
    ∀ᵐ p ∂μ, ∀ i j s s',
      deriv (pertHeight S D p (fun v => (F v).component i) a) s = 0 →
      deriv (pertHeight S D p (fun v => (F v).component j) a) s' = 0 →
      pertHeight S D p (fun v => (F v).component i) a s =
        pertHeight S D p (fun v => (F v).component j) a s' →
      (¬ (i = j ∧ ∃ n : ℤ, s - s' = n * (2 * Real.pi))) →
      deriv (fun v => pertHeight S D p (fun w => (F w).component i) v s) a ≠
        deriv (fun v => pertHeight S D p (fun w => (F w).component j) v s') a := by
  have hta : timeCut a = 0 := by
    rcases ha with rfl | rfl
    exacts [timeCut_zero, timeCut_one]
  have hda : deriv timeCut a ≠ 0 := by
    rcases ha with rfl | rfl
    · rw [deriv_timeCut_zero]; norm_num
    · rw [deriv_timeCut_one]; norm_num
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hh : ∀ i, ContDiff ℝ 2 ((F a).height i) := fun i =>
    (((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
      ((hF i).comp (contDiff_const.prodMk contDiff_id))).of_le (by norm_cast) :
        ContDiff ℝ 2 fun s : ℝ => F a i s 2)
  have hfin := fun i => NondegenerateCritical.finite_critical (hh i) (hM i) 0 (2 * Real.pi)
  -- the finitely many pairs of critical parameters in a period
  have hae : ∀ᵐ p ∂μ, ∀ i j, ∀ x ∈ (hfin i).toFinset ×ˢ (hfin j).toFinset,
      F a i x.1 ≠ F a j x.2 → pertDiffL S D (F a i x.1) (F a j x.2) p ≠
        (deriv (fun v => F v j x.2 2) a - deriv (fun v => F v i x.1 2) a) /
          deriv timeCut a := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    rw [Filter.eventually_all_finset]
    intro x _
    by_cases hxx : F a i x.1 = F a j x.2
    · exact Filter.Eventually.of_forall fun p h => absurd hxx h
    · filter_upwards [ae_pertDiffL_ne (by omega) (by omega) μ hxx
        ((deriv (fun v => F v j x.2 2) a - deriv (fun v => F v i x.1 2) a) / deriv timeCut a)]
        with p hp _
      exact hp
  -- every parameter is congruent to one in the period
  have hred : ∀ t : ℝ, ∃ t₀ ∈ Icc 0 (2 * Real.pi), ∃ n : ℤ, t₀ = t - n * (2 * Real.pi) := by
    intro t
    refine ⟨toIcoMod hpi 0 t, Ico_subset_Icc_self ?_, toIcoDiv hpi 0 t, ?_⟩
    · simpa using toIcoMod_mem_Ico hpi 0 t
    · rw [toIcoMod, zsmul_eq_mul]
  have hcrit : ∀ (i : Fin k) (t : ℝ) (n : ℤ), deriv ((F a).height i) t = 0 →
      deriv ((F a).height i) (t - n * (2 * Real.pi)) = 0 := by
    intro i t n ht
    have hfun : (fun x => (F a).height i (x - n * (2 * Real.pi))) = (F a).height i := by
      funext x
      show F a i (x - n * (2 * Real.pi)) 2 = F a i x 2
      rw [((F a).periodic i).sub_int_mul_eq n]
    rw [← deriv_comp_sub_const, hfun]
    exact ht
  filter_upwards [hae] with p hp i j s s' hs hs' _ hne
  rw [pertHeight_eq_height S D p hta] at hs hs'
  obtain ⟨s₀, hs₀, n, hn⟩ := hred s
  obtain ⟨s₀', hs₀', n', hn'⟩ := hred s'
  have hFs : ∀ v, F v i s₀ = F v i s := fun v => by
    rw [hn]
    exact ((F v).periodic i).sub_int_mul_eq n
  have hFs' : ∀ v, F v j s₀' = F v j s' := fun v => by
    rw [hn']
    exact ((F v).periodic j).sub_int_mul_eq n'
  have hm : s₀ ∈ (hfin i).toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨hs₀, by rw [hn]; exact hcrit i s n hs⟩
  have hm' : s₀' ∈ (hfin j).toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨hs₀', by rw [hn']; exact hcrit j s' n' hs'⟩
  have hneF : F a i s₀ ≠ F a j s₀' := by
    intro h
    rw [hFs, hFs'] at h
    exact hne ((F a).injective h)
  have hmain := hp i j (s₀, s₀') (Finset.mk_mem_product hm hm') hneF
  rw [deriv_pertHeight_time hF S D p hta, deriv_pertHeight_time hF S D p hta]
  intro heq
  apply hmain
  show (pertField S D p (F a i s₀)) 1 - (pertField S D p (F a j s₀')) 1 = _
  simp only [hFs, hFs']
  rw [eq_div_iff hda]
  linarith

end LinkInvariance

end Kontsevich

end
