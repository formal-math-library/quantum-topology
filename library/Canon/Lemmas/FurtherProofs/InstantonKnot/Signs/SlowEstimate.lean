/-
An operator over a cylinder is bounded below if it is near invertible constant ones for long times.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Localise
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineCylinder

/-!
# An estimate for slow changes over a cylinder

Let the slice term of an operator over a cylinder be near constant terms on all intervals of a given
length, and let these constant terms give operators which are bounded below together.  If the
intervals are long, then the operator is bounded below, too.  Its unknowns are cut into pieces which
live on these intervals, and the squares of the cut-offs add up to one.

## Main result

* `FurtherProofs.InstantonKnot.mul_norm_jetValue_le_of_near`: **the estimate.**
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace
open FurtherProofs.PropertyP

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Windows

/-- The slope of the cut-off lives on an interval of length one. -/
private theorem sq_deriv_neckLeft_le (t : ℝ) :
    deriv neckLeft t ^ 2 ≤ neckSlope ^ 2 * if |t| < 1 / 2 then 1 else 0 := by
  split_ifs with h
  · rw [mul_one, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_deriv_neckLeft_le t) 2
  · have h1 : deriv neckLeft t = 0 := by
      rcases le_abs'.1 (not_lt.1 h) with h | h
      · refine IsLocalMax.deriv_eq_zero (.of_forall fun s => ?_)
        exact (Real.cos_le_one _).trans_eq (neckLeft_eq_one (by linarith)).symm
      · refine IsLocalMin.deriv_eq_zero (.of_forall fun s => ?_)
        exact (neckLeft_eq_zero h).trans_le (neckLeft_nonneg s)
    rw [h1]
    simp

/-- The cut-offs of the intervals between the numbers `0`, ..., `m`, and of the two half-lines. -/
private def window (m : ℕ) : Option (Option (Fin m)) → ℝ → ℝ
  | none => neckLeft
  | some none => fun x => neckLeft (m - x)
  | some (some k) => fun x => neckLeft (k - x) * neckLeft (x - (k + 1))

private theorem neckLeft_sq_add (t : ℝ) : neckLeft t ^ 2 + neckLeft (-t) ^ 2 = 1 := by
  have h1 := neckLeft_mul_self_add t
  rw [neckRight_eq] at h1
  linarith

private theorem sum_window_sq (m : ℕ) (x : ℝ) : ∑ i, window m i x ^ 2 = 1 := by
  have h1 (k : ℝ) : (neckLeft (k - x) * neckLeft (x - (k + 1))) ^ 2 =
      neckLeft (k - x) ^ 2 - neckLeft (k + 1 - x) ^ 2 := by
    have h2 := neckLeft_sq_add (x - (k + 1))
    rw [neg_sub] at h2
    rcases le_or_gt x (k + 1 / 2) with h | h
    · rw [neckLeft_eq_zero (show 1 / 2 ≤ k + 1 - x by linarith)] at h2 ⊢
      linear_combination neckLeft (k - x) ^ 2 * h2
    · rw [neckLeft_eq_one (show k - x ≤ -1 / 2 by linarith)]
      linear_combination h2
  rw [Fintype.sum_option, Fintype.sum_option]
  simp only [window, h1]
  have h3 := Finset.sum_range_sub' (fun k : ℕ => neckLeft (k - x) ^ 2) m
  rw [Fin.sum_univ_eq_sum_range fun k : ℕ => neckLeft (k - x) ^ 2 - neckLeft (k + 1 - x) ^ 2]
  push_cast at h3
  rw [h3, zero_sub]
  linear_combination neckLeft_sq_add x

/-- At most one integer is near a given number. -/
private theorem sum_ite_le_one {m : ℕ} (x : ℝ) :
    ∑ k : Fin m, (if |(k : ℝ) - x| < 1 / 2 then 1 else 0 : ℝ) ≤ 1 := by
  rw [Finset.sum_boole]
  refine Nat.cast_le_one.2 (Finset.card_le_one.2 fun k hk l hl => Fin.ext ?_)
  have h1 := abs_lt.1 (Finset.mem_filter.1 hk).2
  have h2 := abs_lt.1 (Finset.mem_filter.1 hl).2
  have h3 : (k : ℝ) < l + 1 := by linarith [h1.2, h2.1]
  have h4 : (l : ℝ) < k + 1 := by linarith [h1.1, h2.2]
  norm_cast at h3 h4
  omega

private theorem contDiff_window (m : ℕ) (i : Option (Option (Fin m))) :
    ContDiff ℝ ∞ (window m i) := by
  have h1 (c : ℝ) : ContDiff ℝ ∞ fun x => neckLeft (c - x) :=
    contDiff_neckLeft.comp (contDiff_const.sub contDiff_id)
  rcases i with - | - | k
  · exact contDiff_neckLeft
  · exact h1 m
  · exact (h1 k).mul (contDiff_neckLeft.comp (contDiff_id.sub contDiff_const))

private theorem sum_sq_deriv_window_le (m : ℕ) (x : ℝ) :
    ∑ i, deriv (window m i) x ^ 2 ≤ 6 * neckSlope ^ 2 := by
  have h0 (t : ℝ) : deriv neckLeft t ^ 2 ≤ neckSlope ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_deriv_neckLeft_le t) 2
  have hd (t : ℝ) : HasDerivAt neckLeft (deriv neckLeft t) t :=
    (contDiff_neckLeft.differentiable (by simp) t).hasDerivAt
  have h1 (c : ℝ) : HasDerivAt (fun x => neckLeft (c - x)) (-deriv neckLeft (c - x)) x :=
    (hd (c - x)).comp_const_sub c x
  have hn (t : ℝ) : neckLeft t ^ 2 ≤ 1 := by linarith [neckLeft_sq_add t, sq_nonneg (neckLeft (-t))]
  have h3 (k : Fin m) : deriv (window m (some (some k))) x ^ 2 ≤
      2 * neckSlope ^ 2 * (if |(k : ℝ) - x| < 1 / 2 then 1 else 0) +
        2 * neckSlope ^ 2 * (if |(k : ℝ) - (x - 1)| < 1 / 2 then 1 else 0) := by
    have e : (k : ℝ) - (x - 1) = -(x - (k + 1)) := by ring
    rw [show deriv (window m (some (some k))) x = _ from
      ((h1 k).mul ((hd (x - (k + 1))).comp_sub_const x _)).deriv, e, abs_neg]
    have a1 := sq_deriv_neckLeft_le (k - x)
    have a2 := sq_deriv_neckLeft_le (x - (k + 1))
    have a3 := mul_le_of_le_one_right (sq_nonneg (deriv neckLeft (k - x))) (hn (x - (k + 1)))
    have a4 := mul_le_of_le_one_left (sq_nonneg (deriv neckLeft (x - (k + 1)))) (hn (k - x))
    nlinarith [sq_nonneg (deriv neckLeft (k - x) * neckLeft (x - (k + 1)) +
      neckLeft (k - x) * deriv neckLeft (x - (k + 1)))]
  rw [Fintype.sum_option, Fintype.sum_option]
  have h4 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h3 k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h4
  have h5 := mul_le_mul_of_nonneg_left (sum_ite_le_one (m := m) x) (sq_nonneg neckSlope)
  have h6 := mul_le_mul_of_nonneg_left (sum_ite_le_one (m := m) (x - 1)) (sq_nonneg neckSlope)
  have h7 : deriv (window m (some none)) x ^ 2 ≤ neckSlope ^ 2 := by
    rw [show deriv (window m (some none)) x = _ from (h1 m).deriv, neg_sq]
    exact h0 _
  linarith [h0 x, show deriv (window m none) x ^ 2 ≤ neckSlope ^ 2 from h0 x]

end Windows

section Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {θ : ℝ → ℝ} {δ : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space N]
  [CompactSpace N] [MeasurableSpace N] [BorelSpace N] in
/-- The derivatives of a function of the time. -/
private theorem sum_sq_frameDeriv_time (hθ : ContDiff ℝ ∞ θ) (p : ℝ × N) :
    ∑ i, frameDeriv T.cylinder.frame i (fun p => θ p.1) p ^ 2 = deriv θ p.1 ^ 2 := by
  have hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) (fun p : ℝ × N => θ p.1) p :=
    (hθ.contMDiff.comp contMDiff_fst).mdifferentiableAt (by simp)
  have h0 : frameDeriv T.cylinder.frame 0 (fun p : ℝ × N => θ p.1) p = deriv θ p.1 :=
    frameDeriv_cylinderFrame_zero hd
  have h1 (i : Fin n) : frameDeriv T.cylinder.frame i.succ (fun p : ℝ × N => θ p.1) p = 0 := by
    have h2 : frameDeriv T.frame i (fun _ : N => θ p.1) p.2 = 0 := frameDeriv_fun_const _ _ _ _
    exact (frameDeriv_cylinderFrame_succ hd i).trans h2
  rw [Fin.sum_univ_succ, h0]
  simp [h1]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space N]
  [CompactSpace N] [MeasurableSpace N] [BorelSpace N] in
/-- Functions of the time are cut-offs. -/
private theorem isSharedCutoff_time (hθ : ContDiff ℝ ∞ θ) (h1 : ∀ t, |θ t| ≤ 1)
    (hδ : ∀ t, |deriv θ t| ≤ δ) : T.cylinder.IsSharedCutoff T.cylinder (.refl _) δ
      (fun p => θ p.1) fun p => θ p.1 where
  toIsIdentification := (MetricBundle.trivial T.cylinder ℝ).isIdentification_refl.toIsIdentification
  contMDiff := hθ.contMDiff.comp contMDiff_fst
  contMDiff' := hθ.contMDiff.comp contMDiff_fst
  tsupport_subset := subset_univ _
  tsupport_subset' := subset_univ _
  apply_eq _ _ := rfl
  abs_le p := h1 p.1
  nonneg := (abs_nonneg _).trans (hδ 0)
  sum_sq_frameDeriv_le p := by
    rw [sum_sq_frameDeriv_time hθ, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hδ _) 2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V}

omit [T2Space N] in
private theorem lpSmul_eq_cutLp (hθ : ContDiff ℝ ∞ θ) (h1 : ∀ t, |θ t| ≤ 1)
    (hδ : ∀ t, |deriv θ t| ≤ δ) (f : Lp V 2 T.cylinder.volume) :
    lpSmul V (isSharedCutoff_time hθ h1 hδ).isBoundedCutoff f =
      (isSharedCutoff_time hθ h1 hδ).cutLp V f :=
  Lp.ext ((coeFn_lpSmul _ f).trans ((isSharedCutoff_time hθ h1 hδ).coeFn_cutLp f).symm)

/-- Slice terms commute with functions of the time. -/
private theorem sliceTerm_cutLp (hθ : ContDiff ℝ ∞ θ) (h1 : ∀ t, |θ t| ≤ 1)
    (hδ : ∀ t, |deriv θ t| ≤ δ)
    (b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))
    (f : Lp V 2 T.cylinder.volume) :
    F.sliceTerm b ((isSharedCutoff_time hθ h1 hδ).cutLp V f) =
      (isSharedCutoff_time hθ h1 hδ).cutLp V (F.sliceTerm b f) := by
  have h2 := MetricBundle.coeFn_sliceEquiv_cutLp (F := F) (c := 0) (isSharedCutoff_time hθ h1 hδ)
    F.cylinder.isIdentification_refl (fun p _ => by rw [add_zero]; rfl) hθ.continuous h1
      fun _ => rfl
  refine F.sliceEquiv.injective (Lp.ext ?_)
  filter_upwards [h2 f, h2 (F.sliceTerm b f), F.coeFn_sliceEquiv_sliceTerm b f,
    F.coeFn_sliceEquiv_sliceTerm b ((isSharedCutoff_time hθ h1 hδ).cutLp V f)] with t h3 h4 h5 h6
  rw [add_zero] at h3 h4
  rw [h4, h6, h3, h5, map_smul]

private theorem lineTerm_lpSmul (hθ : ContDiff ℝ ∞ θ) (h1 : ∀ t, |θ t| ≤ 1)
    (hδ : ∀ t, |deriv θ t| ≤ δ) {V' W : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    [FiniteDimensional ℝ V'] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (L : V' →L[ℝ] V) (L' : V →L[ℝ] W)
    (b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))
    (f : Lp V' 2 T.cylinder.volume) :
    L'.compLpL 2 _ (F.sliceTerm b (L.compLpL 2 _
      (lpSmul V' (isSharedCutoff_time hθ h1 hδ).isBoundedCutoff f))) =
        lpSmul W (isSharedCutoff_time hθ h1 hδ).isBoundedCutoff
          (L'.compLpL 2 _ (F.sliceTerm b (L.compLpL 2 _ f))) := by
  have h := isSharedCutoff_time (T := T) hθ h1 hδ
  rw [lpSmul_eq_cutLp hθ h1 hδ, lpSmul_eq_cutLp hθ h1 hδ]
  exact (congrArg (fun g => L'.compLpL 2 _ (F.sliceTerm b g)) (h.cutLp_compLpL L f).symm).trans
    ((congrArg (L'.compLpL 2 _) (sliceTerm_cutLp hθ h1 hδ b _)).trans (h.cutLp_compLpL L' _).symm)

end Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle Ψ.frame V} {F' : MetricBundle Ψ.frame.cylinder V'}
  {γ : Fin (n + 1) → V' →L[ℝ] W} {L : V' →L[ℝ] V} {L' : V →L[ℝ] W}

/-- **Operators which are near constant ones** on long intervals are bounded below if these are. -/
theorem mul_norm_jetValue_le_of_near (hγ : IsDiracSymbol γ) {κ r : ℝ} (hκ : 0 < κ)
    (hr : 0 < r) (hr' : 6 * (neckSlope / r) ^ 2 ≤ 3 / 16 * κ ^ 2)
    {b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hb : ∀ s, ∃ β, (∀ K, κ * ‖K‖ ≤ ‖F.lineOperator F' γ L L' (.const ℝ β) K‖) ∧
      ∀ t, |t - s| ≤ r → ‖b t - β‖ ≤ κ / (2 * (‖L'‖ * ‖L‖ + 1))) (K : F'.jets) :
    κ / 4 * ‖F'.jetValue K‖ ≤ ‖F.lineOperator F' γ L L' b K‖ := by
  refine MetricBundle.jets_induction (P := fun K => κ / 4 * ‖F'.jetValue K‖ ≤
    ‖F.lineOperator F' γ L L' b K‖) (isClosed_le (by fun_prop) (by fun_prop))
      (fun K w hw hK => ?_) K
  obtain ⟨R, hR⟩ := (hw.isCompact.image continuous_fst).isBounded.exists_norm_le
  have hR' (p : ℝ × Ψ.Slice) (hp : R < |p.1|) : w p = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => (hR _ ⟨p, h, rfl⟩).not_gt hp
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * R / r + 1)
  let ρ (i : Option (Option (Fin m))) (t : ℝ) : ℝ := window m i ((t + R) / r + 1 / 2)
  have h1 (i) : ContDiff ℝ ∞ (ρ i) :=
    (contDiff_window m i).comp (((contDiff_id.add contDiff_const).div_const r).add contDiff_const)
  have h2 (t : ℝ) : ∑ i, ρ i t ^ 2 = 1 := sum_window_sq m _
  have h3 (t : ℝ) : ∑ i, deriv (ρ i) t ^ 2 ≤ 3 / 16 * κ ^ 2 := by
    have h4 (i) : deriv (ρ i) t = deriv (window m i) ((t + R) / r + 1 / 2) * (1 / r) :=
      (((contDiff_window m i).differentiable (by simp) _).hasDerivAt.comp t
        ((((hasDerivAt_id t).add_const R).div_const r).add_const (1 / 2))).deriv
    have h5 := mul_le_mul_of_nonneg_right (sum_sq_deriv_window_le m ((t + R) / r + 1 / 2))
      (sq_nonneg (1 / r))
    simp only [h4, mul_pow, ← Finset.sum_mul]
    refine h5.trans (le_of_eq_of_le ?_ hr')
    ring
  have h4 (i) (t : ℝ) : |ρ i t| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one, ← h2 t]
    exact Finset.single_le_sum (f := fun i => ρ i t ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  have h5 (i) (t : ℝ) : |deriv (ρ i) t| ≤ κ := by
    refine abs_le_of_sq_le_sq ?_ hκ.le
    have h6 := Finset.single_le_sum (f := fun i => deriv (ρ i) t ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
    nlinarith [h3 t]
  have h6 (i) := isSharedCutoff_time (T := Ψ.frame) (h1 i) (h4 i) (h5 i)
  have h7 := MetricBundle.norm_sq_le_of_localise (F := F') hγ (fun i => (h6 i).isBoundedCutoff)
    (fun p => h2 p.1) (B := L'.compLpL 2 _ ∘L F.sliceTerm b ∘L L.compLpL 2 _) (fun i f => ?_)
    (b := 3 / 16 * κ ^ 2) (c := κ ^ 2 / 4) (fun p => ?_) K (fun i => ?_)
  · refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1
      (le_of_eq_of_le ?_ h7)
    ring
  · exact lineTerm_lpSmul (h1 i) (h4 i) (h5 i) L L' b f
  · simp only [sum_sq_frameDeriv_time (h1 _)]
    exact h3 p.1
  · set G := F'.jetSmul (h6 i).isBoundedCutoff K
    have hG : F'.jetValue G =ᵐ[Ψ.frame.cylinder.volume] fun p => ρ i p.1 • w p := by
      filter_upwards [MetricBundle.coeFn_jetValue_jetSmul (h6 i).isBoundedCutoff K, hK.fst_ae_eq]
        with p h8 h9
      exact h8.trans (congrArg _ h9)
    have hG0 (h : ∀ t, |t| ≤ R → ρ i t = 0) : κ ^ 2 / 4 * ‖F'.jetValue G‖ ^ 2 ≤
        ‖F.lineOperator F' γ L L' b G‖ ^ 2 := by
      have h8 : F'.jetValue G = 0 := by
        refine Lp.ext ?_
        filter_upwards [hG, Lp.coeFn_zero V' 2 Ψ.frame.cylinder.volume] with p h8 h9
        rw [h8, h9]
        rcases le_or_gt |p.1| R with h10 | h10
        · rw [h _ h10, zero_smul]
          rfl
        · rw [hR' p h10, smul_zero]
          rfl
      rw [h8, norm_zero]
      simp
    rcases i with - | - | k
    · refine hG0 fun t ht => neckLeft_eq_zero ?_
      have h8 : 0 ≤ (t + R) / r := div_nonneg (by linarith [(abs_le.1 ht).1]) hr.le
      linarith
    · refine hG0 fun t ht => neckLeft_eq_zero ?_
      have h8 : (t + R) / r ≤ 2 * R / r := by
        gcongr
        linarith [(abs_le.1 ht).2]
      linarith
    · obtain ⟨β, h8, h9⟩ := hb (k * r - R)
      have h10 (t : ℝ) (ht : r < |t - (k * r - R)|) : ρ (some (some k)) t = 0 := by
        have e : (t + R) / r + 1 / 2 = k + 1 / 2 + (t - (k * r - R)) / r := by
          field_simp
          ring
        change neckLeft (k - ((t + R) / r + 1 / 2)) * neckLeft ((t + R) / r + 1 / 2 - (k + 1)) = 0
        rw [e]
        rcases lt_abs.1 ht with h | h
        · have h11 := (one_lt_div hr).2 h
          rw [neckLeft_eq_zero (t := k + 1 / 2 + (t - (k * r - R)) / r - (k + 1)) (by linarith),
            mul_zero]
        · have h11 := (one_lt_div hr).2 h
          rw [neg_div] at h11
          rw [neckLeft_eq_zero (by linarith), zero_mul]
      have h12 := MetricBundle.norm_lineOperator_sub_le (γ := γ) (L := L) (L' := L')
        (U := {t | r < |t - (k * r - R)|}) (isOpen_lt continuous_const (by fun_prop))
        (ε := κ / (2 * (‖L'‖ * ‖L‖ + 1))) (by positivity) (b := .const ℝ β) (b' := b)
        (fun t ht => h9 t (not_lt.1 ht)) (G := G) (hG.mono fun p hp h =>
          hp.trans ((congrArg (· • w p) (h10 _ h)).trans (zero_smul _ _)))
      have h13 := mul_div_mul_le (norm_nonneg L') (norm_nonneg L) two_pos hκ.le
        (div_nonneg (norm_nonneg G) zero_le_two)
      rw [mul_div_cancel₀ _ two_ne_zero] at h13
      have h14 := norm_le_norm_add_norm_sub (F.lineOperator F' γ L L' b G)
        (F.lineOperator F' γ L L' (.const ℝ β) G)
      have h15 : κ / 2 * ‖F'.jetValue G‖ ≤ ‖F.lineOperator F' γ L L' b G‖ := by
        have h16 := mul_le_mul_of_nonneg_left (MetricBundle.norm_jetValue_le G) (half_pos hκ).le
        linarith [h8 G]
      refine le_of_eq_of_le ?_ (pow_le_pow_left₀ (by positivity) h15 2)
      ring

end FurtherProofs.InstantonKnot
