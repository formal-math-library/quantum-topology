/-
Functions of the time which all combinations of observables annihilate.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.TimeSeparation

/-!
# Separation in time

A family of functions of the time tells one time apart from all others, from both ends and from
finitely many further values.  If the derivative of every smooth function of finitely many of them,
along decaying variations, has integral zero, then at this time the variations are proportional to
the derivatives.

## Main result

* `FurtherProofs.Orbifold.mul_deriv_eq_of_integral_eq_zero`: the statement.
-/

open scoped ContDiff Topology
open Set Filter MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

/-- Finitely many coordinates tell a point apart from all points of a set, uniformly. -/
def IsFarFrom {ι : Type*} (p : ι → ℝ) (U : Set (ι → ℝ)) : Prop :=
  ∃ (n : ℕ) (c : Fin n → ι) (η : ℝ), 0 < η ∧ ∀ x ∈ U, η ≤ ∑ j, (x (c j) - p (c j)) ^ 2

section Far

variable {ι : Type*} {p : ι → ℝ} {U V : Set (ι → ℝ)}

/-- The same for subsets. -/
theorem IsFarFrom.mono (h : IsFarFrom p V) (hU : U ⊆ V) : IsFarFrom p U :=
  let ⟨n, c, η, hη, hc⟩ := h
  ⟨n, c, η, hη, fun x hx => hc x (hU hx)⟩

/-- The same for the union of two sets. -/
theorem IsFarFrom.union (hU : IsFarFrom p U) (hV : IsFarFrom p V) : IsFarFrom p (U ∪ V) := by
  obtain ⟨n, c, η, hη, hc⟩ := hU
  obtain ⟨m, d, θ, hθ, hd⟩ := hV
  refine ⟨n + m, Fin.append c d, min η θ, lt_min hη hθ, fun x hx => ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  have h1 : 0 ≤ ∑ j, (x (c j) - p (c j)) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have h2 : 0 ≤ ∑ j, (x (d j) - p (d j)) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  rcases hx with hx | hx
  · linarith [hc x hx, min_le_left η θ]
  · linarith [hd x hx, min_le_right η θ]

/-- One coordinate that stays away from a value. -/
theorem isFarFrom_of_le (i : ι) {ε : ℝ} (hε : 0 < ε) (h : ∀ x ∈ U, ε ≤ |x i - p i|) :
    IsFarFrom p U :=
  ⟨1, fun _ => i, ε ^ 2, by positivity, fun x hx => by
    rw [Fin.sum_univ_one, ← sq_abs (x i - p i)]
    exact pow_le_pow_left₀ hε.le (h x hx) 2⟩

/-- A coordinate that tends to another value. -/
theorem exists_isFarFrom_of_tendsto {f : ι → ℝ → ℝ} {l : Filter ℝ} {i : ι} {a : ℝ}
    (h : Tendsto (f i) l (𝓝 a)) (ha : a ≠ p i) :
    ∃ T ∈ l, IsFarFrom p ((fun t i => f i t) '' T) := by
  have h1 : 0 < |a - p i| := abs_pos.2 (sub_ne_zero.2 ha)
  refine ⟨_, (((h.sub_const (p i)).abs).eventually_const_le (half_lt_self h1)),
    isFarFrom_of_le i (half_pos h1) ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact ht

/-- **Finitely many observables tell a time apart** from all times outside of a neighbourhood and
from finitely many further values. -/
theorem isFarFrom_curve {f : ι → ℝ → ℝ} (hf : ∀ i, Continuous (f i)) {a b : ι → ℝ}
    (ha : ∀ i, Tendsto (f i) atBot (𝓝 (a i))) (hb : ∀ i, Tendsto (f i) atTop (𝓝 (b i)))
    {S : Set (ι → ℝ)} (hS : S.Finite) {t₀ : ℝ} (hne : ∀ t ≠ t₀, ∃ i, f i t ≠ f i t₀)
    (hna : ∃ i, a i ≠ f i t₀) (hnb : ∃ i, b i ≠ f i t₀) (hnS : ∀ v ∈ S, ∃ i, v i ≠ f i t₀)
    {O : Set ℝ} (hO : IsOpen O) (hO₀ : t₀ ∈ O) :
    IsFarFrom (fun i => f i t₀) ((fun t i => f i t) '' Oᶜ ∪ S) := by
  obtain ⟨i, hi⟩ := hna
  obtain ⟨T₁, hT₁, h₁⟩ := exists_isFarFrom_of_tendsto (p := fun i => f i t₀) (ha i) hi
  obtain ⟨j, hj⟩ := hnb
  obtain ⟨T₂, hT₂, h₂⟩ := exists_isFarFrom_of_tendsto (p := fun i => f i t₀) (hb j) hj
  obtain ⟨r, hr⟩ := mem_atBot_sets.1 hT₁
  obtain ⟨s, hs⟩ := mem_atTop_sets.1 hT₂
  have h₃ : IsFarFrom (fun i => f i t₀) ((fun t i => f i t) '' (Icc r s ∩ Oᶜ)) := by
    refine (isCompact_Icc.inter_right hO.isClosed_compl).induction_on
      (p := fun T => IsFarFrom (fun i => f i t₀) ((fun t i => f i t) '' T))
      ⟨0, Fin.elim0, 1, one_pos, by simp⟩ (fun T T' h hT' => hT'.mono (image_mono h))
      (fun T T' hT hT' => by rw [image_union]; exact hT.union hT') fun t ht => ?_
    obtain ⟨i, hi⟩ := hne t fun h => ht.2 (h ▸ hO₀)
    obtain ⟨T, hT, h⟩ := exists_isFarFrom_of_tendsto (p := fun i => f i t₀)
      ((hf i).continuousAt (x := t)) hi
    exact ⟨T, mem_nhdsWithin_of_mem_nhds hT, h⟩
  have h₄ : IsFarFrom (fun i => f i t₀) S := by
    induction S, hS using Set.Finite.induction_on with
    | empty => exact ⟨0, Fin.elim0, 1, one_pos, by simp⟩
    | insert _ _ ih =>
      rename_i v S _ _
      obtain ⟨i, hi⟩ := hnS v (mem_insert v S)
      rw [insert_eq]
      refine (isFarFrom_of_le i (abs_pos.2 (sub_ne_zero.2 hi)) ?_).union
        (ih fun v hv => hnS v (mem_insert_of_mem _ hv))
      rintro _ rfl
      exact le_rfl
  refine (((h₁.union h₂).union h₃).mono ?_).union h₄
  rw [← image_union, ← image_union]
  refine image_mono fun t ht => ?_
  rcases le_or_gt t r with h | h
  · exact Or.inl (Or.inl (hr t h))
  rcases le_or_gt s t with h' | h'
  · exact Or.inl (Or.inr (hs t h'))
  · exact Or.inr ⟨⟨h.le, h'.le⟩, ht⟩

end Far

section Separation

open FarTopology.InstantonClosed

variable {ι : Type*} {f V D : ι → ℝ → ℝ}

/-- A function is a function of another one near a time where the derivative of the latter does not
vanish, with a continuous derivative. -/
theorem exists_deriv_quotient (hf : ∀ i t, HasDerivAt (f i) (V i t) t)
    (hV : ∀ i, Continuous (V i)) {i j : ι} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hV₀ : ∀ t ∈ Icc a b, V j t ≠ 0) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ t ∈ Icc a b, g (f j t) = V i t / V j t ∧
      f i t₀ + ∫ s in f j t₀..f j t, g s = f i t := by
  have hfc (i : ι) : Continuous (f i) :=
    continuous_iff_continuousAt.2 fun t => (hf i t).continuousAt
  have hne : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → f j x ≠ f j y := fun x hx y hy hxy heq => by
    obtain ⟨z, hz, hz0⟩ := exists_hasDerivAt_eq_zero hxy (hfc j).continuousOn heq fun z _ => hf j z
    exact hV₀ z ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩ hz0
  have hinj : InjOn (f j) (Icc a b) := fun x hx y hy heq => by
    by_contra hxy
    rcases lt_or_gt_of_ne hxy with h | h
    · exact hne x hx y hy h heq
    · exact hne y hy x hx h heq.symm
  obtain ⟨g, hg, hgm⟩ := exists_continuous_quotient (hfc j).continuousOn hinj
    (q := fun t => V i t / V j t) ((hV i).continuousOn.div (hV j).continuousOn hV₀)
  refine ⟨g, hg, fun t ht => ⟨hgm t ht, ?_⟩⟩
  set ψ₀ : ℝ → ℝ := fun u => f i t₀ + ∫ s in f j t₀..u, g s
  have hψd : ∀ u, HasDerivAt ψ₀ (g u) u := fun u =>
    (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt).const_add _
  have h1 : ∀ t ∈ Icc a b, HasDerivWithinAt (fun t => f i t - ψ₀ (f j t)) 0 (Icc a b) t :=
    fun t ht => by
      refine (((hf i t).sub ((hψd _).comp t (hf j t))).congr_deriv ?_).hasDerivWithinAt
      rw [hgm t ht, div_mul_cancel₀ _ (hV₀ t ht), sub_self]
  have h2 := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le h1
    (fun _ _ => norm_zero.le) ht₀ ht
  simp only [zero_mul, norm_le_zero_iff, ψ₀, intervalIntegral.integral_same, add_zero,
    sub_self, sub_zero] at h2
  exact (sub_eq_zero.1 h2).symm

/-- The test function of a cut-off in the squared distance of finitely many values times the
difference of a value and a function of another one. -/
theorem integral_cutOff_eq_zero {S : Set (ι → ℝ)}
    (h0 : ∀ (l : ℕ) (c : Fin l → ι) (h : (Fin l → ℝ) → ℝ), ContDiff ℝ ∞ h →
      (∀ v ∈ S, ∀ᶠ x in 𝓝 fun j => v (c j), h x = 0) →
        ∫ t, fderiv ℝ h (fun j => f (c j) t) (fun j => D (c j) t) = 0) {n : ℕ} (c : Fin n → ι)
    (p : ι → ℝ) {η : ℝ} (hS : ∀ v ∈ S, η < ∑ k, (v (c k) - p (c k)) ^ 2) {χ ψ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχ₀ : ∀ r, η < r → χ r = 0) (hψ : ContDiff ℝ ∞ ψ) (i j : ι) :
    ∫ t, (deriv χ (∑ k, (f (c k) t - p (c k)) ^ 2) *
      (∑ k, 2 * (f (c k) t - p (c k)) * D (c k) t) * (f i t - ψ (f j t)) +
        χ (∑ k, (f (c k) t - p (c k)) ^ 2) * (D i t - deriv ψ (f j t) * D j t)) = 0 := by
  set h : (Fin (n + 2) → ℝ) → ℝ := fun v =>
    χ (∑ k : Fin n, (v k.succ.succ - p (c k)) ^ 2) * (v 0 - ψ (v 1)) with hhdef
  have hr : ContDiff ℝ ∞ fun v : Fin (n + 2) → ℝ => ∑ k : Fin n, (v k.succ.succ - p (c k)) ^ 2 := by
    fun_prop
  have hh : ContDiff ℝ ∞ h :=
    (hχ.comp hr).mul ((contDiff_apply ℝ ℝ 0).sub (hψ.comp (contDiff_apply ℝ ℝ 1)))
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun t => ?_))
    (h0 _ (Fin.cons i (Fin.cons j c)) h hh fun v hv => ?_)
  · set v : Fin (n + 2) → ℝ := fun k => f ((Fin.cons i (Fin.cons j c) : Fin (n + 2) → ι) k) t
      with hvdef
    set u : Fin (n + 2) → ℝ := fun k => D ((Fin.cons i (Fin.cons j c) : Fin (n + 2) → ι) k) t
      with hudef
    have hj (k : Fin (n + 2)) : HasDerivAt (fun s : ℝ => v k + s * u k) (u k) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u k)).const_add (v k)
    have h1 : HasDerivAt (fun s : ℝ => ∑ k : Fin n,
        (v k.succ.succ + s * u k.succ.succ - p (c k)) ^ 2)
        (∑ k, 2 * (f (c k) t - p (c k)) * D (c k) t) 0 := by
      refine (HasDerivAt.fun_sum fun k _ =>
        ((hj k.succ.succ).sub_const (p (c k))).fun_pow 2).congr_deriv ?_
      exact Finset.sum_congr rfl fun k _ => by simp [v, u]
    have h2 := ((hχ.differentiable (by simp) (∑ k, (f (c k) t - p (c k)) ^ 2)).hasDerivAt.comp_of_eq
      (0 : ℝ) h1 (by simp [v])).fun_mul ((hj 0).fun_sub
        ((hψ.differentiable (by simp) (f j t)).hasDerivAt.comp_of_eq (0 : ℝ) (hj 1) (by simp [v])))
    have hfd := (hh.differentiable (by simp) v).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v) (by simp)
    simp only [Function.comp_def, id, one_smul] at hfd
    refine HasDerivAt.unique ?_ hfd
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp [hhdef]
    · simp [v, u]
  · have h1 : η < ∑ k : Fin n,
        (v ((Fin.cons i (Fin.cons j c) : Fin (n + 2) → ι) k.succ.succ) - p (c k)) ^ 2 := by
      simpa using hS v hv
    filter_upwards [hr.continuous.continuousAt.eventually_const_lt h1] with x hx
    rw [hhdef]
    dsimp only
    rw [hχ₀ _ hx, zero_mul]

/-- The function which decays in both directions of the time is integrable. -/
theorem integrable_exp_neg_abs {δ : ℝ} (hδ : 0 < δ) :
    Integrable fun t : ℝ => Real.exp (-δ * |t|) := by
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-δ * |t|)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_iff_pos.2 hδ) 0).congr_fun
      (fun t ht => by simp only [abs_of_pos (mem_Ioi.1 ht)]) measurableSet_Ioi
  have h2 : IntegrableOn (fun t : ℝ => Real.exp (-δ * |t|)) (Iic 0) :=
    (integrableOn_exp_mul_Iic hδ 0).congr_fun
      (fun t ht => by simp only [abs_of_nonpos (mem_Iic.1 ht), neg_mul_neg]) measurableSet_Iic
  simpa using h2.union h1

/-- The limit of the integrals of the test functions, in which the function of the second value
tends to the first value with its derivative. -/
theorem integral_quotient_eq_zero (hf : ∀ i, Continuous (f i)) (hD : ∀ i, Continuous (D i))
    (hf1 : ∀ i t, |f i t| ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (hE : ∀ i, ∃ E, ∀ t, |D i t| ≤ E * Real.exp (-δ * |t|)) {i j : ι} {a b t₀ : ℝ} {g : ℝ → ℝ}
    (hg : Continuous g) (hgm : ∀ t ∈ Icc a b, f i t₀ + ∫ s in f j t₀..f j t, g s = f i t) {n : ℕ}
    {c : Fin n → ι} {η : ℝ} (hη : ∀ t ∉ Ioo a b, η < ∑ k, (f (c k) t - f (c k) t₀) ^ 2)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ₀ : ∀ r, η < r → χ r = 0) (hχ1 : ∀ r, |χ r| ≤ 1)
    (h0 : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ →
      ∫ t, (deriv χ (∑ k, (f (c k) t - f (c k) t₀) ^ 2) *
        (∑ k, 2 * (f (c k) t - f (c k) t₀) * D (c k) t) * (f i t - ψ (f j t)) +
          χ (∑ k, (f (c k) t - f (c k) t₀) ^ 2) * (D i t - deriv ψ (f j t) * D j t)) = 0) :
    HasCompactSupport (fun t => χ (∑ k, (f (c k) t - f (c k) t₀) ^ 2) *
      (D i t - g (f j t) * D j t)) ∧
      ∫ t, χ (∑ k, (f (c k) t - f (c k) t₀) ^ 2) * (D i t - g (f j t) * D j t) = 0 := by
  choose E hE using hE
  have hE0 (i : ι) : 0 ≤ E i :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hE i 0)) (Real.exp_pos _)
  set R : ℝ → ℝ := fun t => ∑ k, (f (c k) t - f (c k) t₀) ^ 2
  set R' : ℝ → ℝ := fun t => ∑ k, 2 * (f (c k) t - f (c k) t₀) * D (c k) t
  set J : ℝ → ℝ := fun t => χ (R t) * (D i t - g (f j t) * D j t)
  have hRc : Continuous R := by fun_prop
  have hR'c : Continuous R' := by fun_prop
  have hR0 : ∀ t, 0 ≤ R t := fun t => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hJc : Continuous J := by
    have := hχ.continuous
    fun_prop
  have hJs : HasCompactSupport J := HasCompactSupport.intro (isCompact_Icc (a := a) (b := b))
    fun t ht => by
      simp only [J]
      rw [hχ₀ _ (hη t fun h => ht (Ioo_subset_Icc_self h)), zero_mul]
  refine ⟨hJs, ?_⟩
  have hχd₀ : ∀ r, η < r → deriv χ r = 0 := fun r hr => by
    have h : χ =ᶠ[𝓝 r] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds hr] with s hs using hχ₀ s hs
    rw [h.deriv_eq, deriv_const]
  have hχdc : Continuous (deriv χ) := hχ.continuous_deriv (by simp)
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 η) hχdc.continuousOn
  have hLχ : ∀ t, |deriv χ (R t)| ≤ max L 0 := fun t => by
    rcases le_or_gt (R t) η with h | h
    · exact (hL _ ⟨hR0 t, h⟩).trans (le_max_left _ _)
    · rw [hχd₀ _ h, abs_zero]
      exact le_max_right _ _
  set K₀ := ∑ k, 4 * E (c k)
  have hK₀ : 0 ≤ K₀ := Finset.sum_nonneg fun k _ => by linarith [hE0 (c k)]
  have hR'b : ∀ t, |R' t| ≤ K₀ * Real.exp (-δ * |t|) := fun t => by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_mul, abs_two, mul_assoc]
    have h₃ := abs_sub (f (c k) t) (f (c k) t₀)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (by linarith [hf1 (c k) t, hf1 (c k) t₀] :
      _ ≤ (2 : ℝ)) (hE (c k) t) (abs_nonneg _) two_pos.le) two_pos.le).trans (le_of_eq ?_)
    ring
  refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _))
  rw [zero_add]
  set B := max L 0 * K₀ * 2 + E j
  set N := ∫ t, Real.exp (-δ * |t|)
  have hN : 0 ≤ N := integral_nonneg fun t => (Real.exp_pos _).le
  have hB : 0 ≤ B := by have := hE0 j; positivity
  set ε' := ε / (B * N + 1)
  have hε' : 0 < ε' := by positivity
  obtain ⟨ψ, hψ, hψb⟩ := exists_smooth_approx hg (hf1 j t₀) (f i t₀) hε'
  set I : ℝ → ℝ := fun t => deriv χ (R t) * R' t * (f i t - ψ (f j t)) +
    χ (R t) * (D i t - deriv ψ (f j t) * D j t)
  have hIc : Continuous I := by
    have := hχ.continuous
    have := hψ.continuous
    have : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
    fun_prop
  have hdiff : ∀ t, |J t - I t| ≤ ε' * B * Real.exp (-δ * |t|) := fun t => by
    obtain ⟨h1, h2⟩ := hψb _ (hf1 j t)
    have heq : J t - I t = deriv χ (R t) * R' t *
        (ψ (f j t) - (f i t₀ + ∫ s in f j t₀..f j t, g s)) +
          χ (R t) * ((deriv ψ (f j t) - g (f j t)) * D j t) := by
      rcases em (t ∈ Ioo a b) with ht | ht
      · rw [hgm t (Ioo_subset_Icc_self ht)]
        simp only [J, I]
        ring
      · simp only [J, I]
        rw [hχd₀ _ (hη t ht)]
        ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul]
    have hp := mul_le_mul (mul_le_mul (hLχ t) (hR'b t) (abs_nonneg _) (le_max_right _ _)) h1
      (abs_nonneg _) (by positivity)
    have hq := mul_le_mul (hχ1 (R t)) (mul_le_mul h2 (hE j t) (abs_nonneg _) hε'.le)
      (by positivity) zero_le_one
    simp only [B]
    linarith
  have hexp := (integrable_exp_neg_abs hδ).const_mul (ε' * B)
  have hJi : Integrable J := hJc.integrable_of_hasCompactSupport hJs
  have hIi : Integrable I := by
    have h := hJi.sub (hexp.mono' (hJc.sub hIc).aestronglyMeasurable (ae_of_all _ fun t => hdiff t))
    simpa using h
  have h := norm_integral_le_of_norm_le (f := fun t => J t - I t) hexp (ae_of_all _ hdiff)
  rw [integral_sub hJi hIi, h0 ψ hψ, sub_zero, integral_const_mul, Real.norm_eq_abs] at h
  refine h.trans ?_
  rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- **Separation in time.**  The functions `f i` with the derivatives `V i` tell the time `t₀` apart
from all other times, from both ends and from the values in the finite set `S`.  The variations
`D i` decay, and in the mean over the time they are annihilated by all smooth functions of finitely
many values which vanish near those in `S`.  Then at the time `t₀` they are proportional to the
derivatives. -/
theorem mul_deriv_eq_of_integral_eq_zero (hf : ∀ i t, HasDerivAt (f i) (V i t) t)
    (hV : ∀ i, Continuous (V i)) (hD : ∀ i, Continuous (D i)) (hf1 : ∀ i t, |f i t| ≤ 1) {δ : ℝ}
    (hδ : 0 < δ) (hE : ∀ i, ∃ E, ∀ t, |D i t| ≤ E * Real.exp (-δ * |t|)) {a b : ι → ℝ}
    (ha : ∀ i, Tendsto (f i) atBot (𝓝 (a i))) (hb : ∀ i, Tendsto (f i) atTop (𝓝 (b i)))
    {S : Set (ι → ℝ)} (hS : S.Finite) {t₀ : ℝ} (hne : ∀ t ≠ t₀, ∃ i, f i t ≠ f i t₀)
    (hna : ∃ i, a i ≠ f i t₀) (hnb : ∃ i, b i ≠ f i t₀) (hnS : ∀ v ∈ S, ∃ i, v i ≠ f i t₀)
    (h0 : ∀ (l : ℕ) (c : Fin l → ι) (h : (Fin l → ℝ) → ℝ), ContDiff ℝ ∞ h →
      (∀ v ∈ S, ∀ᶠ x in 𝓝 fun j => v (c j), h x = 0) →
        ∫ t, fderiv ℝ h (fun j => f (c j) t) (fun j => D (c j) t) = 0) (i j : ι) :
    D i t₀ * V j t₀ = V i t₀ * D j t₀ := by
  wlog hj : V j t₀ ≠ 0 generalizing i j
  · by_cases hi : V i t₀ = 0
    · rw [hi, not_not.1 hj, mul_zero, zero_mul]
    · rw [mul_comm, ← this j i hi, mul_comm]
  by_contra hne'
  have hfc (i : ι) : Continuous (f i) :=
    continuous_iff_continuousAt.2 fun t => (hf i t).continuousAt
  set q : ℝ → ℝ := fun t => D i t - V i t / V j t * D j t
  have hq₀ : q t₀ ≠ 0 := fun h => hne' (by
    have h1 : D i t₀ = V i t₀ / V j t₀ * D j t₀ := sub_eq_zero.1 h
    rw [h1]
    field_simp)
  have hq : ContinuousAt q t₀ := (hD i).continuousAt.sub
    (((hV i).continuousAt.div (hV j).continuousAt hj).mul (hD j).continuousAt)
  obtain ⟨ρ, hρ, hρs⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (((hV j).continuousAt.eventually_ne hj).and
      ((hq.mul continuousAt_const).eventually_const_lt (mul_self_pos.2 hq₀)))
  rw [Real.closedBall_eq_Icc] at hρs
  have ht₀ : t₀ ∈ Ioo (t₀ - ρ) (t₀ + ρ) := ⟨by linarith, by linarith⟩
  obtain ⟨g, hg, hgm⟩ := exists_deriv_quotient (i := i) hf hV (Ioo_subset_Icc_self ht₀)
    fun t ht => (hρs ht).1
  obtain ⟨n, c, η, hη, hc⟩ := isFarFrom_curve hfc ha hb hS hne hna hnb hnS isOpen_Ioo ht₀
  set χ : ℝ → ℝ := fun r => Real.smoothTransition (1 - 2 * r / η)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const _))
  have hχ₀ : ∀ r, η / 2 < r → χ r = 0 := fun r hr => Real.smoothTransition.zero_of_nonpos (by
    rw [sub_nonpos, le_div_iff₀ hη]
    linarith)
  obtain ⟨hJs, hJ⟩ := integral_quotient_eq_zero (i := i) (j := j) (t₀ := t₀) (c := c) hfc hD hf1 hδ
    hE hg (fun t ht => (hgm t ht).2)
    (fun t ht => (half_lt_self hη).trans_le (hc _ (Or.inl ⟨t, ht, rfl⟩))) hχ hχ₀
    (fun r => by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _)
    fun ψ hψ => integral_cutOff_eq_zero h0 c (fun i => f i t₀)
      (fun v hv => (half_lt_self hη).trans_le (hc v (Or.inr hv))) hχ hχ₀ hψ i j
  set J : ℝ → ℝ := fun t => χ (∑ k, (f (c k) t - f (c k) t₀) ^ 2) * (D i t - g (f j t) * D j t)
  have hJc : Continuous J := by
    have := hχ.continuous
    fun_prop
  have hsgn : ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ), 0 < q t₀ * (D i t - g (f j t) * D j t) := fun t ht => by
    rw [(hgm t ht).1, mul_comm]
    exact (hρs ht).2
  have hpos : 0 < ∫ t, q t₀ * J t := by
    refine integral_pos_of_integrable_nonneg_nonzero (x := t₀) (continuous_const.mul hJc)
      ((hJc.integrable_of_hasCompactSupport hJs).const_mul (q t₀)) (fun t => ?_) ?_
    · show 0 ≤ q t₀ * (χ (∑ k, (f (c k) t - f (c k) t₀) ^ 2) * (D i t - g (f j t) * D j t))
      rcases em (t ∈ Ioo (t₀ - ρ) (t₀ + ρ)) with ht | ht
      · rw [mul_left_comm]
        exact mul_nonneg (Real.smoothTransition.nonneg _) (hsgn t (Ioo_subset_Icc_self ht)).le
      · rw [hχ₀ _ ((half_lt_self hη).trans_le (hc _ (Or.inl ⟨t, ht, rfl⟩))), zero_mul, mul_zero]
    · show q t₀ * (χ (∑ k, (f (c k) t₀ - f (c k) t₀) ^ 2) * (D i t₀ - g (f j t₀) * D j t₀)) ≠ 0
      rw [show χ (∑ k, (f (c k) t₀ - f (c k) t₀) ^ 2) = 1 by simp [χ], one_mul]
      exact (hsgn t₀ (Ioo_subset_Icc_self ht₀)).ne'
  rw [integral_const_mul, hJ, mul_zero] at hpos
  exact lt_irrefl _ hpos

end Separation

end FurtherProofs.Orbifold
