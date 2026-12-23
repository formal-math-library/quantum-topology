/-
The variation of the transport between two lines of a plane.
-/
import Canon.Lemmas.Jacobi.Strands.Sweep.Rates

/-!
# The variation of the transport

For flat random lines the transport between the lines `l` and `c`, as a function of the level, has
as rates the crossings of the two lines: that of the upper line times its value on the right, that
of the lower line, with the opposite sign, times its value on the left.  No continuity of the
densities and no estimate on small intervals is needed.

## Main results

* `Jacobi.Strands.Sweep.Field.IsFlat.transport_sub`
-/

open MeasureTheory Set

noncomputable section

namespace Jacobi.Strands.Sweep.Field

variable {ι A : Type*} {X : ι → Type*} {F : Field ι X A} [∀ i, MeasureSpace (X i)] [Ring A]
  [Algebra ℝ A] [Fintype ι] {U : Set (ℝ × ℝ)} {D : ℕ} [∀ i, SigmaFinite (volume : Measure (X i))]

namespace IsFlat

variable (h : F.IsFlat U D)
include h

omit [∀ i, SigmaFinite (volume : Measure (X i))] in
/-- The transport at a level as a sum over the first line. -/
theorem transport_eq_inside {N : ℕ} (hN : N ≠ 0) (φ : A →ₗ[ℝ] ℝ) (l c : ℝ × ℝ) (t : ℝ) :
    F.transport φ N t (lineAt l t) (lineAt c t) = ∑ i ∈ F.upTo N, ∫ u,
      F.inside l c i u t * F.density i t u * F.transport (φ ∘ₗ LinearMap.mulLeft ℝ (F.value i))
        (N - F.deg i) t (F.param i t u) (lineAt c t) := by
  rw [h.transport_eq_sum_integral hN]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_indicator]
  · refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [indicator, mem_ofPred_eq, Field.inside, ite_mul, one_mul, zero_mul]
  · exact (h.measurable_param_comp measurable_const measurable_id) measurableSet_Ioo

/-- The crossings of the upper line inside, integrated over the first line. -/
theorem sum_pair_upper {N : ℕ} (φ : A →ₗ[ℝ] ℝ) (l c : ℝ × ℝ) (x y : ℝ) {k : ι}
    (hk : F.deg k < N) :
    ∑ i ∈ F.upTo (N - F.deg k), ∫ u, ∫ v, (F.crossTime c k ⁻¹' Ioc x y).indicator (fun v =>
        F.inside l c i u (F.crossTime c k v) * F.density i (F.crossTime c k v) u *
          (F.crossWeight c k v * F.transport ((φ ∘ₗ LinearMap.mulLeft ℝ (F.value i)) ∘ₗ
              LinearMap.mulRight ℝ (F.value k)) (N - F.deg i - F.deg k) (F.crossTime c k v)
            (F.param i (F.crossTime c k v) u) (lineAt c (F.crossTime c k v)))) v =
      ∫ v, (F.crossTime c k ⁻¹' Ioc x y).indicator (F.upperRate φ N l c k) v := by
  have hτ := h.measurable_crossTime c k
  have hlc : ∀ p : ℝ × ℝ, Measurable fun v => lineAt p (F.crossTime c k v) := fun p => by
    unfold lineAt
    fun_prop
  have hint : ∀ i, Integrable (fun q : X i × X k => (F.crossTime c k ⁻¹' Ioc x y).indicator
      (fun v => F.inside l c i q.1 (F.crossTime c k v) * F.density i (F.crossTime c k v) q.1 *
          (F.crossWeight c k v * F.transport ((φ ∘ₗ LinearMap.mulLeft ℝ (F.value i)) ∘ₗ
              LinearMap.mulRight ℝ (F.value k)) (N - F.deg i - F.deg k) (F.crossTime c k v)
            (F.param i (F.crossTime c k v) q.1) (lineAt c (F.crossTime c k v)))) q.2)
      ((volume : Measure (X i)).prod (volume : Measure (X k))) := by
    intro i
    obtain ⟨C, hC⟩ := h.exists_bound ((φ ∘ₗ LinearMap.mulLeft ℝ (F.value i)) ∘ₗ
      LinearMap.mulRight ℝ (F.value k)) (N - F.deg i - F.deg k)
    have hT : Measurable fun q : X i × X k => F.crossTime c k q.2 := hτ.comp measurable_snd
    refine h.integrable_pair (Measurable.ite (hT measurableSet_Ioc)
      (((h.measurable_inside_comp l c hT measurable_fst).mul
        (h.measurable_density_comp hT measurable_fst)).mul
        (((h.measurable_crossWeight c k).comp measurable_snd).mul
          (h.measurable_transport_comp _ _ hT (h.measurable_param_comp hT measurable_fst)
            ((hlc c).comp measurable_snd)))) measurable_const)
      (fun q => F.crossTime c k q.2) (fun q => F.crossTime c k q.2)
      ((abs_nonneg _).trans (hC 0 0 0)) fun q => ?_
    rw [mul_comm C]
    simp only [indicator, mem_preimage]
    split_ifs
    · rw [abs_mul, abs_mul, abs_mul, crossWeight, abs_mul, mul_assoc _ |F.density k _ q.2| C]
      refine mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) (abs_inside_le ..)) ?_
        (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)
      exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) (abs_sign_le _)) (hC _ _ _)
        (abs_nonneg _) (abs_nonneg _)
    · simp only [abs_zero]
      exact mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        ((abs_nonneg _).trans (hC 0 0 0))
  rw [Finset.sum_congr rfl fun i _ => integral_integral_swap (hint i),
    ← integral_finsetSum _ fun i _ => (hint i).integral_prod_right]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  simp only [indicator, mem_preimage]
  split_ifs with hI
  · have hne : N - F.deg k ≠ 0 := by omega
    have key := h.transport_eq_inside hne (φ ∘ₗ LinearMap.mulRight ℝ (F.value k)) l c
      (F.crossTime c k v)
    rw [upperRate]
    split_ifs with hlt
    · rw [key, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      have : (φ ∘ₗ LinearMap.mulLeft ℝ (F.value i)) ∘ₗ LinearMap.mulRight ℝ (F.value k) =
          (φ ∘ₗ LinearMap.mulRight ℝ (F.value k)) ∘ₗ LinearMap.mulLeft ℝ (F.value i) :=
        LinearMap.ext fun z => by simp [mul_assoc]
      simp only [this, Nat.sub_right_comm N (F.deg i) (F.deg k)]
      ring
    · refine Finset.sum_eq_zero fun i _ => ?_
      have : ∀ u : X i, F.inside l c i u (F.crossTime c k v) = 0 := fun u =>
        if_neg fun e => hlt (e.1.trans e.2)
      simp [this]
  · simp

/-- **The rates of the transport between two lines.** -/
theorem transport_sub {N : ℕ} (hN : N ≤ D) (φ : A →ₗ[ℝ] ℝ) {l c : ℝ × ℝ} {x y : ℝ} (hxy : x ≤ y)
    (hle : ∀ t ∈ Icc x y, lineAt l t ≤ lineAt c t)
    (hU : ∀ t ∈ Icc x y, ∀ p ∈ Icc (lineAt l t) (lineAt c t), (p, t) ∈ U) :
    F.transport φ N y (lineAt l y) (lineAt c y) - F.transport φ N x (lineAt l x) (lineAt c x) =
      ∑ k ∈ F.upTo N, ((∫ u, (F.crossTime c k ⁻¹' Ioc x y).indicator (F.upperRate φ N l c k) u) -
        ∫ u, (F.crossTime l k ⁻¹' Ioc x y).indicator (F.lowerRate φ N l c k) u) := by
  induction N using Nat.strong_induction_on generalizing φ l x y with
  | _ N ih => ?_
  rcases eq_or_ne N 0 with rfl | hN0
  · rw [show F.upTo 0 = ∅ from Finset.filter_eq_empty_iff.2 fun k _ => by
      have := F.deg_pos k; omega]
    simp [transport_zero]
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  by_cases htouch : lineAt c x ≤ lineAt l x ∧ lineAt c y ≤ lineAt l y
  · have heq : ∀ t ∈ Icc x y, lineAt c t ≤ lineAt l t := fun t ht =>
      lineAt_le_of_le htouch.1 htouch.2 ht
    rw [transport_eq_zero _ _ hN0 _ (heq y (right_mem_Icc.2 hxy)),
      transport_eq_zero _ _ hN0 _ (heq x (left_mem_Icc.2 hxy)), sub_self]
    refine (Finset.sum_eq_zero fun k _ => ?_).symm
    have h0 : ∀ p, ∀ u : X k, F.crossTime p k u ∈ Ioc x y →
        ¬lineAt l (F.crossTime p k u) < lineAt c (F.crossTime p k u) := fun p u hu =>
      not_lt.2 (heq _ (Ioc_subset_Icc_self hu))
    have e1 : (F.crossTime c k ⁻¹' Ioc x y).indicator (F.upperRate φ N l c k) = 0 :=
      funext fun u => indicator_apply_eq_zero.2 fun hu => if_neg (h0 c u hu)
    have e2 : (F.crossTime l k ⁻¹' Ioc x y).indicator (F.lowerRate φ N l c k) = 0 :=
      funext fun u => indicator_apply_eq_zero.2 fun hu => if_neg (h0 l u hu)
    simp [e1, e2]
  have hlt' : lineAt l x < lineAt c x ∨ lineAt l y < lineAt c y := by
    rcases not_and_or.1 htouch with e | e
    exacts [Or.inl (not_le.1 e), Or.inr (not_le.1 e)]
  -- along one line
  set H : ∀ i, X i → ℝ → ℝ := fun i u t =>
    F.transport (φ ∘ₗ LinearMap.mulLeft ℝ (F.value i)) (N - F.deg i) t (F.param i t u)
      (lineAt c t) with hH
  set up : ∀ i k, X i → X k → ℝ := fun i k u v =>
    (F.crossTime c k ⁻¹' Ioc x y).indicator (fun v =>
      F.inside l c i u (F.crossTime c k v) * F.density i (F.crossTime c k v) u *
        (F.crossWeight c k v * F.transport ((φ ∘ₗ LinearMap.mulLeft ℝ (F.value i)) ∘ₗ
            LinearMap.mulRight ℝ (F.value k)) (N - F.deg i - F.deg k) (F.crossTime c k v)
          (F.param i (F.crossTime c k v) u) (lineAt c (F.crossTime c k v)))) v with hup
  set low : ∀ i k, X i → X k → ℝ := fun i k u v =>
    (F.crossTime (F.line i u) k ⁻¹' Ioc x y).indicator (fun v =>
      F.inside l c i u (F.crossTime (F.line i u) k v) *
        F.density i (F.crossTime (F.line i u) k v) u *
        (F.crossWeight (F.line i u) k v *
          F.transport ((φ ∘ₗ LinearMap.mulLeft ℝ (F.value i)) ∘ₗ
              LinearMap.mulLeft ℝ (F.value k)) (N - F.deg i - F.deg k)
            (F.crossTime (F.line i u) k v) (F.param i (F.crossTime (F.line i u) k v) u)
            (lineAt c (F.crossTime (F.line i u) k v)))) v with hlow
  set TL : ∀ i, X i → ℝ := fun i u =>
    (F.crossTime l i ⁻¹' Ioc x y).indicator (F.lowerRate φ N l c i) u with hTL
  set TC : ∀ i, X i → ℝ := fun i u => if F.deg i = N then
    (F.crossTime c i ⁻¹' Ioc x y).indicator (F.upperRate φ N l c i) u else 0 with hTC
  set J : ∀ i, X i → ℝ := fun i u => ∑ j, (if F.time i u j ∈ Ioc x y then
    F.size i u j * F.inside l c i u (F.time i u j) * H i u (F.time i u j) else 0) with hJ
  have hline : ∀ i ∈ F.upTo N, ∀ᵐ u,
      F.inside l c i u y * F.density i y u * H i u y -
          F.inside l c i u x * F.density i x u * H i u x =
        -TL i u + TC i u + J i u +
          ∑ k ∈ F.upTo (N - F.deg i), ((∫ v, up i k u v) - ∫ v, low i k u v) := by
    intro i hi
    have hiN := (Finset.mem_filter.1 hi).2
    filter_upwards [h.ae_isGeneric l c x y i] with u hu
    set M := N - F.deg i with hM
    have hMN : M < N := by have := F.deg_pos i; omega
    have := hu.sub_eq hlt hle hlt' hU (κ := {k // k ∈ F.upTo M} ⊕ {k // k ∈ F.upTo M})
      (Y := fun q => X (q.elim Subtype.val Subtype.val)) (μ := fun q => volume)
      (τ := fun q v => match q, v with
        | Sum.inl k, v => F.crossTime c k.1 v
        | Sum.inr k, v => F.crossTime (F.line i u) k.1 v)
      (G := fun q v => match q, v with
        | Sum.inl k, v => F.upperRate (φ ∘ₗ LinearMap.mulLeft ℝ (F.value i)) M (F.line i u) c k.1 v
        | Sum.inr k, v => -F.lowerRate (φ ∘ₗ LinearMap.mulLeft ℝ (F.value i)) M (F.line i u) c k.1 v)
      (fun q => by rcases q with k | k <;> exact h.measurable_crossTime _ _)
      (fun q => by
        rcases q with k | k
        exacts [h.integrable_upperRate _ _ _ _ _, (h.integrable_lowerRate _ _ _ _ _).neg])
      (fun q b => by
        rcases q with k | k
        · filter_upwards [h.ae_crossWeight_eq_zero c k.1 b] with v hv e
          simp [upperRate, hv e]
        · filter_upwards [h.ae_crossWeight_eq_zero (F.line i u) k.1 b] with v hv e
          simp [lowerRate, hv e])
      (H := H i u) (fun z w hxz hzw hwy hz hw => by
        have hsub : ∀ t ∈ Icc z w, lineAt l t ≤ F.param i t u ∧ F.param i t u ≤ lineAt c t :=
          fun t ht => ⟨lineAt_le_of_le hz.1 hw.1 ht, lineAt_le_of_le hz.2 hw.2 ht⟩
        refine (ih M hMN (le_trans hMN.le hN) _ hzw (fun t ht => (hsub t ht).2) fun t ht p hp =>
          hU t ⟨hxz.trans ht.1, ht.2.trans hwy⟩ p ⟨(hsub t ht).1.trans hp.1, hp.2⟩).trans ?_
        rw [Fintype.sum_sum_type, Finset.sum_sub_distrib, ← Finset.sum_attach (F.upTo M),
          ← Finset.sum_attach (F.upTo M), sub_eq_add_neg, ← Finset.sum_neg_distrib]
        refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ => ?_)
        rw [← integral_neg]
        refine integral_congr_ae (ae_of_all _ fun v => ?_)
        dsimp only [Sum.elim_inr]
        by_cases hv : F.crossTime (F.line i u) k.1 v ∈ Ioc z w
        · rw [indicator_of_mem (by exact hv), indicator_of_mem (by exact hv)]
        · rw [indicator_of_notMem (by exact hv), indicator_of_notMem (by exact hv), neg_zero])
    rw [this, Fintype.sum_sum_type]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) rfl) ?_
    · simp only [hTL, indicator, mem_preimage, hH, lowerRate]
      by_cases h1 : F.crossTime l i u ∈ Ioc x y
      · by_cases h2 : lineAt l (F.crossTime l i u) < lineAt c (F.crossTime l i u)
        · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2]
          by_cases h0 : (F.line i u).2 = l.2
          · simp [crossWeight, h0]
          · rw [F.lineAt_crossTime l i u h0]
            ring
        · rw [if_neg fun e => h2 e.2, if_pos h1, if_neg h2, neg_zero]
      · rw [if_neg fun e => h1 e.1, if_neg h1, neg_zero]
    · simp only [hTC, indicator, mem_preimage, hH, upperRate]
      by_cases h1 : F.crossTime c i u ∈ Ioc x y
      · by_cases h2 : lineAt l (F.crossTime c i u) < lineAt c (F.crossTime c i u)
        · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2]
          by_cases h0 : (F.line i u).2 = c.2
          · simp [crossWeight, h0]
          · rw [F.lineAt_crossTime c i u h0]
            by_cases hd : F.deg i = N
            · simp [hd, transport_zero]
            · rw [if_neg hd, transport_eq_zero _ _ (by omega) _ le_rfl, mul_zero]
        · rw [if_neg fun e => h2 e.2, if_pos h1, if_neg h2, ite_self]
      · rw [if_neg fun e => h1 e.1, if_neg h1, ite_self]
    · rw [Finset.sum_sub_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib,
        ← Finset.sum_attach (F.upTo M), ← Finset.sum_attach (F.upTo M) fun k => -∫ v, low i k u v]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => ?_)
        (Finset.sum_congr rfl fun k _ => ?_)
      · refine integral_congr_ae (ae_of_all _ fun v => ?_)
        simp only [hup, indicator, mem_preimage, upperRate, hM]
        split_ifs with h1 h2
        · rfl
        · have h3 : F.inside l c i u (F.crossTime c k.1 v) = 0 := if_neg fun e => h2 e.2
          simp [h3]
        · rfl
      · rw [← integral_neg]
        refine integral_congr_ae (ae_of_all _ fun v => ?_)
        simp only [hlow, indicator, mem_preimage, lowerRate, hM]
        split_ifs with h1 h2
        · simp only [Field.param]
          ring
        · have h3 : F.inside l c i u (F.crossTime (F.line i u) k.1 v) = 0 :=
            if_neg fun e => h2 e.2
          simp [h3]
        · simp
  -- integrability
  have hm : ∀ (k : ι) (p q : ℝ × ℝ), Measurable fun v : X k => lineAt p (F.crossTime q k v) :=
    fun k p q => by
      have := h.measurable_crossTime q k
      unfold lineAt
      fun_prop
  have iTL : ∀ i, Integrable (TL i) := fun i =>
    (h.integrable_lowerRate φ N l c i).indicator (h.measurable_crossTime l i measurableSet_Ioc)
  have iTC : ∀ i, Integrable (TC i) := fun i => by
    by_cases hd : F.deg i = N
    · simp only [hTC, hd, if_true]
      exact (h.integrable_upperRate φ N l c i).indicator
        (h.measurable_crossTime c i measurableSet_Ioc)
    · simp only [hTC, hd, if_false]
      exact integrable_zero _ _ _
  have iJ : ∀ i, Integrable (J i) := fun i => by
    obtain ⟨C, hC⟩ := h.exists_bound (φ ∘ₗ LinearMap.mulLeft ℝ (F.value i)) (N - F.deg i)
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0 0)
    refine h.integrable_single (Finset.measurable_sum _ fun j _ => Measurable.ite
      (h.measurable_time i j measurableSet_Ioc) (((h.measurable_size i j).mul
        (h.measurable_inside_comp l c (h.measurable_time i j) measurable_id)).mul
        (h.measurable_transport_comp _ _ (h.measurable_time i j)
          (h.measurable_param_comp (h.measurable_time i j) measurable_id)
          (by have := h.measurable_time i j; unfold lineAt; fun_prop))) measurable_const)
      ⟨F.jumps i * C, fun B hb hs u => ?_⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans
      (b := ∑ _j : Fin (F.jumps i), B u * C) ?_)
    · split_ifs
      · rw [abs_mul, abs_mul]
        exact mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) (abs_inside_le ..)).trans (hs u j))
          (hC _ _ _) (abs_nonneg _) ((abs_nonneg _).trans (hs u j))
      · simp only [abs_zero]
        exact mul_nonneg ((abs_nonneg _).trans (hs u j)) hC0
    · simp [mul_assoc, mul_comm (B u)]
  have iup : ∀ i k, Integrable (fun q : X i × X k => up i k q.1 q.2)
      ((volume : Measure (X i)).prod (volume : Measure (X k))) := fun i k => by
    obtain ⟨C, hC⟩ := h.exists_bound ((φ ∘ₗ LinearMap.mulLeft ℝ (F.value i)) ∘ₗ
      LinearMap.mulRight ℝ (F.value k)) (N - F.deg i - F.deg k)
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0 0)
    have hT : Measurable fun q : X i × X k => F.crossTime c k q.2 :=
      (h.measurable_crossTime c k).comp measurable_snd
    refine h.integrable_pair (Measurable.ite (hT measurableSet_Ioc)
      (((h.measurable_inside_comp l c hT measurable_fst).mul
        (h.measurable_density_comp hT measurable_fst)).mul
        (((h.measurable_crossWeight c k).comp measurable_snd).mul
          (h.measurable_transport_comp _ _ hT (h.measurable_param_comp hT measurable_fst)
            ((hm k c c).comp measurable_snd)))) measurable_const)
      (fun q => F.crossTime c k q.2) (fun q => F.crossTime c k q.2) hC0 fun q => ?_
    simp only [hup, indicator, mem_preimage]
    split_ifs
    · rw [abs_mul, abs_mul, abs_mul, crossWeight, abs_mul, mul_comm C,
        mul_assoc _ |F.density k _ q.2| C]
      refine mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) (abs_inside_le ..)) ?_
        (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)
      exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) (abs_sign_le _)) (hC _ _ _)
        (abs_nonneg _) (abs_nonneg _)
    · simp only [abs_zero]
      exact mul_nonneg hC0 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have ilow : ∀ i k, Integrable (fun q : X i × X k => low i k q.1 q.2)
      ((volume : Measure (X i)).prod (volume : Measure (X k))) := fun i k => by
    obtain ⟨C, hC⟩ := h.exists_bound ((φ ∘ₗ LinearMap.mulLeft ℝ (F.value i)) ∘ₗ
      LinearMap.mulLeft ℝ (F.value k)) (N - F.deg i - F.deg k)
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0 0)
    have hT := h.measurable_crossTime_comp (i := i) (k := k) (Z := X i × X k) measurable_fst
      measurable_snd
    have hw : Measurable fun q : X i × X k => F.crossWeight (F.line i q.1) k q.2 :=
      (measurable_sign.comp ((measurable_snd.comp ((h.measurable_line i).comp measurable_fst)).sub
          (measurable_snd.comp ((h.measurable_line k).comp measurable_snd)))).mul
        (h.measurable_density_comp hT measurable_snd)
    refine h.integrable_pair (Measurable.ite (hT measurableSet_Ioc)
      (((h.measurable_inside_comp l c hT measurable_fst).mul
        (h.measurable_density_comp hT measurable_fst)).mul
        (hw.mul (h.measurable_transport_comp _ _ hT (h.measurable_param_comp hT measurable_fst)
          (by unfold lineAt; fun_prop)))) measurable_const)
      (fun q => F.crossTime (F.line i q.1) k q.2) (fun q => F.crossTime (F.line i q.1) k q.2)
      hC0 fun q => ?_
    simp only [hlow, indicator, mem_preimage]
    split_ifs
    · rw [abs_mul, abs_mul, abs_mul, crossWeight, abs_mul, mul_comm C,
        mul_assoc _ |F.density k _ q.2| C]
      refine mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) (abs_inside_le ..)) ?_
        (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)
      exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) (abs_sign_le _)) (hC _ _ _)
        (abs_nonneg _) (abs_nonneg _)
    · simp only [abs_zero]
      exact mul_nonneg hC0 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  -- summation over the lines
  have iP : ∀ i t, Integrable fun u => F.inside l c i u t * F.density i t u * H i u t := by
    intro i t
    obtain ⟨C, hC⟩ := h.exists_bound (φ ∘ₗ LinearMap.mulLeft ℝ (F.value i)) (N - F.deg i)
    refine h.integrable_single (((h.measurable_inside_comp l c measurable_const measurable_id).mul
      (h.measurable_density_comp measurable_const measurable_id)).mul
      (h.measurable_transport_comp _ _ measurable_const
        (h.measurable_param_comp measurable_const measurable_id) measurable_const))
      ⟨C, fun B hb _ u => ?_⟩
    rw [abs_mul, abs_mul, mul_comm C]
    exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) (abs_inside_le ..)).trans (hb u t))
      (hC _ _ _) (abs_nonneg _) ((abs_nonneg _).trans (hb u t))
  have iS : ∀ i, Integrable fun u =>
      ∑ k ∈ F.upTo (N - F.deg i), ((∫ v, up i k u v) - ∫ v, low i k u v) := fun i =>
    integrable_finsetSum _ fun k _ => (iup i k).integral_prod_left.sub (ilow i k).integral_prod_left
  rw [h.transport_eq_inside hN0, h.transport_eq_inside hN0, ← Finset.sum_sub_distrib]
  have e1 : ∀ i ∈ F.upTo N, (∫ u, F.inside l c i u y * F.density i y u * H i u y) -
      (∫ u, F.inside l c i u x * F.density i x u * H i u x) =
      (∫ u, TC i u) - (∫ u, TL i u) + ((∫ u, J i u) +
        ((∑ k ∈ F.upTo (N - F.deg i), ∫ u, ∫ v, up i k u v) -
          ∑ k ∈ F.upTo (N - F.deg i), ∫ u, ∫ v, low i k u v)) := by
    intro i hi
    have j1 : Integrable fun u => -TL i u := (iTL i).neg
    have j2 : Integrable fun u => -TL i u + TC i u := j1.add (iTC i)
    have j3 : Integrable fun u => -TL i u + TC i u + J i u := j2.add (iJ i)
    have j4 : ∀ k, Integrable fun u => ∫ v, up i k u v := fun k => (iup i k).integral_prod_left
    have j5 : ∀ k, Integrable fun u => ∫ v, low i k u v := fun k => (ilow i k).integral_prod_left
    have j6 : ∀ k, Integrable fun u => (∫ v, up i k u v) - ∫ v, low i k u v := fun k =>
      (j4 k).sub (j5 k)
    rw [← integral_sub (iP i y) (iP i x), integral_congr_ae (hline i hi),
      integral_add j3 (iS i), integral_add j2 (iJ i), integral_add j1 (iTC i),
      integral_neg, integral_finsetSum _ fun k _ => j6 k,
      Finset.sum_congr rfl fun k _ => integral_sub (j4 k) (j5 k),
      Finset.sum_sub_distrib]
    ring
  refine (Finset.sum_congr rfl e1).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    h.sum_jump_eq_sum_pair hN φ l c x y hU]
  have e2 : (∑ i ∈ F.upTo N, ∫ u, TC i u) +
      ∑ i ∈ F.upTo N, ∑ k ∈ F.upTo (N - F.deg i), ∫ u, ∫ v, up i k u v =
      ∑ k ∈ F.upTo N, ∫ u, (F.crossTime c k ⁻¹' Ioc x y).indicator (F.upperRate φ N l c k) u := by
    rw [Finset.sum_comm' (t' := F.upTo N) (s' := fun k => F.upTo (N - F.deg k)),
      ← Finset.sum_add_distrib]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rcases (Finset.mem_filter.1 hk).2.eq_or_lt with hd | hd
      · rw [show F.upTo (N - F.deg k) = ∅ from Finset.filter_eq_empty_iff.2 fun i _ => by
          have := F.deg_pos i; omega, Finset.sum_empty, add_zero]
        simp [hTC, hd]
      · simp only [hTC, hd.ne, if_false, integral_zero, zero_add]
        exact h.sum_pair_upper φ l c x y hd
    · intro i k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  linear_combination e2

end IsFlat

end Jacobi.Strands.Sweep.Field

end
