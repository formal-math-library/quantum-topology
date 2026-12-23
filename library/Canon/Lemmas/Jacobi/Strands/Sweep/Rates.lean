/-
The rates of the transport between two lines, and the cancellation of the jumps inside.
-/
import Canon.Lemmas.Jacobi.Strands.Sweep.Measurable

/-!
# Rates of the transport

The transport between two lines changes where a random line crosses one of them.  Inside, flatness
cancels the jumps against the crossings of two random lines.

## Main definitions

* `Jacobi.Strands.Sweep.Field.upperRate`, `Jacobi.Strands.Sweep.Field.lowerRate`: the rates at
  the two lines.

## Main results

* `Jacobi.Strands.Sweep.Field.IsFlat.sum_jump_eq_sum_pair`
* `Jacobi.Strands.Sweep.Field.IsFlat.integrable_upperRate`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set

noncomputable section

namespace Jacobi.Strands.Sweep.Field

variable {ι A : Type*} {X : ι → Type*} [∀ i, MeasureSpace (X i)] [Ring A] [Algebra ℝ A]
  [Fintype ι]

/-- The rate from the crossings of the upper line `c`: the value of the crossing is last. -/
def upperRate (F : Field ι X A) (φ : A →ₗ[ℝ] ℝ) (N : ℕ) (l c : ℝ × ℝ) (k : ι) (u : X k) : ℝ :=
  if lineAt l (F.crossTime c k u) < lineAt c (F.crossTime c k u) then
    F.crossWeight c k u * F.transport (φ ∘ₗ LinearMap.mulRight ℝ (F.value k)) (N - F.deg k)
      (F.crossTime c k u) (lineAt l (F.crossTime c k u)) (lineAt c (F.crossTime c k u))
  else 0

/-- The rate from the crossings of the lower line `l`: the value of the crossing is first. -/
def lowerRate (F : Field ι X A) (φ : A →ₗ[ℝ] ℝ) (N : ℕ) (l c : ℝ × ℝ) (k : ι) (u : X k) : ℝ :=
  if lineAt l (F.crossTime l k u) < lineAt c (F.crossTime l k u) then
    F.crossWeight l k u * F.transport (φ ∘ₗ LinearMap.mulLeft ℝ (F.value k)) (N - F.deg k)
      (F.crossTime l k u) (lineAt l (F.crossTime l k u)) (lineAt c (F.crossTime l k u))
  else 0

variable {F : Field ι X A}

/-- The indices of degree at most `N`. -/
abbrev upTo (F : Field ι X A) (N : ℕ) : Finset ι := Finset.univ.filter fun i => F.deg i ≤ N

omit [∀ i, MeasureSpace (X i)] [Ring A] [Algebra ℝ A] in
/-- Indices and lists of degree `N` together, by the degree of the index. -/
theorem sum_upTo_lists (N : ℕ) {M : Type*} [AddCommMonoid M] (a : ι → List ι → M) :
    ∑ i ∈ F.upTo N, ∑ L ∈ F.lists (N - F.deg i), a i L =
      ∑ d ∈ Finset.range (N + 1), ∑ L ∈ F.lists (N - d),
        ∑ i ∈ Finset.univ.filter (fun i => F.deg i = d), a i L := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := F.deg) (t := Finset.range (N + 1)) fun i hi =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hi).2)]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.sum_comm' (t' := F.lists (N - d))
    (s' := fun _ => Finset.univ.filter fun i => F.deg i = d)]
  intro i L
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨-, rfl⟩, hL⟩
    exact ⟨rfl, hL⟩
  · rintro ⟨rfl, hL⟩
    exact ⟨⟨Nat.le_of_lt_succ (Finset.mem_range.1 hd), rfl⟩, hL⟩

omit [∀ i, MeasureSpace (X i)] [Ring A] [Algebra ℝ A] in
/-- Two indices and lists of degree `N` together, by the degree of the two indices. -/
theorem sum_upTo_upTo_lists (N : ℕ) {M : Type*} [AddCommMonoid M] (a : ι → ι → List ι → M) :
    ∑ i ∈ F.upTo N, ∑ k ∈ F.upTo (N - F.deg i), ∑ L ∈ F.lists (N - F.deg i - F.deg k), a i k L =
      ∑ d ∈ Finset.range (N + 1), ∑ L ∈ F.lists (N - d),
        ∑ i, ∑ k ∈ Finset.univ.filter (fun k => F.deg i + F.deg k = d), a i k L := by
  have h1 : ∀ d ∈ Finset.range (N + 1), ∑ L ∈ F.lists (N - d),
        ∑ i, ∑ k ∈ Finset.univ.filter (fun k => F.deg i + F.deg k = d), a i k L =
      ∑ i, ∑ k ∈ Finset.univ.filter (fun k => F.deg i + F.deg k = d),
        ∑ L ∈ F.lists (N - F.deg i - F.deg k), a i k L := fun d _ => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Nat.sub_sub, (Finset.mem_filter.1 hk).2]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi
    rw [show F.upTo (N - F.deg i) = ∅ from Finset.filter_eq_empty_iff.2 fun k _ => by
      have := F.deg_pos k; omega, Finset.sum_empty]
  · by_cases hi : F.deg i ≤ N
    · symm
      rw [← Finset.sum_fiberwise_of_maps_to (s := F.upTo (N - F.deg i))
        (g := fun k => F.deg i + F.deg k) (t := Finset.range (N + 1)) fun k hk => by
          have := (Finset.mem_filter.1 hk).2
          exact Finset.mem_range.2 (by omega)]
      refine Finset.sum_congr rfl fun d hd => Finset.sum_congr ?_ fun _ _ => rfl
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := Finset.mem_range.1 hd
      omega
    · rw [show F.upTo (N - F.deg i) = ∅ from Finset.filter_eq_empty_iff.2 fun k _ => by
        have := F.deg_pos k; omega, Finset.sum_empty]
      refine (Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun k hk => absurd hk ?_).symm
      have := Finset.mem_range.1 hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega

variable {U : Set (ℝ × ℝ)} {D : ℕ} [∀ i, SigmaFinite (volume : Measure (X i))]

namespace IsFlat

variable (h : F.IsFlat U D)
include h

omit [∀ i, SigmaFinite (volume : Measure (X i))] in
theorem integrable_crossWeight_mul (l : ℝ × ℝ) (k : ι) {a : X k → ℝ} (ha : Measurable a) {C : ℝ}
    (hC : ∀ u, |a u| ≤ C) : Integrable fun u => F.crossWeight l k u * a u :=
  (h.integrable_crossWeight l k).mul_bdd ha.aestronglyMeasurable (ae_of_all _ hC)

theorem integrable_upperRate (φ : A →ₗ[ℝ] ℝ) (N : ℕ) (l c : ℝ × ℝ) (k : ι) :
    Integrable (F.upperRate φ N l c k) := by
  obtain ⟨C, hC⟩ := h.exists_bound (φ ∘ₗ LinearMap.mulRight ℝ (F.value k)) (N - F.deg k)
  have hτ := h.measurable_crossTime c k
  have hm : ∀ p : ℝ × ℝ, Measurable fun u => lineAt p (F.crossTime c k u) := fun p => by
    unfold lineAt
    fun_prop
  refine ((h.integrable_crossWeight_mul c k (h.measurable_transport_comp _ _ hτ (hm l) (hm c))
    fun u => hC _ _ _).indicator (measurableSet_lt (hm l) (hm c))).congr (ae_of_all _ fun u => ?_)
  simp only [indicator, upperRate, mem_ofPred_eq]

theorem integrable_lowerRate (φ : A →ₗ[ℝ] ℝ) (N : ℕ) (l c : ℝ × ℝ) (k : ι) :
    Integrable (F.lowerRate φ N l c k) := by
  obtain ⟨C, hC⟩ := h.exists_bound (φ ∘ₗ LinearMap.mulLeft ℝ (F.value k)) (N - F.deg k)
  have hτ := h.measurable_crossTime l k
  have hm : ∀ p : ℝ × ℝ, Measurable fun u => lineAt p (F.crossTime l k u) := fun p => by
    unfold lineAt
    fun_prop
  refine ((h.integrable_crossWeight_mul l k (h.measurable_transport_comp _ _ hτ (hm l) (hm c))
    fun u => hC _ _ _).indicator (measurableSet_lt (hm l) (hm c))).congr (ae_of_all _ fun u => ?_)
  simp only [indicator, lowerRate, mem_ofPred_eq]

/-- **The jumps inside cancel the crossings of two random lines.** -/
theorem sum_jump_eq_sum_pair {N : ℕ} (hN : N ≤ D) (φ : A →ₗ[ℝ] ℝ) (l c : ℝ × ℝ) (x y : ℝ)
    (hU : ∀ t ∈ Icc x y, ∀ p ∈ Icc (lineAt l t) (lineAt c t), (p, t) ∈ U) :
    ∑ i ∈ F.upTo N, ∫ u, ∑ j, (if F.time i u j ∈ Ioc x y then
        F.size i u j * F.inside l c i u (F.time i u j) *
          F.transport (φ ∘ₗ LinearMap.mulLeft ℝ (F.value i)) (N - F.deg i) (F.time i u j)
            (F.param i (F.time i u j) u) (lineAt c (F.time i u j)) else 0) =
      ∑ i ∈ F.upTo N, ∑ k ∈ F.upTo (N - F.deg i), ∫ u, ∫ v,
        (F.crossTime (F.line i u) k ⁻¹' Ioc x y).indicator (fun v =>
          F.inside l c i u (F.crossTime (F.line i u) k v) *
            F.density i (F.crossTime (F.line i u) k v) u *
            (F.crossWeight (F.line i u) k v *
              F.transport ((φ ∘ₗ LinearMap.mulLeft ℝ (F.value i)) ∘ₗ
                  LinearMap.mulLeft ℝ (F.value k)) (N - F.deg i - F.deg k)
                (F.crossTime (F.line i u) k v) (F.param i (F.crossTime (F.line i u) k v) u)
                (lineAt c (F.crossTime (F.line i u) k v)))) v := by
  set ψ : List ι → ℝ × ℝ → ℝ := fun L q =>
    if q.2 ∈ Ioc x y ∧ q.1 ∈ Ioo (lineAt l q.2) (lineAt c q.2) then
      iterated (fun i => F.density i q.2) (fun i => F.param i q.2) L q.1 (lineAt c q.2) else 0
    with hψ
  have hψm : ∀ L, Measurable (ψ L) := fun L => by
    have hc : Measurable fun q : ℝ × ℝ => lineAt c q.2 := by unfold lineAt; fun_prop
    refine Measurable.ite ((measurable_snd measurableSet_Ioc).inter ?_) ((h.measurable_iterated L).comp
      (measurable_snd.prodMk (measurable_fst.prodMk hc))) measurable_const
    exact (measurableSet_lt (by unfold lineAt; fun_prop) measurable_fst).inter
        (measurableSet_lt measurable_fst hc)
  have hψU : ∀ L, ∀ q ∉ U, ψ L q = 0 := fun L q hq => if_neg fun hq' =>
    hq (hU q.2 (Ioc_subset_Icc_self hq'.1) q.1 (Ioo_subset_Icc_self hq'.2))
  choose B hB hle using h.bound
  have hψb : ∀ L, ∃ C, 0 ≤ C ∧ ∀ q, |ψ L q| ≤ C := fun L => by
    refine ⟨(L.map fun i => ∫ u, B i u).prod, List.prod_nonneg fun a ha => ?_, fun q => ?_⟩
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
      exact integral_nonneg fun u => (abs_nonneg _).trans ((hle i u).1 0)
    · simp only [hψ]
      split_ifs
      · refine (abs_iterated_le (h.isDensityFamily q.2) L _ _).trans
          (List.prod_map_le_prod_map₀ _ _ (fun i _ => integral_nonneg fun u => abs_nonneg _)
            fun i _ => integral_mono ((h.isDensityFamily q.2).integrable i).abs (hB i)
              fun u => (hle i u).1 q.2)
      · simp only [abs_zero]
        refine List.prod_nonneg fun a ha => ?_
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
        exact integral_nonneg fun u => (abs_nonneg _).trans ((hle i u).1 0)
  -- the two sides by the lists
  have hleft : ∀ i ∈ F.upTo N, (∫ u, ∑ j, (if F.time i u j ∈ Ioc x y then
        F.size i u j * F.inside l c i u (F.time i u j) *
          F.transport (φ ∘ₗ LinearMap.mulLeft ℝ (F.value i)) (N - F.deg i) (F.time i u j)
            (F.param i (F.time i u j) u) (lineAt c (F.time i u j)) else 0)) =
      ∑ L ∈ F.lists (N - F.deg i), φ (F.value i * (L.map F.value).prod) *
        ∫ u, ∑ j, F.size i u j * ψ L (F.point i (F.time i u j) u) := by
    intro i _
    have hi : ∀ L, Integrable fun u => ∑ j, F.size i u j * ψ L (F.point i (F.time i u j) u) := by
      intro L
      obtain ⟨C, hC, hCb⟩ := hψb L
      refine h.integrable_single (Finset.measurable_sum _ fun j _ => (h.measurable_size i j).mul
        ((hψm L).comp ((h.measurable_param_comp (h.measurable_time i j) measurable_id).prodMk
          (h.measurable_time i j)))) ⟨F.jumps i * C, fun B hb hs u => ?_⟩
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => ?_).trans
        (b := ∑ _j : Fin (F.jumps i), C * B u) ?_)
      · rw [abs_mul, mul_comm C]
        exact mul_le_mul (hs u j) (hCb _) (abs_nonneg _) ((abs_nonneg _).trans (hs u j))
      · simp [mul_assoc]
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun L _ => (hi L).const_mul _]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Field.transport, LinearMap.comp_apply, LinearMap.mulLeft_apply, inside, hψ,
      Field.point, Finset.mul_sum]
    by_cases h1 : F.time i u j ∈ Ioc x y
    · rw [if_pos h1]
      refine Finset.sum_congr rfl fun L _ => ?_
      by_cases h2 : F.param i (F.time i u j) u ∈
          Ioo (lineAt l (F.time i u j)) (lineAt c (F.time i u j))
      · rw [if_pos h2, if_pos ⟨h1, h2⟩]
        ring
      · rw [if_neg h2, if_neg fun e => h2 e.2]
        ring
    · rw [if_neg h1]
      exact (Finset.sum_eq_zero fun L _ => by rw [if_neg fun e => h1 e.1]; ring).symm
  have hright : ∀ i ∈ F.upTo N, ∀ k ∈ F.upTo (N - F.deg i), (∫ u, ∫ v,
        (F.crossTime (F.line i u) k ⁻¹' Ioc x y).indicator (fun v =>
          F.inside l c i u (F.crossTime (F.line i u) k v) *
            F.density i (F.crossTime (F.line i u) k v) u *
            (F.crossWeight (F.line i u) k v *
              F.transport ((φ ∘ₗ LinearMap.mulLeft ℝ (F.value i)) ∘ₗ
                  LinearMap.mulLeft ℝ (F.value k)) (N - F.deg i - F.deg k)
                (F.crossTime (F.line i u) k v) (F.param i (F.crossTime (F.line i u) k v) u)
                (lineAt c (F.crossTime (F.line i u) k v)))) v) =
      ∑ L ∈ F.lists (N - F.deg i - F.deg k),
        φ (F.value i * F.value k * (L.map F.value).prod) *
          ∫ u, ∫ v, Real.sign ((F.line i u).2 - (F.line k v).2) *
            (F.density i (F.crossTime (F.line i u) k v) u *
              F.density k (F.crossTime (F.line i u) k v) v) *
            ψ L (F.point i (F.crossTime (F.line i u) k v) u) := by
    intro i _ k _
    have hi : ∀ L, Integrable (fun q : X i × X k =>
        Real.sign ((F.line i q.1).2 - (F.line k q.2).2) *
            (F.density i (F.crossTime (F.line i q.1) k q.2) q.1 *
              F.density k (F.crossTime (F.line i q.1) k q.2) q.2) *
            ψ L (F.point i (F.crossTime (F.line i q.1) k q.2) q.1))
        ((volume : Measure (X i)).prod (volume : Measure (X k))) := by
      intro L
      obtain ⟨C, hC, hCb⟩ := hψb L
      have hT := h.measurable_crossTime_comp (i := i) (k := k) (Z := X i × X k) measurable_fst
        measurable_snd
      refine h.integrable_pair (((measurable_sign.comp
        ((measurable_snd.comp ((h.measurable_line i).comp measurable_fst)).sub
          (measurable_snd.comp ((h.measurable_line k).comp measurable_snd)))).mul
        ((h.measurable_density_comp hT measurable_fst).mul
          (h.measurable_density_comp hT measurable_snd))).mul
        ((hψm L).comp ((h.measurable_param_comp hT measurable_fst).prodMk hT)))
        (fun q => F.crossTime (F.line i q.1) k q.2) (fun q => F.crossTime (F.line i q.1) k q.2)
        hC fun q => ?_
      rw [abs_mul, abs_mul, abs_mul, mul_comm C]
      exact mul_le_mul (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (abs_sign_le _)) (hCb _) (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun L _ => ((hi L).const_mul _).integral_prod_left]
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.2 fun L : F.lists (N - F.deg i - F.deg k) =>
      (hi L.1).prod_right_ae] with u hu
    rw [← integral_finsetSum _ fun L hL => (hu ⟨L, hL⟩).const_mul _]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [indicator, mem_preimage, Field.transport, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, inside, hψ, Field.point, crossWeight, Finset.mul_sum, mul_assoc]
    by_cases h1 : F.crossTime (F.line i u) k v ∈ Ioc x y
    · rw [if_pos h1]
      refine Finset.sum_congr rfl fun L _ => ?_
      by_cases h2 : F.param i (F.crossTime (F.line i u) k v) u ∈
          Ioo (lineAt l (F.crossTime (F.line i u) k v)) (lineAt c (F.crossTime (F.line i u) k v))
      · rw [if_pos h2, if_pos ⟨h1, h2⟩]
        ring
      · rw [if_neg h2, if_neg fun e => h2 e.2]
        ring
    · rw [if_neg h1]
      exact (Finset.sum_eq_zero fun L _ => by rw [if_neg fun e => h1 e.1]; ring).symm
  rw [Finset.sum_congr rfl hleft, Finset.sum_congr rfl fun i hi =>
      Finset.sum_congr rfl (hright i hi),
    sum_upTo_lists N fun i L => φ (F.value i * (L.map F.value).prod) *
      ∫ u, ∑ j, F.size i u j * ψ L (F.point i (F.time i u j) u),
    sum_upTo_upTo_lists N fun i k L => φ (F.value i * F.value k * (L.map F.value).prod) *
      ∫ u, ∫ v, Real.sign ((F.line i u).2 - (F.line k v).2) *
        (F.density i (F.crossTime (F.line i u) k v) u *
          F.density k (F.crossTime (F.line i u) k v) v) *
        ψ L (F.point i (F.crossTime (F.line i u) k v) u)]
  refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun L _ => ?_
  obtain ⟨C, -, hCb⟩ := hψb L
  exact h.curvature d (by have := Finset.mem_range.1 hd; omega)
    (φ ∘ₗ LinearMap.mulRight ℝ (L.map F.value).prod) (ψ L) (hψm L) (hψU L) ⟨C, hCb⟩

end IsFlat

end Jacobi.Strands.Sweep.Field

end
