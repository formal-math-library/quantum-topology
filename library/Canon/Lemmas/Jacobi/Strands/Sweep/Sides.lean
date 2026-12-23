/-
The exact invariance: the products along the two sides of a sweep are equal.
-/
import Canon.Lemmas.Jacobi.Strands.Sweep.Variation

/-!
# The two sides of a sweep

The crossings of a line, with the levels as parameters, form a family of densities.  For flat
random lines the iterated integrals along `l` from the level `x` to `y` times the transport at `y`
are the transport at `x` times the iterated integrals along `c`.

## Main definitions

* `Jacobi.Strands.Sweep.Field.belowLists`: the lists of degree at most `N`.
* `Jacobi.Strands.Sweep.Field.alongLine`: the iterated integrals along a line.

## Main results

* `Jacobi.Strands.Sweep.Field.IsFlat.sweep`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set

noncomputable section

namespace Jacobi.Strands.Sweep

/-- A rate integrated up to the parameter of the first entry is the rate times the integral from
its own parameter. -/
theorem integral_iterated_swap {ι : Type*} {X : ι → Type*} [∀ i, MeasureSpace (X i)]
    [∀ i, SigmaFinite (volume : Measure (X i))] {g π : ∀ i, X i → ℝ} (h : IsDensityFamily g π)
    (i : ι) (L : List ι) {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [SigmaFinite μ]
    {σ G : Y → ℝ} (hσ : Measurable σ) (hG : Integrable G μ) (t y : ℝ) :
    ∫ u, {u | π i u ∈ Ioo t y}.indicator (fun u => g i u * iterated g π L (π i u) y *
        ∫ v, (σ ⁻¹' Ioc t (π i u)).indicator G v ∂μ) u =
      ∫ v, (σ ⁻¹' Ioc t y).indicator (fun v => G v * iterated g π (i :: L) (σ v) y) v ∂μ := by
  set K : X i → Y → ℝ := fun u v =>
    {u | π i u ∈ Ioo t y}.indicator (fun u => g i u * iterated g π L (π i u) y) u *
      {q : X i × Y | σ q.2 ∈ Ioc t (π i q.1)}.indicator (fun q => G q.2) (u, v) with hK
  have hT : MeasurableSet {u | π i u ∈ Ioo t y} := h.measurable i measurableSet_Ioo
  have hS : MeasurableSet {q : X i × Y | σ q.2 ∈ Ioc t (π i q.1)} :=
    (measurableSet_lt measurable_const (hσ.comp measurable_snd)).inter
      (measurableSet_le (hσ.comp measurable_snd) ((h.measurable i).comp measurable_fst))
  have hKi : Integrable (Function.uncurry K) ((volume : Measure (X i)).prod μ) := by
    have h1 := ((integrable_step h i L y).indicator hT).mul_prod hG
    refine (h1.indicator hS).congr (ae_of_all _ fun q => ?_)
    simp only [Function.uncurry, hK, indicator, mem_ofPred_eq, mul_ite, mul_zero]
  have e1 : ∀ u, {u | π i u ∈ Ioo t y}.indicator (fun u => g i u * iterated g π L (π i u) y *
      ∫ v, (σ ⁻¹' Ioc t (π i u)).indicator G v ∂μ) u = ∫ v, K u v ∂μ := fun u => by
    simp only [hK]
    rw [integral_const_mul, indicator_mul_left]
    rfl
  simp only [e1]
  rw [integral_integral_swap hKi]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  by_cases hv : σ v ∈ Ioc t y
  · rw [indicator_of_mem (show v ∈ σ ⁻¹' Ioc t y from hv), iterated_cons_eq_indicator h,
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h.level i (σ v)] with u hu
    simp only [hK, indicator, mem_ofPred_eq, mem_Ioo, mem_Ioc]
    by_cases he : π i u = σ v
    · simp [hu he]
    split_ifs <;> grind
  · rw [indicator_of_notMem (show v ∉ σ ⁻¹' Ioc t y from hv)]
    refine integral_eq_zero_of_ae (ae_of_all _ fun u => ?_)
    simp only [hK, indicator, mem_ofPred_eq, mem_Ioo, mem_Ioc, Pi.zero_apply]
    rw [mem_Ioc] at hv
    split_ifs <;> grind

namespace Field

variable {ι A : Type*} {X : ι → Type*} {F : Field ι X A}

/-- The degree of a list. -/
abbrev listDeg (F : Field ι X A) (P : List ι) : ℕ := (P.map F.deg).sum

section Lists

variable [Finite ι]

/-- The lists of degree at most `N`. -/
def belowLists (F : Field ι X A) (N : ℕ) : Finset (List ι) := by
  classical
  exact (Finset.range (N + 1)).biUnion F.lists

theorem mem_belowLists {N : ℕ} {P : List ι} : P ∈ F.belowLists N ↔ F.listDeg P ≤ N := by
  classical
  simp [belowLists, mem_lists]

/-- A sum over the lists of degree at most `N`, by the first entry. -/
theorem sum_belowLists [Fintype ι] (N : ℕ) {M : Type*} [AddCommMonoid M] (f : List ι → M) :
    ∑ P ∈ F.belowLists N, f P =
      f [] + ∑ i ∈ F.upTo N, ∑ L ∈ F.belowLists (N - F.deg i), f (i :: L) := by
  classical
  rw [← Finset.add_sum_erase _ _ (show [] ∈ F.belowLists N by simp [mem_belowLists, listDeg])]
  refine congrArg (f [] + ·) ?_
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun x _ => x.1 :: x.2) ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨i, L⟩ h
    simp only [Finset.mem_sigma, Finset.mem_filter, mem_belowLists, Finset.mem_univ, true_and,
      Finset.mem_erase, listDeg, List.map_cons, List.sum_cons, ne_eq, reduceCtorEq,
      not_false_eq_true] at h ⊢
    omega
  · rintro ⟨i, L⟩ _ ⟨j, M⟩ _ h
    simp only [List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · intro P hP
    simp only [Finset.mem_erase, mem_belowLists] at hP
    cases P with
    | nil => exact absurd rfl hP.1
    | cons i L =>
      simp only [listDeg, List.map_cons, List.sum_cons] at hP
      exact ⟨⟨i, L⟩, by simp [mem_belowLists, listDeg]; omega, rfl⟩

end Lists

variable [∀ i, MeasureSpace (X i)]

/-- The iterated integrals of the crossings of a line, the least level first. -/
def alongLine (F : Field ι X A) (p : ℝ × ℝ) (P : List ι) (t y : ℝ) : ℝ :=
  iterated (F.crossWeight p) (F.crossTime p) P t y

theorem alongLine_nil (p : ℝ × ℝ) (t y : ℝ) : F.alongLine p [] t y = 1 := rfl

variable [Ring A] [Algebra ℝ A] [Fintype ι] {U : Set (ℝ × ℝ)} {D : ℕ}

/-- A crossing of `p` times the transport at its level. -/
def lineRate (F : Field ι X A) (ψ : A →ₗ[ℝ] ℝ) (M : ℕ) (l c p : ℝ × ℝ) (k : ι) (u : X k) : ℝ :=
  F.crossWeight p k u * F.transport ψ M (F.crossTime p k u) (lineAt l (F.crossTime p k u))
    (lineAt c (F.crossTime p k u))

namespace IsFlat

variable (h : F.IsFlat U D)
include h

theorem isDensityFamily_cross (p : ℝ × ℝ) :
    IsDensityFamily (F.crossWeight p) (F.crossTime p) where
  integrable := h.integrable_crossWeight p
  measurable := h.measurable_crossTime p
  level k b := h.ae_crossWeight_eq_zero p k b

variable [∀ i, SigmaFinite (volume : Measure (X i))]

theorem integrable_lineRate (ψ : A →ₗ[ℝ] ℝ) (M : ℕ) (l c p : ℝ × ℝ) (k : ι) :
    Integrable (F.lineRate ψ M l c p k) := by
  obtain ⟨C, hC⟩ := h.exists_bound ψ M
  have hτ := h.measurable_crossTime p k
  exact h.integrable_crossWeight_mul p k (h.measurable_transport_comp _ _ hτ
    (by unfold lineAt; fun_prop) (by unfold lineAt; fun_prop)) fun u => hC _ _ _

/-- The rates without the condition on the order of the lines. -/
theorem transport_sub_lineRate {N : ℕ} (hN : N ≤ D) (φ : A →ₗ[ℝ] ℝ) {l c : ℝ × ℝ} {x y : ℝ}
    (hxy : x ≤ y) (hle : ∀ t ∈ Icc x y, lineAt l t ≤ lineAt c t)
    (hU : ∀ t ∈ Icc x y, ∀ p ∈ Icc (lineAt l t) (lineAt c t), (p, t) ∈ U) :
    F.transport φ N y (lineAt l y) (lineAt c y) - F.transport φ N x (lineAt l x) (lineAt c x) =
      ∑ k ∈ F.upTo N, ((∫ u, (F.crossTime c k ⁻¹' Ioc x y).indicator
          (F.lineRate (φ ∘ₗ LinearMap.mulRight ℝ (F.value k)) (N - F.deg k) l c c k) u) -
        ∫ u, (F.crossTime l k ⁻¹' Ioc x y).indicator
          (F.lineRate (φ ∘ₗ LinearMap.mulLeft ℝ (F.value k)) (N - F.deg k) l c l k) u) := by
  rw [h.transport_sub hN φ hxy hle hU]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases heq : l = c
  · subst heq
    have e : ∀ u, F.upperRate φ N l l k u = 0 ∧ F.lowerRate φ N l l k u = 0 := fun u =>
      ⟨if_neg (lt_irrefl _), if_neg (lt_irrefl _)⟩
    simp only [indicator, (e _).1, (e _).2, ite_self, integral_zero, sub_self]
    refine (sub_eq_zero.2 (integral_congr_ae (ae_of_all _ fun u => ?_))).symm
    simp only [lineRate]
    split_ifs
    · rcases eq_or_ne (N - F.deg k) 0 with h0 | h0
      · simp [h0, transport_zero]
      · simp [transport_eq_zero _ _ h0 _ le_rfl]
    · rfl
  have key : ∀ p, p = l ∨ p = c → ∀ᵐ u, F.crossTime p k u ∈ Ioc x y → F.crossWeight p k u = 0 ∨
      lineAt l (F.crossTime p k u) < lineAt c (F.crossTime p k u) := by
    intro p _
    filter_upwards [h.ae_crossWeight_eq_zero p k ((c.1 - l.1) / (l.2 - c.2))] with u hu hI
    rcases (hle _ (Ioc_subset_Icc_self hI)).lt_or_eq with h' | h'
    · exact Or.inr h'
    refine Or.inl (hu ?_)
    have hs : l.2 - c.2 ≠ 0 := fun e => heq (Prod.ext
      (by simp only [lineAt, sub_eq_zero.1 e] at h'; linarith) (sub_eq_zero.1 e))
    simp only [lineAt] at h'
    rw [eq_div_iff hs]
    linear_combination h'
  refine congrArg₂ (· - ·) (integral_congr_ae ?_) (integral_congr_ae ?_)
  · filter_upwards [key c (Or.inr rfl)] with u hu
    simp only [indicator, mem_preimage, upperRate, lineRate]
    split_ifs with h1 h2
    · rfl
    · rcases hu h1 with h0 | h0
      · simp [h0]
      · exact absurd h0 h2
    · rfl
  · filter_upwards [key l (Or.inl rfl)] with u hu
    simp only [indicator, mem_preimage, lowerRate, lineRate]
    split_ifs with h1 h2
    · rfl
    · rcases hu h1 with h0 | h0
      · simp [h0]
      · exact absurd h0 h2
    · rfl

omit [∀ i, SigmaFinite (volume : Measure (X i))] in
theorem alongLine_cons (p : ℝ × ℝ) (i : ι) (L : List ι) (t y : ℝ) :
    F.alongLine p (i :: L) t y = ∫ u, {u | F.crossTime p i u ∈ Ioo t y}.indicator
      (fun u => F.crossWeight p i u * F.alongLine p L (F.crossTime p i u) y) u :=
  iterated_cons_eq_indicator (h.isDensityFamily_cross p) i L t y

/-- **Exact invariance under a sweep.** -/
theorem sweep {N : ℕ} (hN : N ≤ D) (φ : A →ₗ[ℝ] ℝ) {l c : ℝ × ℝ} {x y : ℝ} (hxy : x ≤ y)
    (hle : ∀ t ∈ Icc x y, lineAt l t ≤ lineAt c t)
    (hU : ∀ t ∈ Icc x y, ∀ p ∈ Icc (lineAt l t) (lineAt c t), (p, t) ∈ U) :
    ∑ P ∈ F.belowLists N, F.alongLine l P x y *
        F.transport (φ ∘ₗ LinearMap.mulLeft ℝ (P.map F.value).prod) (N - F.listDeg P) y
          (lineAt l y) (lineAt c y) =
      ∑ P ∈ F.belowLists N, F.transport (φ ∘ₗ LinearMap.mulRight ℝ (P.map F.value).prod)
          (N - F.listDeg P) x (lineAt l x) (lineAt c x) * F.alongLine c P x y := by
  induction N using Nat.strong_induction_on generalizing φ x with
  | _ N ih => ?_
  set K : (A →ₗ[ℝ] ℝ) → ℕ → ℝ → ℝ :=
    fun ψ M t => F.transport ψ M t (lineAt l t) (lineAt c t) with hK
  set R : List ι → A →ₗ[ℝ] ℝ :=
    fun P => φ ∘ₗ LinearMap.mulRight ℝ (P.map F.value).prod with hR
  set lowSum : ∀ k, List ι → ℝ := fun k P => ∫ v, (F.crossTime l k ⁻¹' Ioc x y).indicator
    (fun v => F.lineRate (R P ∘ₗ LinearMap.mulLeft ℝ (F.value k)) (N - F.listDeg P - F.deg k) l c l k v *
      F.alongLine c P (F.crossTime l k v) y) v with hlow
  set upSum : ∀ k, List ι → ℝ := fun k P => ∫ v, (F.crossTime c k ⁻¹' Ioc x y).indicator
    (fun v => F.lineRate (R P ∘ₗ LinearMap.mulRight ℝ (F.value k)) (N - F.listDeg P - F.deg k) l c c k v *
      F.alongLine c P (F.crossTime c k v) y) v with hup
  have hfam := h.isDensityFamily_cross c
  have hterm : ∀ i ∈ F.upTo N, ∀ L ∈ F.belowLists (N - F.deg i),
      K (R (i :: L)) (N - F.listDeg (i :: L)) x * F.alongLine c (i :: L) x y =
        upSum i L + ∑ k ∈ F.upTo (N - F.listDeg (i :: L)), (lowSum k (i :: L) - upSum k (i :: L)) := by
    intro i hi L hL
    have hiN := (Finset.mem_filter.1 hi).2
    have hLd := mem_belowLists.1 hL
    have hd : F.listDeg (i :: L) = F.deg i + F.listDeg L := by simp [listDeg]
    set M := N - F.listDeg (i :: L) with hM
    have hcomp : R L ∘ₗ LinearMap.mulRight ℝ (F.value i) = R (i :: L) :=
      LinearMap.ext fun z => by simp [hR, mul_assoc]
    rw [h.alongLine_cons, ← integral_const_mul]
    have hsub : ∀ u, {u | F.crossTime c i u ∈ Ioo x y}.indicator
        (fun u => F.crossWeight c i u * F.alongLine c L (F.crossTime c i u) y) u * K (R (i :: L)) M x =
      ({u | F.crossTime c i u ∈ Ioo x y}.indicator (fun u => F.lineRate (R (i :: L)) M l c c i u *
          F.alongLine c L (F.crossTime c i u) y) u -
        ∑ k ∈ F.upTo M, ({u | F.crossTime c i u ∈ Ioo x y}.indicator (fun u =>
            F.crossWeight c i u * F.alongLine c L (F.crossTime c i u) y *
              ∫ v, (F.crossTime c k ⁻¹' Ioc x (F.crossTime c i u)).indicator
                (F.lineRate (R (i :: L) ∘ₗ LinearMap.mulRight ℝ (F.value k)) (M - F.deg k) l c c k) v) u -
          {u | F.crossTime c i u ∈ Ioo x y}.indicator (fun u =>
            F.crossWeight c i u * F.alongLine c L (F.crossTime c i u) y *
              ∫ v, (F.crossTime l k ⁻¹' Ioc x (F.crossTime c i u)).indicator
                (F.lineRate (R (i :: L) ∘ₗ LinearMap.mulLeft ℝ (F.value k)) (M - F.deg k) l c l k) v) u)) := by
      intro u
      by_cases hu : F.crossTime c i u ∈ Ioo x y
      · simp only [indicator_of_mem (show u ∈ {u | F.crossTime c i u ∈ Ioo x y} from hu), ← mul_sub,
          ← Finset.mul_sum]
        have hsub' := h.transport_sub_lineRate (N := M) (by omega) (R (i :: L)) hu.1.le
          (fun t ht => hle t ⟨ht.1, ht.2.trans hu.2.le⟩)
          (fun t ht => hU t ⟨ht.1, ht.2.trans hu.2.le⟩)
        rw [← hsub']
        simp only [lineRate, hK]
        ring
      · simp only [indicator_of_notMem (show u ∉ {u | F.crossTime c i u ∈ Ioo x y} from hu), zero_mul,
          sub_zero, Finset.sum_const_zero]
    have hup_i : upSum i L = ∫ u, {u | F.crossTime c i u ∈ Ioo x y}.indicator
        (fun u => F.lineRate (R (i :: L)) M l c c i u * F.alongLine c L (F.crossTime c i u) y) u := by
      have eM : N - F.listDeg L - F.deg i = M := by omega
      simp only [hup, hcomp, eM]
      refine integral_congr_ae ?_
      filter_upwards [h.ae_crossWeight_eq_zero c i y] with u hu
      by_cases hy : F.crossTime c i u = y
      · simp [indicator, lineRate, hu hy]
      · simp only [indicator, mem_preimage, mem_ofPred_eq, mem_Ioo, mem_Ioc]
        refine if_congr ⟨fun e => ⟨e.1, lt_of_le_of_ne e.2 hy⟩, fun e => ⟨e.1, e.2.le⟩⟩ rfl rfl
    have hint : ∀ (p : ℝ × ℝ) (ψ : A →ₗ[ℝ] ℝ) (m : ℕ) (k : ι), Integrable fun u =>
        {u | F.crossTime c i u ∈ Ioo x y}.indicator (fun u =>
          F.crossWeight c i u * F.alongLine c L (F.crossTime c i u) y *
            ∫ v, (F.crossTime p k ⁻¹' Ioc x (F.crossTime c i u)).indicator
              (F.lineRate ψ m l c p k) v) u := by
      intro p ψ m k
      have hS : MeasurableSet {q : X i × X k | F.crossTime p k q.2 ∈ Ioc x (F.crossTime c i q.1)} :=
        (measurableSet_lt measurable_const ((h.measurable_crossTime p k).comp measurable_snd)).inter
          (measurableSet_le ((h.measurable_crossTime p k).comp measurable_snd)
            ((h.measurable_crossTime c i).comp measurable_fst))
      refine ((((integrable_step hfam i L y).indicator
        (h.measurable_crossTime c i (measurableSet_Ioo (a := x) (b := y)))).mul_prod
          (h.integrable_lineRate ψ m l c p k)).indicator hS).integral_prod_left.congr
        (ae_of_all _ fun u => ?_)
      by_cases hu : F.crossTime c i u ∈ Ioo x y
      · simp only [indicator, mem_preimage, mem_ofPred_eq, hu, if_true, ← integral_const_mul, mul_ite,
          mul_zero, alongLine]
      · simp only [indicator_of_notMem (show u ∉ {u | F.crossTime c i u ∈ Ioo x y} from hu)]
        refine integral_eq_zero_of_ae (ae_of_all _ fun v => ?_)
        simp only [indicator, mem_preimage, mem_ofPred_eq, hu, if_false, zero_mul, ite_self,
          Pi.zero_apply]
    rw [show (∫ u, K (R (i :: L)) M x * {u | F.crossTime c i u ∈ Ioo x y}.indicator
        (fun u => F.crossWeight c i u * F.alongLine c L (F.crossTime c i u) y) u) = _ from
      integral_congr_ae (ae_of_all _ fun u => (mul_comm _ _).trans (hsub u))]
    have i1 : Integrable fun u => {u | F.crossTime c i u ∈ Ioo x y}.indicator
        (fun u => F.lineRate (R (i :: L)) M l c c i u * F.alongLine c L (F.crossTime c i u) y) u :=
      ((h.integrable_lineRate _ M l c c i).mul_bdd
        (((continuous_iterated hfam L).comp (continuous_id.prodMk continuous_const)).measurable.comp
          (h.measurable_crossTime c i)).aestronglyMeasurable
        (ae_of_all _ fun u => abs_iterated_le hfam L _ _)).indicator
        (h.measurable_crossTime c i measurableSet_Ioo)
    have i2 : ∀ k, Integrable fun u => {u | F.crossTime c i u ∈ Ioo x y}.indicator (fun u =>
          F.crossWeight c i u * F.alongLine c L (F.crossTime c i u) y *
            ∫ v, (F.crossTime c k ⁻¹' Ioc x (F.crossTime c i u)).indicator
              (F.lineRate (R (i :: L) ∘ₗ LinearMap.mulRight ℝ (F.value k)) (M - F.deg k) l c c k) v) u -
        {u | F.crossTime c i u ∈ Ioo x y}.indicator (fun u =>
          F.crossWeight c i u * F.alongLine c L (F.crossTime c i u) y *
            ∫ v, (F.crossTime l k ⁻¹' Ioc x (F.crossTime c i u)).indicator
              (F.lineRate (R (i :: L) ∘ₗ LinearMap.mulLeft ℝ (F.value k)) (M - F.deg k) l c l k) v) u :=
      fun k => (hint c _ _ k).sub (hint l _ _ k)
    rw [integral_sub i1 (integrable_finsetSum _ fun k _ => i2 k),
      integral_finsetSum _ fun k _ => i2 k, ← hup_i, sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    refine congrArg (upSum i L + ·) (Finset.sum_congr rfl fun k _ => ?_)
    rw [integral_sub (hint c _ _ k) (hint l _ _ k), neg_sub]
    simp only [hlow, hup, ← hM]
    refine congrArg₂ (· - ·) ?_ ?_
    · exact integral_iterated_swap hfam i L (h.measurable_crossTime l k)
        (h.integrable_lineRate _ _ l c l k) x y
    · exact integral_iterated_swap hfam i L (h.measurable_crossTime c k)
        (h.integrable_lineRate _ _ l c c k) x y
  have hnil : K (R []) N x * F.alongLine c [] x y = K φ N y +
      ∑ k ∈ F.upTo N, (lowSum k [] - upSum k []) := by
    have e : R [] = φ := LinearMap.ext fun z => by simp [hR]
    have := h.transport_sub_lineRate hN φ hxy hle hU
    simp only [Finset.sum_sub_distrib] at this ⊢
    simp only [hlow, hup, e, alongLine_nil, mul_one, listDeg, List.map_nil, List.sum_nil,
      Nat.sub_zero, hK]
    linarith
  -- the right side
  have hright : ∑ P ∈ F.belowLists N, K (R P) (N - F.listDeg P) x * F.alongLine c P x y =
      K φ N y + ∑ k ∈ F.upTo N, ∑ P ∈ F.belowLists (N - F.deg k), lowSum k P := by
    have hswap : ∀ S : ι → List ι → ℝ, (∑ i ∈ F.upTo N, ∑ L ∈ F.belowLists (N - F.deg i),
          ∑ k ∈ F.upTo (N - F.listDeg (i :: L)), S k (i :: L)) +
        ∑ k ∈ F.upTo N, S k [] = ∑ k ∈ F.upTo N, ∑ P ∈ F.belowLists (N - F.deg k), S k P := by
      intro S
      have e : ∑ i ∈ F.upTo N, ∑ L ∈ F.belowLists (N - F.deg i),
          ∑ k ∈ F.upTo (N - F.listDeg (i :: L)), S k (i :: L) =
          ∑ k ∈ F.upTo N, ∑ i ∈ F.upTo (N - F.deg k),
            ∑ L ∈ F.belowLists (N - F.deg k - F.deg i), S k (i :: L) := by
        rw [Finset.sum_sigma' (F.upTo N) fun i => F.belowLists (N - F.deg i),
          Finset.sum_comm' (t' := F.upTo N) (s' := fun k =>
            (F.upTo (N - F.deg k)).sigma fun i => F.belowLists (N - F.deg k - F.deg i))]
        · simp only [Finset.sum_sigma]
        · rintro ⟨i, L⟩ k
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, mem_belowLists,
            listDeg, List.map_cons, List.sum_cons]
          omega
      rw [e, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sum_belowLists (N - F.deg k) (fun P => S k P), add_comm]
    rw [sum_belowLists]
    simp only [List.map_nil, List.sum_nil, listDeg, Nat.sub_zero] at hnil ⊢
    rw [hnil, Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl (hterm i hi)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linear_combination hswap lowSum - hswap upSum
  refine Eq.trans ?_ hright.symm
  rw [sum_belowLists]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun k hk => ?_)
  · have e : φ ∘ₗ LinearMap.mulLeft ℝ ([] : List A).prod = φ :=
      LinearMap.ext fun z => by simp
    simp only [alongLine_nil, one_mul, e, listDeg, List.map_nil, List.sum_nil, Nat.sub_zero, hK]
  have hkN := (Finset.mem_filter.1 hk).2
  have hlt : N - F.deg k < N := by have := F.deg_pos k; omega
  have hdfam := h.isDensityFamily_cross l
  -- both sides as one integral
  have iL : ∀ (L : List ι) (C : ℝ), Integrable fun v =>
      {v | F.crossTime l k v ∈ Ioo x y}.indicator
        (fun v => F.crossWeight l k v * F.alongLine l L (F.crossTime l k v) y) v * C := fun L C =>
    ((integrable_step hdfam k L y).indicator (h.measurable_crossTime l k measurableSet_Ioo)).mul_const C
  have iR : ∀ (P : List ι), Integrable fun v => (F.crossTime l k ⁻¹' Ioc x y).indicator
      (fun v => F.lineRate (R P ∘ₗ LinearMap.mulLeft ℝ (F.value k)) (N - F.listDeg P - F.deg k)
        l c l k v * F.alongLine c P (F.crossTime l k v) y) v := fun P =>
    ((h.integrable_lineRate _ _ l c l k).mul_bdd
      (((continuous_iterated hfam P).comp (continuous_id.prodMk continuous_const)).measurable.comp
        (h.measurable_crossTime l k)).aestronglyMeasurable
      (ae_of_all _ fun u => abs_iterated_le hfam P _ _)).indicator
      (h.measurable_crossTime l k measurableSet_Ioc)
  simp only [h.alongLine_cons, hlow, ← integral_mul_const]
  rw [← integral_finsetSum _ fun L _ => iL L _, ← integral_finsetSum _ fun P _ => iR P]
  refine integral_congr_ae ?_
  filter_upwards [h.ae_crossWeight_eq_zero l k y] with v hv
  by_cases hy : F.crossTime l k v = y
  · simp [indicator, lineRate, hv hy]
  by_cases hI : F.crossTime l k v ∈ Ioc x y
  · have hI' : F.crossTime l k v ∈ Ioo x y := ⟨hI.1, lt_of_le_of_ne hI.2 hy⟩
    have hih := ih _ hlt (le_trans hlt.le hN) (φ ∘ₗ LinearMap.mulLeft ℝ (F.value k)) hI.2
      (fun t ht => hle t ⟨hI.1.le.trans ht.1, ht.2⟩) fun t ht => hU t ⟨hI.1.le.trans ht.1, ht.2⟩
    simp only [indicator, mem_preimage, mem_ofPred_eq, hI, hI', if_true, lineRate]
    simp only [mul_assoc, ← Finset.mul_sum]
    refine congrArg (F.crossWeight l k v * ·) ?_
    refine Eq.trans (Finset.sum_congr rfl fun L hL => ?_)
      (hih.trans (Finset.sum_congr rfl fun P hP => ?_))
    · have e : φ ∘ₗ LinearMap.mulLeft ℝ (F.value k * (List.map F.value L).prod) =
          (φ ∘ₗ LinearMap.mulLeft ℝ (F.value k)) ∘ₗ LinearMap.mulLeft ℝ (List.map F.value L).prod :=
        LinearMap.ext fun z => by simp
      simp only [listDeg, List.map_cons, List.sum_cons, List.prod_cons, Nat.sub_sub, e]
    · have e : R P ∘ₗ LinearMap.mulLeft ℝ (F.value k) =
          (φ ∘ₗ LinearMap.mulLeft ℝ (F.value k)) ∘ₗ LinearMap.mulRight ℝ (List.map F.value P).prod :=
        LinearMap.ext fun z => by simp [hR, mul_assoc]
      simp only [e, Nat.sub_right_comm N (F.listDeg P) (F.deg k)]
  · have hI' : F.crossTime l k v ∉ Ioo x y := fun e => hI (Ioo_subset_Ioc_self e)
    simp only [indicator_of_notMem (show v ∉ {v | F.crossTime l k v ∈ Ioo x y} from hI'),
      indicator_of_notMem (show v ∉ F.crossTime l k ⁻¹' Ioc x y from hI), zero_mul,
      Finset.sum_const_zero]

end IsFlat

end Field

end Jacobi.Strands.Sweep

end
