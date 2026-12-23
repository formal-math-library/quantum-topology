/-
CAT(0) spaces are contractible.
-/
import Canon.Geometry.Metric.CATZero
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Homotopy.Contractible

/-!
# Contractibility of CAT(0) spaces

In a CAT(0) space the points at one fraction of two geodesics with a common origin are at most
that fraction of the distance of their ends apart. So sliding along the geodesics to a base point
is continuous, and a non-empty CAT(0) space is contractible.

## Main results

* `EMetric.IsCATZero.edist_geodesic_le`: the convexity at a common origin.
* `EMetric.IsCATZero.contractibleSpace`: contractibility.
-/

open Set Filter
open scoped unitInterval Topology

namespace EMetric

variable {X : Type*} [PseudoEMetricSpace X]

theorem IsGeodesic.edist_eq {γ : ℝ → X} {L : ℝ} {x y : X} (h : IsGeodesic γ L x y) :
    edist x y = ENNReal.ofReal L := by
  have := h.2.2.2 0 (left_mem_Icc.2 h.1) L (right_mem_Icc.2 h.1)
  rwa [h.2.1, h.2.2.1, zero_sub, abs_neg, abs_of_nonneg h.1] at this

theorem IsGeodesic.reverse {γ : ℝ → X} {L : ℝ} {x y : X} (h : IsGeodesic γ L x y) :
    IsGeodesic (fun t => γ (L - t)) L y x := by
  refine ⟨h.1, by simp [h.2.2.1], by simp [h.2.1], fun s hs t ht => ?_⟩
  rw [h.2.2.2 _ ⟨by linarith [hs.2], by linarith [hs.1]⟩ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩,
    sub_sub_sub_cancel_left, abs_sub_comm]

/-- A Euclidean triangle with given sides exists. -/
theorem exists_euclidean_triangle {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (h₁ : a ≤ b + c) (h₂ : b ≤ a + c) (h₃ : c ≤ a + b) :
    ∃ y z : EuclideanSpace ℝ (Fin 2), dist 0 y = c ∧ dist y z = a ∧ dist z 0 = b := by
  obtain ⟨θ, hθ⟩ : ∃ θ, b ^ 2 + c ^ 2 - 2 * b * c * Real.cos θ = a ^ 2 := by
    rcases eq_or_ne (b * c) 0 with h | h
    · refine ⟨0, ?_⟩
      rcases mul_eq_zero.1 h with rfl | rfl
      · obtain rfl : a = c := by linarith
        simp
      · obtain rfl : a = b := by linarith
        simp
    · refine ⟨Real.arccos ((b ^ 2 + c ^ 2 - a ^ 2) / (2 * (b * c))), ?_⟩
      have hpos : (0 : ℝ) < 2 * (b * c) := by positivity
      rw [Real.cos_arccos ((le_div_iff₀ hpos).2 (by nlinarith))
        ((div_le_one hpos).2 (by nlinarith))]
      have := left_ne_zero_of_mul h
      have := right_ne_zero_of_mul h
      field_simp
      ring
  have hd : ∀ p q : EuclideanSpace ℝ (Fin 2), ∀ d : ℝ, 0 ≤ d →
      (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = d ^ 2 → dist p q = d := fun p q d hd h => by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs, h,
      Real.sqrt_sq hd]
  refine ⟨!₂[c, 0], !₂[b * Real.cos θ, b * Real.sin θ], hd _ _ c hc (by simp), hd _ _ a ha ?_,
    hd _ _ b hb ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub, neg_sq]
    linear_combination hθ + b ^ 2 * Real.sin_sq_add_cos_sq θ
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply, sub_zero]
    linear_combination b ^ 2 * Real.sin_sq_add_cos_sq θ

/-- **Convexity at a common origin.** -/
theorem IsCATZero.edist_geodesic_le (hX : IsCATZero X) {α β : ℝ → X} {c b : ℝ} {x y z : X}
    (hα : IsGeodesic α c x y) (hβ : IsGeodesic β b x z) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    edist (α (u * c)) (β (u * b)) ≤ ENNReal.ofReal u * edist y z := by
  obtain ⟨γ, a, hγ⟩ := hX.2.1 y z
  have tri : ∀ {p q r : X} {l m k : ℝ}, edist p r = ENNReal.ofReal k →
      edist p q = ENNReal.ofReal l → edist q r = ENNReal.ofReal m → 0 ≤ l → 0 ≤ m → k ≤ l + m :=
    fun {p q r l m k} hk hl hm hl0 hm0 => (ENNReal.ofReal_le_ofReal_iff (add_nonneg hl0 hm0)).1
      (by rw [← hk, ENNReal.ofReal_add hl0 hm0, ← hl, ← hm]; exact edist_triangle _ _ _)
  obtain ⟨y', z', hy, hyz, hz⟩ := exists_euclidean_triangle hβ.1 hα.1 hγ.1
    ((tri hγ.edist_eq hα.reverse.edist_eq hβ.edist_eq hα.1 hβ.1).trans_eq (add_comm _ _))
    ((tri hβ.edist_eq hα.edist_eq hγ.edist_eq hα.1 hγ.1).trans_eq (add_comm _ _))
    ((tri hα.edist_eq hβ.edist_eq hγ.reverse.edist_eq hβ.1 hγ.1).trans_eq (add_comm _ _))
  have h := hX.2.2 ![x, y, z] ![α, γ, fun t => β (b - t)] ![c, a, b] ![0, y', z']
    (fun i => by
      fin_cases i
      exacts [hα, hγ, hβ.reverse])
    (fun i => by
      fin_cases i
      exacts [hy, hyz, hz])
    0 2 (u * c) ⟨mul_nonneg hu.1 hα.1, mul_le_of_le_one_left hα.1 hu.2⟩ (b - u * b)
    ⟨sub_nonneg.2 (mul_le_of_le_one_left hβ.1 hu.2), sub_le_self _ (mul_nonneg hu.1 hβ.1)⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val, sub_sub_cancel] at h
  have e : ∀ {l : ℝ} {p : EuclideanSpace ℝ (Fin 2)}, dist 0 p = l →
      AffineMap.lineMap (k := ℝ) 0 p (u * l / l) = u • p := fun {l p} hp => by
    rcases eq_or_ne l 0 with rfl | hl
    · rw [dist_eq_zero.1 hp |>.symm]
      simp
    · rw [mul_div_assoc, div_self hl, mul_one, AffineMap.lineMap_apply_module]
      simp
  have e' : AffineMap.lineMap (k := ℝ) z' 0 ((b - u * b) / b) = u • z' := by
    rcases eq_or_ne b 0 with rfl | hb
    · rw [dist_eq_zero.1 hz]
      simp
    · rw [sub_div, div_self hb, AffineMap.lineMap_apply_one_sub, e ((dist_comm _ _).trans hz)]
  rw [show ((0 : Fin 3) + 1) = 1 from rfl, show ((2 : Fin 3) + 1) = 0 from rfl] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [e hy, e'] at h
  refine h.trans_eq ?_
  rw [edist_dist, dist_smul₀, hyz, Real.norm_eq_abs, abs_of_nonneg hu.1, ENNReal.ofReal_mul hu.1,
    hγ.edist_eq]

/-- **A non-empty CAT(0) space is contractible.** -/
theorem IsCATZero.contractibleSpace [Nonempty X] (hX : IsCATZero X) : ContractibleSpace X := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  choose sg L hs using fun x => hX.2.1 x₀ x
  let F : I × X → X := fun p => sg p.2 ((1 - (p.1 : ℝ)) * L p.2)
  have hF : Continuous F := continuous_iff_continuousAt.2 fun p => by
    rw [ContinuousAt, EMetric.tendsto_nhds]
    intro ε hε
    have hmem : ∀ (t : I) (x : X), (1 - (t : ℝ)) * L x ∈ Icc 0 (L x) := fun t x =>
      ⟨mul_nonneg (sub_nonneg.2 t.2.2) (hs x).1,
        mul_le_of_le_one_left (hs x).1 (by linarith [t.2.1])⟩
    have h₁ : ∀ q : I × X, edist (F q) (F p) ≤
        edist q.2 p.2 + ENNReal.ofReal (|(q.1 : ℝ) - (p.1 : ℝ)| * L p.2) := fun q => by
      refine (edist_triangle _ (sg p.2 ((1 - (q.1 : ℝ)) * L p.2)) _).trans (add_le_add ?_ ?_)
      · refine (hX.edist_geodesic_le (hs q.2) (hs p.2) ⟨sub_nonneg.2 q.1.2.2,
          sub_le_self _ q.1.2.1⟩).trans ?_
        exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 (sub_le_self _ q.1.2.1))
      · refine ((hs p.2).2.2.2 _ (hmem q.1 p.2) _ (hmem p.1 p.2)).trans_le (le_of_eq ?_)
        rw [← sub_mul, abs_mul, abs_of_nonneg (hs p.2).1, sub_sub_sub_cancel_left, abs_sub_comm]
    have h₂ : Tendsto (fun q : I × X =>
        edist q.2 p.2 + ENNReal.ofReal (|(q.1 : ℝ) - (p.1 : ℝ)| * L p.2)) (𝓝 p) (𝓝 0) := by
      have hc : Continuous fun q : I × X =>
          edist q.2 p.2 + ENNReal.ofReal (|(q.1 : ℝ) - (p.1 : ℝ)| * L p.2) :=
        (continuous_snd.edist continuous_const).add (ENNReal.continuous_ofReal.comp (by fun_prop))
      simpa using hc.tendsto p
    exact (h₂.eventually_lt_const hε).mono fun q hq => (h₁ q).trans_lt hq
  refine (contractible_iff_id_nullhomotopic X).2 ⟨x₀, ⟨⟨⟨F, hF⟩, fun x => ?_, fun x => ?_⟩⟩⟩
  · show sg x ((1 - ((0 : I) : ℝ)) * L x) = x
    rw [Icc.coe_zero, sub_zero, one_mul, (hs x).2.2.1]
  · show sg x ((1 - ((1 : I) : ℝ)) * L x) = x₀
    rw [Icc.coe_one, sub_self, zero_mul, (hs x).2.1]

end EMetric
