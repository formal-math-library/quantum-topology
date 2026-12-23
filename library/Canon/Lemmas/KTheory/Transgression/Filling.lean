/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Transgression.SimplexSection

/-!
# Extending maps from the boundary of a simplex

A map of the boundary of a simplex extends to the simplex when it is homotopic to a constant map,
and maps to the base of a map with compatible lifts of simplices extend when those to the total
space do.

## Main results

* `Supplements.exists_extend_of_homotopic_const`: null-homotopic maps extend.
* `Supplements.fillsBoundary_of_contractibleSpace`: contractible spaces.
* `Supplements.IsSimplexTorsor.fillsBoundary`: the base of a bundle.
-/

open Topology

noncomputable section

namespace Supplements

/-- The point at the time `t` on the segment from the barycentre to a point of the boundary. -/
def boundaryCone (n : ℕ) : C(unitInterval × SimplexBoundary n, stdSimplex ℝ (Fin (n + 1))) where
  toFun z := ⟨fun i => (1 - (z.1 : ℝ)) * (n + 1 : ℝ)⁻¹ + z.1 * z.2.1 i, fun i =>
    add_nonneg (mul_nonneg (sub_nonneg.2 z.1.2.2) (by positivity)) (mul_nonneg z.1.2.1
      (z.2.1.2.1 i)), by
    have h : ∑ i, (z.1 : ℝ) * z.2.1 i = z.1 := by
      rw [← Finset.mul_sum]
      exact (congrArg ((z.1 : ℝ) * ·) z.2.1.2.2).trans (mul_one _)
    rw [Finset.sum_add_distrib, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    field_simp
    ring⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    have : Continuous fun z : unitInterval × SimplexBoundary n => z.2.1 i :=
      (continuous_apply i).comp (continuous_subtype_val.comp (continuous_subtype_val.comp
        continuous_snd))
    fun_prop

/-- A coordinate on the segment. -/
theorem boundaryCone_apply (n : ℕ) (z : unitInterval × SimplexBoundary n) (i : Fin (n + 1)) :
    boundaryCone n z i = (1 - (z.1 : ℝ)) * (n + 1 : ℝ)⁻¹ + z.1 * z.2.1 i :=
  rfl

/-- The segments end on the boundary. -/
theorem boundaryCone_one (n : ℕ) (x : SimplexBoundary n) : boundaryCone n (1, x) = x.1 :=
  stdSimplex.ext (funext fun i => by
    rw [boundaryCone_apply]
    simp)

/-- Each point other than the barycentre lies on one segment. -/
theorem boundaryCone_eq_iff {n : ℕ} {t t' : unitInterval} {x x' : SimplexBoundary n}
    (h : boundaryCone n (t, x) = boundaryCone n (t', x')) : t = t' ∧ (t = 0 ∨ x = x') := by
  have hi : ∀ i, (1 - (t : ℝ)) * (n + 1 : ℝ)⁻¹ + t * x.1 i =
      (1 - (t' : ℝ)) * (n + 1 : ℝ)⁻¹ + t' * x'.1 i := fun i =>
    congrArg (fun y : stdSimplex ℝ (Fin (n + 1)) => y i) h
  have hn : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := by positivity
  obtain ⟨i, hx⟩ := x.2
  obtain ⟨j, hx'⟩ := x'.2
  have h₁ := hi i
  have h₂ := hi j
  rw [hx, mul_zero, add_zero] at h₁
  rw [hx', mul_zero, add_zero] at h₂
  have h₃ : 0 ≤ (t' : ℝ) * x'.1 i := mul_nonneg t'.2.1 (x'.1.2.1 i)
  have h₄ : 0 ≤ (t : ℝ) * x.1 j := mul_nonneg t.2.1 (x.1.2.1 j)
  have h₅ : (t : ℝ) = t' := by nlinarith
  obtain rfl : t = t' := Subtype.ext h₅
  refine ⟨rfl, or_iff_not_imp_left.2 fun ht => Subtype.ext (stdSimplex.ext (funext fun k => ?_))⟩
  exact mul_left_cancel₀ (fun e => ht (Subtype.ext e)) (add_left_cancel (hi k))

/-- The segments fill the simplex. -/
theorem boundaryCone_surjective (n : ℕ) : Function.Surjective (boundaryCone (n + 1)) := fun y => by
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ (fun i => y i) ⟨0, Finset.mem_univ _⟩
  have hk : ∀ i, y k ≤ y i := fun i => hk i (Finset.mem_univ i)
  have hsum : ∑ i, y i = 1 := y.2.2
  have hle : ((n + 1 : ℕ) + 1 : ℝ) * y k ≤ 1 :=
    calc ((n + 1 : ℕ) + 1 : ℝ) * y k = ∑ _i : Fin (n + 1 + 1), y k := by simp
      _ ≤ ∑ i, y i := Finset.sum_le_sum fun i _ => hk i
      _ = 1 := hsum
  have hk0 : 0 ≤ y k := y.2.1 k
  let t : unitInterval := ⟨1 - ((n + 1 : ℕ) + 1 : ℝ) * y k, sub_nonneg.2 hle, by
    have : 0 ≤ ((n + 1 : ℕ) + 1 : ℝ) * y k := by positivity
    linarith⟩
  have ht1 : (1 - (t : ℝ)) * ((n + 1 : ℕ) + 1 : ℝ)⁻¹ = y k := by
    change (1 - (1 - ((n + 1 : ℕ) + 1 : ℝ) * y k)) * ((n + 1 : ℕ) + 1 : ℝ)⁻¹ = y k
    have : ((n + 1 : ℕ) + 1 : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rcases eq_or_ne t 0 with ht | ht
  · refine ⟨(t, boundaryFace 0 (stdSimplex.vertex 0)), stdSimplex.ext (funext fun i => ?_)⟩
    rw [boundaryCone_apply]
    change (1 - (t : ℝ)) * ((n + 1 : ℕ) + 1 : ℝ)⁻¹ + _ = _
    rw [ht1]
    have ht' : (t : ℝ) = 0 := congrArg Subtype.val ht
    change y k + (t : ℝ) * _ = y i
    rw [ht', zero_mul, add_zero]
    refine le_antisymm (hk i) ?_
    have h₁ : ((n + 1 : ℕ) + 1 : ℝ) * y k = 1 := by
      change 1 - ((n + 1 : ℕ) + 1 : ℝ) * y k = 0 at ht'
      linarith
    have h₂ : ∑ j, (y j - y k) = 0 := by
      rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← h₁]
      push_cast
      ring
    have h₃ := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sub_nonneg.2 (hk j)).1 h₂ i
      (Finset.mem_univ i)
    linarith
  · have ht' : (t : ℝ) ≠ 0 := fun e => ht (Subtype.ext e)
    have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht')
    refine ⟨(t, ⟨⟨fun i => (y i - y k) / t, fun i => div_nonneg (sub_nonneg.2 (hk i)) t.2.1, ?_⟩,
      k, by
        change (y k - y k) / (t : ℝ) = 0
        rw [sub_self, zero_div]⟩), stdSimplex.ext (funext fun i => ?_)⟩
    · rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, div_eq_one_iff_eq ht']
      change ∑ i, y i - _ = 1 - ((n + 1 : ℕ) + 1 : ℝ) * y k
      rw [hsum]
      push_cast
      ring
    · rw [boundaryCone_apply]
      change (1 - (t : ℝ)) * ((n + 1 : ℕ) + 1 : ℝ)⁻¹ + (t : ℝ) * ((y i - y k) / t) = y i
      rw [ht1, mul_div_cancel₀ _ ht']
      ring

/-- The boundary of a simplex is compact. -/
theorem compactSpace_simplexBoundary (n : ℕ) : CompactSpace (SimplexBoundary n) := by
  have h : IsClosed {x : stdSimplex ℝ (Fin (n + 1)) | ∃ i, x i = 0} := by
    rw [Set.ofPred_exists]
    exact isClosed_iUnion_of_finite fun i => isClosed_eq
      ((continuous_apply i).comp continuous_subtype_val) continuous_const
  exact isCompact_iff_compactSpace.1 h.isCompact

/-- **A map of the boundary that is homotopic to a constant map extends** to the simplex. -/
theorem exists_extend_of_homotopic_const {X : Type*} [TopologicalSpace X] {n : ℕ}
    (f : C(SimplexBoundary (n + 1), X)) {c : X}
    (h : (ContinuousMap.const (SimplexBoundary (n + 1)) c).Homotopic f) :
    ∃ g : C(stdSimplex ℝ (Fin (n + 2)), X), g.comp (boundaryInclusion (n + 1)) = f := by
  obtain ⟨H⟩ := h
  have hc := compactSpace_simplexBoundary (n + 1)
  have hq : IsQuotientMap (boundaryCone (n + 1)) := (boundaryCone (n + 1)).continuous.isClosedMap
    |>.isQuotientMap (boundaryCone (n + 1)).continuous (boundaryCone_surjective n)
  have hH : ∀ a b, boundaryCone (n + 1) a = boundaryCone (n + 1) b →
      H.toContinuousMap a = H.toContinuousMap b := by
    rintro ⟨t, x⟩ ⟨t', x'⟩ hab
    obtain ⟨rfl, rfl | rfl⟩ := boundaryCone_eq_iff hab
    · exact (H.map_zero_left x).trans (H.map_zero_left x').symm
    · rfl
  refine ⟨hq.lift H.toContinuousMap fun a b e => hH a b e, ContinuousMap.ext fun x => ?_⟩
  have h₁ := congrArg (fun k => k (1, x)) (hq.lift_comp H.toContinuousMap fun a b e => hH a b e)
  refine Eq.trans ?_ (h₁.trans (H.map_one_left x))
  exact congrArg (hq.lift H.toContinuousMap fun a b e => hH a b e) (boundaryCone_one _ x).symm

/-- Maps of the boundary of a simplex to a contractible space extend. -/
theorem fillsBoundary_of_contractibleSpace (X : Type*) [TopologicalSpace X] [ContractibleSpace X]
    (k : ℕ) : FillsBoundary X k := fun f => by
  obtain ⟨c, hc⟩ := id_nullhomotopic X
  exact exists_extend_of_homotopic_const f (c := c)
    (hc.comp (ContinuousMap.Homotopic.refl f)).symm

/-- **Maps of the boundary to the base** of a map with compatible lifts of simplices extend when
those to the total space do. -/
theorem IsSimplexTorsor.fillsBoundary {E B F : Type*} [TopologicalSpace E] [TopologicalSpace B]
    [Group F] [TopologicalSpace F] [MulAction F E] [ContinuousSMul F E] {p : C(E, B)}
    (h : IsSimplexTorsor F p) {k : ℕ} (hF : ∀ j < k, FillsBoundary F j)
    (hE : FillsBoundary E k) : FillsBoundary B k := fun f => by
  obtain ⟨S⟩ := h.nonempty_simplexSection k hF
  obtain ⟨u, hu⟩ := exists_glue_faces (fun i => S.lift k (f.comp (boundaryFace i)))
    (S.lift_eq_of_boundaryFace_eq f)
  obtain ⟨g, hg⟩ := hE u
  refine ⟨p.comp g, ContinuousMap.ext fun x => ?_⟩
  obtain ⟨i, y, rfl⟩ := exists_boundaryFace_eq x
  have h₁ := congrArg (fun f => p (f (boundaryFace i y))) hg
  have h₂ := congrArg (fun f => p (f y)) (hu i)
  exact h₁.trans (h₂.trans (congrArg (fun f => f y) (S.comp_lift k le_rfl _)))

end Supplements
