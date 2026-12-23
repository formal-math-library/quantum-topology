/-
Pushing a path of tuples across the curves on which it ends.
-/
import Canon.Lemmas.FurtherNotions.TriangleChern.LeftTranslation

/-!
# Pushes across curves

Let a path of tuples end with one point on each of the curves of a family of disjoint curves, and
let a push of the surface follow a field that points to the left of the curves.  The path pushed
shortly forwards passes through each of the curves once more than the path pushed shortly backwards.

## Main results

* `FurtherNotions.TriangleChern.passNumber_line`: the line of one point.
* `FurtherNotions.TriangleChern.passNumber_lines`: the lines of a tuple.
* `FurtherNotions.TriangleChern.eventually_passNumber_push_eq`: the path of tuples.
-/

noncomputable section

open Set Filter Complex HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.IND
  FloerAnalysis.TransverseField SymmetricProductSpace
open scoped Manifold ContDiff Topology Real ComplexConjugate

namespace FurtherNotions.TriangleChern

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {g : Fin d → Circle → S} {Φ : ℝ → S → S} {V : S → ℂ}

/-- **The line of a point** of a curve under a push passes once through the curve. -/
theorem passNumber_line (hg : IsCurveFamily g) (hΦ : IsPush Φ V) {k : Fin d} {u : Circle}
    (hV : 0 < (conj (velocity (g k) u) * V (g k u)).im) {t : ℝ} (ht : 0 < t)
    (hW : PushApart Φ {g k u} (range (g k)) t) :
    passNumber (fun x => single (Φ ((2 * x - 1) * t) (g k u))) (fun _ => loopAt (g k) 0) = 1 := by
  have hm : meetings (fun x => Φ ((2 * x - 1) * t) (g k u)) (g k) = {((1 / 2 : ℝ), u)} := by
    ext ⟨x, w⟩
    constructor
    · rintro ⟨hx, e⟩
      have h0 : (2 * x - 1) * t = 0 := by
        by_contra h0
        refine hW.symm.ne hΦ.apply_zero h0 ?_ (mem_range_self w) rfl e.symm
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg t)
          (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      have hx' : x = 1 / 2 := by linarith [(mul_eq_zero.1 h0).resolve_right ht.ne']
      simp only [h0, hΦ.apply_zero] at e
      rw [mem_singleton_iff, hx', hg.injective k e]
    · rintro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ (mem_singleton_iff.1 h)
      exact ⟨by norm_num, by simp [hΦ.apply_zero]⟩
  have hs : passSign (fun x => Φ ((2 * x - 1) * t) (g k u)) (g k) ((1 / 2 : ℝ), u) = 1 := by
    have h₁ : HasDerivAt (fun x : ℝ => (2 * x - 1) * t) (2 * t) (1 / 2) := by
      simpa using (((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).sub_const 1).mul_const t
    have h₂ : deriv (fun x => chartAt ℂ (g k u) (Φ ((2 * x - 1) * t) (g k u))) (1 / 2) =
        (2 * t) • V (g k u) :=
      (HasDerivAt.scomp (g₁ := fun r => chartAt ℂ (g k u) (Φ r (g k u))) (1 / 2 : ℝ)
        (by simpa using hasDerivAt_push hΦ (g k u)) h₁).deriv
    simp only [passSign]
    rw [h₂, mul_smul_comm, smul_im, smul_eq_mul, sign_pos (mul_pos (by positivity) hV),
      SignType.coe_one]
  rw [passNumber_single_eq_finsum (p := fun x => Φ ((2 * x - 1) * t) (g k u))
    (hΦ.continuous.comp (f := fun x : ℝ => ((2 * x - 1) * t, g k u)) (by fun_prop))
    (hg.continuous k) (fun m h => ?_), hm, finsum_mem_singleton, hs]
  rw [hm, mem_singleton_iff] at h
  subst h
  exact ⟨by norm_num, by rw [hs]; exact one_ne_zero⟩

/-- **The lines of a tuple on the curves** under a push pass once through each of the curves. -/
theorem passNumber_lines (hg : IsCurveFamily g) (hΦ : IsPush Φ V)
    (hV : ∀ k u, 0 < (conj (velocity (g k) u) * V (g k u)).im) {t : ℝ} (ht : 0 < t)
    (hW : PushApart Φ (⋃ k, range (g k)) (⋃ k, range (g k)) t) {B : SymmetricProductSpace S d}
    (hB : B ∈ torus (range ∘ g)) (k : Fin d) :
    passNumber (fun x => map (Φ ((2 * x - 1) * t)) B) (fun _ => loopAt (g k) 0) = 1 := by
  obtain ⟨b, hb, hbB⟩ := hB
  have habs : |t| = t := abs_of_pos ht
  have hline : ∀ x ∈ Icc (0 : ℝ) 1, |(2 * x - 1) * t| ≤ t := fun x hx => by
    rw [abs_mul, habs]
    exact mul_le_of_le_one_left ht.le (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hne : ∀ i r, r ≠ 0 → |r| ≤ t → ∀ u, g k u ≠ Φ r (b i) := fun i r hr0 hr u =>
    hW.ne hΦ.apply_zero hr0 (habs.symm ▸ hr) (mem_iUnion.2 ⟨k, mem_range_self u⟩)
      (mem_iUnion.2 ⟨i, hb i⟩)
  have hbc : ∀ i, Continuous fun x : ℝ => Φ ((2 * x - 1) * t) (b i) := fun i =>
    hΦ.continuous.comp (f := fun x : ℝ => ((2 * x - 1) * t, b i)) (by fun_prop)
  have hg0 := ((continuous_loopAt (hg.continuous k) 0).comp continuous_snd).continuousOn
    (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  rw [← hbB]
  simp only [map_mk]
  refine (passNumber_mk (p := fun i x => Φ ((2 * x - 1) * t) (b i))
    (fun i => (hbc i).continuousOn) hg0 (fun _ _ => loopAt_zero_eq _ 0)
    (fun i _ _ => hne i _ (by simpa using ht.ne') (hline 0 (by simp)) _)
    fun i _ _ => hne i _ (by norm_num; exact ht.ne') (hline 1 (by simp)) _).trans ?_
  obtain ⟨u, hu⟩ := hb k
  rw [Finset.sum_eq_single k (fun i _ hi => ?_) fun h => absurd (Finset.mem_univ k) h]
  · rw [← hu]
    refine passNumber_line hg hΦ (hV k u) ht fun r r' hr hr' hrr h0 p hp q hq => ?_
    rw [mem_singleton_iff.1 hp]
    exact hW r r' hr hr' hrr h0 _ (mem_iUnion.2 ⟨k, mem_range_self u⟩) q (mem_iUnion.2 ⟨k, hq⟩)
  · refine passNumber_eq_zero ⟨(IND.continuous_single (hbc i)).continuousOn, hg0,
      fun _ _ => loopAt_zero_eq _ 0⟩ fun x hx w _ hw => ?_
    have e := mem_points_single.1 hw
    obtain h' | h' := eq_or_ne ((2 * x - 1) * t) 0
    · rw [h', hΦ.apply_zero] at e
      exact disjoint_left.1 (hg.disjoint hi) (hb i) (e ▸ mem_range_self _)
    · exact hne i _ h' (hline x hx) _ e

/-- **A path of tuples that ends on the curves**, pushed forwards and backwards. -/
theorem eventually_passNumber_push_eq (hg : IsCurveFamily g) (hΦ : IsPush Φ V)
    (hV : ∀ k u, 0 < (conj (velocity (g k) u) * V (g k u)).im) {T : ℝ → SymmetricProductSpace S d}
    (hT : Continuous T) (h₀ : ∀ p ∈ points (T 0), ∀ k u, g k u ≠ p)
    (h₁ : T 1 ∈ torus (range ∘ g)) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k,
      passNumber (fun x => map (Φ t) (T x)) (fun _ => loopAt (g k) 0) =
        passNumber (fun x => map (Φ (-t)) (T x)) (fun _ => loopAt (g k) 0) + 1 := by
  have hP : PointsTo g (fun _ => 1) V := fun k t => by simpa using hV k t
  have hA := (eventually_all_finite (points (T 0)).finite_toSet).2
    fun p _ => eventually_pushApart_point hΦ hg hP p
  filter_upwards [nhdsWithin_le_nhds hA, nhdsWithin_le_nhds (eventually_pushApart_self hΦ hg hP),
    self_mem_nhdsWithin] with t hA hB ht k
  have ht' : (0 : ℝ) < t := ht
  obtain ⟨b, hb, hbB⟩ := h₁
  have habs : |t| = t := abs_of_pos ht'
  have hoffA : ∀ r, |r| ≤ t → ∀ u, g k u ∉ points (map (Φ r) (T 0)) := fun r hr u hu => by
    obtain ⟨p, hp, e⟩ := Multiset.mem_map.1 (points_map (Φ r) (T 0) ▸ hu)
    obtain rfl | hr0 := eq_or_ne r 0
    · exact h₀ p hp k u (e.symm.trans (hΦ.apply_zero p))
    · exact (hA p hp).symm.ne hΦ.apply_zero hr0 (habs.symm ▸ hr)
        (mem_iUnion.2 ⟨k, mem_range_self u⟩) rfl e.symm
  have hoffB : ∀ r, r ≠ 0 → |r| ≤ t → ∀ u, g k u ∉ points (map (Φ r) (T 1)) :=
    fun r hr0 hr u hu => by
      obtain ⟨p, hp, e⟩ := Multiset.mem_map.1 (points_map (Φ r) (T 1) ▸ hu)
      obtain ⟨j, rfl⟩ := mem_points_mk.1 (hbB.symm ▸ hp)
      exact hB.ne hΦ.apply_zero hr0 (habs.symm ▸ hr) (mem_iUnion.2 ⟨k, mem_range_self u⟩)
        (mem_iUnion.2 ⟨j, hb j⟩) e.symm
  have hline : ∀ x ∈ Icc (0 : ℝ) 1, |(2 * x - 1) * t| ≤ t := fun x hx => by
    rw [abs_mul, habs]
    exact mul_le_of_le_one_left ht'.le (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  -- the potential on the rectangle of times and pushes
  have hmem : ∀ x ∈ Icc (0 : ℝ) 1, ∀ r, |r| ≤ t → (x, r) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-t) t :=
    fun x hx r hr => ⟨hx, abs_le.1 hr⟩
  obtain ⟨τ, hτ⟩ := exists_passNumber_eq_sub (K := Icc (0 : ℝ) 1 ×ˢ Icc (-t) t)
    (isCompact_Icc.prod isCompact_Icc) (fun z hz r hr =>
      ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-t) t)).smul_mem_of_zero_mem
        (hmem 0 (by simp) 0 (by simpa using ht'.le)) hz hr)
    (f := fun z : ℝ × ℝ => map (Φ z.2) (T z.1))
    ((continuous_map_push hΦ).comp (f := fun z : ℝ × ℝ => (z.2, T z.1)) (by fun_prop)).continuousOn
    (hg.continuous k)
  have e₁ := hτ (fun x => (x, t)) (by fun_prop) (fun x hx => hmem x hx t habs.le)
    (hoffA t habs.le) (hoffB t ht'.ne' habs.le)
  have e₂ := hτ (fun x => (x, -t)) (by fun_prop) (fun x hx => hmem x hx (-t) (by simp [habs]))
    (hoffA (-t) (by simp [habs])) (hoffB (-t) (by simpa using ht'.ne') (by simp [habs]))
  have e₃ := hτ (fun x => (0, (2 * x - 1) * t)) (by fun_prop)
    (fun x hx => hmem 0 (by simp) _ (hline x hx)) (hoffA _ (hline 0 (by simp)))
    (hoffA _ (hline 1 (by simp)))
  have e₄ := hτ (fun x => (1, (2 * x - 1) * t)) (by fun_prop)
    (fun x hx => hmem 1 (by simp) _ (hline x hx))
    (hoffB _ (by simpa using ht'.ne') (hline 0 (by simp)))
    (hoffB _ (by norm_num; exact ht'.ne') (hline 1 (by simp)))
  have hg0 := ((continuous_loopAt (hg.continuous k) 0).comp continuous_snd).continuousOn
    (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hzero :
      passNumber (fun x => map (Φ ((2 * x - 1) * t)) (T 0)) (fun _ => loopAt (g k) 0) = 0 :=
    passNumber_eq_zero ⟨((continuous_map_push hΦ).comp
      (f := fun x : ℝ => ((2 * x - 1) * t, T 0)) (by fun_prop)).continuousOn, hg0,
      fun _ _ => loopAt_zero_eq _ 0⟩ fun x hx _ _ => hoffA _ (hline x hx) _
  have hone := passNumber_lines hg hΦ hV ht' hB ⟨b, hb, hbB⟩ k
  simp only [hzero, hone] at e₁ e₂ e₃ e₄
  norm_num at e₁ e₂ e₃ e₄
  rw [e₁, e₂]
  linarith

end FurtherNotions.TriangleChern

end
