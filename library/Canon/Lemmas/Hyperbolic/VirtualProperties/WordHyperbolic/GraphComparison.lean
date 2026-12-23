/-
Graphs that embed quasi-isometrically in hyperbolic geodesic spaces.
-/
import Canon.Combinatorics.SimpleGraph.Hyperbolic
import Canon.Lemmas.Hyperbolic.VirtualProperties.WordHyperbolic.Morse
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Quasi-isometric invariance of hyperbolicity

Let `f` map the vertices of a connected graph to a geodesic space with the four-point condition,
so that the distances of the images and the graph distances bound each other linearly.

## Main results

* `Metric.FourPoint.exists_shadow_segment`: a walk which is at most `6` longer than a geodesic and a
  segment between the images of its ends are within bounded distance of each other.
* `Metric.FourPoint.exists_isCentredHyperbolic_of_comparison`: the graph is hyperbolic.
-/

open Set

namespace Metric.FourPoint

open SimpleGraph (Walk dist_eq_one_iff_adj)

variable {V X : Type*} [PseudoMetricSpace X] {G : SimpleGraph V} {f : V → X} {δ L C : ℝ}

/-- A walk that is at most `6` longer than a geodesic and a segment between the images of its
ends shadow each other. -/
theorem exists_shadow_segment
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (hδ0 : 0 ≤ δ)
    (hseg : ∀ a b : X, ∃ g : ℝ → X, g 0 = a ∧ g (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (g s) (g t) = |s - t|)
    (hG : G.Connected) (hL : 0 ≤ L) (hup : ∀ a b, dist (f a) (f b) ≤ L * G.dist a b + C)
    (hlow : ∀ a b, (G.dist a b : ℝ) ≤ L * dist (f a) (f b) + C) :
    ∃ R : ℝ, ∀ (a b : V) (p : G.Walk a b), p.length ≤ G.dist a b + 6 →
      ∀ g : ℝ → X, g 0 = f a → g (dist (f a) (f b)) = f b →
        (∀ s ∈ Icc 0 (dist (f a) (f b)), ∀ t ∈ Icc 0 (dist (f a) (f b)),
          dist (g s) (g t) = |s - t|) →
        (∀ t ∈ Icc 0 (dist (f a) (f b)), ∃ v ∈ p.support, dist (g t) (f v) ≤ R) ∧
          ∀ v ∈ p.support, ∃ t ∈ Icc 0 (dist (f a) (f b)), dist (f v) (g t) ≤ R := by
  obtain ⟨R, hR⟩ := Metric.FourPoint.exists_morse_bound hδ hδ0 hseg (L + C) (L := L) (C := C + 6) hL
  refine ⟨R, fun a b p hp g hg0 hg1 hg => ?_⟩
  have h := hR p.length (fun i => f (p.getVert i)) (fun i hi => ?_) (fun i j hij hj => ?_) g
    (by simpa using hg0) (by simpa using hg1) (by simpa using hg)
  · simp only [Walk.getVert_zero, Walk.getVert_length] at h
    refine ⟨fun t ht => ?_, fun v hv => ?_⟩
    · obtain ⟨i, -, hi⟩ := h.1 t ht
      exact ⟨p.getVert i, p.getVert_mem_support i, hi⟩
    · obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hv
      exact h.2 i hi
  · have h1 := hup (p.getVert i) (p.getVert (i + 1))
    rw [dist_eq_one_iff_adj.2 (p.adj_getVert_succ hi)] at h1
    simpa using h1
  · have h1 : G.dist a (p.getVert i) ≤ i := by
      simpa [Walk.take_length, hij.trans hj] using SimpleGraph.dist_le (p.take i)
    have h2 : G.dist (p.getVert j) b ≤ p.length - j := by
      simpa [Walk.drop_length] using SimpleGraph.dist_le (p.drop j)
    have h3 := hG.dist_triangle (u := a) (v := p.getVert i) (w := b)
    have h4 := hG.dist_triangle (u := p.getVert i) (v := p.getVert j) (w := b)
    have h5 : j - i ≤ G.dist (p.getVert i) (p.getVert j) + 6 := by omega
    have h6 : ((j - i : ℕ) : ℝ) ≤ (G.dist (p.getVert i) (p.getVert j) : ℝ) + 6 := by
      exact_mod_cast h5
    linarith [hlow (p.getVert i) (p.getVert j)]

/-- A connected graph whose vertices embed quasi-isometrically in a geodesic space with the
four-point condition has centred triangles. -/
theorem exists_isCentredHyperbolic_of_comparison
    (hδ : ∀ x y z w : X, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (hδ0 : 0 ≤ δ)
    (hseg : ∀ a b : X, ∃ g : ℝ → X, g 0 = a ∧ g (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (g s) (g t) = |s - t|)
    (hG : G.Connected) (hL : 0 ≤ L) (hup : ∀ a b, dist (f a) (f b) ≤ L * G.dist a b + C)
    (hlow : ∀ a b, (G.dist a b : ℝ) ≤ L * dist (f a) (f b) + C) :
    ∃ k : ℝ, G.IsCentredHyperbolic k := by
  obtain ⟨R, hR⟩ := exists_shadow_segment hδ hδ0 hseg hG hL hup hlow
  refine ⟨|L * (2 * R + 2 * δ) + C|, hG, fun x y z p q r hp hq hr => ?_⟩
  obtain ⟨g, hg0, hg1, hg⟩ := hseg (f x) (f y)
  obtain ⟨g', hg'0, hg'1, hg'⟩ := hseg (f y) (f z)
  obtain ⟨g'', hg''0, hg''1, hg''⟩ := hseg (f z) (f x)
  -- the point of the first segment at the distance of the Gromov product is a centre
  set t := Metric.FourPoint.product (f x) (f y) (f z) with ht
  have htI : t ∈ Icc 0 (dist (f x) (f y)) := by
    constructor <;> rw [ht, Metric.FourPoint.product] <;>
      linarith [dist_triangle (f y) (f x) (f z), dist_comm (f x) (f y),
        dist_triangle (f x) (f y) (f z)]
  have e1 : dist (f x) (g t) = t := by
    rw [← hg0, hg 0 ⟨le_rfl, dist_nonneg⟩ t htI, zero_sub, abs_neg, abs_of_nonneg htI.1]
  have e2 : dist (g t) (f y) = dist (f x) (f y) - t := by
    conv_lhs => rw [← hg1]
    rw [hg t htI _ ⟨dist_nonneg, le_rfl⟩, abs_sub_comm, abs_of_nonneg (by linarith [htI.2])]
  have e3 : dist (f z) (g t) ≤ Metric.FourPoint.product (f z) (f x) (f y) + δ := by
    have h := hδ (f x) (f z) (f y) (g t)
    rw [e1, dist_comm (f y) (g t), e2] at h
    simp only [Metric.FourPoint.product] at ht ⊢
    have := dist_comm (f z) (f x)
    have := dist_comm (f z) (f y)
    rcases le_total (dist (f x) (f z) + (dist (f x) (f y) - t))
        (t + dist (f z) (f y)) with h' | h'
    · rw [max_eq_right h'] at h; linarith
    · rw [max_eq_left h'] at h; linarith
  have n1 : Metric.FourPoint.product (g t) (f y) (f z) ≤ δ / 2 := by
    simp only [Metric.FourPoint.product] at ht e3 ⊢
    linarith [dist_comm (f z) (g t), dist_comm (f z) (f x), dist_comm (f z) (f y)]
  have n2 : Metric.FourPoint.product (g t) (f z) (f x) ≤ δ / 2 := by
    simp only [Metric.FourPoint.product] at ht e3 ⊢
    linarith [dist_comm (f z) (g t), dist_comm (f z) (f x), dist_comm (f z) (f y),
      dist_comm (g t) (f x)]
  obtain ⟨s, hs, hd⟩ := Metric.FourPoint.exists_dist_le_product hδ (g t) _ _ hg'0 hg'1 hg'
  obtain ⟨u, hu, he⟩ := Metric.FourPoint.exists_dist_le_product hδ (g t) _ _ hg''0 hg''1 hg''
  obtain ⟨c, hc, hcd⟩ := (hR x y p (by omega) g hg0 hg1 hg).1 t htI
  obtain ⟨v, hv, hvd⟩ := (hR y z q (by omega) g' hg'0 hg'1 hg').1 s hs
  obtain ⟨w, hw, hwd⟩ := (hR z x r (by omega) g'' hg''0 hg''1 hg'').1 u hu
  refine ⟨c, ⟨c, hc, by simp⟩, ⟨v, hv, ?_⟩, ⟨w, hw, ?_⟩⟩ <;>
    refine (hlow _ _).trans (le_trans ?_ (le_abs_self _))
  · have := dist_triangle4 (f c) (g t) (g' s) (f v)
    have := dist_comm (f c) (g t)
    nlinarith
  · have := dist_triangle4 (f c) (g t) (g'' u) (f w)
    have := dist_comm (f c) (g t)
    nlinarith

end Metric.FourPoint
