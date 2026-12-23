/-
Slim triangles imply the four-point condition.
-/
import Canon.Geometry.Metric.SlimTriangles
import Canon.Lemmas.Hyperbolic.VirtualProperties.WordHyperbolic.Morse

/-!
# From slim triangles to the four-point condition

In a metric space with `δ`-slim geodesic triangles a point is within `product p x y + 2δ + 1` of
each geodesic from `x` to `y`, and this gives the four-point condition.

## Main results

* `EMetric.IsSlimHyperbolic.exists_segment`: any two points are joined by a segment.
* `EMetric.IsSlimHyperbolic.exists_fourPoint`: the four-point condition.
-/

open Set

namespace EMetric.IsSlimHyperbolic

open Metric.FourPoint (product)

variable {X : Type*} [PseudoMetricSpace X] {δ : ℝ}

/-- A geodesic is parametrised by the distance from its start. -/
theorem _root_.EMetric.IsGeodesic.length_eq_dist {γ : ℝ → X} {L : ℝ} {x y : X}
    (h : IsGeodesic γ L x y) : L = dist x y := by
  obtain ⟨hL, h0, h1, hiso⟩ := h
  have := hiso 0 ⟨le_rfl, hL⟩ L ⟨hL, le_rfl⟩
  rw [h0, h1, edist_dist, zero_sub, abs_neg, abs_of_nonneg hL,
    ENNReal.ofReal_eq_ofReal_iff dist_nonneg hL] at this
  exact this.symm

/-- Along a geodesic distances are differences of parameters. -/
theorem _root_.EMetric.IsGeodesic.dist_apply {γ : ℝ → X} {L : ℝ} {x y : X}
    (h : IsGeodesic γ L x y) {s t : ℝ} (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) :
    dist (γ s) (γ t) = |s - t| := by
  have := h.2.2.2 s hs t ht
  rwa [edist_dist, ENNReal.ofReal_eq_ofReal_iff dist_nonneg (abs_nonneg _)] at this

/-- A space with slim triangles has a segment between any two points. -/
theorem exists_segment (h : IsSlimHyperbolic X δ) (a b : X) :
    ∃ f : ℝ → X, f 0 = a ∧ f (dist a b) = b ∧
      ∀ s ∈ Icc 0 (dist a b), ∀ t ∈ Icc 0 (dist a b), dist (f s) (f t) = |s - t| := by
  obtain ⟨f, L, hf⟩ := h.1 a b
  obtain rfl := hf.length_eq_dist
  exact ⟨f, hf.2.1, hf.2.2.1, fun s hs t ht => hf.dist_apply hs ht⟩

/-- With slim triangles a point is within `product p x y + 2δ + 1` of every geodesic from `x` to
`y`. -/
theorem exists_dist_le_product (h : IsSlimHyperbolic X δ) (hδ : 0 ≤ δ) (p : X) {x y : X}
    {γ : ℝ → X} {L : ℝ} (hγ : IsGeodesic γ L x y) :
    ∃ t ∈ Icc 0 L, dist p (γ t) ≤ product p x y + 2 * δ + 1 := by
  classical
  obtain ⟨α, A, hα⟩ := h.1 y p
  obtain ⟨β, B, hβ⟩ := h.1 p x
  have hL := hγ.1
  have hnear : ∀ k : ℕ, (∃ u ∈ Icc 0 A, dist (γ (min k L)) (α u) ≤ δ) ∨
      ∃ u ∈ Icc 0 B, dist (γ (min k L)) (β u) ≤ δ := by
    intro k
    obtain ⟨q, hq, hd⟩ := h.2 x y p γ α β L A B hγ hα hβ (min k L)
      ⟨le_min k.cast_nonneg hL, min_le_right _ _⟩
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hδ] at hd
    rcases hq with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    exacts [Or.inl ⟨u, hu, hd⟩, Or.inr ⟨u, hu, hd⟩]
  -- a point near the side to `x` and, at most one further, a point near the side to `y`
  obtain ⟨s, t, hs, ht, hst, ⟨u, hu, hsu⟩, ⟨w, hw, htw⟩⟩ : ∃ s t : ℝ, s ∈ Icc 0 L ∧ t ∈ Icc 0 L ∧
      |s - t| ≤ 1 ∧ (∃ u ∈ Icc 0 B, dist (γ s) (β u) ≤ δ) ∧
      ∃ w ∈ Icc 0 A, dist (γ t) (α w) ≤ δ := by
    have hex : ∃ k : ℕ, ∃ u ∈ Icc 0 A, dist (γ (min k L)) (α u) ≤ δ := by
      refine ⟨⌈L⌉₊, 0, ⟨le_rfl, hα.1⟩, ?_⟩
      rw [min_eq_right (Nat.le_ceil L), hγ.2.2.1, hα.2.1, dist_self]
      exact hδ
    have hmem : ∀ k : ℕ, min (k : ℝ) L ∈ Icc 0 L := fun k =>
      ⟨le_min k.cast_nonneg hL, min_le_right _ _⟩
    have hspec := Nat.find_spec hex
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0] at hspec
      refine ⟨_, _, hmem 0, hmem 0, by simp, ⟨B, ⟨hβ.1, le_rfl⟩, ?_⟩, hspec⟩
      rw [Nat.cast_zero, min_eq_left hL, hγ.2.1, hβ.2.2.1, dist_self]
      exact hδ
    · refine ⟨_, _, hmem (Nat.find hex - 1), hmem (Nat.find hex), ?_,
        (hnear _).resolve_left (Nat.find_min hex (by omega)), hspec⟩
      refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      rw [sub_self, abs_zero, Nat.cast_sub h0]
      simp
  refine ⟨s, hs, ?_⟩
  have e1 : dist p x = B := hβ.length_eq_dist.symm
  have e2 : dist y p = A := hα.length_eq_dist.symm
  have e3 : dist p (β u) = u := by
    conv_lhs => rw [← hβ.2.1]
    rw [hβ.dist_apply ⟨le_rfl, hβ.1⟩ hu, zero_sub, abs_neg, abs_of_nonneg hu.1]
  have e4 : dist (β u) x = B - u := by
    conv_lhs => rw [← hβ.2.2.1]
    rw [hβ.dist_apply hu ⟨hβ.1, le_rfl⟩, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hu.2)]
  have e5 : dist y (α w) = w := by
    conv_lhs => rw [← hα.2.1]
    rw [hα.dist_apply ⟨le_rfl, hα.1⟩ hw, zero_sub, abs_neg, abs_of_nonneg hw.1]
  have e6 : dist (α w) p = A - w := by
    conv_lhs => rw [← hα.2.2.1]
    rw [hα.dist_apply hw ⟨hα.1, le_rfl⟩, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hw.2)]
  have e7 : dist x (γ s) = s := by
    conv_lhs => rw [← hγ.2.1]
    rw [hγ.dist_apply ⟨le_rfl, hL⟩ hs, zero_sub, abs_neg, abs_of_nonneg hs.1]
  have e8 : dist (γ t) y = L - t := by
    conv_lhs => rw [← hγ.2.2.1]
    rw [hγ.dist_apply ht ⟨hL, le_rfl⟩, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)]
  rw [product, ← hγ.length_eq_dist]
  have := hγ.dist_apply hs ht
  obtain ⟨h1, h2⟩ := abs_le.1 hst
  linarith [dist_triangle p (β u) (γ s), dist_triangle x (β u) (γ s), dist_comm (γ s) (β u),
    dist_comm x (β u), dist_triangle p (γ t) (γ s), dist_triangle p (α w) (γ t),
    dist_triangle (γ t) (α w) y, dist_comm (γ t) (α w), dist_comm p (α w), dist_comm p y,
    dist_comm (γ s) (γ t), dist_comm y (α w)]

/-- Slim triangles give the four-point condition. -/
theorem exists_fourPoint (h : IsSlimHyperbolic X δ) :
    ∃ η : ℝ, 0 ≤ η ∧ ∀ x y z w : X,
      dist x z + dist y w ≤ max (dist x y + dist z w) (dist x w + dist y z) + η := by
  set d := max δ 0
  have hd : IsSlimHyperbolic X d := ⟨h.1, fun x y z α β γ a b c hα hβ hγ s hs => by
    obtain ⟨q, hq, hle⟩ := h.2 x y z α β γ a b c hα hβ hγ s hs
    exact ⟨q, hq, hle.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩⟩
  have hd0 : 0 ≤ d := le_max_right _ _
  refine ⟨6 * d + 2, by linarith, fun x y z p => ?_⟩
  obtain ⟨γ, C, hγ⟩ := h.1 x z
  obtain ⟨t, ht, hpt⟩ := exists_dist_le_product hd hd0 p hγ
  obtain ⟨α, A, hα⟩ := h.1 z y
  obtain ⟨β, B, hβ⟩ := h.1 y x
  obtain ⟨q, hq, hle⟩ := hd.2 x z y γ α β C A B hγ hα hβ t ht
  rw [edist_dist, ENNReal.ofReal_le_ofReal_iff hd0] at hle
  have hup := dist_triangle p (γ t) q
  have key : ∀ {a b : X} {f : ℝ → X} {L : ℝ}, IsGeodesic f L a b → ∀ s ∈ Icc 0 L,
      product p a b ≤ dist p (f s) := by
    intro a b f L hf s hs
    rw [product]
    have e1 := hf.dist_apply ⟨le_rfl, hf.1⟩ hs
    have e2 := hf.dist_apply hs ⟨hf.1, le_rfl⟩
    rw [hf.2.1, zero_sub, abs_neg, abs_of_nonneg hs.1] at e1
    rw [hf.2.2.1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hs.2)] at e2
    linarith [dist_triangle p (f s) a, dist_triangle p (f s) b, dist_comm a (f s),
      hf.length_eq_dist]
  simp only [product] at hpt key
  rcases hq with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  · have := key hα u hu
    refine le_trans ?_ (add_le_add (le_max_right _ _) le_rfl)
    linarith [dist_comm p x, dist_comm p y, dist_comm p z, dist_comm y z]
  · have := key hβ u hu
    refine le_trans ?_ (add_le_add (le_max_left _ _) le_rfl)
    linarith [dist_comm p x, dist_comm p y, dist_comm p z, dist_comm y x]

end EMetric.IsSlimHyperbolic
