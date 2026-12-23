/-
The edges of classes of discs, triangles and rectangles.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.FloerAnalysis.Domain
import Canon.Lemmas.FloerAnalysis.CLS.Sides
import Canon.Lemmas.FloerAnalysis.TRI.DiscIndex
import Canon.Lemmas.FloerAnalysis.TRI.RectangleIndex
import Canon.Lemmas.FloerAnalysis.TRI.RectangleMultiplicity
import Canon.Lemmas.FloerAnalysis.TRI.TriangleIndex
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.PolygonEdges

/-!
# The edges of classes

A class of discs, triangles or rectangles has a domain that gives its multiplicities and, for
each edge, angles of its two vertices: the domain jumps across the family of the edge, off the
others, by the passages between them, and for every map to the circle the increases of its lifts
between them add up to zero over all edges.  Across any other curve it does not jump.

## Main definitions

* `FloerAnalysis.Surgery.HasEdgeEnds`: the ends of an edge of a domain.

## Main results

* `FloerAnalysis.Surgery.exists_disc_edges`, `exists_triangle_edges`, `exists_rectangle_edges`:
  the edges of the classes.
* `FloerAnalysis.Surgery.hasJump_zero`: no jump off the curves of the domain.
-/

noncomputable section

open Set Function Filter Metric Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Manifold Real

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- *The ends of an edge* on the family `c` from `x` to `x'` of the domain `f`: angles of the two
vertices between whose passages the domain jumps off `C`. -/
structure HasEdgeEnds (f : S → ℤ) (c : Fin d → Circle → S) (C : Set S)
    (x x' : SymmetricProductSpace S d) (s e : Fin d → ℝ) : Prop where
  start : SymmetricProductSpace.mk (fun k => c k (Circle.exp (s k))) = x
  finish : SymmetricProductSpace.mk (fun k => c k (Circle.exp (e k))) = x'
  jump : ∀ k θ, c k (Circle.exp θ) ∉ C → HasJump f (c k) θ (crossCount θ (s k) (e k))

/-- A function constant on the regions of closed curves does not jump across another curve off
them. -/
theorem hasJump_zero {C : Set S} (hC : IsClosed C) {f : S → ℤ}
    (hf : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, f v = f u) {c : Circle → S} {θ : ℝ}
    (hθ : c (Circle.exp θ) ∉ C) : HasJump f c θ 0 := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hnh : ∀ᶠ y in 𝓝 (c (Circle.exp θ)), f y = f (c (Circle.exp θ)) := by
    filter_upwards [hC.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn hθ)]
      with y hy
    exact hf _ hθ y hy
  have h := (tendsto_sidePoint c θ).eventually hnh
  filter_upwards [h.filter_mono nhdsWithin_le_nhds,
    ((tendsto_sidePoint c θ).comp ((continuous_neg.tendsto' 0 0 neg_zero).mono_left
      nhdsWithin_le_nhds)).eventually hnh] with ε h₁ h₂
  simp only [comp_apply] at h₂
  rw [h₁, h₂, sub_self]

variable [RiemannSurface S] [Nonempty S] {a b c e : Fin d → Circle → S}
  {x y z v : SymmetricProductSpace S d}

/-- **The edges of a class of discs.** -/
theorem exists_disc_edges (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y) :
    ∃ (f : S → ℤ) (sa ea sb eb : Fin d → ℝ),
      (∀ w ∈ (circleSet a ∪ circleSet b)ᶜ,
        ∀ w' ∈ connectedComponentIn (circleSet a ∪ circleSet b)ᶜ w, f w' = f w) ∧
      (∀ p, p ∉ circleSet a → p ∉ circleSet b →
        ∀ n, IsClassMultiplicity (range ∘ a) (range ∘ b) p φ n ↔ n = f p) ∧
      HasEdgeEnds f a (circleSet b) x y sa ea ∧ HasEdgeEnds f b (circleSet a) y x sb eb ∧
      ∀ (g : C(S, Circle)) (Ha Hb : Fin d → ℝ → ℝ), (∀ k, IsCircleLift g (a k) (Ha k)) →
        (∀ k, IsCircleLift g (b k) (Hb k)) →
        ∑ k, (Ha k (ea k) - Ha k (sa k)) + ∑ k, (Hb k (eb k) - Hb k (sb k)) = 0 := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ
  have hmap := Polygon.isPolygonMap_of_isWhitneyDisk (q := SymmetricProductSpace.mk) hu
  obtain ⟨f, s, t, hf, hconst, hends, hjump, hsum⟩ := exists_polygon_edges le_rfl
    Polygon.bigonTimes_le Polygon.bigonTimes_two (c := Polygon.bigonFamilies a b)
    (fun i hi => match i, hi with
      | 0, _ => ha
      | 1, _ => hb) hmap
  have hset : (⋃ i ∈ Finset.range 2, circleSet (Polygon.bigonFamilies a b i)) =
      circleSet a ∪ circleSet b := by
    simp [Finset.range_add_one, Polygon.bigonFamilies, union_comm]
  rw [hset] at hconst
  refine ⟨f, s 0, t 0, s 1, t 1, hconst, fun p h₁ h₂ n => ?_,
    ⟨(hends 0 (by omega)).1, (hends 0 (by omega)).2, fun k θ h => hjump 0 (by omega) k θ ?_⟩,
    ⟨(hends 1 (by omega)).1, (hends 1 (by omega)).2, fun k θ h => hjump 1 (by omega) k θ ?_⟩,
    fun g Ha Hb hA hB => ?_⟩
  · have h₁' : ∀ k, p ∉ (range ∘ a) k := fun k hk => h₁ (mem_iUnion.2 ⟨k, hk⟩)
    have h₂' : ∀ k, p ∉ (range ∘ b) k := fun k hk => h₂ (mem_iUnion.2 ⟨k, hk⟩)
    have hw := hf p fun i hi => match i, hi with
      | 0, _ => h₁
      | 1, _ => h₂
    have key : ∀ {n}, IsClassMultiplicity (range ∘ a) (range ∘ b) p
        (Quot.mk _ ⟨u, hu⟩ : WhitneyClass _ _ x y) n → n = f p := fun hn =>
      (hasDiscWinding_of_hasClassMultiplicity h₁' h₂' hu hn).unique
        SymmetricProductSpace.isQuotientMap_mk.surjective hw
    refine ⟨key, fun h => ?_⟩
    obtain ⟨n', hn'⟩ := CLS.exists_hasClassMultiplicity h₁' h₂'
      (Quot.mk _ ⟨u, hu⟩ : WhitneyClass _ _ x y)
    rw [h, ← key hn']
    exact hn'
  · intro j hj hne
    match j, hj with
    | 0, _ => exact absurd rfl hne
    | 1, _ => exact h
  · intro j hj hne
    match j, hj with
    | 0, _ => exact h
    | 1, _ => exact absurd rfl hne
  · have := hsum g (Polygon.bigonFamilies Ha Hb) fun i hi => match i, hi with
      | 0, _ => hA
      | 1, _ => hB
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Polygon.bigonFamilies] at this
    linarith

/-- **The edges of a class of triangles.** -/
theorem exists_triangle_edges (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v) :
    ∃ (f : S → ℤ) (sa ea sb eb sc ec : Fin d → ℝ),
      (∀ w ∈ (circleSet a ∪ circleSet b ∪ circleSet c)ᶜ,
        ∀ w' ∈ connectedComponentIn (circleSet a ∪ circleSet b ∪ circleSet c)ᶜ w, f w' = f w) ∧
      (∀ p, p ∉ circleSet a → p ∉ circleSet b → p ∉ circleSet c →
        ∀ n, IsTriangleMultiplicity p ψ n ↔ n = f p) ∧
      HasEdgeEnds f a (circleSet b ∪ circleSet c) x v sa ea ∧
      HasEdgeEnds f c (circleSet a ∪ circleSet b) v y sc ec ∧
      HasEdgeEnds f b (circleSet a ∪ circleSet c) y x sb eb ∧
      ∀ (g : C(S, Circle)) (Ha Hb Hc : Fin d → ℝ → ℝ), (∀ k, IsCircleLift g (a k) (Ha k)) →
        (∀ k, IsCircleLift g (b k) (Hb k)) → (∀ k, IsCircleLift g (c k) (Hc k)) →
        ∑ k, (Ha k (ea k) - Ha k (sa k)) + ∑ k, (Hb k (eb k) - Hb k (sb k)) +
          ∑ k, (Hc k (ec k) - Hc k (sc k)) = 0 := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep ψ
  have hmap := Polygon.isPolygonMap_of_isWhitneyTriangle (q := SymmetricProductSpace.mk) hu
  obtain ⟨f, s, t, hf, hconst, hends, hjump, hsum⟩ := exists_polygon_edges (by omega : 2 ≤ 3)
    Polygon.triangleTimes_le Polygon.triangleTimes_three (c := Polygon.triangleFamilies a b c)
    (fun i hi => match i, hi with
      | 0, _ => ha
      | 1, _ => hc
      | 2, _ => hb) hmap
  have hset : (⋃ i ∈ Finset.range 3, circleSet (Polygon.triangleFamilies a b c i)) =
      circleSet a ∪ circleSet b ∪ circleSet c := by
    simp [Finset.range_add_one, Polygon.triangleFamilies, union_comm, union_left_comm]
  rw [hset] at hconst
  refine ⟨f, s 0, t 0, s 2, t 2, s 1, t 1, hconst, fun p h₁ h₂ h₃ n => ?_,
    ⟨(hends 0 (by omega)).1, (hends 0 (by omega)).2, fun k θ h => hjump 0 (by omega) k θ ?_⟩,
    ⟨(hends 1 (by omega)).1, (hends 1 (by omega)).2, fun k θ h => hjump 1 (by omega) k θ ?_⟩,
    ⟨(hends 2 (by omega)).1, (hends 2 (by omega)).2, fun k θ h => hjump 2 (by omega) k θ ?_⟩,
    fun g Ha Hb Hc hA hB hC => ?_⟩
  · have hw := hf p fun i hi => match i, hi with
      | 0, _ => h₁
      | 1, _ => h₃
      | 2, _ => h₂
    refine (isTriangleMultiplicity_mk_iff (fun k hk => h₁ (mem_iUnion.2 ⟨k, hk⟩))
      (fun k hk => h₂ (mem_iUnion.2 ⟨k, hk⟩)) (fun k hk => h₃ (mem_iUnion.2 ⟨k, hk⟩)) hu).trans ?_
    exact ⟨fun h => h.unique SymmetricProductSpace.isQuotientMap_mk.surjective hw,
      fun h => h ▸ hw⟩
  · intro j hj hne
    match j, hj with
    | 0, _ => exact absurd rfl hne
    | 1, _ => exact fun hm => h (Or.inr hm)
    | 2, _ => exact fun hm => h (Or.inl hm)
  · intro j hj hne
    match j, hj with
    | 0, _ => exact fun hm => h (Or.inl hm)
    | 1, _ => exact absurd rfl hne
    | 2, _ => exact fun hm => h (Or.inr hm)
  · intro j hj hne
    match j, hj with
    | 0, _ => exact fun hm => h (Or.inl hm)
    | 1, _ => exact fun hm => h (Or.inr hm)
    | 2, _ => exact absurd rfl hne
  · have := hsum g (Polygon.triangleFamilies Ha Hb Hc) fun i hi => match i, hi with
      | 0, _ => hA
      | 1, _ => hC
      | 2, _ => hB
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Polygon.triangleFamilies] at this
    linarith

/-- **The edges of a class of rectangles.** -/
theorem exists_rectangle_edges (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (he : IsCurveFamily e)
    (R : RectangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      (torus (range ∘ e)) x y z v) :
    ∃ (f : S → ℤ) (sa ea sb eb sc ec se ee : Fin d → ℝ),
      (∀ w ∈ (circleSet a ∪ circleSet b ∪ circleSet c ∪ circleSet e)ᶜ, ∀ w' ∈ connectedComponentIn
        (circleSet a ∪ circleSet b ∪ circleSet c ∪ circleSet e)ᶜ w, f w' = f w) ∧
      (∀ p, p ∉ circleSet a → p ∉ circleSet b → p ∉ circleSet c → p ∉ circleSet e →
        ∀ n, HasRectangleWinding p R n ↔ n = f p) ∧
      HasEdgeEnds f a (circleSet b ∪ circleSet c ∪ circleSet e) x v sa ea ∧
      HasEdgeEnds f e (circleSet a ∪ circleSet b ∪ circleSet c) v z se ee ∧
      HasEdgeEnds f c (circleSet a ∪ circleSet b ∪ circleSet e) z y sc ec ∧
      HasEdgeEnds f b (circleSet a ∪ circleSet c ∪ circleSet e) y x sb eb := by
  obtain ⟨u, hu, rfl⟩ := exists_rectangleClassAt_eq standardHeights R
  have hmap := Polygon.isPolygonMap_of_boundaryIn (q := SymmetricProductSpace.mk) standardHeights hu
  obtain ⟨f, s, t, hf, hconst, hends, hjump, -⟩ := exists_polygon_edges (by omega : 2 ≤ 4)
    (Polygon.rectangleTimes_le (by norm_num)) (Polygon.rectangleTimes_four _ _)
    (c := Polygon.rectangleFamilies a b c e)
    (fun i hi => match i, hi with
      | 0, _ => ha
      | 1, _ => he
      | 2, _ => hc
      | 3, _ => hb) hmap
  have hset : (⋃ i ∈ Finset.range 4, circleSet (Polygon.rectangleFamilies a b c e i)) =
      circleSet a ∪ circleSet b ∪ circleSet c ∪ circleSet e := by
    simp [Finset.range_add_one, Polygon.rectangleFamilies, union_comm, union_left_comm]
  rw [hset] at hconst
  refine ⟨f, s 0, t 0, s 3, t 3, s 2, t 2, s 1, t 1, hconst, fun p h₁ h₂ h₃ h₄ n => ?_,
    ⟨(hends 0 (by omega)).1, (hends 0 (by omega)).2, fun k θ h => hjump 0 (by omega) k θ ?_⟩,
    ⟨(hends 1 (by omega)).1, (hends 1 (by omega)).2, fun k θ h => hjump 1 (by omega) k θ ?_⟩,
    ⟨(hends 2 (by omega)).1, (hends 2 (by omega)).2, fun k θ h => hjump 2 (by omega) k θ ?_⟩,
    ⟨(hends 3 (by omega)).1, (hends 3 (by omega)).2, fun k θ h => hjump 3 (by omega) k θ ?_⟩⟩
  · have hw := hf p fun i hi => match i, hi with
      | 0, _ => h₁
      | 1, _ => h₄
      | 2, _ => h₃
      | 3, _ => h₂
    refine (hasRectangleWinding_rectangleClassAt_iff (fun k hk => h₁ (mem_iUnion.2 ⟨k, hk⟩))
      (fun k hk => h₂ (mem_iUnion.2 ⟨k, hk⟩)) (fun k hk => h₃ (mem_iUnion.2 ⟨k, hk⟩))
      (fun k hk => h₄ (mem_iUnion.2 ⟨k, hk⟩)) standardHeights hu).trans ?_
    exact ⟨fun h => h.unique SymmetricProductSpace.isQuotientMap_mk.surjective hw,
      fun h => h ▸ hw⟩
  · intro j hj hne
    match j, hj with
    | 0, _ => exact absurd rfl hne
    | 1, _ => exact fun hm => h (Or.inr hm)
    | 2, _ => exact fun hm => h (Or.inl (Or.inr hm))
    | 3, _ => exact fun hm => h (Or.inl (Or.inl hm))
  · intro j hj hne
    match j, hj with
    | 0, _ => exact fun hm => h (Or.inl (Or.inl hm))
    | 1, _ => exact absurd rfl hne
    | 2, _ => exact fun hm => h (Or.inr hm)
    | 3, _ => exact fun hm => h (Or.inl (Or.inr hm))
  · intro j hj hne
    match j, hj with
    | 0, _ => exact fun hm => h (Or.inl (Or.inl hm))
    | 1, _ => exact fun hm => h (Or.inr hm)
    | 2, _ => exact absurd rfl hne
    | 3, _ => exact fun hm => h (Or.inl (Or.inr hm))
  · intro j hj hne
    match j, hj with
    | 0, _ => exact fun hm => h (Or.inl (Or.inl hm))
    | 1, _ => exact fun hm => h (Or.inr hm)
    | 2, _ => exact fun hm => h (Or.inl (Or.inr hm))
    | 3, _ => exact absurd rfl hne

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

end
