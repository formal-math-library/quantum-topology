/-
Crossings of the parametrised plane diagrams `Khovanov.PlaneDiagram`: the branches, the sign and
the legs of a crossing do not depend on the parameters that describe it.
-/
import Canon.Topology.Knot.Khovanov.Diagram
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Connected.PathConnected

/-!
# Crossings of parametrised plane diagrams

For a diagram `D : Khovanov.PlaneDiagram`:

* `Khovanov.PlaneDiagram.isCrossing_unique`: two descriptions of one crossing have the same over
  point and the same under point;
* `Khovanov.PlaneDiagram.crossingSign_eq_of_isCrossing`,
  `Khovanov.PlaneDiagram.crossingSign_eq_one_or_neg_one`: the sign of a crossing does not depend
  on its description, and it is `1` or `-1`;
* `Khovanov.PlaneDiagram.hasSign_iff_crossingSign`: `HasSign` read on one description;
* `Khovanov.PlaneDiagram.LegExit.unique`, `Khovanov.PlaneDiagram.LegExit.of_add_int`,
  `Khovanov.PlaneDiagram.LegExit.add_int`: the point where a leg leaves a disc is unique and does
  not change when the parameter moves by a period;
* `Khovanov.PlaneDiagram.legExit_over_unique`, `Khovanov.PlaneDiagram.legExit_under_unique`: the
  points where the legs of a crossing leave a disc do not depend on the description of the
  crossing.

For paths in a Hausdorff space:

* `Khovanov.PlaneDiagram.range_subset_or_subset_of_disjoint`,
  `Khovanov.PlaneDiagram.range_subset_of_source_mem`: a path inside the union of two disjoint
  paths runs inside one of them, namely the one that contains its source.
-/

namespace Khovanov

namespace PlaneDiagram

open Set Real

/-- The two branches of a crossing are determined by the crossing point: any two descriptions of
one crossing have the same over point and the same under point. -/
theorem isCrossing_unique {D : PlaneDiagram} {x : ℝ × ℝ} {i j i' j' : Fin D.n} {p q p' q' : ℝ}
    (h : D.IsCrossing x i p j q) (h' : D.IsCrossing x i' p' j' q') :
    D.toFun i p = D.toFun i' p' ∧ D.toFun j q = D.toFun j' q' := by
  obtain ⟨hp, hq, hlt⟩ := h
  obtain ⟨hp', hq', hlt'⟩ := h'
  have hA : D.toFun i p = D.toFun i' p' := by
    rcases D.no_triple i j i' p q p' (hp.trans hq.symm) (hp.trans hp'.symm) with e | e | e
    · rw [e] at hlt; exact absurd hlt (lt_irrefl _)
    · exact e
    · rcases D.no_triple i j j' p q q' (hp.trans hq.symm) (hp.trans hq'.symm) with e' | e' | e'
      · rw [e'] at hlt; exact absurd hlt (lt_irrefl _)
      · rw [e, e'] at hlt; exact absurd (hlt.trans hlt') (lt_irrefl _)
      · rw [← e, e'] at hlt'; exact absurd hlt' (lt_irrefl _)
  refine ⟨hA, ?_⟩
  rcases D.no_triple i j j' p q q' (hp.trans hq.symm) (hp.trans hq'.symm) with e | e | e
  · rw [e] at hlt; exact absurd hlt (lt_irrefl _)
  · rw [← hA, e] at hlt'; exact absurd hlt' (lt_irrefl _)
  · exact e

/-- The velocity of a branch does not change when the parameter moves by a period. -/
theorem velocity_add_int (D : PlaneDiagram) (i : Fin D.n) (p : ℝ) (k : ℤ) :
    D.velocity i (p + k) = D.velocity i p := by
  unfold velocity
  have hf : (fun t => (D.toFun i (t + k)).1) = fun t => (D.toFun i t).1 := by
    funext t
    have := (D.periodic i).int_mul k t
    rw [mul_one] at this
    rw [this]
  rw [← deriv_comp_add_const (f := fun t => (D.toFun i t).1), hf]

/-- The sign of a crossing does not depend on the parameters that describe it. -/
theorem crossingSign_eq_of_isCrossing {D : PlaneDiagram} {x : ℝ × ℝ} {i j i' j' : Fin D.n}
    {p q p' q' : ℝ} (h : D.IsCrossing x i p j q) (h' : D.IsCrossing x i' p' j' q') :
    D.crossingSign i p j q = D.crossingSign i' p' j' q' := by
  obtain ⟨hA, hB⟩ := isCrossing_unique h h'
  obtain ⟨rfl, k, rfl⟩ := D.eq i i' p p' hA
  obtain ⟨rfl, l, rfl⟩ := D.eq j j' q q' hB
  unfold crossingSign
  rw [velocity_add_int, velocity_add_int]

/-- The sign of a crossing is `1` or `-1`: the two branches are transverse. -/
theorem crossingSign_eq_one_or_neg_one {D : PlaneDiagram} {x : ℝ × ℝ} {i j : Fin D.n} {p q : ℝ}
    (h : D.IsCrossing x i p j q) : D.crossingSign i p j q = 1 ∨ D.crossingSign i p j q = -1 := by
  obtain ⟨hp, hq, hlt⟩ := h
  have hne : D.toFun i p ≠ D.toFun j q := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
  have hdet := D.transverse i j p q (hp.trans hq.symm) hne
  unfold crossingSign velocity
  rcases lt_or_gt_of_ne hdet with h | h
  · right; exact sign_neg h
  · left; exact sign_pos h

/-- A crossing has the sign `ε` exactly when the sign read on any one of its descriptions
is `ε`. -/
theorem hasSign_iff_crossingSign {D : PlaneDiagram} {x : ℝ × ℝ} {i j : Fin D.n} {p q : ℝ}
    (h : D.IsCrossing x i p j q) (ε : SignType) : D.HasSign x ε ↔ D.crossingSign i p j q = ε :=
  ⟨fun ⟨_, _, _, _, h', hs⟩ => (crossingSign_eq_of_isCrossing h h').trans hs,
    fun hs => ⟨i, p, j, q, h, hs⟩⟩

/-- The point where a leg leaves the disc is determined by the disc, the branch and the
direction. -/
theorem LegExit.unique {D : PlaneDiagram} {K : Set (ℝ × ℝ)} {i : Fin D.n} {p : ℝ} {e : SignType}
    {y y' : ℝ × ℝ} (h : D.LegExit K i p e y) (h' : D.LegExit K i p e y') : y = y' := by
  obtain ⟨δ, hδ, rfl, hy, hin⟩ := h
  obtain ⟨δ', hδ', rfl, hy', hin'⟩ := h'
  rcases lt_trichotomy δ δ' with hlt | rfl | hlt
  · exact absurd (hin' δ ⟨hδ, hlt⟩) hy
  · rfl
  · exact absurd (hin δ' ⟨hδ', hlt⟩) hy'

/-- Moving the parameter of a branch by a period does not change where its legs leave a disc. -/
theorem LegExit.of_add_int {D : PlaneDiagram} {K : Set (ℝ × ℝ)} {i : Fin D.n} {p : ℝ} (k : ℤ)
    {e : SignType} {y : ℝ × ℝ} (h : D.LegExit K i (p + k) e y) : D.LegExit K i p e y := by
  have hper : ∀ t : ℝ, D.toFun i (p + k + t) = D.toFun i (p + t) := fun t => by
    have := (D.periodic i).int_mul k (p + t)
    rw [mul_one] at this
    rw [← this]; congr 1; ring
  obtain ⟨δ, hδ, hy, hny, hin⟩ := h
  exact ⟨δ, hδ, by rw [← hper]; exact hy, hny, fun δ' hδ' => by rw [← hper]; exact hin δ' hδ'⟩

/-- Moving the parameter of a branch by a period does not change where its legs leave a disc. -/
theorem LegExit.add_int {D : PlaneDiagram} {K : Set (ℝ × ℝ)} {i : Fin D.n} {p : ℝ} (k : ℤ)
    {e : SignType} {y : ℝ × ℝ} (h : D.LegExit K i p e y) : D.LegExit K i (p + k) e y := by
  refine LegExit.of_add_int (-k) ?_
  rwa [Int.cast_neg, add_neg_cancel_right]

/-- The point where the over leg of a crossing in a given direction leaves a disc does not depend
on the description of the crossing. -/
theorem legExit_over_unique {D : PlaneDiagram} {x : ℝ × ℝ} {K : Set (ℝ × ℝ)}
    {i j i' j' : Fin D.n} {p q p' q' : ℝ} (h : D.IsCrossing x i p j q)
    (h' : D.IsCrossing x i' p' j' q') {e : SignType} {y y' : ℝ × ℝ} (hy : D.LegExit K i p e y)
    (hy' : D.LegExit K i' p' e y') : y = y' := by
  obtain ⟨rfl, k, rfl⟩ := D.eq i i' p p' (isCrossing_unique h h').1
  exact (hy.add_int k).unique hy'

/-- The point where the under leg of a crossing in a given direction leaves a disc does not
depend on the description of the crossing. -/
theorem legExit_under_unique {D : PlaneDiagram} {x : ℝ × ℝ} {K : Set (ℝ × ℝ)}
    {i j i' j' : Fin D.n} {p q p' q' : ℝ} (h : D.IsCrossing x i p j q)
    (h' : D.IsCrossing x i' p' j' q') {e : SignType} {z z' : ℝ × ℝ} (hz : D.LegExit K j q e z)
    (hz' : D.LegExit K j' q' e z') : z = z' := by
  obtain ⟨rfl, k, rfl⟩ := D.eq j j' q q' (isCrossing_unique h h').2
  exact (hz.add_int k).unique hz'

/-- A path inside the union of the ranges of two paths with disjoint ranges runs inside one of
the two ranges. -/
theorem range_subset_or_subset_of_disjoint {X : Type*} [TopologicalSpace X] [T2Space X]
    {a b a₁ b₁ a₂ b₂ : X} (γ : Path a b) (A : Path a₁ b₁) (B : Path a₂ b₂)
    (hd : Disjoint (range A) (range B)) (h : range γ ⊆ range A ∪ range B) :
    range γ ⊆ range A ∨ range γ ⊆ range B := by
  by_contra hcon
  rw [not_or, not_subset, not_subset] at hcon
  obtain ⟨⟨P, hP, hPA⟩, Q, hQ, hQB⟩ := hcon
  have hPB : P ∈ range B := (h hP).resolve_left hPA
  have hQA : Q ∈ range A := (h hQ).resolve_right hQB
  obtain ⟨R, -, hRA, hRB⟩ := isPreconnected_closed_iff.1 (isPreconnected_range γ.continuous) _ _
    (isCompact_range A.continuous).isClosed (isCompact_range B.continuous).isClosed h
    ⟨Q, hQ, hQA⟩ ⟨P, hP, hPB⟩
  exact Set.disjoint_left.1 hd hRA hRB

/-- A path inside the union of the ranges of two paths with disjoint ranges, whose source lies
on the first of them, runs inside the first. -/
theorem range_subset_of_source_mem {X : Type*} [TopologicalSpace X] [T2Space X]
    {a b a₁ b₁ a₂ b₂ : X} (γ : Path a b) (A : Path a₁ b₁) (B : Path a₂ b₂)
    (hd : Disjoint (range A) (range B)) (h : range γ ⊆ range A ∪ range B) (ha : a ∈ range A) :
    range γ ⊆ range A :=
  (range_subset_or_subset_of_disjoint γ A B hd h).resolve_right fun hB =>
    Set.disjoint_left.1 hd ha (hB ⟨0, γ.source⟩)

end PlaneDiagram

end Khovanov
