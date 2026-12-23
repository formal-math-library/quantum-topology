/-
On a closed surface the multiplicities of a class of triangles determine the class.
-/
import Canon.Lemmas.FurtherTheory.TriangleClass.BoundaryMatching
import Canon.Lemmas.FurtherTheory.TriangleClass.DifferenceWinding
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.Diagram
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.MOV.Diagrams
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMultiplicity
import Canon.Lemmas.Surface.TypeCompact

/-!
# The multiplicities of a class of triangles determine it

Let two Whitney triangles on the tori of three crossing families of curves have the same vertices
and wind alike about the divisor of every point off the curves.  Then their angles increase
equally along the edges, so the first moves to one with the boundary of the second, and the
difference of these two disks does not wind about the divisor of a point off the curves.  For
tuples of three or more points of a closed surface such a difference contracts, so the two
triangles have one class.

## Main results

* `FurtherTheory.exists_difference`: the difference that does not wind.
* `FurtherTheory.eq_of_isTriangleMultiplicity`: the classes are equal.
-/

noncomputable section

open Set Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Polygon
open Complex (exp I)
open scoped Real Manifold

namespace FurtherTheory

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {x y v : SymmetricProductSpace S d}

/-- Off three families of curves there is a point outside any finite set. -/
theorem exists_notMem_curves (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    {P : Set S} (hP : P.Finite) :
    ∃ w ∉ P, (∀ k, w ∉ range (a k)) ∧ (∀ k, w ∉ range (b k)) ∧ ∀ k, w ∉ range (c k) := by
  have hopen : ∀ {c : Fin d → Circle → S}, IsCurveFamily c → IsOpen (⋃ k, range (c k))ᶜ :=
    fun hc => (isClosed_iUnion_of_finite fun k =>
      (isCompact_range (hc.continuous k)).isClosed).isOpen_compl
  have hne : ∀ p : S, Filter.NeBot (nhdsWithin p {p}ᶜ) := fun p => ⟨fun h => by
    have h0 : IsOpen ({p} : Set S) := by
      rw [isOpen_singleton_iff_punctured_nhds]
      exact h
    have h1 := (chartAt ℂ p).isOpen_image_of_subset_source h0
      (singleton_subset_iff.2 (mem_chart_source ℂ p))
    rw [image_singleton] at h1
    exact not_isOpen_singleton _ h1⟩
  obtain ⟨w, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := ((((dense_compl_iUnion_range ha).inter_of_isOpen_left
    (dense_compl_iUnion_range hb) (hopen ha)).inter_of_isOpen_left (dense_compl_iUnion_range hc)
    ((hopen ha).inter (hopen hb))).diff_finite hP).nonempty
  exact ⟨w, h4, fun k h => h1 (mem_iUnion.2 ⟨k, h⟩), fun k h => h2 (mem_iUnion.2 ⟨k, h⟩),
    fun k h => h3 (mem_iUnion.2 ⟨k, h⟩)⟩

/-- Two triangles with the same boundary that are homotopic relative to it have one class. -/
theorem triangleClass_eq_of_homotopicRel {X : Type*} [TopologicalSpace X] {Tα Tβ Tγ : Set X}
    {x y v : X} {u u' : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyTriangle Tα Tβ Tγ x y v u)
    (hu' : IsWhitneyTriangle Tα Tβ Tγ x y v u')
    (h : u.HomotopicRel u' {z | ‖(z : ℂ)‖ = 1}) :
    (Quot.mk _ ⟨u, hu⟩ : TriangleClass Tα Tβ Tγ x y v) = Quot.mk _ ⟨u', hu'⟩ := by
  obtain ⟨H⟩ := h
  refine Quot.sound ⟨{ toHomotopy := H.toHomotopy
                       prop' := fun t => ?_ }⟩
  have key : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → H (t, z) = u z := fun z hz =>
    H.eq_fst t hz
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hu
  exact ⟨fun z hz => (key z (by simp [hz])).trans (h1 z hz),
    fun z hz => (key z (by simp [hz])).trans (h2 z hz),
    fun z hz => (key z (by simp [hz])).trans (h3 z hz),
    fun z hz hr => (key z hz).symm ▸ h4 z hz hr, fun z hz hr hi => (key z hz).symm ▸ h5 z hz hr hi,
    fun z hz hr hi => (key z hz).symm ▸ h6 z hz hr hi⟩

/-- **The difference that does not wind.**  A triangle with the multiplicities of another one is
homotopic through triangles to one with its boundary, and the difference of these two disks does
not wind about the divisors of the points off the curves that miss its boundary value. -/
theorem exists_difference (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    {u u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
    (hu₀ : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u₀)
    (h : ∀ p, (∀ k, p ∉ range (a k)) → (∀ k, p ∉ range (b k)) → (∀ k, p ∉ range (c k)) →
      ∃ n, HasWindingAt p u n ∧ HasWindingAt p u₀ n) :
    ∃ (u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
      (hu' : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u')
      (hbd : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → u' z = u₀ z),
      (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b))
        (torus (range ∘ c)) x y v) = Quot.mk _ ⟨u', hu'⟩ ∧
      ∀ w, (∀ k, w ∉ range (a k)) → (∀ k, w ∉ range (b k)) → (∀ k, w ∉ range (c k)) →
        w ∉ SymmetricProductSpace.points (u₀ centre) →
        HasWindingAt w (differenceDisk u' u₀ hbd) 0 := by
  classical
  choose! f hf using h
  have hfam : ∀ i < 3, IsCurveFamily (triangleFamilies a b c i) := fun i hi => match i, hi with
    | 0, _ => ha
    | 1, _ => hc
    | 2, _ => hb
  have hlift : ∀ {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)},
      IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u →
      ∃ V : ℕ → Fin d → ℝ → ℝ, ∀ i < 3, IsBoundaryLift (triangleFamilies a b c i) u
        (triangleTimes i) (triangleTimes (i + 1)) (V i) := fun {u} hu => by
    have h1 := (isPolygonMap_of_isWhitneyTriangle (q := SymmetricProductSpace.mk)
      (a := a) (b := b) (c := c) hu).2
    have h2 : ∀ i, ∃ V, i < 3 → IsBoundaryLift (triangleFamilies a b c i) u
        (triangleTimes i) (triangleTimes (i + 1)) V := fun i => by
      by_cases hi : i < 3
      · obtain ⟨V, hV⟩ := exists_isBoundaryLift (hfam i hi) (h1 i hi)
        exact ⟨V, fun _ => hV⟩
      · exact ⟨fun _ _ => 0, fun h => absurd h hi⟩
    choose V hV using h2
    exact ⟨V, hV⟩
  obtain ⟨V, hV⟩ := hlift hu
  obtain ⟨W, hW⟩ := hlift hu₀
  -- a point of each curve off the two other families
  have hoff : ∀ i < 3, ∀ k, ∃ θ : ℝ, ∀ j < 3, j ≠ i → ∀ l,
      triangleFamilies a b c i k (Circle.exp θ) ∉ range (triangleFamilies a b c j l) := by
    intro i hi k
    match i, hi with
    | 0, _ =>
      obtain ⟨θ, h1, h2⟩ := HS.exists_angle_notMem_two hb ha hc hab hac k
      exact ⟨θ, fun j hj hne => match j, hj, hne with
        | 1, _, _ => h2
        | 2, _, _ => h1⟩
    | 1, _ =>
      obtain ⟨θ, h1, h2⟩ := HS.exists_angle_notMem_two ha hc hb (MOV.crosses_symm hac)
        (MOV.crosses_symm hbc) k
      exact ⟨θ, fun j hj hne => match j, hj, hne with
        | 0, _, _ => h1
        | 2, _, _ => h2⟩
    | 2, _ =>
      obtain ⟨θ, h1, h2⟩ := HS.exists_angle_notMem_two ha hb hc (MOV.crosses_symm hab) hbc k
      exact ⟨θ, fun j hj hne => match j, hj, hne with
        | 0, _, _ => h1
        | 1, _, _ => h2
        | 2, _, h => absurd rfl h⟩
  have hjump : ∀ {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {V : ℕ → Fin d → ℝ → ℝ},
      (∀ i < 3, IsBoundaryLift (triangleFamilies a b c i) u (triangleTimes i)
        (triangleTimes (i + 1)) (V i)) →
      (∀ p, (∀ k, p ∉ range (a k)) → (∀ k, p ∉ range (b k)) → (∀ k, p ∉ range (c k)) →
        HasWindingAt p u (f p)) →
      ∀ i < 3, ∀ k (θ : ℝ), (∀ j < 3, j ≠ i → ∀ l,
        triangleFamilies a b c i k (Circle.exp θ) ∉ range (triangleFamilies a b c j l)) →
      HasJump f (triangleFamilies a b c i k) θ
        (crossCount θ (V i k (triangleTimes i)) (V i k (triangleTimes (i + 1)))) :=
    fun hV hf i hi k θ hθ => hasJump_polygon (m := 3) (by omega) triangleTimes_le
      triangleTimes_three hfam hV
      (fun w hw => hf w (hw 0 (by omega)) (hw 2 (by omega)) (hw 1 (by omega))) hi k θ hθ
  have hends : ∀ i < 3, ∀ k, Circle.exp (V i k (triangleTimes i)) =
      Circle.exp (W i k (triangleTimes i)) ∧ Circle.exp (V i k (triangleTimes (i + 1))) =
      Circle.exp (W i k (triangleTimes (i + 1))) := by
    intro i hi k
    have h1 := (isPolygonMap_of_isWhitneyTriangle (q := SymmetricProductSpace.mk)
      (a := a) (b := b) (c := c) hu).1
    have h2 := (isPolygonMap_of_isWhitneyTriangle (q := SymmetricProductSpace.mk)
      (a := a) (b := b) (c := c) hu₀).1
    have hle := triangleTimes_le i hi
    exact ⟨congrFun ((isClosedEmbedding_mk_curves (hfam i hi)).injective
        ((((hV i hi).2 _ (left_mem_Icc.2 hle)).trans (h1 i hi.le)).trans
          (((hW i hi).2 _ (left_mem_Icc.2 hle)).trans (h2 i hi.le)).symm)) k,
      congrFun ((isClosedEmbedding_mk_curves (hfam i hi)).injective
        ((((hV i hi).2 _ (right_mem_Icc.2 hle)).trans (h1 (i + 1) hi)).trans
          (((hW i hi).2 _ (right_mem_Icc.2 hle)).trans (h2 (i + 1) hi)).symm)) k⟩
  obtain ⟨u', hu', hh, hbd⟩ := exists_homotopicWith_eq_on_circle ha hb hc hu hu₀ hV hW
    fun i hi k => by
      obtain ⟨θ, hθ⟩ := hoff i hi k
      refine HS.sub_eq_of_crossCount (θ := θ) (hends i hi k).1 (hends i hi k).2 ?_
      exact (hjump hV (fun p h1 h2 h3 => (hf p h1 h2 h3).1) i hi k θ hθ).unique
        (hjump hW (fun p h1 h2 h3 => (hf p h1 h2 h3).2) i hi k θ hθ)
  refine ⟨u', hu', hbd, Quot.sound hh, fun w h1 h2 h3 hw => ?_⟩
  have hw' : HasWindingAt w u' (f w) := hasDiscWinding_of_homotopicWith h1 h2 h3 hh
    (hf w h1 h2 h3).1
  have := hasWindingAt_differenceDisk (h := hbd) hw hw' (hf w h1 h2 h3).2
  rwa [sub_self] at this

/-- **The multiplicities determine the class.**  For tuples of three or more points of a closed
surface, and for those of at least twice as many points as the genus, two classes of triangles
between the tori of three crossing families of curves with the same vertices and the same
multiplicities at the points off the curves are equal. -/
theorem eq_of_isTriangleMultiplicity {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    (hd : 3 ≤ d ∨ 0 < d ∧ 2 * g ≤ d)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    {ψ ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
    (h : ∀ p, (∀ k, p ∉ range (a k)) → (∀ k, p ∉ range (b k)) → (∀ k, p ∉ range (c k)) →
      ∃ n, IsTriangleMultiplicity p ψ n ∧ IsTriangleMultiplicity p ψ' n) : ψ = ψ' := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep ψ
  obtain ⟨⟨u₀, hu₀⟩, rfl⟩ := Quot.exists_rep ψ'
  obtain ⟨u', hu', hbd, e, h0⟩ := exists_difference ha hb hc hab hbc hac hu hu₀
    fun p h1 h2 h3 => (h p h1 h2 h3).imp fun n hn =>
      ⟨(isTriangleMultiplicity_mk_iff h1 h2 h3 hu).1 hn.1,
        (isTriangleMultiplicity_mk_iff h1 h2 h3 hu₀).1 hn.2⟩
  obtain ⟨w, hw, h1, h2, h3⟩ := exists_notMem_curves ha hb hc
    (SymmetricProductSpace.points (u₀ centre)).finite_toSet
  have := hS.connectedSpace
  rw [e]
  refine triangleClass_eq_of_homotopicRel hu' hu₀ (homotopicRel_of_differenceDisk
    (DomainDetermines.homotopicRel_const_of_hasWindingAt_zero hS ?_ ?_ hw _
      (fun z hz => differenceDisk_of_norm_eq_one hz) (h0 w h1 h2 h3 hw)))
  · omega
  · omega

end FurtherTheory
