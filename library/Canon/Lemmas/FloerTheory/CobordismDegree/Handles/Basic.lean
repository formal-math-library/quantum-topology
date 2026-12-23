/-
Disjoint two-handles attached to a closed subset of an oriented four-manifold.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Square.Periods

/-!
# Two-handles of a four-manifold

`IsTwoHandles o C h` says that a four-manifold is a closed subset `C` with finitely many disjoint
two-handles `h j : D² × D² → X`, attached along `S¹ × D²`.  The trace of a framed link has this form
with `C` a cylinder; the file proves what follows from the form alone.

## Main definitions

* `FloerTheory.CobordismDegree.IsTwoHandles`: the handles.
* `FloerTheory.CobordismDegree.middlesCompl`: the complement of the middle discs `0 × D²`.
-/

open Set Metric Filter Topology AlgebraicTopology
open FloerTheory.NegativeDefinite.TraceSquare
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.CobordismDegree

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {n : ℕ}

/-- The maps `h j` are disjoint two-handles `D² × D²` of the oriented four-manifold `X`, attached
to the closed set `C` along `S¹ × D²`: the set `C` is the complement of the handles without their
attaching parts, the parts `D² × S¹` are in the boundary of `X`, and the handles are positively
oriented by their four coordinates. -/
structure IsTwoHandles (o : Manifold.Orientation (𝓡∂ 4) X) (C : Set X)
    (h : Fin n → Plane × Plane → X) : Prop where
  /-- The set to which the handles are attached is closed. -/
  isClosed : IsClosed C
  /-- The handles are continuous. -/
  continuousOn : ∀ j, ContinuousOn (h j) fullHandle
  /-- The handles are disjointly embedded. -/
  eq_of_eq : ∀ i j, ∀ p ∈ fullHandle, ∀ q ∈ fullHandle, h i p = h j q → i = j ∧ p = q
  /-- Off the set `C` there are the handles without their attaching parts. -/
  compl_eq : Cᶜ = ⋃ j, h j '' openHandle
  /-- The outer parts are in the boundary. -/
  isBoundaryPoint : ∀ j, ∀ q ∈ fullHandle, ‖q.2‖ = 1 → (𝓡∂ 4).IsBoundaryPoint (h j q)
  /-- The inner points are interior. -/
  isInteriorPoint : ∀ j, ∀ q ∈ ball (0 : Plane) 1 ×ˢ ball (0 : Plane) 1,
    (𝓡∂ 4).IsInteriorPoint (h j q)
  /-- The handles are positively oriented. -/
  hasLocalSign : ∀ j x, planes x ∈ ball (0 : Plane) 1 ×ˢ ball (0 : Plane) 1 →
    o.HasLocalSign (fun x => h j (planes x)) x 1

variable {o : Manifold.Orientation (𝓡∂ 4) X} {C : Set X} {h : Fin n → Plane × Plane → X}

/-- The complement of the middle discs `0 × D²` of the handles. -/
def middlesCompl (h : Fin n → Plane × Plane → X) : Set X :=
  (⋃ j, h j '' ({0} ×ˢ closedBall (0 : Plane) 1))ᶜ

namespace IsTwoHandles

/-- One handle as a map. -/
def handleMap (H : IsTwoHandles o C h) (j : Fin n) : C(↥fullHandle, X) :=
  ⟨fun q => h j q, (H.continuousOn j).domRestrict⟩

/-- A handle is embedded. -/
theorem handleMap_injective (H : IsTwoHandles o C h) (j : Fin n) :
    Function.Injective (H.handleMap j) :=
  fun p q e => Subtype.ext (H.eq_of_eq j j p p.2 q q.2 e).2

/-- All handles as one map. -/
def handlesMap (H : IsTwoHandles o C h) : C(Fin n × ↥fullHandle, X) :=
  ⟨fun q => h q.1 q.2, continuous_prod_of_discrete_left.2 fun j => (H.handleMap j).continuous⟩

/-- The handles are closed and disjoint from one another. -/
theorem isClosedEmbedding_handlesMap [T2Space X] (H : IsTwoHandles o C h) :
    IsClosedEmbedding H.handlesMap := by
  have : CompactSpace ↥fullHandle := isCompact_iff_compactSpace.1
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  refine H.handlesMap.continuous.isClosedEmbedding fun p q e => ?_
  obtain ⟨h1, h2⟩ := H.eq_of_eq p.1 q.1 p.2 p.2.2 q.2 q.2.2 e
  exact Prod.ext h1 (Subtype.ext h2)

/-- A point of a handle is in the set to which it is attached when its first vector is a unit
vector. -/
theorem mem_iff (H : IsTwoHandles o C h) (j : Fin n) {q : Plane × Plane} (hq : q ∈ fullHandle) :
    h j q ∈ C ↔ ‖q.1‖ = 1 := by
  rw [← not_iff_not, ← mem_compl_iff, H.compl_eq, mem_iUnion]
  constructor
  · rintro ⟨i, p, hp, e⟩
    obtain ⟨rfl, rfl⟩ := H.eq_of_eq i j p (openHandle_subset hp) q hq e
    exact (mem_ball_zero_iff.1 hp.1).ne
  · exact fun h1 => ⟨j, q, ⟨mem_ball_zero_iff.2
      (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hq.1) h1), hq.2⟩, rfl⟩

/-- Every point is in the set or in a handle. -/
theorem mem_or_mem_range (H : IsTwoHandles o C h) (x : X) : x ∈ C ∨ x ∈ range H.handlesMap := by
  by_cases hx : x ∈ C
  · exact Or.inl hx
  · rw [← mem_compl_iff, H.compl_eq, mem_iUnion] at hx
    obtain ⟨j, q, hq, rfl⟩ := hx
    exact Or.inr ⟨(j, ⟨q, openHandle_subset hq⟩), rfl⟩

/-- A point of a handle off its middle disc is off all middle discs. -/
theorem mem_middlesCompl (H : IsTwoHandles o C h) (j : Fin n) {q : Plane × Plane}
    (hq : q ∈ fullHandle) (h0 : q.1 ≠ 0) : h j q ∈ middlesCompl h := by
  intro hm
  obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 hm
  obtain ⟨rfl, rfl⟩ := H.eq_of_eq i j p
    ⟨hp.1.symm ▸ mem_closedBall_self zero_le_one, hp.2⟩ q hq e
  exact h0 hp.1

/-- The set to which the handles are attached is off the middle discs. -/
theorem subset_middlesCompl (H : IsTwoHandles o C h) : C ⊆ middlesCompl h := by
  intro x hx hm
  obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hm
  have h1 := (H.mem_iff i ⟨hp.1.symm ▸ mem_closedBall_self zero_le_one, hp.2⟩).1 hx
  rw [show p.1 = 0 from hp.1, norm_zero] at h1
  exact zero_ne_one h1

/-- The complement of the middle discs is open. -/
theorem isOpen_middlesCompl [T2Space X] (H : IsTwoHandles o C h) : IsOpen (middlesCompl h) := by
  refine (isClosed_iUnion_of_finite fun j => IsCompact.isClosed ?_).isOpen_compl
  exact (isCompact_singleton.prod (isCompact_closedBall _ _)).image_of_continuousOn
    ((H.continuousOn j).mono (prod_mono
      (singleton_subset_iff.2 (mem_closedBall_self zero_le_one)) subset_rfl))

end IsTwoHandles

end FloerTheory.CobordismDegree

end
