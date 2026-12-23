/-
The piece of a sum with `S¹ × S²`.
-/
import Canon.HeegaardFloer.AbsoluteGrading
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Frames.System
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.Carrier
import Canon.Lemmas.HeegaardFloer.DiagramClasses

/-!
# The piece of a one-handle sum

A diagram `D'` that is the sum of `D` with the diagram of `S¹ × S²` comes with a map carrying the
surface of `D` less the two feet of the handle onto that of `D'` less a compact piece that holds
the two new circles and meets no other circle; no component of the surface less one of the new
circles stays in the piece, and the new circles cross transversally in two points.

## Main definitions

* `FloerTheory.AbsoluteGrading.IsHandlePiece D D' f a b p q K`: the feet and the piece.

## Main results

* `FloerTheory.AbsoluteGrading.exists_isHandlePiece`: every one-handle sum has them.
* `FloerTheory.AbsoluteGrading.IsHandlePiece.isAttachingFamily_lower`: carried systems.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}
  {Y' : Type} [TopologicalSpace Y'] [T2Space Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {o' : Manifold.Orientation (𝓡 3) Y'}
  {D : AnalyticDiagram o} {D' : AnalyticDiagram o'}
  {f : OpenPartialHomeomorph D.Surface D'.Surface} {a b : Fin (D'.genus + 1 - 1)}

/-- The points `p`, `q` of the region of the basepoint are the feet and `K` is the piece of the
handle of the sum of `D` with `S¹ × S²` whose new circles are `a` and `b`. -/
structure IsHandlePiece (D : AnalyticDiagram o) (D' : AnalyticDiagram o')
    (f : OpenPartialHomeomorph D.Surface D'.Surface) (a b : Fin (D'.genus + 1 - 1))
    (p q : D.Surface) (K : Set D'.Surface) : Prop where
  /-- The map carries the surface less the feet onto the surface less the piece. -/
  isCarrier : IsCarrier f {p, q} K
  /-- The first foot is in the region of the basepoint. -/
  fst_mem : p ∈ connectedComponentIn (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)ᶜ
    D.basepoint
  /-- The second foot is in the region of the basepoint. -/
  snd_mem : q ∈ connectedComponentIn (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)ᶜ
    D.basepoint
  /-- The feet are distinct. -/
  ne : p ≠ q
  /-- The basepoint is no foot. -/
  basepoint_notMem : D.basepoint ∉ ({p, q} : Set D.Surface)
  /-- The basepoint is carried to the basepoint. -/
  map_basepoint : f D.basepoint = D'.basepoint
  /-- The new lower circle lies in the piece. -/
  lower_subset : range (D'.lower a) ⊆ K
  /-- The new upper circle lies in the piece. -/
  upper_subset : range (D'.upper b) ⊆ K
  /-- The lower circles are the carried ones and the new one. -/
  circleSet_lower : Manifold3.circleSet D'.lower =
    f '' Manifold3.circleSet D.lower ∪ range (D'.lower a)
  /-- The upper circles are the carried ones and the new one. -/
  circleSet_upper : Manifold3.circleSet D'.upper =
    f '' Manifold3.circleSet D.upper ∪ range (D'.upper b)

/-- The circles of one side of a sum, read from the equation of their ranges. -/
theorem circleSet_eq_of_range_eq {X X' : Type*} {m n : ℕ} {g' : Fin m → Circle → X'}
    {g : Fin n → Circle → X} {a : Fin m} {φ : X → X'}
    (h : range (range ∘ g') = insert (range (g' a)) (range fun i => range (φ ∘ g i))) :
    Manifold3.circleSet g' = φ '' Manifold3.circleSet g ∪ range (g' a) := by
  rw [Manifold3.circleSet, Manifold3.circleSet, ← sUnion_range]
  change ⋃₀ range (range ∘ g') = _
  rw [h, sUnion_insert, sUnion_range, image_iUnion, union_comm]
  simp only [range_comp]

/-- The feet are off the circles of the diagram. -/
theorem notMem_circles_of_mem_region {p : D.Surface}
    (hp : p ∈ connectedComponentIn (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)ᶜ
      D.basepoint) :
    p ∉ Manifold3.circleSet D.lower ∧ p ∉ Manifold3.circleSet D.upper :=
  ⟨fun h => connectedComponentIn_subset _ _ hp (Or.inl h),
    fun h => connectedComponentIn_subset _ _ hp (Or.inr h)⟩

/-- **The piece of a one-handle sum.** -/
theorem exists_isHandlePiece (h : IsOneHandleSum D D' f a b) :
    ∃ p q K, IsHandlePiece D D' f a b p q K := by
  obtain ⟨-, -, -, ⟨p, q, K, hne, hp, hq, hKc, -, hab, hsrc, htgt⟩, hb₀, hbz, hfs, hfs', hor,
    hl, hu⟩ := h
  exact ⟨p, q, K,
    { isCarrier := ⟨(finite_singleton q).insert p, hKc, hsrc, htgt, hfs, hfs', hor⟩
      fst_mem := hp
      snd_mem := hq
      ne := hne
      basepoint_notMem := fun e => absurd e (by rwa [hsrc] at hb₀)
      map_basepoint := hbz
      lower_subset := subset_union_left.trans hab
      upper_subset := subset_union_right.trans hab
      circleSet_lower := circleSet_eq_of_range_eq hl
      circleSet_upper := circleSet_eq_of_range_eq hu }⟩

namespace IsHandlePiece

variable {p q : D.Surface} {K : Set D'.Surface} (h : IsHandlePiece D D' f a b p q K)
include h

/-- The feet are off the lower circles. -/
theorem disjoint_lower : Disjoint (Manifold3.circleSet D.lower) {p, q} := by
  simp [(notMem_circles_of_mem_region h.fst_mem).1, (notMem_circles_of_mem_region h.snd_mem).1]

/-- The feet are off the upper circles. -/
theorem disjoint_upper : Disjoint (Manifold3.circleSet D.upper) {p, q} := by
  simp [(notMem_circles_of_mem_region h.fst_mem).2, (notMem_circles_of_mem_region h.snd_mem).2]

/-- The piece is off the basepoint of the sum. -/
theorem basepoint_notMem_piece : D'.basepoint ∉ K :=
  h.map_basepoint ▸ h.isCarrier.apply_notMem h.basepoint_notMem

/-- No component off the new lower circle stays in the piece. -/
theorem not_component_subset_lower :
    ∀ x ∈ K \ range (D'.lower a), ¬ connectedComponentIn (range (D'.lower a))ᶜ x ⊆ K :=
  fun _ hx => IsCarrier.not_connectedComponentIn_subset
    (isPointedSystem_lower D').isConnected_compl.isPreconnected
    (subset_iUnion (fun i => range (D'.lower i)) a)
    (by
      rw [h.circleSet_lower, union_inter_distrib_right,
        (h.isCarrier.disjoint_image h.disjoint_lower).inter_eq, empty_union]
      exact inter_subset_left)
    (fun hw => (mem_iUnion.1 hw).elim (isPointedSystem_lower D').notMem)
    h.basepoint_notMem_piece hx

/-- No component off the new upper circle stays in the piece. -/
theorem not_component_subset_upper :
    ∀ x ∈ K \ range (D'.upper b), ¬ connectedComponentIn (range (D'.upper b))ᶜ x ⊆ K :=
  fun _ hx => IsCarrier.not_connectedComponentIn_subset
    (isPointedSystem_upper D').isConnected_compl.isPreconnected
    (subset_iUnion (fun i => range (D'.upper i)) b)
    (by
      rw [h.circleSet_upper, union_inter_distrib_right,
        (h.isCarrier.disjoint_image h.disjoint_upper).inter_eq, empty_union]
      exact inter_subset_left)
    (fun hw => (mem_iUnion.1 hw).elim (isPointedSystem_upper D').notMem)
    h.basepoint_notMem_piece hx

/-- Attaching circles off the feet, carried, with the new lower circle, are attaching circles. -/
theorem isAttachingFamily_lower {d : ℕ} {g : Fin d → Circle → D.Surface}
    (hg : IsAttachingFamily g D.basepoint) (hgP : Disjoint (Manifold3.circleSet g) {p, q}) :
    IsAttachingFamily (Fin.cons (D'.lower a) fun i => f ∘ g i : Fin (d + 1) → Circle → D'.Surface)
      D'.basepoint :=
  h.map_basepoint ▸ h.isCarrier.isAttachingFamily_cons hg hgP h.basepoint_notMem
    ((isPointedSystem_lower D').isSmoothEmbedding a) h.lower_subset h.not_component_subset_lower

/-- Attaching circles off the feet, carried, with the new upper circle, are attaching circles. -/
theorem isAttachingFamily_upper {d : ℕ} {g : Fin d → Circle → D.Surface}
    (hg : IsAttachingFamily g D.basepoint) (hgP : Disjoint (Manifold3.circleSet g) {p, q}) :
    IsAttachingFamily (Fin.cons (D'.upper b) fun i => f ∘ g i : Fin (d + 1) → Circle → D'.Surface)
      D'.basepoint :=
  h.map_basepoint ▸ h.isCarrier.isAttachingFamily_cons hg hgP h.basepoint_notMem
    ((isPointedSystem_upper D').isSmoothEmbedding b) h.upper_subset h.not_component_subset_upper

omit h in
/-- The new circles cross transversally. -/
theorem crossingSign_ne_zero {s t : Circle} (hst : D'.lower a s = D'.upper b t) :
    crossingSign (D'.lower a) (D'.upper b) s t ≠ 0 := by
  obtain ⟨-, -, hX⟩ := DiagramClasses.isCurveFamily_and_crosses D'.isDiagram
    (a := D'.lower) (b := D'.upper) fun _ _ => ⟨rfl, rfl⟩
  rcases lt_or_gt_of_ne (hX a b s t hst) with h' | h'
  · rw [crossingSign, sign_neg h']; decide
  · rw [crossingSign, sign_pos h']; decide

end IsHandlePiece

end FloerTheory.AbsoluteGrading
