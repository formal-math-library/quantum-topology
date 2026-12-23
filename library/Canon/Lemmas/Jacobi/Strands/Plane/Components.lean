/-
Diagrams with several parts on a plane of feet.
-/
import Canon.Lemmas.Jacobi.Strands.Plane.MergeValue
import Canon.Lemmas.Jacobi.Strands.Plane.Order
import Canon.Lemmas.Jacobi.Invariance.InsertBlock

/-!
# Parts of a diagram on a plane of feet

A part is a set of vertices that the edges do not leave.  Three parts with legs move vertically on
their own, so no line has a jump.

## Main definitions and results

* `Jacobi.Strands.IsPart`: a set of vertices that the edges do not leave.
* `Jacobi.Strands.endValue_eq_zero_of_unlinked`: three parts with legs.
* `Jacobi.Strands.exists_insertBlock_part`: a diagram with a part is the union of two.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set
open scoped Classical

noncomputable section

namespace Jacobi.Strands

open Diagram

variable {t s n : ℕ} (p v w : Feet n) (col : Fin s → Fin n) (D : Diagram (Fin t) (Fin s))
  (T : Finset (HalfEdge (Fin t) (Fin s))) (Φ : (LegPair col → SignType) → ℝ)
  (ψ : PlaneCoord t s → ℝ)

/-- A set of vertices that the edges do not leave. -/
def IsPart (S : Finset (Fin t ⊕ Fin s)) : Prop :=
  ∀ h, vertexOf h ∈ S → vertexOf (D.pair h) ∈ S

variable {D}

/-- The vertices linked to a vertex form a part. -/
theorem isPart_linked (a : Fin t ⊕ Fin s) :
    IsPart D (Finset.univ.filter fun b => D.Linked a b) := fun h hh => by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
  exact hh.trans (D.linked_pair h)

/-- The coordinates of the move that lifts each vertex by the amount given to it. -/
def liftVector (μ : Fin t ⊕ Fin s → ℝ) : PlaneCoord t s :=
  Sum.elim (Sum.elim (fun x => if x.2 = 2 then μ (Sum.inl x.1) else 0) fun l => μ (Sum.inr l)) 0

/-- A lift moves the third coordinate of a point only. -/
theorem linear_planePoint_liftVector (μ : Fin t ⊕ Fin s → ℝ) (a : Fin t ⊕ Fin s) (i : Fin 3) :
    (planePoint p v w col a i).linear (liftVector μ) = if i = 2 then μ a else 0 := by
  rcases a with a | l
  · simp [planePoint, planeCoordinate, liftVector]
  · fin_cases i <;> simp [planePoint, footMap, planeCoordinate, liftVector]

/-- A lift by an amount that is constant on edges keeps their differences. -/
theorem linear_planeDiff_liftVector {μ : Fin t ⊕ Fin s → ℝ}
    (hμ : ∀ h, μ (vertexOf (D.pair h)) = μ (vertexOf h)) (h : HalfEdge (Fin t) (Fin s))
    (i : Fin 3) : (planeDiff p v w col D h i).linear (liftVector μ) = 0 := by
  simp [planeDiff, linear_planePoint_liftVector, hμ]

/-- With three legs no two of which are linked every rate is zero. -/
theorem constraintRate_eq_zero_of_unlinked {l₁ l₂ l₃ : Fin s}
    (h₁₂ : ¬D.Linked (Sum.inr l₁) (Sum.inr l₂)) (h₁₃ : ¬D.Linked (Sum.inr l₁) (Sum.inr l₃))
    (h₂₃ : ¬D.Linked (Sum.inr l₂) (Sum.inr l₃)) (u : HalfEdge (Fin t) (Fin s) → ℝ)
    (c : Constraint t col) : constraintRate p v w col D T u c = 0 := by
  set S := planeSystem p v w col D T
  set C := planeConstraint p v w col D c
  rw [constraintRate, LineSystem.linear_direction]
  let L : Fin 3 → Fin s := ![l₁, l₂, l₃]
  have hL : ∀ i j, D.Linked (Sum.inr (L i)) (Sum.inr (L j)) → i = j := by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      first
        | rfl
        | exact absurd h h₁₂
        | exact absurd h h₁₃
        | exact absurd h h₂₃
        | exact absurd h.symm h₁₂
        | exact absurd h.symm h₁₃
        | exact absurd h.symm h₂₃
  let μ : Fin 3 → Fin t ⊕ Fin s → ℝ := fun i a => if D.Linked (Sum.inr (L i)) a then 1 else 0
  have hμ : ∀ i h, μ i (vertexOf (D.pair h)) = μ i (vertexOf h) := fun i h =>
    if_congr ⟨fun e => e.trans (D.linked_pair h).symm, fun e => e.trans (D.linked_pair h)⟩ rfl rfl
  let g : (Fin 3 → ℝ) →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun α => (∑ i, α i * S.norm.linear (liftVector (μ i)),
        ∑ i, α i * C.linear (liftVector (μ i)))
      map_add' := fun α β => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r α => by simp [mul_assoc, Finset.mul_sum] }
  obtain ⟨α, hα, hα0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := g) (by simp))
  obtain ⟨hn, hc⟩ : (∑ i, α i * S.norm.linear (liftVector (μ i))) = 0 ∧
      (∑ i, α i * C.linear (liftVector (μ i))) = 0 :=
    Prod.mk.injEq .. ▸ LinearMap.mem_ker.1 hα
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨∑ i, α i • liftVector (μ i), fun h0 => hα0 ?_,
    funext fun r => ?_⟩
  · funext j
    have := congrFun h0 (Sum.inl (Sum.inr (L j)))
    rw [Finset.sum_apply, Finset.sum_eq_single j] at this
    · simpa [liftVector, μ, Linked.refl] using this
    · intro i _ hi
      have hn : ¬D.Linked (Sum.inr (L i)) (Sum.inr (L j)) := fun e => hi (hL i j e)
      simp [liftVector, μ, hn]
    · simp
  · have key := fun (f : PlaneCoord t s →ᵃ[ℝ] ℝ) =>
      (map_sum f.linear (fun i => α i • liftVector (μ i)) Finset.univ).trans
        (Finset.sum_congr rfl fun i _ => (map_smul f.linear (α i) _).trans (smul_eq_mul _ _))
    rw [LineSystem.borderedMatrix, SlopeSystem.matrix_mulVec, key, key]
    rcases r with h | r
    · simp [LineSystem.bordered, planeSystem_num, planeSystem_den,
        linear_planeDiff_liftVector p v w col (hμ _)]
    · fin_cases r
      · simpa [LineSystem.bordered, LineSystem.extendSlopes] using hn
      · simpa [LineSystem.bordered, LineSystem.extendSlopes] using hc

/-- **Three legs no two of which are linked: the end value is zero.** -/
theorem endValue_eq_zero_of_unlinked {l₁ l₂ l₃ : Fin s}
    (h₁₂ : ¬D.Linked (Sum.inr l₁) (Sum.inr l₂)) (h₁₃ : ¬D.Linked (Sum.inr l₁) (Sum.inr l₃))
    (h₂₃ : ¬D.Linked (Sum.inr l₂) (Sum.inr l₃)) : endValue p v w col D T Φ ψ = 0 := by
  simp [endValue, endDensity, endTerm,
    constraintRate_eq_zero_of_unlinked p v w col T h₁₂ h₁₃ h₂₃]

/-- A small loop: the end value is zero. -/
theorem endValue_eq_zero_of_not_isLoopFree (h : ¬D.IsLoopFree) :
    endValue p v w col D T Φ ψ = 0 := by
  obtain ⟨x, hx⟩ : ∃ x, vertexOf (D.pair x) = vertexOf x :=
    not_forall_not.1 h
  simp [endValue, endDensity, endTerm_eq_zero_of_loop p v w col D T Φ ψ hx]

/-- The weight of the class of a diagram that is not leg-linked. -/
theorem endValue_orderWeight_eq_zero
    (f : TangleSpace ℝ (fun _ : Fin n => SiteKind.interval) →ₗ[ℝ] ℝ) (h : ¬D.IsLegLinked) :
    endValue p v w col D T (orderWeight D col f) ψ = 0 := by
  simp [endValue, endDensity, endTerm, jump, orientedWeight, orderWeight, orderClass, h]

/-- A diagram with a part is the union of two. -/
theorem exists_insertBlock_part {t₁ t₂ k s₂ : ℕ} (e : Fin t₁ ⊕ Fin t₂ ≃ Fin t)
    (b : Fin k ⊕ Fin s₂ ≃ Fin s)
    (hD : IsPart D ((Finset.univ.map (Function.Embedding.inl.trans e.toEmbedding)).disjSum
      (Finset.univ.map (Function.Embedding.inl.trans b.toEmbedding)))) :
    ∃ D₁ D₂, Invariance.insertBlock e b D₁ D₂ = D :=
  Invariance.exists_insertBlock_of_forall e b hD

section Union

variable {t₁ t₂ k s₂ : ℕ} (e : Fin t₁ ⊕ Fin t₂ ≃ Fin t) (b : Fin k ⊕ Fin s₂ ≃ Fin s)
  (D₁ : Diagram (Fin t₁) (Fin k)) (D₂ : Diagram (Fin t₂) (Fin s₂))

/-- Linkedness in an inserted diagram. -/
theorem linked_insertBlock_iff (x y : (Fin t₁ ⊕ Fin t₂) ⊕ (Fin k ⊕ Fin s₂)) :
    (Invariance.insertBlock e b D₁ D₂).Linked (Sum.map e b x) (Sum.map e b y) ↔
      (D₁.sum D₂).Linked x y := by
  refine ⟨fun h => ?_, fun h => h.map_equiv e b⟩
  have h' := h.map_equiv e.symm b.symm
  have he : (TangleDiagram.halfEdgeEquiv e b).trans (TangleDiagram.halfEdgeEquiv e.symm b.symm) =
      Equiv.refl (HalfEdge (Fin t₁ ⊕ Fin t₂) (Fin k ⊕ Fin s₂)) := by
    ext x; rcases x with ⟨v, i⟩ | l <;> simp
  rw [Invariance.insertBlock, map_map, he, map_refl] at h'
  simpa using h'

/-- Linkedness in the first diagram. -/
theorem connected_left_iff (a c : Fin t₁ ⊕ Fin k) :
    (Invariance.insertBlock e b D₁ D₂).Linked (Sum.map (e ∘ Sum.inl) (b ∘ Sum.inl) a)
        (Sum.map (e ∘ Sum.inl) (b ∘ Sum.inl) c) ↔ D₁.Linked a c := by
  rw [← Sum.map_map, ← Sum.map_map, linked_insertBlock_iff]
  refine ⟨fun h => ?_, fun h => h.sum_inl D₂⟩
  obtain ⟨z, hz, haz⟩ := Invariance.exists_of_linked_sum_inl h
  rwa [(Function.Injective.sumMap Sum.inl_injective Sum.inl_injective) hz]

/-- Linkedness in the second diagram. -/
theorem connected_right_iff (a c : Fin t₂ ⊕ Fin s₂) :
    (Invariance.insertBlock e b D₁ D₂).Linked (Sum.map (e ∘ Sum.inr) (b ∘ Sum.inr) a)
        (Sum.map (e ∘ Sum.inr) (b ∘ Sum.inr) c) ↔ D₂.Linked a c := by
  rw [← Sum.map_map, ← Sum.map_map, linked_insertBlock_iff]
  refine ⟨fun h => ?_, fun h => h.sum_inr D₁⟩
  obtain ⟨z, hz, haz⟩ := Invariance.exists_of_linked_sum_inr h
  rwa [(Function.Injective.sumMap Sum.inr_injective Sum.inr_injective) hz]

/-- No vertex of the first diagram is linked to one of the second. -/
theorem not_linked_left_right (a : Fin t₁ ⊕ Fin k) (c : Fin t₂ ⊕ Fin s₂) :
    ¬(Invariance.insertBlock e b D₁ D₂).Linked (Sum.map (e ∘ Sum.inl) (b ∘ Sum.inl) a)
        (Sum.map (e ∘ Sum.inr) (b ∘ Sum.inr) c) := by
  rw [← Sum.map_map, ← Sum.map_map, linked_insertBlock_iff]
  intro h
  obtain ⟨z, hz, -⟩ := Invariance.exists_of_linked_sum_inl h
  rcases z with z | z <;> rcases c with c | c <;> simp at hz

end Union

end Jacobi.Strands

end
