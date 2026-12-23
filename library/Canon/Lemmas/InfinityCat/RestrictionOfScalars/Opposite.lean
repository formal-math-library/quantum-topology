import Canon.InfinityCat.Conservative
import Canon.InfinityCat.OppositeEdge
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.MappingSpaces.Opposite
import Canon.Lemmas.InfinityCat.RelativeAdjoint.Initial

/-!
# Invertible transformations and opposite simplicial sets

An edge is invertible exactly when it is so in the opposite simplicial set.  Hence the opposite
of a conservative map is conservative and the opposites of naturally equivalent maps are
naturally equivalent, in the reverse order.

## Main results

* `InfinityCat.isInvertibleEdge_opEdge_iff`
* `InfinityCat.IsConservative.op`
* `InfinityCat.AreNaturallyEquivalent.op`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X Y : SSet.{u}} {x y z : X _⦋0⦌}

/-- A triangle of the opposite with the reversed edges gives a triangle. -/
theorem nonempty_compStruct_opEdge_iff (a : Edge x y) (b : Edge y z) (c : Edge x z) :
    Nonempty (Edge.CompStruct (opEdge b) (opEdge a) (opEdge c)) ↔
      Nonempty (Edge.CompStruct a b c) := by
  refine ⟨fun ⟨t⟩ => ⟨Edge.CompStruct.mk (opObjEquiv t.simplex) ?_ ?_ ?_⟩,
    fun ⟨t⟩ => ⟨Edge.CompStruct.mk (opObjEquiv.symm t.simplex) ?_ ?_ ?_⟩⟩
  · rw [δ_opObjEquiv]; exact congrArg opObjEquiv t.d₀
  · rw [δ_opObjEquiv]; exact congrArg opObjEquiv t.d₂
  · rw [δ_opObjEquiv]; exact congrArg opObjEquiv t.d₁
  · rw [op_δ]; exact congrArg opObjEquiv.symm t.d₀
  · rw [op_δ]; exact congrArg opObjEquiv.symm t.d₂
  · rw [op_δ]; exact congrArg opObjEquiv.symm t.d₁

/-- The opposite of a degenerate edge is degenerate. -/
theorem opEdge_id (x : X _⦋0⦌) : opEdge (Edge.id x) = Edge.id (opObjEquiv.symm x) :=
  Edge.ext ((op_σ X 0 (opObjEquiv.symm x)).symm)

/-- An edge is invertible exactly when its opposite is. -/
theorem isInvertibleEdge_opEdge_iff (f : Edge x y) :
    IsInvertibleEdge (opEdge f) ↔ IsInvertibleEdge f := by
  constructor
  · rintro ⟨g, l, hg, hl⟩
    let back : Edge (opObjEquiv.symm x : X.op _⦋0⦌) (opObjEquiv.symm y) → Edge y x := fun e =>
      Edge.mk (opObjEquiv e.edge)
        ((δ_opObjEquiv X 1 e.edge).trans (congrArg opObjEquiv e.tgt_eq))
        ((δ_opObjEquiv X 0 e.edge).trans (congrArg opObjEquiv e.src_eq))
    have h : ∀ e, opEdge (back e) = e := fun e => Edge.ext rfl
    refine ⟨back l, back g, (nonempty_compStruct_opEdge_iff _ _ _).1 ?_,
      (nonempty_compStruct_opEdge_iff _ _ _).1 ?_⟩
    · rw [h, opEdge_id]; exact hl
    · rw [h, opEdge_id]; exact hg
  · rintro ⟨g, l, hg, hl⟩
    refine ⟨opEdge l, opEdge g, ?_, ?_⟩
    · rw [← opEdge_id]; exact (nonempty_compStruct_opEdge_iff _ _ _).2 hl
    · rw [← opEdge_id]; exact (nonempty_compStruct_opEdge_iff _ _ _).2 hg

/-- Every edge of the opposite is the opposite of an edge. -/
theorem exists_opEdge_eq {x y : X.op _⦋0⦌} (e : Edge x y) :
    ∃ f : Edge (opObjEquiv y) (opObjEquiv x), opEdge f = e :=
  ⟨Edge.mk (opObjEquiv e.edge) ((δ_opObjEquiv X 1 e.edge).trans (congrArg opObjEquiv e.tgt_eq))
    ((δ_opObjEquiv X 0 e.edge).trans (congrArg opObjEquiv e.src_eq)), Edge.ext rfl⟩

/-- The opposite of a conservative map is conservative. -/
theorem IsConservative.op {U : X ⟶ Y} (hU : IsConservative U) :
    IsConservative (opFunctor.map U) := by
  intro x y e he
  obtain ⟨f, rfl⟩ := exists_opEdge_eq e
  exact (isInvertibleEdge_opEdge_iff f).2 (hU f ((isInvertibleEdge_opEdge_iff (f.map U)).1 he))

/-- The opposites of naturally equivalent maps are naturally equivalent, in the reverse order. -/
theorem AreNaturallyEquivalent.op {f g : X ⟶ Y} (h : AreNaturallyEquivalent f g) :
    AreNaturallyEquivalent (opFunctor.map g) (opFunctor.map f) := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  refine ⟨opCylinder X ≫ opFunctor.map H, ?_, ?_, fun k => ?_⟩
  · rw [reassoc_of% ι₀_opCylinder, ← Functor.map_comp, h₁]
  · rw [reassoc_of% ι₁_opCylinder, ← Functor.map_comp, h₀]
  · have e : SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ opCylinder X ≫ opFunctor.map H) =
        opObjEquiv.symm (SSet.yonedaEquiv (lift (SSet.const (opObjEquiv k)) (𝟙 Δ[1]) ≫ H)) := by
      refine congrArg (fun z => opObjEquiv.symm (H.app _ z)) (Prod.ext ?_ ?_)
      · exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => X.map φ.op (opObjEquiv k)) (Subsingleton.elim _ _)
      · exact asOrderHom_injective fun l => by fin_cases l <;> rfl
    exact isInvertibleEdge_of_edge_eq (f := opEdge (Edge.mk'
      (SSet.yonedaEquiv (lift (SSet.const (opObjEquiv k)) (𝟙 Δ[1]) ≫ H)))) e.symm
      ((isInvertibleEdge_opEdge_iff _).2 (hH (opObjEquiv k)))

end InfinityCat
