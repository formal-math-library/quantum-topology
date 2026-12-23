import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bridge.Proofs.Surface.CutSystem.Traces

/-!
# Simple connectivity on a smooth surface

Every loop of simple moves is traced by a closed path of vertices, which is homotopic to the
constant one in the graph of vertices.

## Main results

* `FurtherProofs.DInvariant.Canon.CutVertex.isSimplyConnectedWith_cells`
-/

noncomputable section

open Set Function Surface SimpleGraph

open scoped Manifold ContDiff

namespace FurtherProofs.DInvariant.Canon.CutVertex

open _root_.Canon _root_.Canon.CutVertex

open FurtherProofs.DInvariant

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [CompactSpace F] [ConnectedSpace F] {n : ℕ}

/-- A vertex is traced by the empty walk of its system. -/
private theorem trace_singleton {o : ManifoldOrientation (𝓡 2) F} {x : CutVertex n F}
    {S : CutSystem F n} (hx : x.toCutSystem o = S) :
    Trace o [x] (.nil : (CutSystem.moveGraph F n).Walk S S) := by
  subst hx
  exact .single x

/-- A walk of a step may be put in front of a trace. -/
private theorem trace_cons {o : ManifoldOrientation (𝓡 2) F} {x y : CutVertex n F}
    {l : List (CutVertex n F)} {S T U : CutSystem F n} (hx : x.toCutSystem o = S)
    (hy : y.toCutSystem o = T) {p : (CutSystem.moveGraph F n).Walk S T}
    {q : (CutSystem.moveGraph F n).Walk T U} (hp : StepWalk o p) (hq : Trace o (y :: l) q) :
    Trace o (x :: y :: l) (p.append q) := by
  subst hx hy
  exact .cons hp hq

/-- A walk of cut systems is traced, up to homotopy, by a path between any vertices over its
ends. -/
theorem exists_isPath_trace (o : ManifoldOrientation (𝓡 2) F) (x₀ : CutVertex n F) :
    ∀ {S T : CutSystem F n} (p : (CutSystem.moveGraph F n).Walk S T) (x z : CutVertex n F),
      x.toCutSystem o = S → z.toCutSystem o = T →
      ∃ (l : List (CutVertex n F)) (q : (CutSystem.moveGraph F n).Walk S T),
        IsPath (x :: l) ∧ (x :: l).getLast? = some z ∧ Trace o (x :: l) q ∧
          WalkHomotopic (CutSystem.cells F n) p q := by
  intro S T p
  induction p with
  | nil =>
    intro x z hx hz
    have hstep : x.IsStep z := .inl (.inl (isIsotopyStep_of_toCutSystem_eq o (hx.trans hz.symm)))
    exact ⟨[z], _, List.isChain_pair.2 hstep, rfl,
      trace_cons hx hz (.same _) (trace_singleton hz), .refl _⟩
  | cons h p ih =>
    intro x z hx hz
    obtain ⟨x', y', hxy, hx', hy'⟩ := exists_isSimpleStep_of_adj o x₀ h
    obtain ⟨l, q, hl, hlast, hq, he⟩ := ih y' z hy' hz
    have hstep : x.IsStep x' :=
      .inl (.inl (isIsotopyStep_of_toCutSystem_eq o (hx.trans hx'.symm)))
    exact ⟨x' :: y' :: l, _, List.isChain_cons_cons.2 ⟨hstep, List.isChain_cons_cons.2 ⟨.inr hxy, hl⟩⟩,
      by rw [List.getLast?_cons_cons, List.getLast?_cons_cons]; exact hlast,
      trace_cons hx hx' (.same _) (trace_cons hx' hy' (.edge h) hq), he.cons h⟩

/-- The complex of cut systems of a smooth closed oriented surface with a maximal system is
connected and simply connected. -/
theorem isSimplyConnectedWith_cells (o : ManifoldOrientation (𝓡 2) F) (x₀ : CutVertex n F) :
    (CutSystem.moveGraph F n).IsSimplyConnectedWith (CutSystem.cells F n) := by
  refine ⟨(connected_iff _).2 ⟨fun S T => ?_, ⟨x₀.toCutSystem o⟩⟩, fun S p => ?_⟩
  · obtain ⟨x, rfl⟩ := exists_toCutSystem_eq o x₀ S
    obtain ⟨y, rfl⟩ := exists_toCutSystem_eq o x₀ T
    obtain ⟨l, hl, hh, hlast⟩ := exists_isPath o x y
    obtain ⟨q, -⟩ := exists_trace o hl hh hlast
    exact ⟨q⟩
  · obtain ⟨x, hx⟩ := exists_toCutSystem_eq o x₀ S
    obtain ⟨l, q, hl, hlast, hq, he⟩ := exists_isPath_trace o x₀ p x x hx hx
    exact he.trans (hq.homotopic_of_isHomotopic (isHomotopic_singleton o hl hlast) hl
      (trace_singleton hx))

end FurtherProofs.DInvariant.Canon.CutVertex
