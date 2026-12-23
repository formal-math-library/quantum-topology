import Canon.Lemmas.SharedLemmasB.Proofs.PositiveOrder
import Canon.Lemmas.Links.Proofs.Skein.MarkedCorner
import Canon.Lemmas.Links.Proofs.Skein.SimpleSystem
import Canon.Lemmas.Links.Proofs.Skein.VerticalPosition

/-!
# Müller's diagrams, in two forms

A diagram of Müller's basis is a simple diagram on a marked surface, taken in the positive order,
with the state `+` on the arcs that are not corner arcs and one state on the corner arcs at each
puncture.  `Canon.Skein.StatedTangle.IsMullerDiagram` says this for a tangle given by framed
curves, with trivial arcs and corner arcs told by homotopies.  `Skein.StatedTangle.IsMullerDiagram`
says it for a tangle given by bands, with trivial arcs and corner arcs told by what they cut off
from the surface.  The two agree on a marked surface with a marked point on every boundary
component, and differ on the annulus without marked points.

## Main results

* `isSimple_iff`: the simple diagrams agree.
* `states_iff`: the conditions on the states agree.
* `isMullerDiagram_iff`: a diagram is one of Müller's exactly when the vertical bands over it are.
* `exists_isMullerDiagram`: every diagram of bands comes from a diagram of curves.
-/

open Set Function Topology
open Canon.Skein (endTime endTime_mem)
open Skein
open scoped Manifold ContDiff

noncomputable section

namespace Published.Links.MullerDiagram

variable {S : Canon.MarkedSurface}

/-- The marked points of a marked surface with a marked point on every boundary component are the
punctures of a punctured bordered surface. -/
theorem isPuncturedBordered (hM : ∀ x ∈ S.boundary, ∃ p ∈ S.marked,
      p ∈ connectedComponentIn S.boundary x) {o : Manifold.Orientation (𝓡∂ 2) S.punctured}
    (ho : o.Preserves (Manifold.Orientation.ofOther S.orientation) Subtype.val)
    (hne : S.marked.Nonempty) : Surface.IsPuncturedBordered o :=
  ⟨S.carrier, inferInstance, inferInstance, inferInstance,
    Manifold.Orientation.ofOther S.orientation, S.marked, S.punctured, Diffeomorph.refl _ _ _,
    inferInstance, inferInstance, S.marked.finite_toSet, hne, fun y hy => by
      obtain ⟨p, hp, hpy⟩ := hM y hy
      exact ⟨p, hpy, hp⟩, rfl, ho⟩

/-- With a marked point on every boundary component, no boundary edge is compact. -/
theorem not_isCompact_boundaryEdge (hM : ∀ x ∈ S.boundary, ∃ p ∈ S.marked,
      p ∈ connectedComponentIn S.boundary x) (o : Manifold.Orientation (𝓡∂ 2) S.punctured)
    {x : S.punctured} (hx : x ∈ (𝓡∂ 2).boundary S.punctured) :
    ¬ IsCompact (connectedComponentIn ((𝓡∂ 2).boundary S.punctured) x) := by
  obtain ⟨p, hp, hpx⟩ := hM x ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 hx)
  exact Export.not_isCompact_edge o hx ⟨p, hpx, fun h => h hp⟩

/-- An embedded diagram is simple in the sense of `Canon.Skein.Tangle.IsSimple` exactly when its
shadow is a simple diagram in the sense of `Skein.IsSimpleDiagram`. -/
theorem isSimple_iff (hM : ∀ x ∈ S.boundary, ∃ p ∈ S.marked,
      p ∈ connectedComponentIn S.boundary x) (o : Manifold.Orientation (𝓡∂ 2) S.punctured)
    {T : Canon.Skein.Tangle S.punctured} (hT : T.IsEmbeddedDiagram) :
    T.IsSimple ↔ IsSimpleDiagram (𝓡∂ 2) ((⋃ i, range (Export.loopShadow T i)) ∪
      ⋃ j, Export.arcShadow T j '' Icc 0 1) := by
  have := S.secondCountableTopology_carrier
  rw [isSimpleDiagram_iff (Export.isLoopArcSystem_shadow hT)]
  constructor
  · rintro ⟨-, hl, ha⟩
    refine ⟨hl, fun j hj => ?_⟩
    obtain ⟨i, hi⟩ | ⟨i, hi⟩ := exists_isTrivialArc hT hj
    exacts [ha i hi, hl i hi]
  · rintro ⟨hl, ha⟩
    refine ⟨hT, hl, fun j hj => ha j ?_⟩
    obtain ⟨k, hk, hkb⟩ := exists_homotopicRelEnds hj
    exact (isProperArc_of_isLoopArcSystem (Export.isLoopArcSystem_shadow hT) j).isTrivialArc o
      (fun x hx => not_isCompact_boundaryEdge hM o hx) hk hkb

/-- The path `g` is parallel to the corner arc at the marked point `p`. -/
def IsParallelToCorner (p : S.carrier) (g : ℝ → S.punctured) : Prop :=
  ∃ (ε ε' : ℤˣ) (β : Canon.Skein.StatedTangle S.punctured) (k : Fin β.numArcs),
    Canon.Skein.IsCornerArc S p ε ε' β ∧ AreParallel g (Export.arcShadow β.toTangle k)

/-- Parallel paths are parallel to the same corner arcs. -/
theorem AreParallel.isParallelToCorner_iff {g k : ℝ → S.punctured} (h : AreParallel g k)
    (p : S.carrier) : IsParallelToCorner p g ↔ IsParallelToCorner p k :=
  ⟨fun ⟨ε, ε', β, i, hβ, hi⟩ => ⟨ε, ε', β, i, hβ, h.symm.trans hi⟩,
    fun ⟨ε, ε', β, i, hβ, hi⟩ => ⟨ε, ε', β, i, hβ, h.trans hi⟩⟩

/-- **Müller's conditions on the states.**  Let the ends of disjoint proper arcs that are not
trivial have states.  Then the states are `+` on the arcs parallel to no corner arc, and constant on
the arcs parallel to each corner arc, exactly when they are `+` on the arcs that are no corner arcs,
and constant on the corner arcs at each boundary puncture. -/
theorem states_iff (hM : ∀ x ∈ S.boundary, ∃ p ∈ S.marked,
      p ∈ connectedComponentIn S.boundary x) {o : Manifold.Orientation (𝓡∂ 2) S.punctured}
    (ho : o.Preserves (Manifold.Orientation.ofOther S.orientation) Subtype.val) {m : ℕ}
    {g : Fin m → ℝ → S.punctured} (hg : ∀ j, IsProperArc (g j))
    (hnt : ∀ j, ¬ IsTrivialArc (𝓡∂ 2) (g j '' Icc 0 1)) (s : Fin m × Bool → ℤˣ) :
    ((∀ j, (∀ p, ¬ IsParallelToCorner p (g j)) → ∀ b, s (j, b) = 1) ∧
      ∀ p, ∃ ε, ∀ j, IsParallelToCorner p (g j) → ∀ b, s (j, b) = ε) ↔
    (∀ j, (¬ ∃ ψ, IsCornerCurveAt (𝓡∂ 2) ψ (g j '' Icc 0 1)) → ∀ b, s (j, b) = 1) ∧
      ∀ ψ, IsCornerChart (𝓡∂ 2) ψ →
        ∃ ε, ∀ j, IsCornerCurveAt (𝓡∂ 2) ψ (g j '' Icc 0 1) → ∀ b, s (j, b) = ε := by
  -- every chart at a boundary puncture has a marked point
  have h₁ : ∀ χ, IsCornerChart (𝓡∂ 2) χ → ∃ p, ∀ j,
      IsCornerCurveAt (𝓡∂ 2) χ (g j '' Icc 0 1) → IsParallelToCorner p (g j) := fun χ hχ => by
    obtain ⟨p, hp, hpb, H⟩ := exists_forall_areParallel hχ
    obtain ⟨ψ, hψ⟩ := Canon.Skein.exists_isCornerChart hp hpb
    exact ⟨p, fun j hj => ⟨1, 1, hψ.cornerArc 1 1, (0 : Fin 1), hψ.isCornerArc 1 1,
      H _ (hg j) hj (hψ.isCornerArc 1 1) (0 : Fin 1)⟩⟩
  -- every marked point with a corner arc has a chart at a boundary puncture
  have h₂ : ∀ p, (∃ j, IsParallelToCorner p (g j)) → ∃ χ, IsCornerChart (𝓡∂ 2) χ ∧ ∀ j,
      IsParallelToCorner p (g j) → IsCornerCurveAt (𝓡∂ 2) χ (g j '' Icc 0 1) := by
    rintro p ⟨i, ε, ε', β, k, hβ, -⟩
    obtain ⟨χ, hχ, H⟩ := exists_forall_isCornerCurveAt (isPuncturedBordered hM ho ⟨p, hβ.1⟩) hβ
    exact ⟨χ, hχ, fun j ⟨_, _, _, k', hβ', hj⟩ => H _ (hg j) (hnt j) hβ' k' hj⟩
  constructor
  · rintro ⟨ha, hc⟩
    refine ⟨fun j hj => ha j fun p hp => ?_, fun χ hχ => ?_⟩
    · obtain ⟨χ, -, H⟩ := h₂ p ⟨j, hp⟩
      exact hj ⟨χ, H j hp⟩
    · obtain ⟨p, H⟩ := h₁ χ hχ
      exact (hc p).imp fun ε hε j hj => hε j (H j hj)
  · rintro ⟨ha, hc⟩
    refine ⟨fun j hj => ha j ?_, fun p => ?_⟩
    · rintro ⟨-, ψ, hψ, -, himg⟩
      obtain ⟨p, H⟩ := h₁ ψ hψ
      exact hj p (H j (himg ▸ isCornerCurveAt_self hψ))
    · by_cases hne : ∃ j, IsParallelToCorner p (g j)
      · obtain ⟨χ, hχ, H⟩ := h₂ p hne
        exact (hc χ hχ).imp fun ε hε j hj => hε j (H j hj)
      · exact ⟨1, fun j hj => absurd ⟨j, hj⟩ hne⟩

/-- The ends of a vertical lift of an embedded diagram lie over the ends of its arcs, and have their
states. -/
theorem forall_ends_iff {α : Canon.Skein.StatedTangle S.punctured} (hα : α.IsEmbeddedDiagram)
    {T : StatedSurfaceTangle (𝓡∂ 2) S.punctured} (hT : Export.IsDiagramLift α T) :
    (∀ l, ∀ p ∈ T.1.2 l, ∃ j, p.1 ∈ Export.arcShadow α.toTangle j '' Icc 0 1) ∧
      ∀ j ε, (∀ l, ∀ p ∈ T.1.2 l, p.1 ∈ Export.arcShadow α.toTangle j '' Icc 0 1 → l = ε) ↔
        ∀ b, α.state (j, b) = ε := by
  obtain ⟨ρ, hρ, h, rfl⟩ := hT
  have hS := Export.isLoopArcSystem_shadow hα
  have hmem : ∀ l p, p ∈ (StatedTangle.ofParam h fun j b => α.state (j, b)).1.2 l ↔
      ∃ e : Fin α.numArcs × Bool, α.state (e.1, e.2) = l ∧ ∃ s ∈ Icc (-1 : ℝ) 1,
        verticalBand (Export.arcShadow α.toTangle e.1) (fun t => (α.arc e.1 t).height) ρ
          (endParam e.2, s) = p := fun l p => mem_bandEnds_iff
    (a := fun j => verticalBand (Export.arcShadow α.toTangle j) (fun t => (α.arc j t).height) ρ)
    (σ := fun j b => α.state (j, b))
  have hend : ∀ b : Bool, endParam b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endParam]
  refine ⟨fun l p hp => ?_, fun j ε => ⟨fun H b => ?_, ?_⟩⟩
  · obtain ⟨⟨k, b⟩, -, s, -, rfl⟩ := (hmem _ _).1 hp
    exact ⟨k, endParam b, hend b, rfl⟩
  · exact H _ _ ((hmem _ _).2 ⟨(j, b), rfl, 0, by norm_num, rfl⟩) ⟨endParam b, hend b, rfl⟩
  · rintro H l p hp ⟨t, ht, htp⟩
    obtain ⟨⟨k, b⟩, rfl, s, hs, rfl⟩ := (hmem _ _).1 hp
    obtain ⟨rfl, -⟩ := hS.eq_imp j k t ht (endParam b) (hend b) htp
    exact H b

/-- **The two definitions of Müller's diagrams agree.**  Let `S` be a marked surface with a marked
point on every boundary component, and `α` a stated diagram without double points on the punctured
surface.  Then `α` is a diagram of Müller's basis in the sense of
`Canon.Skein.StatedTangle.IsMullerDiagram` exactly when the vertical bands `T` over `α`, with the
heights and the states of `α`, are one in the sense of `Skein.StatedTangle.IsMullerDiagram`. -/
theorem isMullerDiagram_iff (hM : ∀ x ∈ S.boundary, ∃ p ∈ S.marked,
      p ∈ connectedComponentIn S.boundary x) {o : Manifold.Orientation (𝓡∂ 2) S.punctured}
    (ho : o.Preserves (Manifold.Orientation.ofOther S.orientation) Subtype.val)
    {α : Canon.Skein.StatedTangle S.punctured} (hα : α.IsEmbeddedDiagram)
    {T : StatedSurfaceTangle (𝓡∂ 2) S.punctured} (hT : Export.IsDiagramLift α T) :
    α.IsMullerDiagram ↔ T.IsMullerDiagram o := by
  have hS := Export.isLoopArcSystem_shadow hα
  obtain ⟨hover, hends⟩ := forall_ends_iff hα hT
  have hpos := SharedLemmasB.PositiveOrder.isPositivelyOrdered_iff_of_isDiagramLift hM ho hT
  have hD : Prod.fst '' T.1.1 = (⋃ i, range (Export.loopShadow α.toTangle i)) ∪
      ⋃ j, Export.arcShadow α.toTangle j '' Icc 0 1 := by
    obtain ⟨ρ, hρ, h, rfl⟩ := hT
    exact image_fst_bandSystemSet_verticalBand
  have hord : ∀ z, {h : ℝ | (z, h) ∈ T.1.1}.OrdConnected := by
    obtain ⟨ρ, hρ, h, rfl⟩ := hT
    exact hS.ordConnected_fibre_bandSystemSet hρ fun i t =>
      congrArg Canon.Skein.FramedPoint.height (α.isTangleBand.loops.periodic i t)
  obtain ⟨-, hca⟩ := connectedComponentIn_of_isLoopArcSystem hS
  -- conditions on the ends over the components are conditions on the arcs
  have hcomp : ∀ (P : Set S.punctured → Prop) (ε : ℤˣ),
      (∀ x, P (connectedComponentIn (Prod.fst '' T.1.1) x) → ∀ l, ∀ p ∈ T.1.2 l,
        p.1 ∈ connectedComponentIn (Prod.fst '' T.1.1) x → l = ε) ↔
      ∀ j, P (Export.arcShadow α.toTangle j '' Icc 0 1) → ∀ b, α.state (j, b) = ε := by
    intro P ε
    rw [hD]
    constructor
    · intro H j hj
      refine (hends j ε).1 ?_
      have := H (Export.arcShadow α.toTangle j 0)
      rw [hca j _ ⟨0, by simp, rfl⟩] at this
      exact this hj
    · intro H x hx l p hp hpx
      obtain ⟨j, hj⟩ := hover l p hp
      rw [connectedComponentIn_eq hpx, hca j _ hj] at hx
      exact (hends j ε).2 (H j hx) l p hp hj
  have hstates : IsSimpleDiagram (𝓡∂ 2) (Prod.fst '' T.1.1) → _ := fun hs =>
    states_iff hM ho (isProperArc_of_isLoopArcSystem hS) ((isSimpleDiagram_iff hS).1 (hD ▸ hs)).2
      α.state
  have h₁ := hcomp (fun K => ¬ ∃ ψ, IsCornerCurveAt (𝓡∂ 2) ψ K) 1
  have h₂ : ∀ ψ ε, _ := fun ψ => hcomp (IsCornerCurveAt (𝓡∂ 2) ψ)
  constructor
  · rintro ⟨hs, hp, hst⟩
    have hs' := hD ▸ (isSimple_iff hM o hα).1 hs
    obtain ⟨ha, hc⟩ := (hstates hs').1 hst
    exact ⟨hs', hord, hpos.1 hp, h₁.2 ha, fun ψ hψ => (hc ψ hψ).imp fun ε => (h₂ ψ ε).2⟩
  · rintro ⟨hs, -, hp, ha, hc⟩
    exact ⟨(isSimple_iff hM o hα).2 (hD ▸ hs), hpos.2 hp, (hstates hs).2
      ⟨h₁.1 ha, fun ψ hψ => (hc ψ hψ).imp fun ε => (h₂ ψ ε).1⟩⟩

/-- **Every diagram of bands comes from a diagram of curves.**  Let `S` be a marked surface with a
marked point on every boundary component.  Every diagram of Müller's basis in the sense of
`Skein.StatedTangle.IsMullerDiagram` is isotopic to the vertical bands over one in the sense of
`Canon.Skein.StatedTangle.IsMullerDiagram`. -/
theorem exists_isMullerDiagram (hM : ∀ x ∈ S.boundary, ∃ p ∈ S.marked,
      p ∈ connectedComponentIn S.boundary x) {o : Manifold.Orientation (𝓡∂ 2) S.punctured}
    (ho : o.Preserves (Manifold.Orientation.ofOther S.orientation) Subtype.val)
    {T : StatedSurfaceTangle (𝓡∂ 2) S.punctured} (hT : T.IsMullerDiagram o) :
    ∃ (α : Canon.Skein.StatedTangle S.punctured) (T' : StatedSurfaceTangle (𝓡∂ 2) S.punctured),
      α.IsMullerDiagram ∧ Export.IsDiagramLift α T' ∧ T.IsotopicB T' := by
  have := S.secondCountableTopology_carrier
  obtain ⟨hD, hf, hp, h₁, h₂⟩ := hT
  obtain ⟨α, γ, η, hα, ⟨T', hT', hTT'⟩, hS, hU, hhom, hend, hlt⟩ :=
    exists_isDiagramLift_isotopicB o hD hf
  have hP := isProperArc_of_isLoopArcSystem hS
  obtain ⟨hl, ha⟩ := (isSimpleDiagram_iff hS).1 (hU ▸ hD)
  obtain ⟨-, hca⟩ := connectedComponentIn_of_isLoopArcSystem hS
  rw [hU] at hca
  have hmem : ∀ e : α.End, ((α.endPoint e).proj.1, η e) ∈ T.1.1 := fun e =>
    (T.ends_subset_inter_boundary _ (hend e)).1
  have hpar : ∀ j, AreParallel (γ j) (Export.arcShadow α.toTangle j) := fun j =>
    (hP j).areParallel_of_homotopicRelEnds (hhom j)
  have hcomp : ∀ (P : Set S.punctured → Prop) (ε : ℤˣ),
      (∀ x, P (connectedComponentIn (Prod.fst '' T.1.1) x) → ∀ l, ∀ p ∈ T.1.2 l,
        p.1 ∈ connectedComponentIn (Prod.fst '' T.1.1) x → l = ε) →
      ∀ j, P (γ j '' Icc 0 1) → ∀ b, α.state (j, b) = ε := fun P ε H j hj b => by
    refine H (γ j 0) ?_ _ _ (hend (j, b)) ?_ <;> rw [hca j _ ⟨0, by simp, rfl⟩]
    exacts [hj, ⟨endTime b, endTime_mem b, (apply_endTime_of_homotopicRelEnds (hhom j) b).symm⟩]
  have hst := (states_iff hM ho hP ha α.state).2
    ⟨hcomp (fun K => ¬ ∃ ψ, IsCornerCurveAt (𝓡∂ 2) ψ K) 1 h₁, fun ψ hψ =>
      (h₂ ψ hψ).imp fun ε => hcomp (IsCornerCurveAt (𝓡∂ 2) ψ) ε⟩
  simp only [fun p j => (hpar j).isParallelToCorner_iff p] at hst
  refine ⟨α, T', ⟨⟨hα, hl, fun j hj => ha j ?_⟩, fun p q hpq => hlt p q (hp _ (hmem p) _ (hmem q)
    ((SharedLemmasB.PositiveOrder.boundaryPrecedes_iff hM ho).1 hpq)), hst⟩, hT', hTT'⟩
  obtain ⟨k, hk, hkb⟩ := exists_homotopicRelEnds hj
  exact (hP j).isTrivialArc o (fun x hx => not_isCompact_boundaryEdge hM o hx)
    ((hhom j).trans hk) hkb

end Published.Links.MullerDiagram

end
