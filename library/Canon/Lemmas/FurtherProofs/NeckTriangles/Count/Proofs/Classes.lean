/-
The classes of the triangles of a long neck that are pairs.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Proofs.TurnIndex
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.Collapse
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.ClassBounds

/-!
# The classes of pairs of triangles

A triangle of the model of a long neck that is a pair has, at the old points away from the neck, the
multiplicities of its first part, and its index is that of the first part and the index of the
corners in the torus.

## Main results

* `FurtherProofs.NeckTriangles.IsNeckTriple.index_eq_of_pair`: the index and the multiplicities.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}
  {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0} {O : Set (SymmetricProductSpace D.Surface D.d)}
  {ρ t : ℝ} {χ : AngleTorus → ℝ} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
  {J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ)
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {e : C(closedBall (0 : ℂ) 1, AngleTorus)}
  {u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (hu : IsPairDisc Θ u e u')

include h in
/-- A point outside `‖ζ‖ ≤ 2` is an old point. -/
theorem IsNeckTriple.mem_oldMap_source {q : D.Surface}
    (hq : q ∉ (S.coord.coord 0).symm '' closedBall 0 2) : q ∈ (oldMap c).source :=
  mem_oldMap_source_of_one_lt h.shrunk h.four_mul_le_one fun hs => not_le.1 fun hle =>
    hq ⟨_, mem_closedBall_zero_iff.2 (by linarith), (S.coord.coord 0).left_inv hs⟩

include h hu

/-- **The class of a pair.**  The multiplicities at the old points away from the neck are those of
the first part, and the index is the sum of its index and that of the corners in the torus. -/
theorem IsNeckTriple.index_eq_of_pair {b : ℕ → ℕ} (hold : T.HasOldTriangles b) (hk : D.k = 1)
    {x : D.Generator 0 1} {y : D.Generator 1 2} {v : D.Generator 0 2} {p q r : AngleTorus}
    {x' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 0 1}
    {y' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 1 2}
    {v' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 0 2}
    (hx : x'.1 = gluePoint (oldMap c) (x.1, newMap c p))
    (hy : y'.1 = gluePoint (oldMap c) (y.1, newMap c q))
    (hv : v'.1 = gluePoint (oldMap c) (v.1, newMap c r))
    (hW : IsWhitneyTriangle (torus (range ∘ D.curve 0)) (torus (range ∘ D.curve 1))
      (torus (range ∘ D.curve 2)) x.1 y.1 v.1 u)
    (hW' : IsWhitneyTriangle
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0))
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1))
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 2))
      x'.1 y'.1 v'.1 u') {f : D.Surface → ℤ} {g : ModelSurface c → ℤ} {μ μ' : ℤ}
    (hf : HS.IsTriangleMultiplicities (D.curve 0) (D.curve 1) (D.curve 2)
      (Quot.mk _ ⟨u, hW⟩ : D.TriClass x y v) f)
    (hg : HS.IsTriangleMultiplicities ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0)
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1)
      ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve 2)
      (Quot.mk _ ⟨u', hW'⟩ : (modelMultiDiagram D c hc hdis T.isTorusSystem).TriClass x' y' v') g)
    (hμ : IsTriangleIndex (range ∘ D.curve 0) (range ∘ D.curve 1) (range ∘ D.curve 2)
      (Quot.mk _ ⟨u, hW⟩ : D.TriClass x y v) μ)
    (hμ' : IsTriangleIndex (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 2)
      (Quot.mk _ ⟨u', hW'⟩ : (modelMultiDiagram D c hc hdis T.isTorusSystem).TriClass x' y' v')
      μ') :
    μ' = μ + T.triangleIndex p q r ∧ ∀ a ∉ (S.coord.coord 0).symm '' closedBall 0 2,
      a ∉ circleUnion D → g (oldMap c a) = f a := by
  have hmult : ∀ a ∉ (S.coord.coord 0).symm '' closedBall 0 2, a ∉ circleUnion D →
      g (oldMap c a) = f a := fun a ha hac => by
    have ho := D.notMem_circle hac
    have ho' := (modelMultiDiagram D c hc hdis T.isTorusSystem).notMem_circle
      (oldMap_notMem_circleUnion T.isTorusSystem (h.mem_oldMap_source ha) hac)
    exact h.winding_eq hu ha (triangle_boundary_off (ho 0) (ho 1) (ho 2) hW).1
      (hf.hasWindingAt a (ho 0) (ho 1) (ho 2)) (hg.hasWindingAt _ (ho' 0) (ho' 1) (ho' 2))
  refine ⟨?_, hmult⟩
  obtain ⟨ψ₀, f₀, μ₀, m, -, hf₀, hμ₀, rfl, hgf, -, -⟩ := hold hk hc hdis hx hy hv _ hg hμ'
  -- the multiplicities of the first part are those of the old class with a constant
  have hsub : (S.coord.coord 0).symm '' closedBall 0 2 ⊆ (S.coord.coord 0).source := by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact (S.coord.coord 0).map_target (S.target ▸ closedBall_subset_ball (by norm_num) hζ)
  have hout : ∀ a ∉ (S.coord.coord 0).symm '' closedBall 0 2, a ∉ circleUnion D →
      f a = f₀ a + m := fun a ha hac =>
    (hmult a ha hac).symm.trans (hgf a (h.mem_oldMap_source ha) hac)
  obtain ⟨z, hz, hzd⟩ := S.exists_mem_region
  have hall : ∀ a ∉ circleUnion D, f a = f₀ a + m := fun a hac => by
    by_cases ha : a ∈ (S.coord.coord 0).source
    · rw [eq_of_mem_connectedComponentIn hf (S.source_subset ha),
        eq_of_mem_connectedComponentIn hf₀ (S.source_subset ha),
        ← eq_of_mem_connectedComponentIn hf hz, ← eq_of_mem_connectedComponentIn hf₀ hz]
      exact hout _ hzd (connectedComponentIn_subset _ _ hz)
    · exact hout a (fun h => ha (hsub h)) hac
  have := D.index_eq_add_of_multiplicities (by decide) (by decide) (by decide) hμ₀ hμ hf₀
    (K := m) fun a h₀ h₁ h₂ => (congrArg (IsTriangleMultiplicity a _) (hall a fun ha => ?_)).mp
      (hf a h₀ h₁ h₂)
  · rw [this, hk]
    ring
  · obtain ⟨i, k, hik⟩ := mem_iUnion₂.1 ha
    fin_cases i
    exacts [h₀ k hik, h₁ k hik, h₂ k hik]

end FurtherProofs.NeckTriangles

end
