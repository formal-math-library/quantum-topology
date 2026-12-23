/-
The classes of the discs of a long neck that are pairs.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.Classes
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.DiscClasses

/-!
# The classes of pairs of discs

A disc of the model of a long neck that is a pair has, at the old points away from the neck, the
multiplicities of its first part, and its index is that of the first part and the index of the
corners in the torus.

## Main results

* `FurtherProofs.NeckTriangles.IsNeckTriple.discIndex_eq_of_pair`: the index and the
  multiplicities.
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
include h hu

/-- **The class of a pair of discs.**  The multiplicities at the old points away from the neck are
those of the first part, and the index is the sum of its index and that of the corners in the
torus. -/
theorem IsNeckTriple.discIndex_eq_of_pair {b : ℕ → ℕ} (hold : T.HasOldDiscs b) (hk : D.k = 1)
    {i j : Fin 3} (hij : i < j) {x y : D.Generator i j} {p q : AngleTorus}
    {x' y' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j}
    (hx : x'.1 = gluePoint (oldMap c) (x.1, newMap c p))
    (hy : y'.1 = gluePoint (oldMap c) (y.1, newMap c q))
    (hW : IsWhitneyDisk (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) x.1 y.1 u)
    (hW' : IsWhitneyDisk
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)) x'.1 y'.1 u')
    {f : D.Surface → ℤ} {g : ModelSurface c → ℤ} {μ μ' : ℤ}
    (hf : IsDomain (range ∘ D.curve i) (range ∘ D.curve j)
      (Quot.mk _ ⟨u, hW⟩ : D.DiscClass x y) f)
    (hg : IsDomain (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)
      (Quot.mk _ ⟨u', hW'⟩ : (modelMultiDiagram D c hc hdis T.isTorusSystem).DiscClass x' y') g)
    (hμ : IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j)
      (Quot.mk _ ⟨u, hW⟩ : D.DiscClass x y) μ)
    (hμ' : IsMaslovIndex (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)
      (Quot.mk _ ⟨u', hW'⟩ : (modelMultiDiagram D c hc hdis T.isTorusSystem).DiscClass x' y') μ') :
    μ' = μ + T.discIndex i j p q ∧ ∀ a ∉ (S.coord.coord 0).symm '' closedBall 0 2,
      a ∉ circleUnion D → g (oldMap c a) = f a := by
  have hmult : ∀ a ∉ (S.coord.coord 0).symm '' closedBall 0 2, a ∉ circleUnion D →
      g (oldMap c a) = f a := fun a ha hac => by
    have hoff := oldMap_notMem_circleUnion (hc := hc) (hdis := hdis) T.isTorusSystem
      (h.mem_oldMap_source ha) hac
    have hi := D.notMem_circle hac
    have hi' := (modelMultiDiagram D c hc hdis T.isTorusSystem).notMem_circle hoff
    have hwf := (CLS.hasClassMultiplicity_iff_hasWindingAt (hi i) (hi j) hW).1
      ((hf a (mem_offCurves_of_notMem_circleUnion hac) _).2 rfl)
    have hwg := (CLS.hasClassMultiplicity_iff_hasWindingAt
      (S := (modelMultiDiagram D c hc hdis T.isTorusSystem).Surface) (hi' i) (hi' j) hW').1
      ((hg _ (mem_offCurves_of_notMem_circleUnion hoff) _).2 rfl)
    refine h.winding_eq hu ha (fun z hz => ?_) hwf hwg
    rcases le_total 0 (z : ℂ).re with hre | hre
    exacts [FloerAnalysis.notMem_points_of_mem_torus (hi i) (hW.2.2.1 z hz hre),
      FloerAnalysis.notMem_points_of_mem_torus (hi j) (hW.2.2.2 z hz hre)]
  refine ⟨?_, hmult⟩
  obtain ⟨φ₀, f₀, μ₀, m, -, hf₀, hμ₀, rfl, hgf, -, -⟩ := hold hk hc hdis hij hx hy _ hg hμ'
  -- the multiplicities of the first part are those of the old class with a constant
  have hout : ∀ a ∉ (S.coord.coord 0).symm '' closedBall 0 2, a ∉ circleUnion D →
      f a = f₀ a + m := fun a ha hac =>
    (hmult a ha hac).symm.trans (hgf a (h.mem_oldMap_source ha)
      (mem_offCurves_of_notMem_circleUnion hac))
  have hall : ∀ a ∈ offCurves (range ∘ D.curve i) (range ∘ D.curve j), f a = f₀ a + m := by
    intro a ha
    obtain ⟨r, hr, hra⟩ := exists_domain_eq ha
    obtain ⟨z, hz, hzd⟩ : ∃ z ∈ connectedComponentIn (circleUnion D)ᶜ r,
        z ∉ (S.coord.coord 0).symm '' closedBall 0 2 := by
      by_cases hrd : r ∈ (S.coord.coord 0).symm '' closedBall 0 2
      · obtain ⟨ζ, hζ, rfl⟩ := hrd
        have hs := S.source_subset ((S.coord.coord 0).map_target
          (S.target.symm ▸ closedBall_subset_ball (by norm_num) hζ))
        exact S.exists_mem_region.imp fun _ hz => ⟨connectedComponentIn_eq hs ▸ hz.1, hz.2⟩
      · exact ⟨r, mem_connectedComponentIn hr, hrd⟩
    rw [← hra hf z hz, ← hra hf₀ z hz]
    exact hout z hzd (connectedComponentIn_subset _ _ hz)
  have hadd : μ = μ₀ + 2 * m * D.k :=
    (D.pair i j hij.ne).isMaslovIndex_eq_add hμ₀ hμ hf₀ hf hall
  rw [hadd, hk]
  ring

end FurtherProofs.NeckTriangles

end
