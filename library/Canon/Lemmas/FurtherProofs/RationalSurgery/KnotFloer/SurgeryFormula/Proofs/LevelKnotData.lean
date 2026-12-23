/-
The complex of the knot and the regular paths of the surgery at the common data of a level.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.DataGenericPath
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.Geometry

/-!
# The pairs of the knot and of the surgery at common data

The data of a twisted quadruple that mark the basepoint of the knot give data of the pair of the
knot and of the pair of the surgery with the same points, open set and metric.  So what holds for
the complexes of the knot holds at a generic path of the last pair near the complex structure, and
generic paths of the first pair are regular for the plus complex of the surgery.

Ozsváth and Szabó, *Knot Floer homology and rational surgeries*, Section 4.

## Main results

* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_knotData`: the complex of the knot.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_surgeryData`: the regular paths.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Diag
  HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SurgeryGeometry

open _root_.KnotFloer _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {q : ℕ} {n : ℤ} (G : SurgeryGeometry T q n) {c : ℝ} {m a : ℕ}
  (D : IsTwistedSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q n m a G.ε G.b c G.η
    G.φ G.γ (G.δ c m a))
  (Δ : MultiAnalyticData (D.quadruple G.p (D.base_notMem G.picture G.gap)))

include D

/-- **The complex of the knot at common data**: at a generic path near the complex structure there
is one, with every property that the complexes at all data have generically. -/
theorem exists_knotData (hw : G.F.wPoint ∈ Δ.marked)
    {H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {ι : G.S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hc₁ : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) (G.t + 1) 1 H₁ H₂
      (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.lower i)
      (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.core i) (fun _ => ι G.F.wPoint) ι)
    {A₁ : AnalyticData G.knotPair} {P : KnotComplex (G.knotDiagram A₁ hc₁).Generator → Prop}
    (hP : ∀ A₂ : AnalyticData G.knotPair,
      SurgeryFormula.HoldsForKnotComplex K (G.knotDiagram A₂ hc₁) G.F.zPoint P) :
    ∃ A₂ : AnalyticData G.knotPair, A₂.marked = Δ.marked ∧ A₂.nearDiagonal = Δ.nearDiagonal ∧
      A₂.metric = Δ.metric ∧
      ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace G.S (G.t + 1))),
        (Δ.pairData 0 3 (by decide)).HoldsForGenericPath fun J => J ∈ O →
          ∃ C : KnotComplex (G.knotDiagram A₁ hc₁).Generator,
            IsKnotComplex K (G.knotDiagram A₂ hc₁) G.F.zPoint J C ∧ P C := by
  set E := Δ.pairData 0 3 (by decide)
  let A₂ : AnalyticData G.knotPair :=
    { marked := Δ.marked
      nearDiagonal := Δ.nearDiagonal
      metric := Δ.metric
      isData := E.isData
      meetsEveryRegion := E.meetsEveryRegion
      disjoint_closure := E.disjoint_closure
      w_mem := fun _ => hw }
  obtain ⟨O, hO, h⟩ := AnalyticBridge.exists_holdsForGenericPath_of_diagram
    (G.knotDiagram A₂ hc₁) (Nat.succ_pos G.t) (hP A₂)
  obtain ⟨S, hS, hSd, hSP⟩ := h
  exact ⟨A₂, rfl, rfl, rfl, O, hO, S, hS, hSd, fun J hJ hJO => by
    obtain ⟨⟨C, hC⟩, hall⟩ := hSP J hJ hJO
    exact ⟨C, hC, hall C hC⟩⟩

/-- **Regular paths of the surgery at common data** are generic. -/
theorem exists_surgeryData :
    ∃ A : AnalyticData G.surgeryPair, A.marked = Δ.marked ∧ A.nearDiagonal = Δ.nearDiagonal ∧
      A.metric = Δ.metric ∧
      (Δ.pairData 0 1 (by decide)).HoldsForGenericPath (FlavourLevels.IsPlusRegular A) := by
  set E := Δ.pairData 0 1 (by decide)
  let A : AnalyticData G.surgeryPair :=
    { marked := Δ.marked
      nearDiagonal := Δ.nearDiagonal
      metric := Δ.metric
      isData := E.isData
      meetsEveryRegion := E.meetsEveryRegion
      disjoint_closure := E.disjoint_closure
      w_mem := fun i => E.w_mem i }
  exact ⟨A, rfl, rfl, rfl, FlavourLevels.holdsForGenericPath_isPlusRegular A⟩

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SurgeryGeometry

end
