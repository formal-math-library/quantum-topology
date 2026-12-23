/-
The hat differential of a glued diagram near the complex structure, read on its code.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.NiceCounts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.UnitCycle
import Canon.Lemmas.FloerAnalysis.HAT.CodeCount

/-!
# The glued differential near the complex structure

When the glued diagram of two pieces has a reading of an admissible code with bigon and square
faces, the matrix of its hat differential at every path of any data close to the complex
structure is that of the polygon counts of the code.

## Main results

* `FloerTheory.BorderedUniqueness.eventually_hatMatrix_eq_polygonCount`: the matrix.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.CodeCells BorderedFloer
  BorderedFloer.Gluing FarFloer.Based

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W} {hd : 0 < L.genus + H.genus}

/-- A nonempty moduli space has a nonempty quotient by translations. -/
theorem moduliSpace_eq_empty {J : EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}
    {x y : SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d}
    {φ : WhitneyClass (torus (range ∘ (gluedBased L H).lower))
      (torus (range ∘ (gluedBased L H).upper)) x y}
    (h : unparametrizedModuli 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) J
      (torus (range ∘ (gluedBased L H).lower)) (torus (range ∘ (gluedBased L H).upper)) x y φ = ∅) :
    moduliSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) J (torus (range ∘ (gluedBased L H).lower))
      (torus (range ∘ (gluedBased L H).upper)) x y φ = ∅ :=
  eq_empty_iff_forall_notMem.2 fun u hu =>
    eq_empty_iff_forall_notMem.1 h _ ⟨u, hu, rfl⟩

/-- **The differential near the complex structure.**  At every path of data near the complex
structure the coefficients are the numbers modulo two of the bigons and squares of the code. -/
theorem eventually_hatMatrix_eq_polygonCount (data : AnalyticData (gluedBased L H)) {m : ℕ}
    {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    {circ : Fin m × Bool → Fin (gluedDiagram L H hd).d} {B : Finset (Fin m × ZMod 4)}
    {σ : Fin m × ZMod 4 ≃ (Cells.cellPair (gluedDiagram L H hd)).Dart}
    (h : IsReading (Cells.cellPair (gluedDiagram L H hd)) (gluedBasepoint L H) edge circ B σ)
    (hbs : HasBigonSquareFaces edge B) (hadm : IsAdmissibleCode edge B)
    {e : {x : Finset (Fin m) // IsGenerator circ x} ≃ (gluedBased L H).Generator}
    (he : ∀ x d, (Cells.cellPair (gluedDiagram L H hd)).vertexSet (e x).1 (σ d) ↔ d.1 ∈ x.1) :
    ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)) in
      𝓝[{K | data.IsPath K}] complexStructurePath (d := (gluedBased L H).d)
        (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d),
      ∀ x y, hatMatrix (gluedBased L H) K (e x) (e y) = (polygonCount edge B x.1 y.1 : ZMod 2) := by
  have hoff : gluedBasepoint L H ∈ (Cells.cellPair (gluedDiagram L H hd)).off := by
    refine (Cells.CurvePair.mem_off_iff (Cells.cellPair (gluedDiagram L H hd))).2 ?_
    rw [Bool.forall_bool]
    exact ⟨fun hm => (gluedDiagram L H hd).w_notMem (0 : Fin 1) (Or.inl hm),
      fun hm => (gluedDiagram L H hd).w_notMem (0 : Fin 1) (Or.inr hm)⟩
  have hw : ∀ i, (gluedDiagram L H hd).w i = gluedBasepoint L H := fun _ => rfl
  have hnice : Manifold3.IsNiceDiagram (univ : Set (gluedDiagram L H hd).Surface)
      (gluedDiagram L H hd).lower (gluedDiagram L H hd).upper (range (gluedDiagram L H hd).w) :=
    (base_props hoff hw).1 ▸ h.isNice hbs
  have hd2 : 2 ≤ (gluedDiagram L H hd).d := by
    show 2 ≤ L.genus + H.genus
    simp only [AnalyticBorderedDiagram.genus]
    omega
  filter_upwards [eventually_hasPolygonCounts data hnice] with K hK x y
  refine hatDifferential_eq_polygonCount (D := gluedDiagram L H hd) (J := K) h he hoff hw hbs hadm
    (fun x y φ hφ hμ => ?_) (realisesIndexOne_of_two_le hd2)
    (fun x y φ f hf hφ hμ hpos => Cells.isEmptyPolygon_of_index_one hnice hf hpos
      ((hf.isWFree_iff fun i => (gluedDiagram L H hd).w_notMem i).1 hφ)
      ((gluedDiagram L H hd).maslovIndex_eq_measures x y hμ hf)) x y
  obtain ⟨hone, hnone⟩ := hK x y φ hφ hμ
  exact ⟨fun f hf hp => ⟨0, hone f hf hp⟩, fun hno => moduliSpace_eq_empty (hnone hno)⟩

end FloerTheory.BorderedUniqueness

end
