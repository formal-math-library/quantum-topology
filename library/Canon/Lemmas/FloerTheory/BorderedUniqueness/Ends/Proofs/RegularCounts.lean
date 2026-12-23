/-
The hat differential of a nice glued diagram at every regular path, read on its code.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.HasUnitCycle
import Canon.Lemmas.FloerAnalysis.HAT.CodeCount
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.Assembly
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.ModelOrbit
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.Parity
import Canon.Lemmas.FloerAnalysis.NICE.Proofs.Shape

/-!
# The glued differential at regular paths

When the glued diagram of two pieces has a reading of an admissible code with bigon and square
faces it is nice, so no disc can break.  The parity of the discs of each class is then the same
at all regular paths, and the matrix of the hat differential at any of them is that of the
polygon counts of the code, however far it is from the complex structure.

## Main results

* `FloerTheory.BorderedUniqueness.hatMatrix_eq_polygonCount_of_isRegularBothWays`: the matrix.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set HeegaardFloer FloerAnalysis FloerAnalysis.CodeCells BorderedFloer BorderedFloer.Gluing

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W} {hd : 0 < L.genus + H.genus}

/-- **The differential at a regular path.**  At every regular path of any data the coefficients
are the numbers modulo two of the bigons and squares of the code. -/
theorem hatMatrix_eq_polygonCount_of_isRegularBothWays
    (data : FarFloer.Based.AnalyticData (gluedBased L H)) {m : ℕ}
    {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    {circ : Fin m × Bool → Fin (gluedDiagram L H hd).d} {B : Finset (Fin m × ZMod 4)}
    {σ : Fin m × ZMod 4 ≃ (Cells.cellPair (gluedDiagram L H hd)).Dart}
    (h : IsReading (Cells.cellPair (gluedDiagram L H hd)) (gluedBasepoint L H) edge circ B σ)
    (hbs : HasBigonSquareFaces edge B) (hadm : IsAdmissibleCode edge B)
    {e : {x : Finset (Fin m) // IsGenerator circ x} ≃ (gluedBased L H).Generator}
    (he : ∀ x d, (Cells.cellPair (gluedDiagram L H hd)).vertexSet (e x).1 (σ d) ↔ d.1 ∈ x.1)
    {J : EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}
    (hJ : data.IsPath J) (hreg : IsRegularBothWays (gluedBased L H) J)
    (x y : {x : Finset (Fin m) // IsGenerator circ x}) :
    hatMatrix (gluedBased L H) J (e x) (e y) = (polygonCount edge B x.1 y.1 : ZMod 2) := by
  set D := gluedDiagram L H hd
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  let A : FloerAnalysis.AnalyticData D :=
    ⟨⟨data.marked, data.nearDiagonal, data.metric, data.isData, data.meetsEveryRegion⟩,
      data.disjoint_closure, data.w_mem⟩
  have hoff : gluedBasepoint L H ∈ (Cells.cellPair D).off := by
    refine (Cells.CurvePair.mem_off_iff (Cells.cellPair D)).2 ?_
    rw [Bool.forall_bool]
    exact ⟨fun hm => D.w_notMem (0 : Fin 1) (Or.inl hm),
      fun hm => D.w_notMem (0 : Fin 1) (Or.inr hm)⟩
  have hw : ∀ i, D.w i = gluedBasepoint L H := fun _ => rfl
  have hn : Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) :=
    (base_props hoff hw).1 ▸ h.isNice hbs
  have hd2 : 2 ≤ D.d := by
    show 2 ≤ L.genus + H.genus
    simp only [AnalyticBorderedDiagram.genus]
    omega
  have hindex : TR.HasDiscIndex A 4 := TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs A)
  refine hatDifferential_eq_polygonCount (D := D) (J := J) h he hoff hw hbs hadm
    (fun x y φ hφ hμ => ⟨fun f hf hpoly => ?_, fun hno => ?_⟩) (realisesIndexOne_of_two_le hd2)
    (fun x y φ f hf hφ hμ hpos => Cells.isEmptyPolygon_of_index_one hn hf hpos
      ((hf.isWFree_iff fun i => D.w_notMem i).1 hφ) (D.maslovIndex_eq_measures x y hμ hf)) x y
  · refine NICE.odd_ncard_biUnion_discs A (p := 4) hJ hf hφ hμ (fun ψ hψ u hu => ?_)
      (NICE.ncard_eq_one_and_isRegularDisc_of_isEmptyPolygon A hp hp' hindex hpoly)
      fun J' hJ' ψ _ hwψ hμψ h₁ h₂ => NICE.finite_and_ncard_mod_two_eq A
        (Cells.hasNoFlatDomains_of_isNiceDiagram hn) hp hp' J J' hJ hJ' x y ψ hwψ hμψ h₁ h₂
    obtain ⟨-, hW, rfl, hhol⟩ := hu
    exact hreg.1 _ _ u hW hhol (GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses x.2 hψ one_ne_zero hW rfl)
  · refine eq_empty_iff_forall_notMem.2 fun u hu => ?_
    obtain ⟨f, hf, hpos, hf0, hform⟩ := Cells.exists_domain_of_mem_moduliSpace A hJ hu hφ hμ
    exact hno ⟨f, hf, Cells.isEmptyPolygon_of_index_one hn hf hpos hf0 hform⟩

end FloerTheory.BorderedUniqueness

end
