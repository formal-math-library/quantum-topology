/-
Analytic data over an arbitrary pointed diagram.
-/
import Canon.Lemmas.FloerTheory.GradingDefect.Proofs.CommonSurface
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists

/-!
# Analytic data over a pointed diagram

A pointed Heegaard diagram in general position, with any complex structure on its surface, has
analytic data: a complex structure generic for its finitely many crossings, read through a
diffeomorphism of positive Jacobian, with marked points, a neighbourhood of the diagonal and a
metric.

## Main results

* `FloerTheory.exists_analyticDiagram_of_isComplexHeegaardDiagram`: the diagram with data, on
  the same handlebodies, circles and basepoint.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {g : ℕ} {H₁ H₂ : Set Y}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y}
  {α β : Fin (g + 1 - 1) → Circle → Y} {z : Y}

/-- **Analytic data exist over every pointed diagram.**  A diagram in general position with a
complex structure has a diagram with analytic data on the same handlebodies, with the same circles
and basepoint. -/
theorem exists_analyticDiagram_of_isComplexHeegaardDiagram
    (h : IsComplexHeegaardDiagram o g 1 H₁ H₂ α β (fun _ => z) ι) :
    ∃ E : AnalyticDiagram o, E.genus = g ∧ E.lowerBody = H₁ ∧ E.upperBody = H₂ ∧
      E.inclusion E.basepoint = z ∧ (fun i => E.inclusion ∘ E.lower i) ≍ α ∧
      (fun i => E.inclusion ∘ E.upper i) ≍ β := by
  obtain ⟨a, b, w', hab, hw⟩ := PointedDiagram.exists_lifts_of_isComplex h
  have : Nonempty S := ⟨w' 0⟩
  obtain ⟨hA, hB, hAB⟩ := DiagramClasses.isCurveFamily_and_crosses h hab
  have hsp := h.complexStructure.isHeegaardSplitting
  have hS : Surface.IsOfType S g 0 0 := hsp.isOfType_inter.of_homeomorph
    ((h.complexStructure.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr h.complexStructure.range_eq)).symm)
  -- the complex structure, generic for the crossings
  obtain ⟨T, tT, cT, rT, nT, e, he, hgen⟩ :=
    GradingDefect.exists_diffeomorph_generic_of_isOfType hS
      (P := (⋃ i, range (a i)) ∩ ⋃ j, range (b j)) (finite_curves_inter hA hB hAB)
  have hι : ∀ x, (ι ∘ e.symm) (e x) = ι x := fun x => congrArg ι (e.symm_apply_apply x)
  have hD : IsComplexHeegaardDiagram o g 1 H₁ H₂ α β (fun _ => z) (ι ∘ e.symm) :=
    { isPointed := h.isPointed
      complexStructure := FloerTheory.GradingDefect.isSurfaceComplexStructure_comp_diffeomorph e.symm
        (BP.det_mfderiv_symm_pos e he) h.complexStructure
      lower_isSmoothEmbedding := h.lower_isSmoothEmbedding
      upper_isSmoothEmbedding := h.upper_isSmoothEmbedding
      exists_crossing := h.exists_crossing }
  have ha : (fun i => (ι ∘ e.symm) ∘ e ∘ a i) = α :=
    funext fun i => funext fun u => (hι _).trans (hab i u).1
  have hb : (fun i => (ι ∘ e.symm) ∘ e ∘ b i) = β :=
    funext fun i => funext fun u => (hι _).trans (hab i u).2
  have hz : (ι ∘ e.symm) (e (w' 0)) = z := (hι _).trans (hw 0)
  have hab' : ∀ i u, (ι ∘ e.symm) (e (a i u)) = α i u ∧ (ι ∘ e.symm) (e (b i u)) = β i u :=
    fun i u => ⟨(hι _).trans (hab i u).1, (hι _).trans (hab i u).2⟩
  obtain ⟨hA', hB', hAB'⟩ :=
    DiagramClasses.isCurveFamily_and_crosses (a := fun i => e ∘ a i) (b := fun i => e ∘ b i) hD
      hab'
  have : CompactSpace T := ⟨hD.complexStructure.isEmbedding.isCompact_iff.2 (by
    rw [image_univ, hD.complexStructure.range_eq]
    exact (hsp.isClosed_fst.inter hsp.isClosed_snd).isCompact)⟩
  have hoff := DiagramClasses.basepoint_notMem hD (a := fun i => e ∘ a i)
    (b := fun i => e ∘ b i) hab' (w' := fun _ => e (w' 0)) (fun _ => hz) 0
  obtain ⟨M, V, η, hzM, hmeet, hV, hJ⟩ := Diag.exists_analyticData hA' hB' hAB'
    (finite_singleton (e (w' 0))) (disjoint_singleton_left.2 fun hm => by
      obtain ⟨j, hj | hj⟩ := mem_iUnion.1 hm
      exacts [(hoff j).1 hj, (hoff j).2 hj])
  have hdiag : IsComplexHeegaardDiagram o g 1 H₁ H₂ (fun i => (ι ∘ e.symm) ∘ e ∘ a i)
      (fun i => (ι ∘ e.symm) ∘ e ∘ b i) (fun _ => (ι ∘ e.symm) (e (w' 0))) (ι ∘ e.symm) := by
    rw [ha, hb, hz]
    exact hD
  exact ⟨{
    genus := g
    lowerBody := H₁
    upperBody := H₂
    Surface := T
    inclusion := ι ∘ e.symm
    lower := fun i => e ∘ a i
    upper := fun i => e ∘ b i
    basepoint := e (w' 0)
    isDiagram := hdiag
    sphere_eq_const := fun u v hu hv huv h0 => hgen a b hA.disjoint
      (fun i j => inter_subset_inter (subset_iUnion (fun i => range (a i)) i)
        (subset_iUnion (fun j => range (b j)) j)) u v hu hv huv h0
    marked := M
    nearDiagonal := V
    metric := η
    exists_isNearlySymmetric := hJ
    meetsEveryRegion := hmeet
    basepoint_mem_marked := hzM rfl
    disjoint_closure := hV }, rfl, rfl, rfl, hz, heq_of_eq ha, heq_of_eq hb⟩

end FloerTheory
