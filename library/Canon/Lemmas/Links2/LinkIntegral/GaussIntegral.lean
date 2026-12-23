/-
A knot whose Gauss integral is not zero.
-/
import Canon.Lemmas.Jacobi.KnotSeriesLowDegree
import Canon.Lemmas.Jacobi.Universality.ChordResolution
import Canon.Lemmas.Vassiliev.SymbolUnique
import Canon.Published2.LinkIntegral.Integral

/-!
# A knot whose Gauss integral is not zero

At a double point of a curve the Gauss integrals of the two resolutions differ by two in the limit,
so they are not all zero.
-/

open MeasureTheory Jacobi Jacobi.Diagram Universality Filter
open scoped Manifold Classical

namespace Published2.LinkIntegral

/-- For the form of Gauss the integral of the diagram with one chord is that of its graph. -/
theorem integral_singleChord (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    integral gaussForm (singleChord.toTangleDiagram fun v => v.elim0) {Sum.inr (0 : Fin 2)}
      (fun _ => γ) = singleChord.knotConfigurationIntegral γ := by
  have hS : configurationSpace (singleChord.toTangleDiagram fun v => v.elim0) (fun _ => γ) =
      singleChord.knotConfigurationDomain γ :=
    Set.ext fun x => and_congr_right fun _ => and_congr_left fun _ => ⟨fun H => H (), fun H _ => H⟩
  have hT : singleChord.edgeTails = {Sum.inr 0} := by
    unfold singleChord
    decide
  have hη (x y a b a' b' : EuclideanSpace ℝ (Fin 3)) : gaussForm (x, y) ![(a, b), (a', b')] =
      Manifold.solidAngleForm (y - x) ![b - a, b' - a'] := by
    show Manifold.solidAngleForm (y - x) _ = _
    congr 1
    ext i
    fin_cases i <;> rfl
  have hF (p : Fin 0 ⊕ Fin 2 → EuclideanSpace ℝ (Fin 3))
      (w : HalfEdge (Fin 0) (Fin 2) → Fin 0 ⊕ Fin 2 → EuclideanSpace ℝ (Fin 3)) :
      edgeProduct gaussForm singleChord {Sum.inr 0} p w =
        singleChord.directionFormValue singleChord.edgeTails p w := by
    rw [hT]
    simp only [edgeProduct, directionFormValue, hη]
  show ∫ x in configurationSpace (singleChord.toTangleDiagram _) fun _ => γ, _ = _
  rw [hS]
  exact integral_congr_ae (Eventually.of_forall fun x => hF _ _)

/-- The Gauss integral of some knot is not zero. -/
theorem exists_integral_singleChord_ne_zero :
    ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      integral gaussForm (singleChord.toTangleDiagram fun v => v.elim0) {Sum.inr (0 : Fin 2)}
        (fun _ => K 0) ≠ 0 := by
  simp only [integral_singleChord]
  obtain ⟨S, -⟩ := Vassiliev.exists_singularLink_branch_eq (fun _ : Fin 1 => (1 : ℝ)) (fun _ => 2)
    (fun _ => ⟨zero_le_one, by linarith [Real.pi_gt_three]⟩)
    (fun _ => ⟨zero_le_two, by linarith [Real.pi_gt_three]⟩)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ _ => by norm_num)
  obtain ⟨g, -, -, r₀, -, -, -, hr₀, -, hres, hlim⟩ := exists_chordResolution S
  have hall : ∀ φ : Fin (2 * 1) ≃ Fin 1 × Bool, ∀ l, singleChord.pair (Sum.inr l) =
      Sum.inr (φ.symm ((φ l).1, !(φ l).2)) := by decide
  have hcount : namingCount (branchParam S) singleChord = 2 := by
    refine (congrArg Finset.card (Finset.filter_congr fun φ _ => ?_)).trans
      ((card_increasing _ (branchParam_injective S)).trans rfl)
    exact and_iff_right (hall φ)
  have hgap := hlim singleChord isLoopFree_singleChord
  rw [hcount] at hgap
  obtain ⟨r, hr, hnear⟩ := ((Eventually.and (Ioo_mem_nhdsGT hr₀)
    (hgap.eventually (Metric.ball_mem_nhds _ one_pos)))).exists
  obtain ⟨T, -, hiso⟩ := hres r hr
  choose K hK hKg using fun ε => hiso ε
  by_contra hne
  push Not at hne
  have hz : (altSum fun ε => singleChord.knotConfigurationIntegral (g r ε)) = 0 :=
    Finset.sum_eq_zero fun ε _ => by simp [← hKg ε, hne]
  rw [hz, Real.dist_eq] at hnear
  norm_num at hnear

end Published2.LinkIntegral
