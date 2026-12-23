/-
The complement of the figure-eight knot as a complete hyperbolic 3-manifold.
-/
import Canon.Knot.HyperbolicKnot
import Canon.Lemmas.FurtherTheory.KnotTriangulations.FigureEight
import Canon.Lemmas.FurtherTheorems.FigureEightComplement.Collapse
import Canon.Lemmas.FurtherTheorems.FigureEightComplement.Volume

/-!
# The complement of the figure-eight knot

The complement of the figure-eight knot in the 3-sphere is homeomorphic to the orbit space of a
group of isometries of hyperbolic 3-space, with volume `6 Λ(π/3)`.

## Main results

* `FurtherTheorems.FigureEight.exists_completeStructure`
* `FurtherTheorems.FigureEight.isHyperbolicKnot`
-/

noncomputable section

open Hyperbolic FurtherTheory FurtherTheory.TriangulationSigns
open scoped Manifold

namespace FurtherTheorems.FigureEight

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The complement of the figure-eight knot** is the orbit space. -/
theorem exists_homeomorph_complement (hK : K.IsotopicB Knot.figureEight.toSphere) :
    Nonempty (K.complement ≃ₜ Orbits) := by
  obtain ⟨T, φ, hg, hi, -, hK⟩ := isGluedPair_figureEight hK
  have hπ := tableGluing_gluedSpace (p := hPartner) hi φ (by decide) T.perm_apex
    (fun f => (hg f).1) fun f => (hg f).2
  obtain ⟨e⟩ := exists_homeomorph_compl hπ
  have h : (T.homeo '' edge fun x => Quot.mk _ (tetrahedraHomeomorph hi φ x)) = K.carrier := by
    have h0 : IsAlone (X := figureEightHTriangulation) (0 : Fin 3) {2, 3} := by
      unfold IsAlone figureEightHTriangulation
      decide
    rw [← hK]
    ext p
    constructor
    · rintro ⟨_, ⟨x, h2, h3, rfl⟩, rfl⟩
      refine ⟨(0 : Fin 3), ⟨{2, 3}, rfl⟩, ⟨x, x.2, fun a h => absurd h (hi _ a)⟩, rfl, ?_, rfl⟩
      intro a ha
      fin_cases a
      · exact h2
      · exact h3
      · simp at ha
      · simp at ha
    · rintro ⟨t, s, x, he, hx, rfl⟩
      obtain ⟨rfl, rfl⟩ := h0.edge_eq_iff.1 he
      exact ⟨_, ⟨⟨x.1, x.2.1⟩, hx 0 (by simp), hx 1 (by simp), rfl⟩, rfl⟩
  have h' : T.homeo '' (edge fun x => Quot.mk _ (tetrahedraHomeomorph hi φ x))ᶜ = K.complement := by
    rw [Set.image_compl_eq T.homeo.bijective, h]
    rfl
  exact ⟨(Homeomorph.setCongr h'.symm).trans ((T.homeo.image _).symm.trans e)⟩

/-- **A hyperbolic structure.**  The orbit space makes the complement a complete hyperbolic
3-manifold, with the volume of two regular ideal tetrahedra. -/
theorem exists_completeStructure (hK : K.IsotopicB Knot.figureEight.toSphere) :
    ∃ S : CompleteStructure K.complement, S.Γ = group ∧
      S.volume = ENNReal.ofReal (6 * lobachevsky (Real.pi / 3)) := by
  obtain ⟨e⟩ := exists_homeomorph_complement hK
  exact ⟨model.transport e, rfl, volume_model⟩

/-- **The figure-eight knot is hyperbolic.** -/
theorem isHyperbolicKnot (hK : K.IsotopicB Knot.figureEight.toSphere) : K.IsHyperbolicKnot := by
  obtain ⟨S, hS, hv⟩ := exists_completeStructure hK
  exact ⟨S, hS ▸ group_le, hv ▸ ENNReal.ofReal_lt_top⟩

end FurtherTheorems.FigureEight

end
