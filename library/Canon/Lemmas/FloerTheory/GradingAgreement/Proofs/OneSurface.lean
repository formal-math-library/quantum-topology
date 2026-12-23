/-
Two diagrams of one genus on one surface.
-/
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.Reduction
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.FloerAnalysis.SURG.PositiveJacobian
import Canon.Lemmas.Surface.SmoothClassification

/-!
# Diagrams of one genus on one surface

The surfaces of two diagrams of one genus are identified by an orientation preserving
diffeomorphism that carries the basepoint to the basepoint.  So the spread of vanishing in a genus
is that between two pairs of systems of circles on one pointed surface.

## Main definitions

* `FloerTheory.GradingAgreement.SpreadsAlong f`: vanishing passes along such an identification.

## Main results

* `FloerTheory.GradingAgreement.exists_pointed_diffeomorph_surface`: the identification.
* `FloerTheory.GradingAgreement.spreadsInGenus_of_spreadsAlong`: the reduction.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.GradingAgreement

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {o : Manifold.Orientation (𝓡 3) Y} {o' : Manifold.Orientation (𝓡 3) Y'}

omit [CompactSpace Y] in
/-- The surface of a diagram has the genus of the diagram. -/
theorem isOfType_surface (D : AnalyticDiagram o) : _root_.Surface.IsOfType D.Surface D.genus 0 0 :=
  D.isDiagram.complexStructure.isHeegaardSplitting.isOfType_inter.of_homeomorph
    ((D.isDiagram.complexStructure.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr D.isDiagram.complexStructure.range_eq)).symm)

omit [CompactSpace Y] [CompactSpace Y'] in
/-- **One pointed surface in each genus**: the surfaces of two diagrams of one genus are identified
with their orientations and basepoints. -/
theorem exists_pointed_diffeomorph_surface (D : AnalyticDiagram o) (D' : AnalyticDiagram o')
    (h : D'.genus = D.genus) :
    ∃ e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface,
      (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) ∧
        e D.basepoint = D'.basepoint := by
  have hS := isOfType_surface D
  have hS' : _root_.Surface.IsOfType D'.Surface D.genus 0 0 := h ▸ isOfType_surface D'
  have : ConnectedSpace D'.Surface := hS'.connectedSpace
  have : CompactSpace D'.Surface := hS'.compactSpace
  obtain ⟨oS, hoS⟩ := Diag.exists_complexPositive_orientation D.Surface
  obtain ⟨oS', hoS'⟩ := Diag.exists_complexPositive_orientation D'.Surface
  obtain ⟨Z, _, _, _, oZ, Ψ, hΨ⟩ := oS.exists_overEuclidean Complex.finrank_real_complex
  obtain ⟨Z', _, _, _, oZ', Ψ', hΨ'⟩ := oS'.exists_overEuclidean Complex.finrank_real_complex
  obtain ⟨e₀, he₀⟩ := _root_.Surface.exists_diffeomorph_of_isOfType oZ oZ'
    (hS.of_homeomorph Ψ.toHomeomorph) (hS'.of_homeomorph Ψ'.toHomeomorph)
  have he := (hΨ.diffeomorph_trans he₀).diffeomorph_trans hΨ'.diffeomorph_symm
  set e₁ := (Ψ.trans e₀).trans Ψ'.symm
  obtain ⟨π, hπ, -, hπe⟩ := BP.exists_diffeomorph_push (S := D'.Surface) isOpen_univ
    isPreconnected_univ (mem_univ (e₁ D.basepoint)) (mem_univ D'.basepoint)
  refine ⟨e₁.trans π, fun x => ?_, hπe⟩
  exact BP.det_mfderiv_comp_pos (f := e₁) (g := π)
    (e₁.contMDiff.mdifferentiable (by simp) x) (π.contMDiff.mdifferentiable (by simp) _)
    (Surgery.det_mfderiv_pos_of_preserves hoS hoS' (he x)) (hπ _)

/-- Vanishing of `f` passes between two diagrams of rational homology spheres whose pointed
surfaces are identified with their orientations. -/
def SpreadsAlong (f : DegreeFamily) : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
    {o : Manifold.Orientation (𝓡 3) Y} {o' : Manifold.Orientation (𝓡 3) Y'},
    Manifold3.IsRationalHomologySphere (𝓡 3) Y → Manifold3.IsRationalHomologySphere (𝓡 3) Y' →
    ∀ (D : AnalyticDiagram o) (D' : AnalyticDiagram o')
      (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface), 2 ≤ D.genus → D'.genus = D.genus →
      (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) →
      e D.basepoint = D'.basepoint → (∀ t, ∀ x ∈ D.spinGenerators t, f D x = 0) →
      ∀ t, ∀ x ∈ D'.spinGenerators t, f D' x = 0

/-- **The reduction to one surface.** -/
theorem spreadsInGenus_of_spreadsAlong {f : DegreeFamily} (h : SpreadsAlong f) :
    SpreadsInGenus f := fun hY hY' D D' hg hgg hzero => by
  obtain ⟨e, he, hb⟩ := exists_pointed_diffeomorph_surface D D' hgg
  exact h hY hY' D D' e hg hgg he hb hzero

end FloerTheory.GradingAgreement

end
