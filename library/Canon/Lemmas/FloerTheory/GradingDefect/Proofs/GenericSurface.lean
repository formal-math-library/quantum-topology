/-
A generic complex structure on the surface of a diagram.
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.GenericStructureExists
import Canon.Lemmas.FloerAnalysis.Diag.SphereThroughGenerator
import Canon.Lemmas.FloerAnalysis.SURG.PositiveJacobian
import Canon.Bridge.Proofs.Surface.ClosedModel
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Surface.TorusType

/-!
# Generic structures on the surface of a diagram

For finitely many points of the surface of a diagram, an orientation preserving diffeomorphism
carries it to a Riemann surface on which no non-constant sphere passes through a generator of two
families of circles whose crossings lie among the points.

## Main results

* `FloerTheory.GradingDefect.isOfType_surface`: the genus of the surface.
* `FloerTheory.GradingDefect.exists_diffeomorph_generic_of_isOfType`,
  `FloerTheory.GradingDefect.exists_diffeomorph_generic`: the structure.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.GradingDefect

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- The surface of a diagram with analytic data is closed, of the genus of the diagram. -/
theorem isOfType_surface (D : AnalyticDiagram o) : Surface.IsOfType D.Surface D.genus 0 0 := by
  have hι := D.isDiagram.complexStructure
  let j : D.Surface ≃ₜ ↥(D.lowerBody ∩ D.upperBody) :=
    hι.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hι.range_eq)
  obtain ⟨eS⟩ := D.isDiagram.isPointed.isHeegaardSplitting.nonempty_homeomorph_inter_standard
  exact Surface.isOfType_of_homeomorph_standard (j.trans eS)

/-- **A generic surface.**  For a finite set `P` of a closed Riemann surface of genus `g`, an
orientation preserving diffeomorphism onto a Riemann surface lets no non-constant sphere through a
generator of two families of circles, the first disjoint, that cross only in `P`. -/
theorem exists_diffeomorph_generic_of_isOfType {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) {P : Set S} (hP : P.Finite) :
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : ChartedSpace ℂ T) (_ : RiemannSurface T)
      (_ : Nonempty T) (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T),
      (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x : ℂ →L[ℝ] ℂ).det) ∧
      ∀ a b : Fin g → Circle → S, Pairwise (Disjoint on (range ∘ a)) →
        (∀ i j, range (a i) ∩ range (b j) ⊆ P) →
        ∀ u v : ℂ → SymmetricProductSpace T g, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) u →
          MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin g → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
          u 0 ∈ torus (range ∘ fun i => φ ∘ a i) ∩ torus (range ∘ fun j => φ ∘ b j) →
            ∀ z, u z = u 0 := by
  obtain ⟨oS, hoS⟩ := Diag.exists_complexPositive_orientation S
  obtain ⟨X, _, _, _, oX, Ψ, hΨ⟩ := oS.exists_overEuclidean Complex.finrank_real_complex
  obtain ⟨T, tT, cT, rT, _, nT, _, _, oT, Φ, hoT, -, hΦ, hgen⟩ :=
    Diag.exists_generic_complexStructure (hS.of_homeomorph Ψ.toHomeomorph) oX
      (hP.image Ψ)
  refine ⟨T, tT, cT, rT, nT, Ψ.trans Φ.symm, fun x =>
    Surgery.det_mfderiv_pos_of_preserves hoS hoT ((hΨ.diffeomorph_trans hΦ.diffeomorph_symm) x),
    fun a b ha hab => Diag.forall_eq_apply_zero_of_mem_torus_inter (fun i j hij => ?_)
      (Q := Φ ⁻¹' (Ψ '' P)) (fun i j x hx => ?_) fun p hp hpP => hgen p hp hpP⟩
  · simp only [onFun, comp_apply, range_comp]
    exact (disjoint_image_iff (Ψ.trans Φ.symm).injective).2 (ha hij)
  · obtain ⟨⟨s, rfl⟩, t, ht⟩ := hx
    refine ⟨a i s, hab i j ⟨mem_range_self s, t, (Ψ.trans Φ.symm).injective ht⟩, ?_⟩
    simp

/-- **A generic surface of a diagram.** -/
theorem exists_diffeomorph_generic (D : AnalyticDiagram o) {P : Set D.Surface} (hP : P.Finite) :
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : ChartedSpace ℂ T) (_ : RiemannSurface T)
      (_ : Nonempty T) (φ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T),
      (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x : ℂ →L[ℝ] ℂ).det) ∧
      ∀ a b : Fin D.genus → Circle → D.Surface, Pairwise (Disjoint on (range ∘ a)) →
        (∀ i j, range (a i) ∩ range (b j) ⊆ P) →
        ∀ u v : ℂ → SymmetricProductSpace T D.genus, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin D.genus → ℂ) u →
          MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin D.genus → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
          u 0 ∈ torus (range ∘ fun i => φ ∘ a i) ∩ torus (range ∘ fun j => φ ∘ b j) →
            ∀ z, u z = u 0 :=
  exists_diffeomorph_generic_of_isOfType (isOfType_surface D) hP

end FloerTheory.GradingDefect

end
