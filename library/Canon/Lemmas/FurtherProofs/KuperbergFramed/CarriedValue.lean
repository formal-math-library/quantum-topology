/-
Framed Heegaard diagrams and their loose scalars, carried by a diffeomorphism.
-/
import Canon.Lemmas.Kuperberg.FramedDiagramDiffeomorph
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseCode

/-!
# Loose scalars under diffeomorphisms

An orientation-preserving diffeomorphism `φ` which carries the frame field `F` to the frame field
`G`, in the sense that `G (φ p) = dφ_p ∘ F p`, carries a Heegaard diagram framed by `F` to one
framed by `G`, with the same rotations and twists along its circles.  So the loose scalars are the
same.

## Main results

* `IsReadingElement.map`: the scalar.
* `IsCombed.map_diffeomorph`: the framed diagram.
-/

open CategoryTheory MonoidalCategory Set Kuperberg
open scoped Manifold ContDiff

universe v u

namespace FurtherProofs.KuperbergFramed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H] {P : TypedIntegrals H L} {g : ℕ}

/-- The scalars of two families of circles depend on their crossings only, so they do not change
under an injective map. -/
theorem IsReadingElement.map {S S' : Type*} {φ : S → S'} (hφ : Function.Injective φ)
    {α β : Fin g → Circle → S} {θl : Fin g → ℝ} {ϑl ψl : Fin g → ℝ → ℝ} {θu : Fin g → ℝ}
    {ϑu ψu : Fin g → ℝ → ℝ} {z : End (𝟙_ C)} (h : IsReadingElement P α β θl ϑl ψl θu ϑu ψu z) :
    IsReadingElement P (fun i w => φ (α i w)) (fun j w => φ (β j w)) θl ϑl ψl θu ϑu ψu z := by
  obtain ⟨c, lower, upper, n, t, ⟨i, j, s, u, hx, hinj, hall, hlow, hupp⟩, hval⟩ := h
  refine ⟨c, lower, upper, n, t, ⟨i, j, s, u, fun x => ?_, fun x y e => hinj x y (hφ e),
    fun i₀ j₀ z w e => ?_, hlow, hupp⟩, hval⟩
  · obtain ⟨hs, hu, e, h⟩ := hx x
    exact ⟨hs, hu, congrArg φ e, h⟩
  · obtain ⟨x, e'⟩ := hall i₀ j₀ z w (hφ e)
    exact ⟨x, congrArg φ e'⟩

variable {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B'}
  {M M' : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M]
  [TopologicalSpace M'] [T2Space M'] [ChartedSpace B' M'] [IsManifold I' ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
  {G : (q : M') → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I' q} {H₁ H₂ : Set M}
  {α β : Fin g → Circle → M}

/-- An orientation-preserving diffeomorphism carries a framed diagram to a framed diagram, with the
same rotations and twists. -/
theorem IsCombed.map_diffeomorph (φ : M ≃ₘ^∞⟮I, I'⟯ M') (hφ : o.Preserves o' φ)
    (hG : ∀ p v, G (φ p) v = mfderiv I I' φ p (F p v)) {h : M → ℝ} {θl : Fin g → ℝ}
    {ϑl ψl : Fin g → ℝ → ℝ} {θu : Fin g → ℝ} {ϑu ψu : Fin g → ℝ → ℝ}
    (hc : IsCombed o F H₁ H₂ α β h θl ϑl ψl θu ϑu ψu) :
    IsCombed o' G (φ '' H₁) (φ '' H₂) (fun i z => φ (α i z)) (fun j z => φ (β j z))
      (fun q => h (φ.symm q)) θl ϑl ψl θu ϑu ψu := by
  have himage : ∀ S : Set M, φ '' S = {q | φ.symm q ∈ S} := fun S => by
    ext q
    exact ⟨fun ⟨p, hp, e⟩ => by rw [← e]; simpa using hp,
      fun hq => ⟨φ.symm q, hq, φ.apply_symm_apply q⟩⟩
  refine ⟨hc.isFraming.map_diffeomorph φ hφ hG, hc.isHeegaardDiagram.image φ.toHomeomorph,
    hc.contMDiff.comp φ.symm.contMDiff, ?_, ?_, fun q hq => ?_, fun i => ?_, fun j => ?_⟩
  · rw [himage, hc.eq_lower]
    rfl
  · rw [himage, hc.eq_upper]
    rfl
  · obtain ⟨p, rfl⟩ := φ.surjective q
    obtain ⟨i, hi⟩ := hc.regular p (by simpa using hq)
    exact ⟨i, (frameGradient_map_diffeomorph φ hG h p i).trans_ne hi⟩
  · obtain ⟨ψ₀, h0, hl⟩ := hc.lower i
    exact ⟨ψ₀, h0, hl.map_diffeomorph φ hφ hG⟩
  · obtain ⟨ψ₀, h0, hu⟩ := hc.upper j
    exact ⟨ψ₀, h0, hu.map_diffeomorph φ hφ hG⟩

end FurtherProofs.KuperbergFramed
