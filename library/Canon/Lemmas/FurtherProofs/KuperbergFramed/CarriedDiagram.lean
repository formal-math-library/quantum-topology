/-
Framed Heegaard diagrams carried by an isotopy.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Shrink

/-!
# Framed Heegaard diagrams carried by an isotopy

An isotopy of the manifold which keeps the two handlebodies and the ball around the singular point
carries a framed Heegaard diagram to a diagram which presents a homotopic framing, with the same
scalar.

## Main results

* `IsLooseElement.exists_carried`: the carried diagram.
-/

open CategoryTheory MonoidalCategory Set Filter Metric Kuperberg Manifold
open scoped Manifold ContDiff Topology

universe v u

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {g : ℕ}
  {α β : Fin g → Circle → M} {χ : EuclideanSpace ℝ (Fin 3) → M} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [SymmetricCategory C] [Preadditive C] {H L : C} [HopfObj H]
  {P : TypedIntegrals H L} {z : End (𝟙_ C)}

/-- **A framed Heegaard diagram carried by an isotopy** which keeps the two handlebodies and the
ball around the singular point. -/
theorem IsLooseElement.exists_carried (hF : IsLooseElement P o F h α β χ z)
    {Ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Ψ p.1 p.2) (h0 : ∀ x, Ψ 0 x = x)
    (hsign : ∀ p, SignType.sign (h (Ψ 1 p)) = SignType.sign (h p))
    (hfix : ∀ᶠ v in 𝓝ˢ (closedBall 0 1), Ψ 1 (χ v) = χ v) : ∃ G, FramingHomotopic o F G ∧
      IsLooseElement P o G h (fun i w => Ψ 1 (α i w)) (fun j w => Ψ 1 (β j w)) χ z := by
  obtain ⟨θl, ϑl, ψl, θu, ϑu, ψu, hc, -⟩ := hF.2
  obtain ⟨G, hG⟩ := exists_frame_map_diffeomorph (Ψ 1) F
  refine ⟨G, framingHomotopic_of_family hΨ h0 hc.isFraming hG, ?_⟩
  have h2 := (hF.map_diffeomorph (Ψ 1)
    (Orientation.preserves_of_diffeomorph_family _ Ψ hΨ (Diffeomorph.ext h0) 1) hG).congr_sides
      hc.contMDiff (fun p hp h0 => ?_) fun p => ?_
  · have he : ∀ᶠ v in 𝓝ˢ (closedBall 0 1), χ v = Ψ 1 (χ v) := hfix.mono fun v hv => hv.symm
    refine ⟨⟨hF.1.chart, fun v hv i w => ?_, h2.1.lower.congr_chart (.inr rfl) he,
      h2.1.upper.congr_chart (.inl rfl) he⟩, h2.2⟩
    have h3 := hfix.self_of_nhdsSet v (mem_closedBall_zero_iff.2 hv)
    exact ⟨fun e => (hF.1.off v hv i w).1 ((Ψ 1).injective (h3.trans e)),
      fun e => (hF.1.off v hv i w).2 ((Ψ 1).injective (h3.trans e))⟩
  · obtain ⟨i, hi⟩ := hc.regular p hp
    exact hi (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L _) h0)
  · have := hsign ((Ψ 1).symm p)
    rwa [Diffeomorph.apply_symm_apply] at this

end FurtherProofs.KuperbergFramed
