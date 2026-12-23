import Canon.Bridge.Proofs.Clasper.DiffeomorphTransport
import Canon.Published2.ClasperLink.Image

/-!
# The image of a link with arcs under a diffeomorphism

## Main results

* `Published2.Links.ClasperLink.mapDiffeomorph_eq`: the image of the proofs is the official one.
-/

open scoped Manifold ContDiff

namespace Published2.Links.ClasperLink

/-- **The image of a link with arcs and circles under a diffeomorphism in the proofs is the official
image**, for every diffeomorphism that carries the marked points to the marked points. -/
theorem mapDiffeomorph_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I ∞ M] [IsManifold I' ∞ M'] [T2Space M'] {a c : ℕ}
    {P : Fin a × Bool → M} {P' : Fin a × Bool → M'} (γ : Clasper.Link I M P c)
    (Φ : M ≃ₘ⟮I, I'⟯ M') (h : ∀ e, Φ (P e) = P' e) :
    γ.mapDiffeomorph Φ h = ClasperLink.image γ Φ h :=
  Clasper.Link.ext (fun _ _ => rfl) fun _ _ => rfl

end Published2.Links.ClasperLink
