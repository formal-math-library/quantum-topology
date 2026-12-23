import Canon.Manifold.MappingClassGroupRel
import Canon.Other.Proofs.Lemmas.Manifold.PointPush.Unique

/-!
# Diffeomorphisms that fix a point, up to isotopy

The proofs identify two diffeomorphisms of a manifold that fix the point `x₀` when an isotopy that
holds `x₀` joins them. The classes are the elements of the official mapping class group relative to
the point, the group `Manifold.MCGRel` for the map from a one point set to `x₀`.

## Main results

* `Published2.Links.Manifold.fibreSetoid_iff`
* `Published2.Links.Manifold.fibreEquiv`
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] (x₀ : M)

/-- The diffeomorphisms that fix a point are the members of the official group. -/
def diffeoFixingEquiv : {φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M // φ x₀ = x₀} ≃
    _root_.Manifold.diffeoGroupRel 𝓘(ℝ, E) fun _ : Unit => x₀ where
  toFun φ := ⟨φ.1.toHomeomorph, φ.1.contMDiff, φ.1.symm.contMDiff, funext fun _ => φ.2⟩
  invFun d := ⟨⟨d.1.toEquiv, d.2.1, d.2.2.1⟩, congrFun d.2.2.2 ()⟩

/-- **Isotopies that hold a point.** The proofs identify two diffeomorphisms that fix a point
exactly when they have the same class in the official mapping class group relative to the point. -/
theorem fibreSetoid_iff {φ ψ : {φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M // φ x₀ = x₀}} :
    Canon.PointPush.fibreSetoid x₀ φ ψ ↔
      (QuotientGroup.mk (diffeoFixingEquiv x₀ φ) :
        _root_.Manifold.MCGRel 𝓘(ℝ, E) fun _ : Unit => x₀) =
          QuotientGroup.mk (diffeoFixingEquiv x₀ ψ) := by
  rw [_root_.Manifold.MCGRel.mk_eq_mk_iff]
  refine ⟨fun ⟨Θ, hΘ, hx, h0, h1⟩ => ⟨fun t => (Θ t).toHomeomorph, fun t =>
    ⟨(Θ t).contMDiff, (Θ t).symm.contMDiff, funext fun _ => (hx t).trans φ.2⟩, hΘ,
    congrArg _ h0, congrArg _ h1⟩, fun ⟨F, hF, hs, h0, h1⟩ =>
    ⟨fun t => ((diffeoFixingEquiv x₀).symm ⟨F t, hF t⟩).1, hs,
      fun t => (congrFun (hF t).2.2 ()).trans φ.2.symm, ?_, ?_⟩⟩
  · ext x
    exact DFunLike.congr_fun h0 x
  · ext x
    exact DFunLike.congr_fun h1 x

/-- **The classes of diffeomorphisms that fix a point**, up to isotopies that hold it, are the
elements of the official mapping class group relative to the point: the class of a diffeomorphism
corresponds to its class. -/
def fibreEquiv : Canon.PointPush.Fibre (E := E) x₀ ≃
    _root_.Manifold.MCGRel 𝓘(ℝ, E) fun _ : Unit => x₀ :=
  Quotient.congr (diffeoFixingEquiv x₀) fun _ _ =>
    (fibreSetoid_iff x₀).trans Quotient.eq''

end Published2.Links.Manifold
