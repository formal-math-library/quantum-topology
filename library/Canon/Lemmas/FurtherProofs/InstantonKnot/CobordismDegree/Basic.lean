/-
Cobordisms with half-cylinders attached, and the maps of instanton homology which they induce.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrix
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Oriented
import Canon.Manifold.OrientedCobordism

/-!
# Cobordisms and their maps

A compact oriented cobordism between closed connected three-manifolds becomes a bordism when
half-cylinders are attached to its two boundary parts.  The signed numbers of the solutions on the
bordism are the matrix of a chain map, which induces a map of instanton homology.

## Main definitions

* `FurtherProofs.InstantonKnot.Bordism.IsCompletion X oW j f`: the bordism `X` is the cobordism
  `W` with half-cylinders attached.
* `FurtherProofs.InstantonKnot.Bordism.IsInducedMap X F`: the map `F` of instanton homology is
  induced by `X`.
-/

open scoped Manifold ContDiff
open Set Function InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot.Bordism

variable {N N' : FloerSlice} (X : Bordism (fun _ : Unit => N) fun _ : Unit => N')

/-- The bordism `X` is the compact oriented cobordism `W` from `N` to `N'` with half-cylinders
attached to the two parts of its boundary: the map `f` embeds `W` as the complement of the ends
beyond the times `-1` and `1`. -/
structure IsCompletion {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    (oW : Manifold.Orientation (𝓡∂ 4) W) (j : N.Space ⊕ N'.Space → W) (f : W → X.Space) :
    Prop where
  isOrientedCobordism :
    Manifold.IsOrientedCobordism N.marked.orientation N'.marked.orientation oW j
  contMDiff : ContMDiff (𝓡∂ 4) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ f
  injective : Injective f
  exists_preserves : ∃ oX, X.frame.IsOriented oX ∧ oW.Preserves oX f
  apply_inl (y : N.Space) : f (j (.inl y)) = X.incoming () (-1, y)
  apply_inr (y : N'.Space) : f (j (.inr y)) = X.outgoing () (1, y)
  range_eq : range f =
    (X.incoming () '' {p | p.1 < -1} ∪ X.outgoing () '' {p | 1 < p.1})ᶜ

/-- The linear map `F` of instanton homology is **induced** by the bordism `X`: it takes the class
of a cycle `z` to the class of `∑ y, (∑ x, z x * c x y) • y`, where `c x y` is the signed number of
the solutions on `X` with the limits `x` and `y`, for some regular data and coherent signs. -/
def IsInducedMap (F : N.homology →ₗ[ℂ] N'.homology) : Prop :=
  ∃ (o : ∀ K : FloerSlice, K.datum.Signs) (r r' : Unit → ℕ)
    (c : Entries (fun _ : Unit => N) fun _ : Unit => N'), (∀ K : FloerSlice, K.IsOfficial (o K)) ∧
      X.IsCount o r r' c ∧ ∀ z : LinearMap.ker N.orientation.differential,
        ∃ z' : LinearMap.ker N'.orientation.differential,
          (∀ y, z'.1 y = ∑ x, z.1 x * c (fun _ => x) fun _ => y) ∧
            F (Submodule.Quotient.mk z) = Submodule.Quotient.mk z'

end FurtherProofs.InstantonKnot.Bordism
