/-
The linking homomorphism of a boundary curve of a surface, on the complement of the surface in the
complement of a link, is the linking homomorphism of the component.
-/
import Canon.Lemmas.Knot.ComponentLinking
import Canon.Lemmas.Knot.SeifertPushOffHoms

/-!
# Linking with a boundary curve of a surface, off the surface

Let `F` be a subset of Euclidean 3-space that contains a component of a link `L`.  The complement
`Knot.cutOpen F L.carrier` of `F` in the complement of `L` maps to the complement of the component
in two ways: directly, by `Knot.cutOpenToCompl`, and through the complement of the link.

* `Knot.Link.linkingHom_cutOpenToCompl_eq_componentLinkingHom`: on the loops of the complement of
  `F`, the linking homomorphism of the component, as a closed curve of `F`, is the linking
  homomorphism `Knot.Link.componentLinkingHom` of the component on the group of the link.
-/

open scoped Manifold

namespace Knot

namespace Link

variable {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- **The linking homomorphism of a boundary curve is that of the component.**  Let `F` be a
subset of `ℝ³` and `K` a closed curve of `F` that is the `k`-th component of the link `L`, as a
parametrised curve.  On the class of a loop of the complement of `F` in the complement of `L`,
the linking homomorphism of `K` is the linking homomorphism of the `k`-th component of `L` on
the image of the class in the group of the link. -/
theorem linkingHom_cutOpenToCompl_eq_componentLinkingHom {F : Set (EuclideanSpace ℝ (Fin 3))}
    (k : Fin n) {K : ℝ → EuclideanSpace ℝ (Fin 3)} (hKL : ∀ t, K t = L k t)
    (hK : ContDiff ℝ 1 K) (hp : Function.Periodic K (2 * Real.pi)) (hKF : ∀ t, K t ∈ F)
    (u₀ : ↥(cutOpen F L.carrier)) (w : FundamentalGroup ↥(cutOpen F L.carrier) u₀) :
    linkingHom hK hp (cutOpenToCompl L.carrier hKF u₀)
        (FundamentalGroup.map (cutOpenToCompl L.carrier hKF) u₀ w) =
      L.componentLinkingHom k (u₀ : ↥(L.carrier)ᶜ)
        (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ u₀ w) := by
  obtain rfl : K = L k := funext hKL
  induction w using Quotient.inductionOn with
  | _ γ => rfl

end Link

end Knot
