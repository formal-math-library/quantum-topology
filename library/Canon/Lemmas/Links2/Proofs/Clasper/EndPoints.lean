/-
The ends of a class of links: those of the proofs and the official end points.
-/
import Canon.Lemmas.Links2.Proofs.Clasper.ProperLinkType
import Canon.Other.Proofs.Lemmas.FiniteType.Proper.Vassiliev
import Canon.Published2.ProperLink

/-!
# The ends of a class of links

`Canon.ProperLinkType.ends` lists the first and the last point of every arc of a class of links of
the proofs.  They are the official end points of the class.

## Main results

* `Published2.Links.ProperLink.ends_type`: the ends of the class of a link.
* `Published2.Links.ProperLink.ends_eq`: the ends of all classes, in a manifold with smooth
  boundary.
-/

open Clasper Published2.ProperLink
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.ProperLink

variable {a c : ℕ}

/-- The class of a link has the same ends in the proofs and officially. -/
theorem ends_type {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {P : Fin a × Bool → M} {γ : Link J M P c}
    {L : Canon.ProperLink J M c a} (h : IsSame γ L) (i : Fin a) :
    Canon.ProperLinkType.ends L.type i =
      (endPoints (Quot.mk _ γ) (i, false), endPoints (Quot.mk _ γ) (i, true)) :=
  Prod.ext (h.arc i 0) (h.arc i 1)

/-- **The ends of a class of links.**  In a manifold with smooth boundary, where the classes of the
proofs are the official ones, a class has the same ends in the proofs and officially. -/
theorem ends_eq {n : ℕ} [NeZero n] {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N] [T2Space N]
    (e : Canon.ProperLinkType (𝓡∂ n) N c a ≃
      Σ P : Fin a × Bool → N, Quot (Link.Equivalent (I := 𝓡∂ n) (P := P) (c := c)))
    (he : ∀ (P : Fin a × Bool → N) (γ : Link (𝓡∂ n) N P c) (L : Canon.ProperLink (𝓡∂ n) N c a),
      IsSame γ L → e L.type = ⟨P, Quot.mk _ γ⟩) (κ : Canon.ProperLinkType (𝓡∂ n) N c a)
    (i : Fin a) : κ.ends i = (endPoints (e κ).2 (i, false), endPoints (e κ).2 (i, true)) := by
  obtain ⟨L⟩ := κ
  obtain ⟨P, γ, h⟩ := exists_isSame L
  rw [show e (Quot.mk _ L) = _ from he P γ L h]
  exact ends_type h i

end Published2.Links.ProperLink
