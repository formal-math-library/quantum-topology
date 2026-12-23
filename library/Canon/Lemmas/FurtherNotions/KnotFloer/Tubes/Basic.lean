/-
Surfaces with tubes, and circles pushed on them.
-/
import Canon.Lemmas.FloerAnalysis.LINK.MoveChain

/-!
# Surfaces with tubes

A surface with several tubes is compared with the surface without them by one map, which is defined
off the feet of the tubes.  Locally constant functions go forth and back along this map, so the
components of the one surface are known from those of the other.

Near every component of a link, a diagram looks like a neighbourhood of the two coordinate circles
of a torus.  There the circles are pushed off one foot of a tube, to the other.

## Main definitions

* `FurtherNotions.KnotFloer.IsPlumbing f R`: the map `f` compares two surfaces, of which one has tubes
  between the pairs of points in `R`.
* `FurtherNotions.KnotFloer.IsTorusPiece D w z ε G`: the map `G` embeds a neighbourhood of the two
  coordinate circles of a torus in the surface of the diagram `D`.
* `FurtherNotions.KnotFloer.pushed f φ b`: the circles `b`, pushed by the diffeomorphism `φ`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KnotFloer

open FloerAnalysis

section

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
  [ChartedSpace ℂ S']

/-- The surface `S'` is the surface `S` with a tube from `r.1` to `r.2` for every pair `r` in `R`,
by the map `f` off these points: a function that is locally constant off a closed set and takes
equal values at the ends of the tubes is such a function on the other surface. -/
structure IsPlumbing (f : OpenPartialHomeomorph S S') (R : Set (S × S)) : Prop where
  finite : R.Finite
  source_eq : f.source = (Prod.fst '' R ∪ Prod.snd '' R)ᶜ
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f f.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f.symm f.target
  isOrientationPreservingOn : IsOrientationPreservingOn f f.source
  exists_push : ∀ A : Set S, IsClosed A → A ⊆ f.source → ∀ χ : S → Bool, ContinuousOn χ Aᶜ →
    (∀ r ∈ R, χ r.1 = χ r.2) → ∃ χ' : S' → Bool, ContinuousOn χ' (f '' A)ᶜ ∧
      ∀ x ∈ f.source, χ' (f x) = χ x
  exists_pull : ∀ A : Set S, IsClosed A → A ⊆ f.source → ∀ χ' : S' → Bool,
    ContinuousOn χ' (f '' A)ᶜ → ∃ χ : S → Bool, ContinuousOn χ Aᶜ ∧
      (∀ x ∈ f.source, χ x = χ' (f x)) ∧ (∀ r ∈ R, χ r.1 = χ r.2) ∧
        ∀ y ∉ f.target, ∃ r ∈ R, χ' y = χ r.1

/-- Circles on the surface with tubes, pushed by a diffeomorphism of the old surface. -/
def pushed (f : OpenPartialHomeomorph S S') (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) {n : ℕ}
    (b : Fin n → Circle → S') : Fin n → Circle → S' :=
  fun i t => f (φ.symm (f.symm (b i t)))

end

/-- The points of the torus `(ℝ / 2π)²` near the two coordinate circles. -/
def cross (ε : ℝ) : Set (ℝ × ℝ) :=
  {p | Real.cos ε < Real.cos p.1 ∨ Real.cos ε < Real.cos p.2}

/-- The map `G` embeds a neighbourhood of the two coordinate circles of the torus `(ℝ / 2π)²` in
the surface of `D`.  One lower circle is the second coordinate circle, the other lower circles miss
the image.  The points `w` and `z` lie on the first coordinate circle on either side, and the upper
circles miss a square about them. -/
structure IsTorusPiece (D : PointedDiagram) (w z : D.Surface) (ε : ℝ) (G : ℝ × ℝ → D.Surface) :
    Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G (cross ε)
  bijective_mfderiv : ∀ p ∈ cross ε, Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G p)
  eq_iff : ∀ p ∈ cross ε, ∀ q ∈ cross ε,
    G p = G q ↔ Circle.exp p.1 = Circle.exp q.1 ∧ Circle.exp p.2 = Circle.exp q.2
  exists_lower : ∃ k, range (D.lower k) = (range fun t => G (0, t)) ∧
    ∀ j, j ≠ k → Disjoint (range (D.lower j)) (G '' cross ε)
  disjoint_upper : ∀ j, Disjoint (range (D.upper j)) (G '' (Ioo (-ε) ε ×ˢ Ioo (-ε) ε))
  w_eq : w = G (-(ε / 2), 0)
  z_eq : z = G (ε / 2, 0)

end FurtherNotions.KnotFloer
