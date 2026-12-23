/-
The vectors of upper lollipops with rings and of the diagrams in the strip over a banded point.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DoorSpan
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.StripFunctor

/-!
# Vectors of lollipops round a hole

The linear maps of upper lollipops with rings and those of the morphisms of the Temperley-Lieb
category in the strip over a banded point, followed by the vectors of the surface.  They are the
maps to which the spanning sets from lollipops round a hole refer.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.upperState`, `FurtherTheorems.GraphLikeBasis.stripState`

## Main results

* `FurtherTheorems.GraphLikeBasis.isDoorMap_throughMap`: the maps of the lower lollipops.
-/

noncomputable section

open BordismB CategoryTheory Function FurtherNotions.PointAction Polynomial
open Canon (PlanarMatching TLCat)
open Canon.PlanarMatching (petalSize)
open Canon.TL (basis diagram petalBand)
open WRT (BandedPoints PointStateSpace)

namespace FurtherTheorems.GraphLikeBasis

variable {S T : ExtendedSurface} {P : BandedPoints S} {i : Fin P.count} {D : ExtendedBordismB S T}
  {C : ExtendedBordismB T S} {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ} (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
  {δ : ℂ} {e : ℕ} {U : ∀ b, PlanarMatching (petalSize ![b]) (e + e) → ℕ → Set C.toBordismB.carrier}
  (hU : ∀ b R k, IsThrough (BandedPoints.empty T) (P.recolour (update P.colour i (e + e)))
    C.toBordismB (U b R k))

/-- The vectors of upper lollipops with rings: the tangle `U b R k` has the matching `R` and `k`
rings, which are weighted by the coefficients of a morphism and of a polynomial. -/
def upperState (b : ℕ) (q : ℂ[X]) (h : TLCat.of δ (petalSize ![b]) ⟶ TLCat.of δ (e + e)) :
    RawSpace p A (BandedPoints.empty T) →ₗ[ℂ]
      PointStateSpace p A (P.recolour (update P.colour i (e + e))) :=
  toState p A _ ∘ₗ ∑ R, ∑ k ∈ Finset.range (q.natDegree + 1),
    ((basis δ _ _).repr h R * q.coeff k) • throughMap hp hA (hU b R k)

variable (P i) in
/-- The vectors of the morphisms of the Temperley-Lieb category, drawn in the strip over a banded
point. -/
def stripState (δ : ℂ) (e c : ℕ) : (TLCat.of δ c ⟶ TLCat.of δ (e + e)) →ₗ[ℂ]
    RawSpace p A (P.recolour (update P.colour i c)) →ₗ[ℂ]
      PointStateSpace p A (P.recolour (update P.colour i (e + e))) :=
  LinearMap.llcomp ℂ _ _ _ (toState p A _) ∘ₗ stripMap i P.colour hp hA c (e + e)

variable {hU}

/-- **The map of a lower lollipop** gives, with the maps of the upper ones, those of morphisms in
the strip. -/
theorem isDoorMap_throughMap {a c k : ℕ} {W : Set D.toBordismB.carrier}
    {M : PlanarMatching c (petalSize ![a])}
    (hW : IsThrough (P.recolour (update P.colour i c)) (BandedPoints.empty T) D.toBordismB W)
    (h : ∀ {b : ℕ} {q : ℂ[X]}, IsRowPolynomial A δ (a + b) q →
      ∀ c' : PlanarMatching (petalSize ![b]) (e + e) → ℂ,
        (∑ R, ∑ k ∈ Finset.range (q.natDegree + 1), (c' R * q.coeff k) •
            throughMap hp hA (hU b R k)) ∘ₗ throughMap hp hA hW =
          q.eval δ • stripMap i P.colour hp hA c (e + e) (δ ^ k • diagram δ M ≫
            petalBand δ ![a] ![b] ≫ ∑ R, c' R • diagram δ R)) :
    IsDoorMap (V := fun c => RawSpace p A (P.recolour (update P.colour i c)))
      (upperState hp hA hU) (stripState P i hp hA δ e) A a (δ ^ k • diagram δ M)
      (throughMap hp hA hW) := fun b q g hq x => by
  have h1 := congrArg (toState p A _) (LinearMap.congr_fun (h hq ((basis δ _ _).repr g)) x)
  have h2 : ∑ R, (basis δ _ _).repr g R • diagram δ R = g := (basis δ _ _).sum_repr g
  rw [h2, ← Linear.smul_comp, LinearMap.smul_apply, map_smul] at h1
  exact h1

end FurtherTheorems.GraphLikeBasis

end
