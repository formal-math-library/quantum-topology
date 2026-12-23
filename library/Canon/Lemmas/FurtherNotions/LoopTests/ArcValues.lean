import Canon.ClassicalLanglands.LoopQuotient
import Canon.Lemmas.AffineGrassmannian.MultiplicativeGroup

/-!
# The arc groups of the multiplicative and of the additive group

The arc group of `𝔾_m` takes an algebra `R` to the units of `R⟦t⟧`, that of `𝔾_a` to the additive
group of `R⟦t⟧`, both naturally in `R`.

## Main results

* `FurtherNotions.arcGroupFunctor_gm`, `FurtherNotions.arcGroupFunctor_ga`.
* `FurtherNotions.points_ga`: the additive group of any algebra as the points of `𝔾_a`.
-/

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra Polynomial
open scoped TensorProduct

namespace FurtherNotions

variable {k : Type u} [CommRing k]

/-- **`L⁺𝔾_m(R) = R⟦t⟧ˣ`**, naturally in the algebra. -/
theorem arcGroupFunctor_gm {R S : CommAlgCat.{u} k} (φ : R ⟶ S) :
    Function.Bijective (fun g : (arcGroupFunctor k (LaurentPolynomial k)).obj R =>
        gmPointValue k (PowerSeries R) g) ∧
      ∀ g : (arcGroupFunctor k (LaurentPolynomial k)).obj R,
        gmPointValue k (PowerSeries S) ((arcGroupFunctor k (LaurentPolynomial k)).map φ g) =
          Units.map (PowerSeries.mapAlgHom φ.hom : PowerSeries R →* PowerSeries S)
            (gmPointValue k (PowerSeries R) g) :=
  ⟨gmPointValue_bijective k _, fun g => gmPointValue_pointsMap k _ g⟩

/-- **`𝔾_a(A) = A`**, the group law being addition: the coordinate ring of `𝔾_a` is the polynomial
ring in one primitive element. -/
theorem points_ga {H : Type u} [CommRing H] [HopfAlgebra k H] (e : k[X] ≃ₐ[k] H)
    (he : Coalgebra.comul (R := k) (e X) = e X ⊗ₜ[k] 1 + 1 ⊗ₜ e X) (A : Type u) [CommRing A]
    [Algebra k A] : Function.Bijective (fun g : Points k H A => (Units.val g).ofConv (e X)) ∧
      ∀ g g' : Points k H A, (Units.val (g * g')).ofConv (e X) =
        (Units.val g).ofConv (e X) + (Units.val g').ofConv (e X) := by
  refine ⟨⟨fun g g' h => Units.ext (WithConv.ofConv_injective ?_),
    fun f => ⟨Points.ofAlgHom k H ((aeval f).comp e.symm.toAlgHom), ?_⟩⟩, fun g g' => ?_⟩
  · exact (AlgHom.cancel_right e.surjective (f := e.toAlgHom)).1 (Polynomial.algHom_ext h)
  · show aeval f (e.symm (e X)) = f
    rw [e.symm_apply_apply, aeval_X]
  · change (Units.val g * Units.val g') (e X) = _
    rw [AlgHom.convMul_apply, he]
    simp

/-- **`L⁺𝔾_a(R) = R⟦t⟧`**, the group law being addition. -/
theorem arcGroupFunctor_ga {H : Type u} [CommRing H] [HopfAlgebra k H] (e : k[X] ≃ₐ[k] H)
    (he : Coalgebra.comul (R := k) (e X) = e X ⊗ₜ[k] 1 + 1 ⊗ₜ e X) (R : CommAlgCat.{u} k) :
    Function.Bijective (fun g : (arcGroupFunctor k H).obj R => (Units.val g).ofConv (e X)) ∧
      ∀ g g' : (arcGroupFunctor k H).obj R, (Units.val (g * g')).ofConv (e X) =
        (Units.val g).ofConv (e X) + (Units.val g').ofConv (e X) :=
  points_ga e he (PowerSeries R)

end FurtherNotions
