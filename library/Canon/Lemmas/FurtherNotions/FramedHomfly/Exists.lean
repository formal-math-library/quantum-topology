/-
The framed Homfly polynomial exists, and it exists only if the skein of the plane is a line.
-/
import Canon.Homfly.FramedPolynomial
import Canon.Lemmas.FurtherNotions.FramedHomfly

/-!
# Existence of the framed Homfly polynomial

## Main results

* `FurtherNotions.FramedHomfly.isFramedHomflyPolynomial_planeValue`: for an invertible `z` the value
  of framed links is the framed Homfly polynomial.
* `FurtherNotions.FramedHomfly.existsUnique_isFramedHomflyPolynomial`: for an invertible `z` there is
  exactly one framed Homfly polynomial.
* `FurtherNotions.FramedHomfly.exists_isFramedHomflyPolynomial_iff`: there is one exactly if the skein
  of the plane is free of rank one on the empty link.
-/

noncomputable section

namespace FurtherNotions.FramedHomfly

open Homfly Set

variable {R : Type*} [CommRing R] (x v : Rˣ) {z : R}

/-- **The framed Homfly polynomial exists**: for an invertible `z` it is the linear form whose value
on a framed link is `x v⁻¹` to the power of the writhe times the Homfly value of the link. -/
theorem isFramedHomflyPolynomial_planeValue (hz : IsUnit z) :
    IsFramedHomflyPolynomial x v z (planeValue x v hz) :=
  ⟨planeValue_empty x v hz, planeValue_smul_empty x v hz⟩

/-- For an invertible `z` there is exactly one framed Homfly polynomial. -/
theorem existsUnique_isFramedHomflyPolynomial (hz : IsUnit z) :
    ∃! X, IsFramedHomflyPolynomial x v z X :=
  ⟨planeValue x v hz, isFramedHomflyPolynomial_planeValue x v hz, fun X hX =>
    LinearMap.ext fun a => by
      conv_lhs => rw [← planeValue_smul_empty x v hz a, map_smul, hX.1, smul_eq_mul, mul_one]⟩

/-- There is a framed Homfly polynomial exactly if the skein of the plane is free of rank one on the
empty link. -/
theorem exists_isFramedHomflyPolynomial_iff :
    (∃ X, IsFramedHomflyPolynomial x v z X) ↔
      ∃ b : Module.Basis Unit R (ClosedSkein (univ : Set ℂ) x v z),
        b () = ClosedSkein.mk x v z (ClosedLink.empty univ) := by
  constructor
  · rintro ⟨X, h1, h2⟩
    let e : ClosedSkein (univ : Set ℂ) x v z ≃ₗ[R] R :=
      LinearEquiv.ofLinearMap X
        (LinearMap.toSpanSingleton R _ (ClosedSkein.mk x v z (ClosedLink.empty univ)))
        (LinearMap.ext_ring (by simp [h1])) (LinearMap.ext fun a => h2 a)
    exact ⟨(Module.Basis.singleton Unit R).map e.symm, by simp [e]⟩
  · rintro ⟨b, hb⟩
    refine ⟨b.coord (), by simp [← hb], fun a => ?_⟩
    rw [← hb]
    exact (Fintype.sum_unique fun i => b.repr a i • b i).symm.trans (b.sum_repr a)

end FurtherNotions.FramedHomfly
