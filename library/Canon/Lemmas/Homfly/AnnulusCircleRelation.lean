import Canon.Lemmas.Homfly.AnnulusMulLaws
import Canon.Lemmas.Homfly.CrossingCurlForms

/-!
# The skein algebra of the annulus with the relation of the circles

Aiston and Morton define the skein of a surface by the crossing and curl relations and give a
null-homotopic circle the value `(v⁻¹ - v) / z` beside every diagram.  That follows from the two
relations except beside the empty diagram.  For the theorem on the annulus this makes no
difference: the relations of the circles generate an ideal, so the skein with these relations is a
commutative algebra with the same product.

## Main results

* `Homfly.Annulus.exists_mul_comm_circle`: the theorem with the relation of the circles.
-/

noncomputable section

namespace Homfly.Annulus

/-- **The skein algebra of the annulus with the relation of the circles.**  Impose on the skein
`Homfly.CrossingCurlSkein` of the annulus also `z (D ⊔ O) = (v⁻¹ - v) D` for every diagram `D`, the
empty one included, and a null-homotopic circle `O` beside it.  On this quotient the rule
`D₁ · D₂ = φ_out(D₁) ∪ φ_in(D₂)` gives a bilinear product too; it is associative, the empty diagram
is its unit, and it is commutative. -/
theorem exists_mul_comm_circle (R : Type*) [CommRing R] (x v : Rˣ) (z : R) :
    ∃ (q : CrossingCurlSkein region x v z →ₗ[R] ClosedSkein region x v z)
      (μ : ClosedSkein region x v z →ₗ[R] ClosedSkein region x v z →ₗ[R] ClosedSkein region x v z),
      Function.Surjective q ∧
      LinearMap.ker q = Submodule.span R {a | ∃ φ, ∃ D D' : ClosedLink region,
        IsChartIn (thickening region) φ ∧ ShowsPicture φ ∅ D ∧ ShowsPicture φ trivialCircle D' ∧
        AgreeOff φ D D' ∧
        a = ((↑v⁻¹ : R) - v) • CrossingCurlSkein.mk x v z D - z • CrossingCurlSkein.mk x v z D'} ∧
      (∀ D₁ D₂ : ClosedLink region,
        μ (q (CrossingCurlSkein.mk x v z D₁)) (q (CrossingCurlSkein.mk x v z D₂)) =
          q (CrossingCurlSkein.mk x v z (stack D₁ D₂))) ∧
      (∀ a b c, μ (μ a b) c = μ a (μ b c)) ∧
      (∀ a, μ (q (CrossingCurlSkein.mk x v z (ClosedLink.empty region))) a = a ∧
        μ a (q (CrossingCurlSkein.mk x v z (ClosedLink.empty region))) = a) ∧
      ∀ a b, μ a b = μ b a :=
  ⟨CrossingCurlSkein.toClosedSkein region x v z, mul x v z,
    CrossingCurlSkein.toClosedSkein_surjective region x v z,
    CrossingCurlSkein.ker_toClosedSkein region x v z, mul_mk x v z, mul_assoc',
    fun a => ⟨empty_mul a, (mul_comm' a _).trans (empty_mul a)⟩, mul_comm'⟩

end Homfly.Annulus
