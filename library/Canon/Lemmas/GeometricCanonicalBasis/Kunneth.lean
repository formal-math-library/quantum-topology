import Canon.Lemmas.GeometricCanonicalBasis.ProjectionFormula
import Canon.Lemmas.GeometricCanonicalBasis.WordMap

/-!
# The Künneth formula for good morphisms

The tensor product of the direct images of the constant sheaf along two good morphisms is the direct
image of the constant sheaf on the fibre product.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [IsAlgClosed k] {P Q S W : Scheme.{u}}
  {p : P ⟶ S} {q : Q ⟶ S} {p' : W ⟶ Q} {q' : W ⟶ P}

/-- **The Künneth formula**: the tensor product of `p_* ℚ̄_ℓ` and `q_* ℚ̄_ℓ`, for good morphisms `p`
and `q`, is the direct image of the constant sheaf on the fibre product. -/
theorem IsGood.isTensorProduct_pushforward (hp : IsGood ℓ k p) (hq : IsGood ℓ k q)
    (sq : IsPullback q' p' p q) (s : S ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    {r : W ⟶ S} (hr : q' ≫ p = r) :
    AdicComplex.IsTensorProduct ((AdicComplex.pushforward ℓ p).obj (AdicComplex.constant ℓ P))
      ((AdicComplex.pushforward ℓ q).obj (AdicComplex.constant ℓ Q))
      ((AdicComplex.pushforward ℓ r).obj (AdicComplex.constant ℓ W)) := by
  have := hp.isProper
  obtain ⟨e⟩ := hq.nonempty_pullback_iso sq.flip s
  have h := hp.isTensorProduct_pushforward_pullback s (hq.isConstructible_pushforward_constant s)
  exact h.of_iso (Iso.refl _) (Iso.refl _) ((AdicComplex.pushforward ℓ p).mapIso e ≪≫
    (AdicComplex.pushforwardComp' hr).app _)

end ComparisonTheorems.GeometricCanonicalBasis
