import Canon.Lemmas.Links2.Proofs.QuantumGroup.SlTwoHopf
import Canon.Models.QuantumSl2.SmallCasimir
import Canon.Published2.QuantumCasimir

/-!
# The Casimir element of the small quantum group

The proofs on the Hennings invariant use a Casimir element of the small quantum group, which they
define by its coefficients in a basis of weight vectors. It is the image of the official Casimir
element of `U_q(sl₂)`.

## Main result

* `Published2.Links.SlTwoHopf.toSmall_casimir`
-/

namespace Published2.Links.SlTwoHopf

open QuantumGroup

variable {k : Type*} [Field k] {q : kˣ} {ℓ : ℕ} [NeZero ℓ]

/-- **The Casimir elements agree.** Let `q` be a primitive root of unity of order `ℓ ≥ 3`. The
quotient map from `U_q(sl₂)` to the small quantum group takes the official Casimir element to that
of the proofs. -/
theorem toSmall_casimir (hq : (q : k) ^ 2 ≠ 1) (hζ : IsPrimitiveRoot (q : k) ℓ) (hℓ : 3 ≤ ℓ) :
    UqSl2.toSmall q ℓ ((equivSlTwo hq).symm (QuantumCasimir.casimir q)) =
      HenningsSmall.casimir q ℓ := by
  have h (g : UqSl2.Gen) : (equivSlTwo hq).symm (letter q g) = UqSl2.gen g := by
    rw [← equivSlTwo_gen hq, AlgEquiv.symm_apply_apply]
  have hE : (equivSlTwo hq).symm (QuantumSlTwo.E q) = UqSl2.gen .E := h .E
  have hF : (equivSlTwo hq).symm (QuantumSlTwo.F q) = UqSl2.gen .F := h .F
  have hK : (equivSlTwo hq).symm (QuantumSlTwo.K q) = UqSl2.gen .K := h .K
  have hKi : (equivSlTwo hq).symm (QuantumSlTwo.Kinv q) = UqSl2.gen .Kinv := h .Kinv
  rw [HenningsSmall.casimir_eq hζ hℓ, QuantumCasimir.casimir]
  simp only [map_add, map_smul, map_mul, hE, hF, hK, hKi]

end Published2.Links.SlTwoHopf
