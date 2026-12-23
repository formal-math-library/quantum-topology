/-
The Poincaré–Birkhoff–Witt basis of `U_q(sl₂)`.
-/
import Canon.Lemmas.Links2.Proofs.QuantumGroup.QuantumSlTwo
import Canon.Lemmas.QuantumGroup.ParameterOne
import Canon.Models.QuantumSl2.Basis
import Canon.QuantumGroup.PBW

/-!
# The basis `F^a K^b E^c` of `U_q(sl₂)`

The members of the basis `UqSl2.pbwBasis` of `UqSl2.U q` are the products of the official ordered
monomials `QuantumGroup.Uq.negPBWMonomial` and `QuantumGroup.Uq.posPBWMonomial` for the word that
consists of the only simple reflection of `sl₂`, with a power of `K` between them.

## Main statements

* `Published2.Links.QuantumGroup.map_pbwBasis`
-/

noncomputable section

universe u

namespace Published2.Links.QuantumGroup

open _root_.QuantumGroup

/-- **The bases agree**: along each isomorphism `e` with the official quantum group that matches the
generators, the element `(a, b, c)` of the basis is the product of the official monomials with the
exponents `a` and `c` and of `K^b`.  For `q² ≠ 1`, the case in which the basis is defined, there is
such an isomorphism, by `exists_algEquiv_uq_iff`. -/
theorem map_pbwBasis {k : Type u} [Field k] {q : kˣ} (hq : (q : k) ^ 2 ≠ 1)
    {e : UqSl2.U q ≃ₐ[k] Uq k q (RootDatum.rootLattice CartanDatum.slTwo)}
    (he : ∀ g, e (UqSl2.gen g) = slTwoGen q g) (a : ℕ) (b : ℤ) (c : ℕ) :
    e (UqSl2.pbwBasis hq (a, b, c)) =
      Uq.negPBWMonomial k q CartanDatum.slTwo [0] (fun _ => a) * Uq.K k q _ (Finsupp.single 0 b) *
        Uq.posPBWMonomial k q CartanDatum.slTwo [0] fun _ => c := by
  have hK : e ((UqSl2.Kunit ^ b : (UqSl2.U q)ˣ) : UqSl2.U q) = Uq.K k q _ (Finsupp.single 0 b) := by
    induction b using Int.induction_on with
    | zero => rw [zpow_zero, Units.val_one, map_one, Finsupp.single_zero, Uq.K_zero]
    | succ n ih =>
      rw [zpow_add_one, Units.val_mul, map_mul, ih, Finsupp.single_add, ← Uq.K_mul_K]
      exact congrArg _ (he .K)
    | pred n ih =>
      rw [zpow_sub_one, Units.val_mul, map_mul, ih, sub_eq_add_neg, Finsupp.single_add,
        ← Uq.K_mul_K, Finsupp.single_neg (b := (1 : ℤ))]
      exact congrArg _ (he .Kinv)
  have hF : Uq.negPBWMonomial k q CartanDatum.slTwo [0] (fun _ => a) = slTwoGen q .F ^ a := by
    simp only [Uq.negPBWMonomial, Uq.negRootVector_singleton]
    simp [slTwoGen]
  have hE : Uq.posPBWMonomial k q CartanDatum.slTwo [0] (fun _ => c) = slTwoGen q .E ^ c := by
    simp only [Uq.posPBWMonomial, Uq.posRootVector_singleton]
    simp [slTwoGen]
  rw [UqSl2.pbwBasis_apply, UqSl2.pbw, map_mul, map_mul, map_pow, map_pow, he, he, hK, hF, hE]

end Published2.Links.QuantumGroup
