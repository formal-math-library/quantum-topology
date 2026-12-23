import Canon.Bridge.Proofs.CGP.WeightModule
import Canon.Published2.UnrolledSl2.Restriction

/-!
# The restricted unrolled quantum group

The proofs on invariants from weight modules have a presentation of their own of the restricted
unrolled quantum group of `sl(2)` at `q = exp (π i / r)`.

## Main definitions

* `Published2.Links.UnrolledSl2.restrictedEquiv`: it is isomorphic to the official one.

## Main results

* `Published2.Links.UnrolledSl2.restrictedEquiv_restrictedMap`: the quotient maps agree.
-/

noncomputable section

open QuantumGroup UnrolledSl2 CGP.Bridge QuantumSl2 Restricted

namespace Published2.Links.UnrolledSl2

/-- **The two presentations of the restricted unrolled quantum group agree**, for every `r`: an
isomorphism carries each generator to the generator of the same name. -/
def restrictedEquiv (r : ℕ) :
    Canon.UnrolledQuantumGroup.Carrier r ≃ₐ[ℂ] Restricted ℂ (rootQ r) r :=
  .ofAlgHom
    (Canon.UnrolledQuantumGroup.lift (gen .E) (gen .F) (gen .H) (gen .K) (gen .Kinv) fun a b h => by
      cases h
      case K_mul_Kinv => exact KKinv
      case Kinv_mul_K => exact KinvK
      case H_mul_K => exact HK
      case H_mul_Kinv => exact HKinv
      case H_E => exact HE_sub
      case H_F => exact HF_sub
      case K_E => rw [← rootQ_sq]; exact KEKinv
      case K_F => rw [← rootQ_inv_sq, ← Units.val_inv_eq_inv_val]; exact KFKinv
      case E_F => rw [← rootQ_sub_inv, ← Units.val_inv_eq_inv_val]; exact EF_sub
      case E_pow => exact E_pow
      case F_pow => exact F_pow)
    (Restricted.lift (fun
      | .E => Canon.UnrolledQuantumGroup.E
      | .F => Canon.UnrolledQuantumGroup.F
      | .K => Canon.UnrolledQuantumGroup.K
      | .Kinv => Canon.UnrolledQuantumGroup.Kinv
      | .H => Canon.UnrolledQuantumGroup.H) fun a b h => by
        have hr := @Canon.UnrolledQuantumGroup.eq_of_rel r
        cases h <;> simp only [map_mul, map_sub, map_smul, map_neg, map_pow, map_one, map_zero,
          FreeAlgebra.lift_ι_apply]
        case hK => exact hr .H_mul_K
        case hKinv => exact hr .H_mul_Kinv
        case hE => exact hr .H_E
        case hF => exact hr .H_F
        case kKinv => exact hr .K_mul_Kinv
        case kinvK => exact hr .Kinv_mul_K
        case kE => rw [rootQ_sq]; exact hr .K_E
        case kF => rw [Units.val_inv_eq_inv_val, rootQ_inv_sq]; exact hr .K_F
        case eF => rw [Units.val_inv_eq_inv_val, rootQ_sub_inv]; exact hr .E_F
        case ePow => exact hr .E_pow
        case fPow => exact hr .F_pow)
    (algHom_ext_gen fun x => by cases x <;> simp)
    (by ext <;> simp)

/-- **The quotient maps from the unrolled quantum group agree**, for every `r`. -/
theorem restrictedEquiv_restrictedMap (r : ℕ) (x : UnrolledSl2 ℂ (rootQ r)) :
    restrictedEquiv r (restrictedMap r x) =
      Published2.UnrolledSl2.toRestricted ℂ (rootQ r) r x := by
  refine DFunLike.congr_fun (hom_ext (φ := (restrictedEquiv r).toAlgHom.comp (restrictedMap r))
    ?_ ?_ ?_ ?_ ?_) x
  all_goals simp [restrictedEquiv, Published2.UnrolledSl2.toRestricted]

end Published2.Links.UnrolledSl2
