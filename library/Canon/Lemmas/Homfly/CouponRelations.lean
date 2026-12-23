/-
The relations of the skein category with coupons.
-/
import Canon.Lemmas.Homfly.SUNSkein.TangleInclusion

/-!
# The relations of the skein category with coupons

The relations `CouponSkeinRelator` have the same consequences as the framed HOMFLY-PT relations with
`v = s⁻ᴺ` together with one coupon relation: the other one, on downward strands, follows.

## Main results

* `Homfly.forall_couponSkeinRelator_iff`: which tensor ideals contain the relations.
-/

open CategoryTheory MonoidalCategory TangleB

universe w

noncomputable section

namespace Homfly

variable {k : Type w} [Field k] {N : ℕ} {x s : kˣ}

/-- A tensor ideal contains all relations exactly if it contains the framed HOMFLY-PT relations with
`v = s⁻ᴺ`, `δ = [N]`, and the relation that a pair of coupons is the quantum antisymmetriser. -/
theorem forall_couponSkeinRelator_iff (I : TensorIdeal k (FreeLinear k (CouponTangle k N))) :
    (∀ {X Y} {f : X ⟶ Y}, CouponSkeinRelator x s f → f ∈ I.hom X Y) ↔
      (∀ {X Y : FreeLinear k FT} {f : X ⟶ Y},
        SkeinRelator x (s ^ N)⁻¹ ((s : k) - (↑s⁻¹ : k)) (QuantumGroup.qInt s N) f →
          ofTangles f ∈ I.hom _ _) ∧
      couponPair k N - ofTangles (antisymmetriser x s (wordObj k [false]) N) ∈ I.hom _ _ :=
  ⟨fun h => ⟨fun h' => h (.tangle h'), h .couponPair⟩, fun h X Y _ hf =>
    couponSkeinIdeal_le h.1 h.2 X Y (TensorIdeal.subset_generate _ _ _ hf)⟩

end Homfly

end
