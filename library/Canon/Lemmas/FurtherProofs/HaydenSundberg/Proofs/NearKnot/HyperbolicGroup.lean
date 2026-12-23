/-
Commuting elements of the group of a hyperbolic link.
-/
import Canon.Knot.Hyperbolic
import Canon.Lemmas.Hyperbolic.CentraliserSquares

/-!
# The group of a hyperbolic link

In the group of a hyperbolic link the elements that commute with one element other than the identity
commute with each other, and only the identity commutes with all elements.

## Main results

* `FurtherProofs.HaydenSundberg.commute_of_isHyperbolic`: centralisers are commutative.
* `FurtherProofs.HaydenSundberg.eq_one_of_isHyperbolic`: the centre is trivial.
-/

open scoped Manifold
open Hyperbolic MulOpposite

namespace FurtherProofs.HaydenSundberg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {n : ℕ} {L : Knot.Link I M n} {x : L.complement}

/-- In the group of a hyperbolic link elements that commute with an element other than the identity
commute with each other. -/
theorem commute_of_isHyperbolic (hL : L.IsHyperbolic) {a b c : FundamentalGroup L.complement x}
    (ha : a ≠ 1) (hb : Commute a b) (hc : Commute a c) : Commute b c := by
  obtain ⟨S, hS, -⟩ := hL
  obtain ⟨p, rfl⟩ := S.proj_isQuotientCoveringMap.surjective x
  have : IsIsometricSMul S.Γ UpperHalfSpace := ⟨fun g => g.1.isometry⟩
  let e : FundamentalGroup L.complement (S.proj p) ≃* S.Γᵐᵒᵖ :=
    S.proj_isQuotientCoveringMap.fundamentalGroupEquiv ⟨p, rfl⟩
  have hcomm : ∀ {g h}, ((e g).unop : UpperHalfSpace ≃ᵢ UpperHalfSpace) * (e h).unop =
      (e h).unop * (e g).unop ↔ Commute g h := fun {g h} => by
    rw [← Subgroup.coe_mul, ← Subgroup.coe_mul, Subtype.coe_inj, ← unop_mul, ← unop_mul, unop_inj,
      ← map_mul, ← map_mul, e.injective.eq_iff, eq_comm]
    rfl
  have hne : ((e a).unop : UpperHalfSpace ≃ᵢ UpperHalfSpace) ≠ 1 := fun h =>
    ha (e.injective ((unop_injective (Subtype.ext h)).trans (map_one e).symm))
  obtain ⟨A, hA⟩ := hS (e a).unop.2
  obtain ⟨B, hB⟩ := hS (e b).unop.2
  obtain ⟨C, hC⟩ := hS (e c).unop.2
  rw [← hcomm, ← hB, ← hC]
  refine moebius_comm_of_commute (A := A) ?_ (hA ▸ hne) ?_ ?_
  · rintro ⟨z, hz⟩
    exact hne (S.free _ (e a).unop.2 z (by rw [← hA]; exact hz))
  · rw [hA, hB]
    exact hcomm.2 hb
  · rw [hA, hC]
    exact hcomm.2 hc

/-- In the group of a hyperbolic link only the identity commutes with all elements. -/
theorem eq_one_of_isHyperbolic (hL : L.IsHyperbolic) {z : FundamentalGroup L.complement x}
    (hz : ∀ g, Commute g z) : z = 1 := by
  obtain ⟨S, -, hv⟩ := hL
  obtain ⟨p, rfl⟩ := S.proj_isQuotientCoveringMap.surjective x
  by_contra hne
  obtain ⟨w, hw, hw1, hwc⟩ := S.exists_mem_ne_one_forall_mul_comm p hne hz
  exact hv.ne (S.volume_eq_top_of_central w hw hw1 hwc)

end FurtherProofs.HaydenSundberg
