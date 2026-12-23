import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Archimedean
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Orders after surgery on a knot and its meridian

The first homology `G` of the exterior of a knot in a rational homology sphere maps onto `ℤ` with
finite kernel `T`; a filling slope `a` gives a group of order `|T| * |π a|`.  A meridian `e` of
the knot adds a factor `ℤ`, in which surgery on `e` with framing `n` has the relation `(μ, n)`,
the meridian `μ` of the knot becomes `(μ, 0)` and its parallel `ν` becomes `(ν, 1)`.  So when the
two slopes of the knot give one order, the meridian alone and both surgeries give two other
orders as soon as `2 < |n|`.

## Main results

* `FurtherProofs.DInvariant.AddSubgroup.index_zmultiples_of_finite_ker`: the order after one
  filling.
* `FurtherProofs.DInvariant.AddSubgroup.exists_addMonoidHom_int`: the map onto the integers. -/

open AddSubgroup

variable {G : Type*} [AddCommGroup G]

namespace FurtherProofs.DInvariant

/-- A group over the integers with finite kernel, modulo a multiple cycle not in the kernel. -/
theorem AddSubgroup.index_zmultiples_of_finite_ker {π : G →+ ℤ} (hπ : Function.Surjective π)
    {a : G} (ha : π a ≠ 0) : (zmultiples a).index = Nat.card π.ker * (π a).natAbs := by
  have hsup : zmultiples a ⊔ π.ker = (zmultiples (π a)).comap π := by
    rw [← AddMonoidHom.map_zmultiples, comap_map_eq]
  have hinf : zmultiples a ⊓ π.ker = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨k, rfl⟩, hk⟩
    have hk' : k * π a = 0 := by rw [← smul_eq_mul, ← map_zsmul]; exact hk
    simp [(mul_eq_zero.1 hk').resolve_right ha]
  rw [← relIndex_mul_index (le_sup_left : zmultiples a ≤ zmultiples a ⊔ π.ker), hsup,
    index_comap_of_surjective _ hπ, Int.index_zmultiples, ← hsup, relIndex_sup_left,
    ← inf_relIndex_right, hinf, relIndex_bot_left]

/-- An infinite group in which the multiples of `a` have finite index maps onto the integers with
finite kernel and `a` not in it. -/
theorem AddSubgroup.exists_addMonoidHom_int {a : G} [Infinite G] (ha : (zmultiples a).index ≠ 0) :
    ∃ π : G →+ ℤ, Function.Surjective π ∧ Finite π.ker ∧ π a ≠ 0 := by
  set m := (zmultiples a).index
  have hfin : FiniteIndex (zmultiples a) := ⟨ha⟩
  have hord : ∀ k : ℤ, k • a = 0 → k = 0 := fun k hk => by
    by_contra h0
    have : Finite (zmultiples a) :=
      (isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨k, h0, hk⟩).finite_zmultiples.to_subtype
    exact not_finite_iff_infinite.2 ‹Infinite G› (Nat.finite_of_card_ne_zero (by
      rw [← card_mul_index (zmultiples a)]
      exact Nat.mul_ne_zero Nat.card_pos.ne' ha))
  have hm : ∀ g : G, ∃ k : ℤ, k • a = m • g := fun g =>
    mem_zmultiples_iff.1 (nsmul_index_mem _ g)
  choose f hf using hm
  have huniq : ∀ {i j : ℤ}, i • a = j • a → i = j := fun h =>
    sub_eq_zero.1 (hord _ (by rw [sub_smul, h, sub_self]))
  let F : G →+ ℤ := AddMonoidHom.mk' f fun x y => huniq (by rw [hf, add_smul, hf, hf, smul_add])
  have hFa : F a = m := huniq (show f a • a = (m : ℤ) • a by rw [hf, natCast_zsmul])
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic F.range
  have hd0 : d ≠ 0 := fun h => by
    have : F a ∈ AddSubgroup.closure {d} := hd ▸ ⟨a, rfl⟩
    rw [h, closure_singleton_zero, mem_bot, hFa] at this
    exact ha (by exact_mod_cast this)
  have hdvd : ∀ g, d ∣ F g := fun g => by
    have : F g ∈ AddSubgroup.closure {d} := hd ▸ ⟨g, rfl⟩
    obtain ⟨k, hk⟩ := mem_closure_singleton.1 this
    exact ⟨k, by rw [← hk, smul_eq_mul, mul_comm]⟩
  refine ⟨AddMonoidHom.mk' (fun g => F g / d) fun x y => by
    rw [map_add, Int.add_ediv_of_dvd_left (hdvd x)], fun k => ?_, ?_, ?_⟩
  · obtain ⟨g, hg⟩ : k * d ∈ F.range := hd ▸ mem_closure_singleton.2 ⟨k, smul_eq_mul k d⟩
    exact ⟨g, show F g / d = k by rw [hg, Int.mul_ediv_cancel _ hd0]⟩
  · refine Finite.of_injective (fun g => (QuotientAddGroup.mk g.1 : G ⧸ zmultiples a)) ?_
    rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    have hz : ∀ {g : G}, F g / d = 0 → F g = 0 := fun {g} h =>
      Int.eq_zero_of_ediv_eq_zero (hdvd g) h
    obtain ⟨k, hk⟩ : ∃ k : ℤ, k • a = -x + y := (QuotientAddGroup.eq.1 h)
    have : k * F a = 0 := by
      rw [← smul_eq_mul, ← map_zsmul, hk, map_add, map_neg, hz hx, hz hy, neg_zero, add_zero]
    rw [(mul_eq_zero.1 this).resolve_right (by rw [hFa]; exact_mod_cast ha), zero_smul] at hk
    exact Subtype.ext (neg_add_eq_zero.1 hk.symm)
  · exact fun h => ha (by
      have := Int.eq_zero_of_ediv_eq_zero (hdvd a) h
      rw [hFa] at this
      exact_mod_cast this)

end FurtherProofs.DInvariant
