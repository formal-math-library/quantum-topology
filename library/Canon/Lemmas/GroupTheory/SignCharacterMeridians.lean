/-
A sign character that is trivial where finitely many sign characters are all trivial is a
product of some of them.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Int.Order.Units

/-!
# Sign characters determined by finitely many sign characters

Let `T` be a commutative group, `m : T →* (Fin n → ℤˣ)` a family of `n` homomorphisms to the
signs and `e : T →* ℤˣ` one more.  If `e` is trivial on every element on which all the `m j` are
trivial, then `e` is the product of some of the `m j`
(`MonoidHom.exists_finset_prod_eq_of_forall_eq_one`).  This is the extension of a linear form
from a subspace of `𝔽₂ⁿ` to the whole space, read off on the coordinates.

The lemma serves where `T` is the group of homomorphisms from the fundamental group of the
complement of a link to the signs, the `m j` evaluate on the meridians of the components and `e`
evaluates on a cycle of the complement that bounds in the ambient manifold: the cycle has, modulo
two, the class of a sum of meridians.
-/

namespace MonoidHom

/-- **A sign character trivial on the common kernel of `n` sign characters is a product of some
of them.**  Let `m j : T →* ℤˣ`, `j : Fin n`, and `e : T →* ℤˣ` be homomorphisms from a
commutative group to the signs.  If `e t = 1` whenever `m j t = 1` for all `j`, then there is a
set `S` of indices with `e t = ∏ j ∈ S, m j t` for all `t`. -/
theorem exists_finset_prod_eq_of_forall_eq_one {T : Type*} [CommGroup T] {n : ℕ}
    (m : T →* (Fin n → ℤˣ)) (e : T →* ℤˣ) (h : ∀ t, m t = 1 → e t = 1) :
    ∃ S : Finset (Fin n), ∀ t, e t = ∏ j ∈ S, m t j := by
  induction n generalizing T with
  | zero => exact ⟨∅, fun t => by simpa using h t (funext fun j => j.elim0)⟩
  | succ n ih =>
    -- the subgroup on which the first character is trivial, and the remaining characters on it
    let T₀ : Subgroup T := ((Pi.evalMonoidHom (fun _ : Fin (n + 1) => ℤˣ) 0).comp m).ker
    have hT₀ : ∀ t : T, t ∈ T₀ ↔ m t 0 = 1 := fun t => Iff.rfl
    let m' : T₀ →* (Fin n → ℤˣ) :=
      { toFun := fun t j => m t j.succ
        map_one' := by ext j; simp
        map_mul' := fun t t' => by ext j; simp }
    obtain ⟨S', hS'⟩ := ih m' (e.comp T₀.subtype) fun t ht => h t <| funext fun j => by
      refine Fin.cases ((hT₀ t).1 t.2) (fun j => ?_) j
      exact congrFun ht j
    have hS'' : ∀ t : T, m t 0 = 1 → e t = ∏ j ∈ S', m t j.succ := fun t ht =>
      hS' ⟨t, (hT₀ t).2 ht⟩
    have hmap : ∀ t : T, ∏ j ∈ S'.map (Fin.succEmb n), m t j = ∏ j ∈ S', m t j.succ := fun t =>
      Finset.prod_map S' (Fin.succEmb n) fun j => m t j
    have h0 : (0 : Fin (n + 1)) ∉ S'.map (Fin.succEmb n) := by
      simp [Fin.succ_ne_zero]
    by_cases hall : ∀ t, m t 0 = 1
    · exact ⟨S'.map (Fin.succEmb n), fun t => by rw [hmap, hS'' t (hall t)]⟩
    obtain ⟨t₀, ht₀⟩ := not_forall.1 hall
    have ht₀' : m t₀ 0 = -1 := (Int.units_eq_one_or _).resolve_left ht₀
    -- the sign by which `e` differs from the product over `S'` off the subgroup
    have key : ∀ t : T, m t 0 = -1 →
        e t = (e t₀ * ∏ j ∈ S', m t₀ j.succ) * ∏ j ∈ S', m t j.succ := fun t ht => by
      have hmem : m (t * t₀⁻¹) 0 = 1 := by
        rw [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, ht, ht₀', Int.units_inv_eq_self]
        exact Int.units_mul_self _
      have h1 := hS'' (t * t₀⁻¹) hmem
      simp only [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, Int.units_inv_eq_self,
        Finset.prod_mul_distrib] at h1
      have h2 : e t = e t * e t₀ * e t₀ := by
        rw [mul_assoc, Int.units_mul_self, mul_one]
      rw [h2, h1]
      ac_rfl
    rcases Int.units_eq_one_or (e t₀ * ∏ j ∈ S', m t₀ j.succ) with hc | hc
    · refine ⟨S'.map (Fin.succEmb n), fun t => ?_⟩
      rw [hmap]
      rcases Int.units_eq_one_or (m t 0) with ht | ht
      · exact hS'' t ht
      · rw [key t ht, hc, one_mul]
    · refine ⟨insert 0 (S'.map (Fin.succEmb n)), fun t => ?_⟩
      rw [Finset.prod_insert h0, hmap]
      rcases Int.units_eq_one_or (m t 0) with ht | ht
      · rw [ht, one_mul]
        exact hS'' t ht
      · rw [key t ht, hc, ht]

end MonoidHom
