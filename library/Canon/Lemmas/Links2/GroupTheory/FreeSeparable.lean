import Canon.Lemmas.GroupTheory.CayleyGraph
import Canon.Lemmas.GroupTheory.TreeSeparability.Finite
import Canon.Lemmas.NormalSurfaces.SeifertBase.FreeTree
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.Perm.Support

/-!
# Separable subgroups of free groups

Marshall Hall's theorem: the finitely generated subgroups of a free group of finite rank are
separable. The other subgroups need not be: the kernel of a homomorphism of the free group of rank
two to the permutations of the integers is not separable.

## Main results

* `Published2.isLERF_freeGroup`: free groups of finite rank are LERF.
* `Published2.not_isSeparable_ker`: a subgroup of a free group that is not separable.
-/

open MulAction SimpleGraph
open scoped commutatorElement

namespace Published2

/-- **Marshall Hall's theorem.** Free groups of finite rank are LERF. -/
theorem isLERF_freeGroup (α : Type*) [Finite α] : Group.IsLERF (FreeGroup α) := by
  classical
  intro H hH
  have h1 (a : FreeGroup α) : stabilizer (FreeGroup α) a = ⊥ := by
    ext g
    simp
  have hfin (a : FreeGroup α) : Finite (stabilizer (FreeGroup α) a) := by
    rw [h1]
    infer_instance
  have := (pretransitive_iff_subsingleton_quotient (FreeGroup α) (FreeGroup α)).1 inferInstance
  have hT := NormalSurfaces.SeifertBase.isTree_mulCayley_freeGroup (α := α)
  refine hT.isSeparable_of_fg (fun g a b h => ?_) (fun g a b h hab hba => ?_) (fun a => ?_)
    (fun a b _ => ?_) (fun a => inferInstance) hH fun a => ?_
  · rw [mulCayley_adj] at h ⊢
    simpa [mul_assoc] using h
  · have hg : g ^ 2 = 1 := by
      rw [← hab, smul_smul, smul_eq_mul, mul_eq_right] at hba
      rw [sq, hba]
    rw [(pow_eq_one_iff_left two_ne_zero).1 hg, one_smul] at hab
    exact h.ne hab
  · refine ⟨{b | (mulCayley (Set.range FreeGroup.of)).Adj a b}, ?_, fun b h =>
      ⟨1, one_smul _ a, by simpa using h⟩⟩
    refine ((Set.finite_range fun x : α => a * FreeGroup.of x).union
      (Set.finite_range fun x : α => a * (FreeGroup.of x)⁻¹)).subset fun b hb => ?_
    obtain ⟨-, ⟨x, hx⟩ | ⟨x, hx⟩⟩ := (mulCayley_adj _ _ _).1 hb
    · exact .inl ⟨x, by simp [hx]⟩
    · exact .inr ⟨x, by simp [hx]⟩
  · simp
  · exact fun x hx => ⟨_, inferInstance, le_rfl, hx⟩

/-- If modulo the normal subgroup `N` the element `s` commutes with its conjugates by `t ^ i` for
`i ≥ 2`, then every subgroup of finite index that contains `N` contains the commutator of `s` and
`t * s * t⁻¹`. -/
theorem commutator_mem_of_finiteIndex {G : Type*} [Group G] {s t : G} {N : Subgroup G} [N.Normal]
    (h : ∀ i : ℕ, 2 ≤ i → ⁅s, t ^ i * s * (t ^ i)⁻¹⁆ ∈ N) {K : Subgroup G} [K.FiniteIndex]
    (hK : N ≤ K) : ⁅s, t * s * t⁻¹⁆ ∈ K := by
  refine K.normalCore_le ((QuotientGroup.eq_one_iff _).1 ?_)
  let φ := QuotientGroup.mk' K.normalCore
  have h1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.normal_le_normalCore.2 hK
    (h (orderOf (φ t) + 1) (by have := orderOf_pos (φ t); omega)))
  change φ _ = 1 at h1 ⊢
  rw [map_commutatorElement, map_mul, map_mul, map_inv] at h1 ⊢
  rwa [map_pow, pow_succ, pow_orderOf_eq_one, one_mul] at h1

/-- The conjugates of the exchange of `0` and `1` by the powers of the translation by one. -/
theorem conj_swap (i : ℕ) :
    Equiv.addRight (1 : ℤ) ^ i * Equiv.swap 0 1 * (Equiv.addRight 1 ^ i)⁻¹ =
      Equiv.swap (i : ℤ) (i + 1) := by
  have h (x : ℤ) : (Equiv.addRight (1 : ℤ) ^ i) x = x + i := by
    induction i generalizing x with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, Equiv.Perm.mul_apply, ih]
      simp [add_assoc, add_comm (1 : ℤ)]
  have h1 := Equiv.swap_apply_apply (Equiv.addRight (1 : ℤ) ^ i) 0 1
  rw [h, h, zero_add, add_comm 1] at h1
  exact h1.symm

/-- For `i ≥ 2` the exchange of `0` and `1` commutes with its conjugate. -/
theorem commutator_conj_swap {i : ℕ} (hi : 2 ≤ i) :
    ⁅Equiv.swap (0 : ℤ) 1,
      Equiv.addRight (1 : ℤ) ^ i * Equiv.swap 0 1 * (Equiv.addRight 1 ^ i)⁻¹⁆ = 1 := by
  rw [conj_swap]
  exact commutatorElement_eq_one_iff_commute.2
    (Equiv.Perm.disjoint_swap_swap (by simp; omega)).commute

/-- The exchange of `0` and `1` does not commute with the exchange of `1` and `2`. -/
theorem commutator_swap_ne_one :
    ⁅Equiv.swap (0 : ℤ) 1,
      Equiv.addRight (1 : ℤ) * Equiv.swap 0 1 * (Equiv.addRight 1)⁻¹⁆ ≠ 1 := by
  intro h
  have h1 := (commutatorElement_eq_one_iff_commute.1 h).eq
  have h2 := conj_swap 1
  rw [pow_one] at h2
  rw [h2] at h1
  have := DFunLike.congr_fun h1 0
  simp [Equiv.swap_apply_of_ne_of_ne] at this

/-- The kernel of the homomorphism from the free group of rank two to the permutations of the
integers, which sends the generators to the exchange of `0` and `1` and to the translation by one,
is not separable. -/
theorem not_isSeparable_ker : ¬ (FreeGroup.lift fun b : Bool =>
    cond b (Equiv.swap (0 : ℤ) 1) (Equiv.addRight 1)).ker.IsSeparable := by
  intro h
  obtain ⟨K, hK, hle, hm⟩ := h
    ⁅FreeGroup.of true, FreeGroup.of false * FreeGroup.of true * (FreeGroup.of false)⁻¹⁆
    fun h1 => commutator_swap_ne_one (by simpa [map_commutatorElement] using h1)
  refine hm (commutator_mem_of_finiteIndex (fun i hi => ?_) hle)
  simpa [map_commutatorElement] using commutator_conj_swap hi

end Published2
