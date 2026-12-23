/-
Homomorphisms to the group with two elements from a subgroup of index two.
-/
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Group

/-!
# Homomorphisms from a subgroup of index two to the group with two elements

Let `G` be a group with only one non-trivial homomorphism `χ` to the group with two elements,
as the group of a knot has, and let `φ : P → G` be an injective homomorphism onto the kernel of
`χ`.  If `μ` is an element of `G` outside that kernel, a homomorphism from `P` to the group with
two elements that kills the element of `P` over `μ²` is trivial.

For the group of a knot, `P` is the group of the complement of the knot in its double covering
and `μ` is a meridian: a homomorphism to the group with two elements that is defined on the
whole double branched covering kills the lift of `μ²`, which bounds a disc there, so it is
trivial on the complement of the branch set.

## Main results

* `MonoidHom.exists_extension_of_index_two`: a homomorphism from `P` to the group with two
  elements that is invariant under conjugation by `μ` and kills the element over `μ²` extends to
  `G`, with value one at `μ`.
* `MonoidHom.eq_one_of_range_eq_ker`: the triviality statement above.
-/

namespace MonoidHom

variable {P G : Type*} [Group P] [Group G]

/-- In the group with two elements every element is its own inverse. -/
private theorem zmodTwo_mul_self (x : Multiplicative (ZMod 2)) : x * x = 1 := by
  revert x
  decide

/-- The group with two elements has only one element other than the identity. -/
private theorem zmodTwo_eq_of_ne_one {x y : Multiplicative (ZMod 2)} (hx : x ≠ 1) (hy : y ≠ 1) :
    x = y := by
  revert x y
  decide

/-- Let `φ : P → G` be an injective homomorphism onto the kernel of a homomorphism `χ` from `G`
to the group with two elements, `μ` an element of `G` outside the kernel and `m` the element of
`P` over `μ²`.  A homomorphism `ψ` from `P` to the group with two elements that takes the same
value on `a` and on the element over `μ φ(a) μ⁻¹`, for every `a`, and that kills `m`, extends to
a homomorphism of `G` that kills `μ`. -/
theorem exists_extension_of_index_two (φ : P →* G) (hφ : Function.Injective φ)
    (χ : G →* Multiplicative (ZMod 2)) (hχ : χ.ker = φ.range) {μ : G} (hμ : χ μ ≠ 1) {m : P}
    (hm : φ m = μ * μ) (ψ : P →* Multiplicative (ZMod 2))
    (hinv : ∀ a b : P, φ b = μ * φ a * μ⁻¹ → ψ b = ψ a) (hψ : ψ m = 1) :
    ∃ Ψ : G →* Multiplicative (ZMod 2), (∀ a, Ψ (φ a) = ψ a) ∧ Ψ μ = 1 := by
  classical
  have hker : ∀ a, χ (φ a) = 1 := fun a => by
    have : φ a ∈ χ.ker := by
      rw [hχ]
      exact ⟨a, rfl⟩
    exact this
  -- every element of `G` is `φ a` or `μ * φ a`
  have hcases : ∀ g : G, (∃ a, g = φ a) ∨ ∃ a, g = μ * φ a := by
    intro g
    by_cases hg : χ g = 1
    · have : g ∈ φ.range := by
        rw [← hχ]
        exact hg
      obtain ⟨a, rfl⟩ := this
      exact Or.inl ⟨a, rfl⟩
    · have h1 : χ (μ⁻¹ * g) = 1 := by
        rw [map_mul, map_inv, zmodTwo_eq_of_ne_one hμ hg, inv_mul_cancel]
      have : μ⁻¹ * g ∈ φ.range := by
        rw [← hχ]
        exact h1
      obtain ⟨a, ha⟩ := this
      exact Or.inr ⟨a, by rw [ha, mul_inv_cancel_left]⟩
  -- conjugation by `μ⁻¹` on `P`
  have hconj : ∀ a : P, ∃ b, φ a = μ * φ b * μ⁻¹ := by
    intro a
    have h1 : χ (μ⁻¹ * φ a * μ) = 1 := by
      rw [map_mul, map_mul, map_inv, hker, mul_one, inv_mul_cancel]
    have : μ⁻¹ * φ a * μ ∈ φ.range := by
      rw [← hχ]
      exact h1
    obtain ⟨b, hb⟩ := this
    exact ⟨b, by rw [hb]; group⟩
  let Ψ : G → Multiplicative (ZMod 2) := fun g =>
    if χ g = 1 then ψ (Function.invFun φ g) else ψ (Function.invFun φ (μ⁻¹ * g))
  have hΨ1 : ∀ a, Ψ (φ a) = ψ a := by
    intro a
    simp only [Ψ]
    rw [if_pos (hker a), Function.leftInverse_invFun hφ]
  have hΨ2 : ∀ a, Ψ (μ * φ a) = ψ a := by
    intro a
    simp only [Ψ]
    rw [if_neg (by rw [map_mul, hker, mul_one]; exact hμ), inv_mul_cancel_left,
      Function.leftInverse_invFun hφ]
  have hmul : ∀ g g', Ψ (g * g') = Ψ g * Ψ g' := by
    intro g g'
    rcases hcases g with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases hcases g' with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · rw [← map_mul, hΨ1, hΨ1, hΨ1, map_mul]
    · obtain ⟨a', ha'⟩ := hconj a
      have h1 : φ a * (μ * φ b) = μ * φ (a' * b) := by
        rw [ha', map_mul]
        group
      rw [h1, hΨ2, hΨ1, hΨ2, map_mul, hinv a' a ha']
    · rw [mul_assoc, ← map_mul, hΨ2, hΨ2, hΨ1, map_mul]
    · obtain ⟨a', ha'⟩ := hconj a
      have h1 : μ * φ a * (μ * φ b) = φ (m * a' * b) := by
        rw [ha', map_mul, map_mul, hm]
        group
      rw [h1, hΨ1, hΨ2, hΨ2, map_mul, map_mul, hψ, one_mul, hinv a' a ha']
  refine ⟨MonoidHom.mk' Ψ hmul, hΨ1, ?_⟩
  have h2 := hΨ2 1
  rw [map_one, mul_one, map_one] at h2
  exact h2

/-- **A homomorphism from a subgroup of index two that kills the square of an outside element
is trivial**, when the group has only one non-trivial homomorphism to the group with two
elements.  Let `φ : P → G` be an injective homomorphism onto the kernel of `χ`, the only
non-trivial homomorphism from `G` to the group with two elements, `μ` an element of `G` outside
the kernel and `m` the element of `P` over `μ²`.  Then a homomorphism from `P` to the group with
two elements that kills `m` is trivial. -/
theorem eq_one_of_range_eq_ker (φ : P →* G) (hφ : Function.Injective φ)
    (χ : G →* Multiplicative (ZMod 2)) (hχ : χ.ker = φ.range)
    (huniq : ∀ χ' : G →* Multiplicative (ZMod 2), χ' ≠ 1 → χ' = χ) {μ : G} (hμ : χ μ ≠ 1) {m : P}
    (hm : φ m = μ * μ) (ψ : P →* Multiplicative (ZMod 2)) (hψ : ψ m = 1) : ψ = 1 := by
  classical
  have hker : ∀ a, χ (φ a) = 1 := fun a => by
    have : φ a ∈ χ.ker := by
      rw [hχ]
      exact ⟨a, rfl⟩
    exact this
  -- an invariant homomorphism that kills `m` is trivial
  have key : ∀ ψ' : P →* Multiplicative (ZMod 2),
      (∀ a b : P, φ b = μ * φ a * μ⁻¹ → ψ' b = ψ' a) → ψ' m = 1 → ψ' = 1 := by
    intro ψ' hinv hψ'
    obtain ⟨Ψ, hΨ, hΨμ⟩ := exists_extension_of_index_two φ hφ χ hχ hμ hm ψ' hinv hψ'
    have hΨ1 : Ψ = 1 := by
      by_contra hne
      have := huniq Ψ hne
      rw [this] at hΨμ
      exact hμ hΨμ
    ext a
    rw [← hΨ a, hΨ1]
    rfl
  -- conjugation by `μ` on `P`
  have hconj : ∀ a : P, ∃ b, φ b = μ * φ a * μ⁻¹ := by
    intro a
    have h1 : χ (μ * φ a * μ⁻¹) = 1 := by
      rw [map_mul, map_mul, map_inv, hker, mul_one, mul_inv_cancel]
    have : μ * φ a * μ⁻¹ ∈ φ.range := by
      rw [← hχ]
      exact h1
    exact this
  choose c hc using hconj
  have hcmul : ∀ a b, c (a * b) = c a * c b := by
    intro a b
    apply hφ
    rw [hc, map_mul, map_mul, hc, hc]
    group
  have hcc : ∀ a, c (c a) = m * a * m⁻¹ := by
    intro a
    apply hφ
    rw [hc, hc, map_mul, map_mul, map_inv, hm]
    group
  have hcuniq : ∀ a b, φ b = μ * φ a * μ⁻¹ → b = c a := fun a b hb => hφ (hb.trans (hc a).symm)
  -- the product of `ψ` and its conjugate is invariant and kills `m`
  let ψc : P →* Multiplicative (ZMod 2) := MonoidHom.mk' (fun a => ψ (c a)) fun a b => by
    rw [hcmul, map_mul]
  have hψψc : ψ * ψc = 1 := by
    apply key
    · intro a b hb
      rw [hcuniq a b hb]
      show ψ (c a) * ψ (c (c a)) = ψ a * ψ (c a)
      rw [hcc, map_mul, map_mul, map_inv, hψ, one_mul, inv_one, mul_one, mul_comm]
    · show ψ m * ψ (c m) = 1
      have : c m = m := by
        apply hφ
        rw [hc, hm]
        group
      rw [this, hψ, one_mul]
  apply key ψ _ hψ
  intro a b hb
  rw [hcuniq a b hb]
  have h1 : ψ a * ψ (c a) = 1 := congrArg (fun f : P →* Multiplicative (ZMod 2) => f a) hψψc
  calc ψ (c a) = ψ a * ψ a * ψ (c a) := by rw [zmodTwo_mul_self, one_mul]
    _ = ψ a := by rw [mul_assoc, h1, mul_one]

end MonoidHom
