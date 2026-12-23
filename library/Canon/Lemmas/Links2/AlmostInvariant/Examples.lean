import Canon.Lemmas.Links2.AlmostInvariant.Basic
import Mathlib.Algebra.Group.Action.TypeTags
import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Int.Interval

/-!
# Examples of nontrivial almost invariant sets

* Over the trivial group of translations, the sets of integers between two half-lines.
* Over the group of the translations along its edge, a half-plane with an edge of integral slope.
-/

open Set
open scoped Pointwise

namespace Published2.AlmostInvariant

open RelativeEnds

variable {Z : Set ℤ} {a b : ℤ}

/-- A set of integers between two half-lines is a nontrivial almost invariant set over the trivial
group of translations. -/
theorem isNontrivial_of_subset (hb : Ici b ⊆ Z) (ha : Z ⊆ Ici a) :
    IsNontrivial (⊥ : Subgroup (Multiplicative ℤ)) Z := by
  refine ⟨⟨fun h hh => ?_, fun x y => ?_⟩, 0, ?_, ?_⟩
  · rw [Subgroup.mem_bot.1 hh, one_smul]
  · rw [isHFinite_bot]
    refine ((finite_Icc (a - x) (b - y)).image Multiplicative.ofAdd).subset fun g hg => ?_
    have h₁ : a ≤ g.toAdd + x := ha hg.1
    have h₂ : ¬ b ≤ g.toAdd + y := fun h => hg.2 (hb h)
    exact ⟨g.toAdd, ⟨by omega, by omega⟩, rfl⟩
  · refine fun h => infinite_range_of_injective (f := fun n : ℕ => Multiplicative.ofAdd (b + n : ℤ))
      (fun m n e => ?_) ((isHFinite_bot.1 h).subset ?_)
    · simpa using e
    · rintro _ ⟨n, rfl⟩
      exact hb (by change b ≤ b + n + 0; omega)
  · refine fun h => infinite_range_of_injective
      (f := fun n : ℕ => Multiplicative.ofAdd (a - 1 - n : ℤ)) (fun m n e => ?_)
        ((isHFinite_bot.1 h).subset ?_)
    · simpa using e
    · rintro _ ⟨n, rfl⟩ h
      have : a ≤ a - 1 - n + 0 := ha h
      omega

/-- A set is not finite over the kernel of a homomorphism to the integers if the homomorphism takes
infinitely many values on it. -/
theorem not_isHFinite_ker {f : ℤ × ℤ →+ ℤ} {S : Set (Multiplicative (ℤ × ℤ))} {v : ℕ → ℤ × ℤ}
    (hv : Function.Injective (f ∘ v)) (h : ∀ n, Multiplicative.ofAdd (v n) ∈ S) :
    ¬ IsHFinite f.toMultiplicative.ker S := by
  rw [isHFinite_ker_iff]
  refine fun hS => infinite_range_of_injective (Multiplicative.ofAdd.injective.comp hv)
    (hS.subset ?_)
  rintro _ ⟨n, rfl⟩
  exact ⟨_, h n, rfl⟩

/-- A half-plane with an edge of integral slope is a nontrivial almost invariant set over the group
of the translations along its edge. -/
theorem isNontrivial_halfPlane (f : ℤ × ℤ →+ ℤ) {p : ℤ × ℤ} (hp : f p = 1) (k : ℤ) :
    IsNontrivial f.toMultiplicative.ker {p | k ≤ f p} := by
  have e (g : Multiplicative (ℤ × ℤ)) (p : ℤ × ℤ) : f (g • p) = f g.toAdd + f p := map_add f _ _
  have hz (n : ℤ) : f (n • p) = n := by rw [map_zsmul, hp, smul_eq_mul, mul_one]
  refine ⟨⟨fun h hh => ?_, fun x y => ?_⟩, 0, ?_, ?_⟩
  · have hh' : f h.toAdd = 0 := hh
    ext p
    rw [mem_smul_set_iff_inv_smul_mem, mem_ofPred, mem_ofPred, e, toAdd_inv, map_neg, hh', neg_zero,
      zero_add]
  · rw [isHFinite_ker_iff]
    refine ((finite_Ico (k - f x) (k - f y)).image Multiplicative.ofAdd).subset ?_
    rintro _ ⟨g, ⟨h₁, h₂⟩, rfl⟩
    rw [mem_ofPred, e] at h₁ h₂
    exact ⟨f g.toAdd, ⟨by omega, by omega⟩, rfl⟩
  · refine not_isHFinite_ker (v := fun n => (k + n) • p) (fun m n h => ?_) fun n => ?_
    · simpa [hz] using h
    · simp [e, hz]
  · refine not_isHFinite_ker (v := fun n => (k - 1 - n) • p) (fun m n h => ?_) fun n => ?_
    · simpa [hz] using h
    · simp [e, hz]
      omega

/-- A translation carries the origin to its vector. -/
theorem smul_zero_ofAdd (p : ℤ × ℤ) : Multiplicative.ofAdd p • (0 : ℤ × ℤ) = p :=
  add_zero p

end Published2.AlmostInvariant
