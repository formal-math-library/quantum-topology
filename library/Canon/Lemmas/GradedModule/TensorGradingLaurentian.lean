/-
The tensor grading of two gradings that are bounded below with finitely generated pieces.
-/
import Canon.Lemmas.LinearAlgebra.TensorGrading
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Finiteness.Bilinear

/-!
# Laurentian tensor gradings

Let `M` and `N` be modules over a commutative ring `k` with families of submodules `P` and `Q`
indexed by the integers. If `P` vanishes below the degree `a₀` and `Q` below the degree `b₀`,
the piece of degree `x` of `M ⊗ N` (`Submodule.tensorGrading`) is the sum of the images of
`P a ⊗ Q (x - a)` for the finitely many `a` with `a₀ ≤ a ≤ x - b₀`. So the tensor grading
vanishes below the degree `a₀ + b₀`, and its pieces are finitely generated when those of `P`
and `Q` are.

## Main results

* `Submodule.tensorGrading_eq_biSup_map₂`: the piece of degree `x` as a finite sum.
* `Submodule.tensorGrading_eq_bot`, `Submodule.fg_tensorGrading`: the tensor grading is bounded
  below, with finitely generated pieces.
* `GradedModuleCatB.tensorGrading_laurentian`: for algebras over a field, the tensor grading of
  two gradings that are bounded below with finite-dimensional pieces is bounded below with
  finite-dimensional pieces.
-/

open TensorProduct

universe u v

namespace Submodule

variable {k : Type*} [CommRing k] {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N]
  [Module k N] {P : ℤ → Submodule k M} {Q : ℤ → Submodule k N} {a₀ b₀ : ℤ}

/-- If `P` vanishes below the degree `a₀` and `Q` below the degree `b₀`, the piece of degree
`x` of the tensor grading is the sum of the images of `P a ⊗ Q (x - a)` over the degrees `a`
with `a₀ ≤ a ≤ x - b₀`. -/
theorem tensorGrading_eq_biSup_map₂ (hP : ∀ a < a₀, P a = ⊥) (hQ : ∀ b < b₀, Q b = ⊥) (x : ℤ) :
    tensorGrading P Q x =
      ⨆ a ∈ Finset.Icc a₀ (x - b₀), map₂ (TensorProduct.mk k M N) (P a) (Q (x - a)) := by
  refine le_antisymm (span_le.2 ?_) (iSup₂_le fun a _ => map₂_le.2 fun v hv w hw => ?_)
  · rintro _ ⟨a, b, rfl, v, hv, w, hw, rfl⟩
    by_cases ha : a < a₀
    · rw [hP a ha, mem_bot] at hv
      rw [hv, zero_tmul]
      exact zero_mem _
    by_cases hb : b < b₀
    · rw [hQ b hb, mem_bot] at hw
      rw [hw, tmul_zero]
      exact zero_mem _
    have hmem : a ∈ Finset.Icc a₀ (a + b - b₀) := Finset.mem_Icc.2 ⟨not_lt.1 ha, by omega⟩
    have hw' : w ∈ Q (a + b - a) := by rwa [add_sub_cancel_left]
    exact mem_iSup_of_mem a (mem_iSup_of_mem hmem (apply_mem_map₂ _ hv hw'))
  · have h := tmul_mem_tensorGrading hv hw
    rwa [add_sub_cancel] at h

/-- If `P` vanishes below the degree `a₀` and `Q` below the degree `b₀`, the tensor grading
vanishes below the degree `a₀ + b₀`. -/
theorem tensorGrading_eq_bot (hP : ∀ a < a₀, P a = ⊥) (hQ : ∀ b < b₀, Q b = ⊥) {x : ℤ}
    (hx : x < a₀ + b₀) : tensorGrading P Q x = ⊥ := by
  rw [tensorGrading_eq_biSup_map₂ hP hQ, Finset.Icc_eq_empty (by omega)]
  simp

/-- If `P` and `Q` are bounded below and their pieces are finitely generated, the pieces of
the tensor grading are finitely generated. -/
theorem fg_tensorGrading (hP : ∀ a < a₀, P a = ⊥) (hQ : ∀ b < b₀, Q b = ⊥)
    (hPfg : ∀ a, (P a).FG) (hQfg : ∀ b, (Q b).FG) (x : ℤ) : (tensorGrading P Q x).FG := by
  rw [tensorGrading_eq_biSup_map₂ hP hQ]
  exact fg_biSup _ _ fun a _ => (hPfg a).map₂ _ (hQfg _)

end Submodule

namespace GradedModuleCatB

variable {k : Type v} [Field k] {A : Type u} {B : Type u} [Ring A] [Ring B] [Algebra k A]
  [Algebra k B] {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}

/-- The tensor grading of two Laurentian gradings is Laurentian: if the gradings of `A` and of
`B` vanish below some degree and have finite-dimensional pieces, so does the grading of
`A ⊗ B` by the total degree. -/
theorem tensorGrading_laurentian (hbddA : ∃ m₀ : ℤ, ∀ m < m₀, 𝒜 m = ⊥)
    (hfinA : ∀ m, Module.Finite k (𝒜 m)) (hbddB : ∃ m₀ : ℤ, ∀ m < m₀, ℬ m = ⊥)
    (hfinB : ∀ m, Module.Finite k (ℬ m)) :
    (∃ m₀ : ℤ, ∀ m < m₀, Submodule.tensorGrading 𝒜 ℬ m = ⊥) ∧
      ∀ m, Module.Finite k (Submodule.tensorGrading 𝒜 ℬ m) := by
  obtain ⟨a₀, ha⟩ := hbddA
  obtain ⟨b₀, hb⟩ := hbddB
  exact ⟨⟨a₀ + b₀, fun m hm => Submodule.tensorGrading_eq_bot ha hb hm⟩, fun m =>
    Module.Finite.iff_fg.2 (Submodule.fg_tensorGrading ha hb
      (fun a => Module.Finite.iff_fg.1 (hfinA a)) (fun b => Module.Finite.iff_fg.1 (hfinB b)) m)⟩

end GradedModuleCatB
