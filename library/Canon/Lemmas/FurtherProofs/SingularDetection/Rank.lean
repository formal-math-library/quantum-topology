/-
The rank of the homology of an integral complex and its complex cycles.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer

/-!
# Complex cycles and the rank of the integral homology

The complex cycles of a complex with a finite basis over the integers are combinations of integral
ones.  So a space of complex cycles in which only zero is a boundary has at most the dimension given
by the rank of the integral homology.

## Main results

* `FurtherProofs.SingularDetection.mem_span_of_vecMul_eq_zero`
* `FurtherProofs.SingularDetection.finrank_le_rank`
-/

open Module Matrix

universe u

namespace FurtherProofs.SingularDetection

/-- A complex solution of linear equations with integer coefficients is a combination of integer
solutions. -/
theorem mem_span_of_vecMul_eq_zero {S T : Type*} [Fintype S] (D : Matrix S T ℤ) {a : S → ℂ}
    (ha : a ᵥ* D.map (↑) = 0) :
    a ∈ Submodule.span ℂ {z | ∃ b : S → ℤ, b ᵥ* D = 0 ∧ z = fun s => (b s : ℂ)} := by
  classical
  let e := Basis.ofVectorSpace ℚ ℂ
  let J := Finset.univ.biUnion fun s => (e.repr (a s)).support
  have h1 : a = ∑ j ∈ J, e j • fun s => ((e.repr (a s) j : ℚ) : ℂ) := by
    funext s
    rw [Finset.sum_apply]
    conv_lhs => rw [← e.linearCombination_repr (a s), Finsupp.linearCombination_apply]
    refine (Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
      (fun s => (e.repr (a s)).support) (Finset.mem_univ s)) _ (by simp)).trans
        (Finset.sum_congr rfl fun j _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, Rat.smul_def, mul_comm]
  rw [h1]
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  obtain ⟨⟨m, hm⟩, hz⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun s => (e.repr (a s) j : ℚ)
  choose z hz using hz
  have h2 (s : S) : (z s : ℚ) = m * e.repr (a s) j := by simpa using hz s
  have hm0 : (m : ℂ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hm)
  have h3 : (fun s => ((e.repr (a s) j : ℚ) : ℂ)) = (m : ℂ)⁻¹ • fun s => (z s : ℂ) := by
    funext s
    have h4 := congrArg (Rat.cast : ℚ → ℂ) (h2 s)
    push_cast at h4
    rw [Pi.smul_apply, smul_eq_mul, h4, inv_mul_cancel_left₀ hm0]
  rw [h3]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, funext fun t => ?_, rfl⟩)
  have h5 : ∑ s, a s * D s t = 0 := congrFun ha t
  have h6 : ∑ s, e.repr (a s) j * D s t = 0 := by
    have h7 := congrArg (fun x => e.repr x j) h5
    simp only [map_sum, map_zero, Finsupp.coe_zero, Pi.zero_apply, Finsupp.finsetSum_apply] at h7
    refine (Finset.sum_congr rfl fun s _ => ?_).trans h7
    have h8 : a s * D s t = (D s t : ℚ) • a s := by
      rw [Rat.smul_def]
      push_cast
      ring
    rw [h8, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
  have h9 : ((∑ s, z s * D s t : ℤ) : ℚ) = 0 := by
    push_cast
    simp only [h2, mul_assoc, ← Finset.mul_sum, h6, mul_zero]
  exact Int.cast_eq_zero.1 h9

/-- If an additive map to a complex space vanishes where one to a group `H` does, its image spans a
space whose dimension is at most the rank of `H`. -/
theorem rank_span_range_le {Z : Type*} {H V : Type u} [AddCommGroup Z] [AddCommGroup H]
    [AddCommGroup V] [Module ℂ V] (f : Z →+ V) (g : Z →+ H) (hg : ∀ z, g z = 0 → f z = 0) :
    Module.rank ℂ ↥(Submodule.span ℂ (Set.range f)) ≤ Module.rank ℤ H := by
  obtain ⟨s, hs, hspan, hli⟩ := exists_linearIndependent ℂ (Set.range f)
  choose z hz using fun x : s => hs x.2
  have h1 : LinearIndependent ℤ fun x => g (z x) := by
    have h2 : LinearIndependent ℤ fun x : s => (x : V) := hli.restrict_scalars fun a b h => by
      simpa using h
    rw [linearIndependent_iff'] at h2 ⊢
    refine fun t c hc => h2 t c ?_
    have h3 := hg (∑ x ∈ t, c x • z x) (by simpa using hc)
    simpa [hz] using h3
  rw [← hspan, rank_span_set hli]
  exact h1.cardinal_le_rank

/-- **The rank of the homology of a complex with a finite basis** bounds the dimension of every
space of complex cycles in which only zero is a boundary. -/
theorem finrank_le_rank {S : Type} [Fintype S] (D : Matrix S S ℤ) {Z : Type*} [AddCommGroup Z]
    (i : Z →+ S → ℤ) (hi : ∀ a, a ᵥ* D = 0 → ∃ z, i z = a) {H : Type} [AddCommGroup H] (g : Z →+ H)
    (hg : ∀ z, g z = 0 → ∃ b, i z = b ᵥ* D) {X : Submodule ℂ (S → ℂ)}
    (hX : ∀ a ∈ X, a ᵥ* D.map (↑) = 0) (hX' : ∀ a ∈ X, ∀ b, a = b ᵥ* D.map (↑) → a = 0) :
    finrank ℂ X ≤ Module.rank ℤ H := by
  let π := (LinearMap.range (D.map ((↑) : ℤ → ℂ)).vecMulLinear).mkQ
  let c : (S → ℤ) →+ S → ℂ := (Int.castAddHom ℂ).compLeft S
  have h1 := rank_span_range_le ((π.toAddMonoidHom.comp c).comp i) g fun z hz => by
    obtain ⟨b, hb⟩ := hg z hz
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨c b, ?_⟩
    funext t
    rw [hb]
    simp [c, vecMul, dotProduct]
  have h2 (a : X) : π a ∈ Submodule.span ℂ (Set.range ((π.toAddMonoidHom.comp c).comp i)) := by
    have h3 := Submodule.mem_map_of_mem (f := π) (mem_span_of_vecMul_eq_zero D (hX a a.2))
    rw [Submodule.map_span] at h3
    refine Submodule.span_mono ?_ h3
    rintro _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    obtain ⟨z, rfl⟩ := hi b hb
    exact ⟨z, rfl⟩
  rw [finrank_eq_rank]
  refine (LinearMap.rank_le_of_injective ((π.domRestrict X).codRestrict _ h2)
    ((injective_iff_map_eq_zero _).2 fun a ha => Subtype.ext ?_)).trans h1
  obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero _).1 (congrArg Subtype.val ha)
  exact hX' a a.2 b hb.symm

end FurtherProofs.SingularDetection
