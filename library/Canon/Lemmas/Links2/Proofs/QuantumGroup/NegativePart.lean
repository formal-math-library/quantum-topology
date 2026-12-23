/-
The negative part of Lusztig's integral form of the generic quantum group.
-/
import Canon.Bridge.Proofs.QuantumGroup.Generic
import Canon.Lemmas.Links2.Proofs.QuantumGroup.Datum
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylModuleGlobal
import Canon.QuantumGroup.IntegralForm

/-!
# The negative part of Lusztig's integral form

`Canon.lusztigForm.negativePart` is the span over `ℚ[q, q⁻¹]` of the products of divided powers of
the `F_i`, inside the integral form of the generic quantum group.  The official negative part
`QuantumGroup.Uq.lusztigFormNeg ℚ ℚ` is the subalgebra over `ℚ[q, q⁻¹]` that the divided powers of
the `F_i` generate.  They are the same set of elements of the quantum group of the root lattice.
The Cartan data of the two correspond, by the equivalence
`Published2.Links.QuantumGroup.cartanDatum`.

## Main statements

* `image_lusztigFormNeg`: the two negative parts agree.
-/

noncomputable section

namespace Published2.Links.QuantumGroup

open _root_.QuantumGroup

variable {I : Type*} (C : CartanDatum I)

/-- The span of the products of divided powers of the `F_i` is closed under multiplication. -/
private theorem mul_mem_negativePart {D : Canon.CartanDatum I} {g h : Canon.lusztigForm D}
    (hg : g ∈ Canon.lusztigForm.negativePart D) (hh : h ∈ Canon.lusztigForm.negativePart D) :
    g * h ∈ Canon.lusztigForm.negativePart D := by
  have hm := Submodule.mul_mem_mul hg hh
  rw [Canon.lusztigForm.negativePart, Submodule.span_mul_span] at hm
  refine Submodule.span_mono ?_ hm
  rintro _ ⟨_, ⟨v, rfl⟩, _, ⟨w, rfl⟩, rfl⟩
  exact ⟨v ++ w, by simp [Canon.lusztigForm.fMonomial]⟩

/-- The isomorphism of the generic quantum groups is semilinear over `ℚ[q, q⁻¹]`. -/
private theorem genericEquiv_smul (c : LaurentPolynomial ℚ)
    (x : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) :
    Uq.genericEquiv C (genericLaurentEquiv c • x) = c • Uq.genericEquiv C x := by
  have := Uq.isScalarTower (genericLaurent ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
  rw [Canon.QuantumGroup.laurent_smul_def, ← coe_genericLaurentEquiv, ← map_smul]
  exact congrArg _ (algebraMap_smul (RatFunc ℚ) (genericLaurentEquiv c) x).symm

/-- The isomorphism `QuantumGroup.Uq.genericEquiv` of the two generic quantum groups of the root
lattice carries the official negative part `QuantumGroup.Uq.lusztigFormNeg` of the integral form,
with coefficients in `ℚ[q, q⁻¹]`, onto `Canon.lusztigForm.negativePart`. -/
theorem image_lusztigFormNeg :
    Uq.genericEquiv C '' (Uq.lusztigFormNeg ℚ ℚ (RootDatum.rootLattice C) : Set _) =
      Subtype.val '' (Canon.lusztigForm.negativePart C.toOther :
        Set (Canon.lusztigForm C.toOther)) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, n, rfl⟩ := hx
      refine ⟨Canon.lusztigForm.fMonomial C.toOther [(i, n)], Submodule.subset_span ⟨_, rfl⟩, ?_⟩
      rw [Uq.genericEquiv_dividedPower_F]
      simp [Canon.lusztigForm.fMonomial, Canon.lusztigForm.dividedF]
    | algebraMap r =>
      obtain ⟨c, rfl⟩ := genericLaurentEquiv.surjective r
      refine ⟨c • Canon.lusztigForm.fMonomial C.toOther [],
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩), ?_⟩
      rw [Algebra.algebraMap_eq_smul_one]
      refine Eq.trans ?_ (genericEquiv_smul C c 1).symm
      rw [map_one]
      rfl
    | add x y _ _ hx hy =>
      obtain ⟨g, hg, eg⟩ := hx
      obtain ⟨h, hh, eh⟩ := hy
      exact ⟨g + h, add_mem hg hh, by rw [map_add, ← eg, ← eh]; rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨g, hg, eg⟩ := hx
      obtain ⟨h, hh, eh⟩ := hy
      exact ⟨g * h, mul_mem_negativePart hg hh, by rw [map_mul, ← eg, ← eh]; rfl⟩
  · rintro _ ⟨g, hg, rfl⟩
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨w, rfl⟩ := hg
      induction w with
      | nil => exact ⟨1, one_mem _, map_one _⟩
      | cons p w ih =>
        obtain ⟨x, hx, ex⟩ := ih
        refine ⟨dividedPowerB (genericParameter ℚ ^ C.d p.1) (Uq.F _ _ _ p.1) p.2 * x,
          mul_mem (Algebra.subset_adjoin ⟨p.1, p.2, rfl⟩) hx, ?_⟩
        rw [map_mul, Uq.genericEquiv_dividedPower_F, ex]
        rfl
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add g h _ _ hg hh =>
      obtain ⟨x, hx, ex⟩ := hg
      obtain ⟨y, hy, ey⟩ := hh
      exact ⟨x + y, add_mem hx hy, by rw [map_add, ex, ey]; rfl⟩
    | smul c g _ hg =>
      obtain ⟨x, hx, ex⟩ := hg
      refine ⟨genericLaurentEquiv c • x, Subalgebra.smul_mem _ hx _, ?_⟩
      rw [genericEquiv_smul, ex]
      rfl

end Published2.Links.QuantumGroup
