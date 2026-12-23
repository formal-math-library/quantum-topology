/-
The degree of the matrix of a bordism.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrix
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.RegularSlice
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Shift
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Dimension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Ends

/-!
# Degrees of matrices

The entries of the matrix of a bordism are numbers of solutions of dimension zero.  So they vanish
unless the degrees of the limits differ by the degree of the bordism.

## Main result

* `FurtherProofs.InstantonKnot.Bordism.IsMatrix.degree_eq`
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace Bordism

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}
  {o₀ : ∀ N : FloerSlice, N.datum.Signs}

/-- Entries which are not zero count solutions of index zero: if the indices on a suitable model
with the limits `x` and `y` have the parity `p`, then `p` is zero. -/
theorem IsMatrix.exists_model [Finite ι] [Finite κ] {X : Bordism N N'} {r r' c}
    (h : IsMatrix o₀ X r r' c) : ∃ (m : X.Model) (P : Perturbation m.bundle) (R : ℝ),
      (∀ e, (m.ends.toEnd e).IsSliceTermAfter P.toFun R) ∧ ∀ x y, c x y ≠ 0 → ∀ p : ZMod 2,
        (∀ (A : X.Space → FormSpace) (C : ℝ≥0) (R' : ℝ) (hA : m.bundle.IsConnection A)
          (hb : ∃ K, ∀ y, ‖A y‖ ≤ K) (hC : m.bundle.imaginaryForms.IsEmbedded C),
            (∀ e, (m.ends.toEnd e).IsConstantAfter A (limits x y e) R') →
              ((P.sliceDeriv hA hb hC 0).toLinearMap.index : ZMod 2) = p) → p = 0 := by
  obtain ⟨a, -, -, ⟨-, -, m, P, o, -, -, hP, -, rfl⟩, rfl⟩ := h
  obtain ⟨R', hR'⟩ := hP.isCylindrical.isAdapted
  refine ⟨m, P.fixedTerm, R', hR', fun x y hxy p hp => ?_⟩
  -- a solution of dimension zero
  obtain ⟨z, hz, hzr⟩ : ∃ z ∈ (P.problem fun _ _ => ()).solutions
      {z | z.2 ∈ m.ends.withLimits (limits x y) ∧ z.1 ∈ univ},
      (P.problem fun _ _ => ()).IsRegular z := by
    by_contra! hn
    refine hxy ?_
    have h1 : (P.problem fun _ _ => ()).number {z | z.2 ∈ m.ends.withLimits (limits x y) ∧
        z.1 ∈ univ} (o (limits x y)).sgn = 0 :=
      finsum_eq_zero_of_forall_eq_zero fun c => if_neg (hn _ c.out.2)
    change a * ((_ : ℤ) : ℂ) = 0
    rw [h1, Int.cast_zero, mul_zero]
  obtain ⟨A₀, R, hA₀, hA, hR⟩ := hz.2.1
  obtain ⟨C₀, hC₀⟩ := m.ends.isEndSystem.exists_isSobolevPiece_univ
  have hC := m.bundle.imaginaryForms.isEmbedded hC₀
  have hb := m.ends.exists_norm_le hA₀ hR
  -- its dimension is the index
  obtain ⟨L, hL, -, h2⟩ := m.ends.hasDimension_of_memLp hP.isCylindrical.isAdapted
    (fun e => (Sum.elim N N' e).isRegular) hA₀ hR hb hC hz.1.isField hA
    (hP.isCylindrical.posDef z.1) hP.isCondition (c := fun _ _ => ()) (l := z.1) (by
      rw [hz.1.equation_eq_zero]
      exact MemLp.zero)
  obtain ⟨L', hL', -, h3⟩ := hzr.hasDimension
  rw [hL.eq hL', h3, Module.finrank_zero_of_subsingleton, Nat.cast_zero, sub_zero, add_zero] at h2
  rw [← hp A₀ _ R hA₀ hb hC hR, ← h2, Int.cast_zero]

/-- The degrees of the limits of an entry. -/
theorem sum_degrees_eq [Fintype ι] [Fintype κ] {s : ZMod 2} {x : ∀ i, (N i).Generator}
    {y : ∀ k, (N' k).Generator} (h : ∑ e, endParity N N' e (limits x y e) + s = 0) :
    ∑ k, degrees y k = ∑ i, degrees x i + s := by
  rw [Fintype.sum_sum_type] at h
  have h1 : ∑ i, degrees x i + ∑ k, degrees y k + s = 0 :=
    (congrArg (· + s) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ =>
      congrArg (N i).parity ((N i).classEquiv.apply_symm_apply (x i))) (Finset.sum_congr rfl
        fun k _ => congrArg (N' k).parity ((N' k).classEquiv.apply_symm_apply (y k))))).symm.trans h
  linear_combination h1 - (∑ i, degrees x i + s) * CharTwo.two_eq_zero (R := ZMod 2)

/-- **The degree of the map of a bordism.** -/
theorem IsMatrix.degree_eq [Fintype ι] [Fintype κ] {X : Bordism N N'} {r r' c s}
    (h : IsMatrix o₀ X r r' c) (hs : X.HasShift s) {x y} (hxy : c x y ≠ 0) :
    ∑ k, degrees y k = ∑ i, degrees x i + s := by
  obtain ⟨m, P, R, hP, h⟩ := h.exists_model
  exact sum_degrees_eq <| h x y hxy _ fun A C R' hA hb hC hR => hs m P A C (max R R') hA hb hC
    (limits x y) (fun e A hA t y ht => hP e A hA t y ((le_max_left _ _).trans_lt ht)) fun e =>
      (hR e).imp fun B hB => ⟨hB.1, fun t y ht => hB.2 t y ((le_max_right _ _).trans_lt ht)⟩

end Bordism

end FurtherProofs.InstantonKnot
