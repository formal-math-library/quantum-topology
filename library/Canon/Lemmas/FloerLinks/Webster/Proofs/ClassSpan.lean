/-
The classes of the triples span the Grothendieck group over the series.
-/
import Canon.Bridge.Proofs.Stendhal.K0
import Canon.Lemmas.FloerLinks.Webster.ClassFunctional
import Canon.Lemmas.FloerLinks.Webster.ClassScalars
import Canon.Lemmas.FloerLinks.Webster.EulerShift
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Classes

/-!
# The classes of triples and divided powers

Webster's Lemma 4.37: the Grothendieck group of a block is spanned by the triples with divided
powers. So a class is, up to a factor that is a product of quantum factorials, a combination of
the classes of the triples. These factors are invertible as Laurent series.

## Main results

* `FloerLinks.Webster.exists_isUnit_smul_mem_span_projClass`
-/

noncomputable section

universe u v

open scoped DirectSum LaurentPolynomial

namespace FloerLinks.Webster

open FoamCat.Webster KLR

/-- A quantum integer is invertible as a series in the inverse variable. -/
theorem isUnit_ofPolynomial_qInt {d : ℕ} (hd : 0 < d) (n : ℕ) :
    IsUnit (QSeries.ofPolynomial
      (Canon.qInt (Canon.KLR.qUnit (d : ℤ)) ((n + 1 : ℕ) : ℤ))) := by
  have hT : ∀ a : ℤ, QSeries.ofPolynomial (LaurentPolynomial.T a) = HahnSeries.single (-a) 1 :=
    fun a => algebraMap_T_eq_single a
  rw [Canon.KLR.qInt_qUnit, map_sum]
  simp only [hT]
  let p : PowerSeries ℤ := ∑ r ∈ Finset.range (n + 1), PowerSeries.X ^ (2 * d * r)
  have hp : IsUnit p := by
    refine PowerSeries.isUnit_iff_constantCoeff.2 ?_
    rw [map_sum, Finset.sum_eq_single 0 (fun r _ hr => ?_) (by simp)]
    · simp
    · rw [map_pow, PowerSeries.constantCoeff_X, zero_pow]
      positivity
  have hu : IsUnit (HahnSeries.single (-(d * n : ℤ)) (1 : ℤ) : LaurentSeries ℤ) :=
    isUnit_iff_exists_inv.2 ⟨HahnSeries.single (d * n : ℤ) 1, by
      rw [HahnSeries.single_mul_single, neg_add_cancel, one_mul, HahnSeries.single_zero_one]⟩
  convert hu.mul (hp.map (HahnSeries.ofPowerSeries ℤ ℤ)) using 1
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_pow, HahnSeries.ofPowerSeries_X, HahnSeries.single_pow, one_pow,
    HahnSeries.single_mul_single, one_mul, nsmul_one]
  congr 1
  push_cast
  ring_nf

/-- A quantum factorial is invertible as a series in the inverse variable. -/
theorem isUnit_ofPolynomial_qFactorial {d : ℕ} (hd : 0 < d) (n : ℕ) :
    IsUnit (QSeries.ofPolynomial (Canon.qFactorial (Canon.KLR.qUnit (d : ℤ)) n)) := by
  rw [Canon.qFactorial, map_prod]
  exact Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one
    fun r _ => isUnit_ofPolynomial_qInt hd r

section Other

open Canon

open scoped Classical

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k]
  (P : Canon.KLRParameters D k) {ℓ : ℕ}

/-- The classes with an invertible multiple in the span of those of triples. -/
def unitSpan (lam : Fin ℓ → I → ℕ) :
    Submodule ℤ[T;T⁻¹] (Canon.TensorProductAlgebra.K0 P lam) where
  carrier := {x | ∃ c : ℤ[T;T⁻¹], IsUnit (QSeries.ofPolynomial c) ∧
    c • x ∈ Canon.TensorProductAlgebra.plainSpan P lam}
  zero_mem' := ⟨1, by rw [map_one]; exact isUnit_one, by rw [smul_zero]; exact zero_mem _⟩
  add_mem' := by
    rintro x y ⟨c, hc, hx⟩ ⟨d, hd, hy⟩
    refine ⟨c * d, by rw [map_mul]; exact hc.mul hd, ?_⟩
    rw [smul_add]
    exact add_mem (by rw [mul_comm, mul_smul]; exact Submodule.smul_mem _ _ hx)
      (by rw [mul_smul]; exact Submodule.smul_mem _ _ hy)
  smul_mem' := by
    rintro a x ⟨c, hc, hx⟩
    exact ⟨c, hc, by rw [smul_comm]; exact Submodule.smul_mem _ _ hx⟩

/-- Appending a divided power keeps a class in the span up to invertible factors. -/
theorem appendDivided_mem_unitSpan {lam : Fin ℓ → I → ℕ} {ν : I →₀ ℕ}
    (Q : Canon.GradedProjective (Canon.TensorProductAlgebra.degreePiece P lam ν))
    (hQ : Canon.TensorProductAlgebra.K0.of P lam Q ∈ unitSpan P lam) (i : I) (n : ℕ) :
    Canon.TensorProductAlgebra.K0.of P lam
      (Canon.TensorProductAlgebra.appendDivided P lam Q i n) ∈ unitSpan P lam := by
  rw [Canon.TensorProductAlgebra.of_appendDivided]
  refine Submodule.smul_mem _ _ ?_
  obtain ⟨c, hc, hx⟩ := hQ
  refine ⟨c * Canon.qFactorial (Canon.KLR.qUnit (D.d i)) n, by
    rw [map_mul]
    exact hc.mul (isUnit_ofPolynomial_qFactorial (D.d_pos i) n), ?_⟩
  rw [mul_smul, Canon.TensorProductAlgebra.qFactorial_smul_appendClass]
  have h : Canon.TensorProductAlgebra.plainSpan P lam ≤
      (Canon.TensorProductAlgebra.plainSpan P lam).comap
        ((Canon.TensorProductAlgebra.appendClass P lam).flip (Canon.KLR.K0.of P
          (Canon.KLR.seqModule P ((List.replicate n i).map fun i => (i, 1))))) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨l, rfl⟩
    exact Submodule.subset_span ⟨l ++ (List.replicate n i).map some,
      (Canon.TensorProductAlgebra.appendClass_classOfList P lam l _).symm⟩
  have h' := h hx
  rwa [Submodule.mem_comap, map_smul] at h'

/-- Up to invertible factors the classes of triples span. -/
theorem mem_unitSpan : ∀ {ℓ : ℕ} (lam : Fin ℓ → I → ℕ) (x : Canon.TensorProductAlgebra.K0 P lam),
    x ∈ unitSpan P lam := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro lam x
    induction x using DirectSum.induction_on with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | of ν x =>
      let S := fun ν => (unitSpan P lam).comap (DirectSum.lof ℤ[T;T⁻¹] (I →₀ ℕ)
        (fun ν => Canon.GradedProjective.K0 (Canon.TensorProductAlgebra.degreePiece P lam ν)) ν)
      have htop := Canon.TensorProductAlgebra.eq_top_of_appendBlack P (ν := ν) lam S ?_
        fun ν Q i n hQ => appendDivided_mem_unitSpan P Q hQ i n
      · exact (eq_top_iff.1 htop) (Submodule.mem_top (x := x))
      · refine ⟨1, by rw [map_one]; exact isUnit_one, ?_⟩
        rw [one_smul]
        exact Submodule.subset_span
          ⟨[], (Canon.TensorProductAlgebra.of_free_eq_classOfList_nil P lam).symm⟩
  | succ ℓ ih =>
    intro lam x
    induction x using DirectSum.induction_on with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | of ν x =>
      let S := fun ν => (unitSpan P lam).comap (DirectSum.lof ℤ[T;T⁻¹] (I →₀ ℕ)
        (fun ν => Canon.GradedProjective.K0 (Canon.TensorProductAlgebra.degreePiece P lam ν)) ν)
      have htop := Canon.TensorProductAlgebra.eq_top_of_appendRed_appendBlack P (ν := ν) lam S ?_
        fun ν Q i n hQ => appendDivided_mem_unitSpan P Q hQ i n
      · exact (eq_top_iff.1 htop) (Submodule.mem_top (x := x))
      · intro ν Q
        show Canon.TensorProductAlgebra.K0.of P lam
          (Canon.TensorProductAlgebra.appendRedObj P lam Q) ∈ unitSpan P lam
        rw [Canon.TensorProductAlgebra.appendRedObj, ← Canon.TensorProductAlgebra.redClass_of]
        obtain ⟨c, hc, hc'⟩ := ih (Fin.init lam)
          (Canon.TensorProductAlgebra.K0.of P (Fin.init lam) Q)
        refine ⟨c, hc, ?_⟩
        have h : Canon.TensorProductAlgebra.plainSpan P (Fin.init lam) ≤
            (Canon.TensorProductAlgebra.plainSpan P lam).comap
              (Canon.TensorProductAlgebra.redClass P lam) := by
          refine Submodule.span_le.2 ?_
          rintro _ ⟨l, rfl⟩
          exact Submodule.subset_span
            ⟨l ++ [none], (Canon.TensorProductAlgebra.redClass_classOfList P lam l).symm⟩
        have h' := h hc'
        rwa [Submodule.mem_comap, map_smul] at h'

end Other

open QuantumGroup

variable {I : Type u} [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [hQ : Fact (IsParameterPolynomials C Q)]
  {l : ℕ} {ls : Fin l → I → ℕ}

/-- The isomorphism with the other presentation inverts the variable. -/
theorem k0OtherEquiv_smul (p : ℤ[T;T⁻¹])
    (x : ⨁ ν, KTheory.GradedK0 (plainGrading C Q ls ν)) :
    TensorProductAlgebra.k0OtherEquiv Q ls (p • x) =
      LaurentPolynomial.invert p • TensorProductAlgebra.k0OtherEquiv Q ls x := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_smul, map_add, hp, hq, map_add, add_smul]
  | C_mul_T n a =>
    rw [map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T]
    have hC : (LaurentPolynomial.C a : ℤ[T;T⁻¹]) = (a : ℤ[T;T⁻¹]) :=
      map_intCast LaurentPolynomial.C a
    rw [hC, mul_smul, mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul,
      TensorProductAlgebra.k0OtherEquiv_T_smul]

/-- **Spanning up to invertible factors.** -/
theorem exists_isUnit_smul_mem_span_projClass {ν : Multiset I}
    (x : KTheory.GradedK0 (plainGrading C Q ls ν)) :
    ∃ c : ℤ[T;T⁻¹], IsUnit (QSeries.ofPolynomial (LaurentPolynomial.invert c)) ∧
      c • x ∈ Submodule.span ℤ[T;T⁻¹] (Set.range fun t : StendhalTriple ls ν =>
        TensorProductAlgebra.K0.projClass C.pairing (fun i => (C.d i : ℤ)) Q ls t) := by
  classical
  set Φ := TensorProductAlgebra.k0OtherEquiv (C := C) Q ls
  set S := Submodule.span ℤ[T;T⁻¹] (Set.range fun t : StendhalTriple ls ν =>
    TensorProductAlgebra.K0.projClass C.pairing (fun i => (C.d i : ℤ)) Q ls t)
  obtain ⟨c, hc, hx⟩ := mem_unitSpan hQ.out.toOther ls (Φ (DirectSum.of (fun ν => KTheory.GradedK0 (plainGrading C Q ls ν)) ν x))
  refine ⟨LaurentPolynomial.invert c, by rwa [LaurentPolynomial.involutive_invert c], ?_⟩
  suffices key : ∀ z ∈ Canon.TensorProductAlgebra.plainSpan hQ.out.toOther ls, Φ.symm z ν ∈ S by
    have h := key _ hx
    rw [show c • Φ (DirectSum.of (fun ν => KTheory.GradedK0 (plainGrading C Q ls ν)) ν x) = Φ (LaurentPolynomial.invert c • DirectSum.of (fun ν => KTheory.GradedK0 (plainGrading C Q ls ν)) ν x) from by
      rw [k0OtherEquiv_smul, LaurentPolynomial.involutive_invert c], AddEquiv.symm_apply_apply,
      ← DirectSum.of_smul, DirectSum.of_eq_same] at h
    exact h
  intro z hz
  induction hz using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add, DirectSum.add_apply]; exact add_mem ha hb
  | smul p a _ ha =>
    have hp : Φ.symm (p • a) = LaurentPolynomial.invert p • Φ.symm a := Φ.injective (by
      rw [AddEquiv.apply_symm_apply, k0OtherEquiv_smul, LaurentPolynomial.involutive_invert p,
        AddEquiv.apply_symm_apply])
    rw [hp, DFinsupp.smul_apply]
    exact Submodule.smul_mem _ _ ha
  | mem a ha =>
    obtain ⟨L, rfl⟩ := ha
    by_cases hL : Canon.Stendhal.redCount L = l
    swap
    · rw [Canon.TensorProductAlgebra.classOfList_of_redCount_ne _ ls hL, map_zero]
      exact zero_mem _
    obtain ⟨μ, w, rfl⟩ := Canon.Stendhal.exists_triple_val.2 hL
    obtain ⟨s, rfl⟩ := (StendhalTriple.tripleEquiv (lam := ls)
      (rfl : Finsupp.toMultiset μ = _)).surjective w
    rw [Canon.TensorProductAlgebra.classOfList_val, StendhalTriple.tripleEquiv_apply,
      ← TensorProductAlgebra.k0OtherEquiv_projModule Q ls s, AddEquiv.symm_apply_apply]
    by_cases hμ : Finsupp.toMultiset μ = ν
    · subst hμ
      rw [DirectSum.of_eq_same]
      exact Submodule.subset_span ⟨s, rfl⟩
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hμ)]
      exact zero_mem _

end FloerLinks.Webster
