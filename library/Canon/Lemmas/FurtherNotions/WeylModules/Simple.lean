import Canon.Lemmas.ClassicalLanglands.Holonomic.Bridge
import Canon.Lemmas.LanglandsStatement.WeylSymbol
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.SimpleRing.Basic

/-!
# The Weyl algebra is a simple domain

The Weyl algebra `D(n)` over a field has no zero divisors, and it is simple if the characteristic is
zero.

## Main results

* `FurtherNotions.isDomain_weylAlgebra`: the Weyl algebra is a domain.
* `FurtherNotions.isSimpleRing_weylAlgebra`: in characteristic zero it is simple.
-/

universe u w

open MvPolynomial WeylAction
open Monodromic.Weyl (normalOrder normalOrder_monomial normalOrder_symbol symbol_normalOrder)

namespace FurtherNotions

variable {k : Type u} [Field k] {n : ℕ}

/-- Normally ordered operators are the action of normally ordered elements. -/
theorem op_ofModule {M : Type w} [AddCommGroup M] [Module k M] [Module (WeylAlgebra k (Fin n)) M]
    [IsScalarTower k (WeylAlgebra k (Fin n)) M] (p : MvPolynomial (Fin n ⊕ Fin n) k) (m : M) :
    (ofModule (k := k) (n := n) M).op p m = normalOrder p • m := by
  have hx (f : MvPolynomial (Fin n) k) :
      (ofModule (k := k) (n := n) M).xPoly f = Algebra.lsmul k k M (Monodromic.Weyl.xPoly f) := by
    refine DFunLike.congr_fun (f := (ofModule (k := k) (n := n) M).xPoly)
      (g := (Algebra.lsmul k k M).comp Monodromic.Weyl.xPoly) (algHom_ext fun i => ?_) f
    rw [xPoly_X, AlgHom.comp_apply, Monodromic.Weyl.xPoly, commutingEval_X]
    rfl
  have hd (f : MvPolynomial (Fin n) k) :
      (ofModule (k := k) (n := n) M).dPoly f = Algebra.lsmul k k M (Monodromic.Weyl.dPoly f) := by
    refine DFunLike.congr_fun (f := (ofModule (k := k) (n := n) M).dPoly)
      (g := (Algebra.lsmul k k M).comp Monodromic.Weyl.dPoly) (algHom_ext fun i => ?_) f
    rw [dPoly_X, AlgHom.comp_apply, Monodromic.Weyl.dPoly, commutingEval_X]
    rfl
  have h : (ofModule (k := k) (n := n) M).op =
      (Algebra.lsmul k k M).toLinearMap.comp (normalOrder (k := k) (ι := Fin n)) := by
    refine Monodromic.Weyl.linearMap_ext fun s => ?_
    rw [LinearMap.comp_apply, normalOrder_monomial, AlgHom.toLinearMap_apply, map_mul, ← hx, ← hd,
      ← op_monomial, rename_monomial_mul_rename_monomial]
  exact LinearMap.congr_fun (LinearMap.congr_fun h p) m

/-- A normally ordered element is the value of its operator at `1`. -/
theorem normalOrder_eq_op (p : MvPolynomial (Fin n ⊕ Fin n) k) :
    normalOrder p = (ofModule (k := k) (n := n) (WeylAlgebra k (Fin n))).op p 1 :=
  ((op_ofModule p 1).trans (mul_one _)).symm

/-- The product of normally ordered elements is that of the polynomials up to lower terms. -/
theorem exists_normalOrder_mul {d e : ℕ} {f g : MvPolynomial (Fin n ⊕ Fin n) k}
    (hf : f ∈ degreeLT k n (d + 1)) (hg : g ∈ degreeLT k n (e + 1)) :
    ∃ r ∈ degreeLT k n (d + e), normalOrder f * normalOrder g = normalOrder (f * g + r) := by
  obtain ⟨r, hr, h⟩ := (ofModule (k := k) (n := n) (WeylAlgebra k (Fin n))).exists_op_mul_op hf hg
  refine ⟨r, hr, ?_⟩
  have h1 := LinearMap.congr_fun h 1
  rwa [Module.End.mul_apply, op_ofModule, op_ofModule, op_ofModule, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one] at h1

/-- **The Weyl algebra over a field is a domain.** -/
theorem isDomain_weylAlgebra : IsDomain (WeylAlgebra k (Fin n)) := by
  have hinj : Function.Injective (normalOrder (k := k) (ι := Fin n)) :=
    Function.LeftInverse.injective symbol_normalOrder
  have : Nontrivial (WeylAlgebra k (Fin n)) := hinj.nontrivial
  have hdeg (f : MvPolynomial (Fin n ⊕ Fin n) k) : f ∈ degreeLT k n (f.totalDegree + 1) :=
    mem_degreeLT.2 fun s hs => Nat.lt_succ_of_le (le_totalDegree hs)
  have : NoZeroDivisors (WeylAlgebra k (Fin n)) := by
    refine ⟨fun {a b} hab => ?_⟩
    by_contra! h
    obtain ⟨f, rfl⟩ : ∃ f, normalOrder f = a := ⟨_, normalOrder_symbol a⟩
    obtain ⟨g, rfl⟩ : ∃ g, normalOrder g = b := ⟨_, normalOrder_symbol b⟩
    have hf : f ≠ 0 := fun hf => h.1 (by rw [hf, map_zero])
    have hg : g ≠ 0 := fun hg => h.2 (by rw [hg, map_zero])
    obtain ⟨r, hr, hfg⟩ := exists_normalOrder_mul (hdeg f) (hdeg g)
    rw [hab, ← map_zero (normalOrder (k := k) (ι := Fin n))] at hfg
    obtain ⟨s, hs, hs'⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 (mul_ne_zero hf hg))
      fun s => s.sum fun _ e => e
    have hlt := mem_degreeLT.1 (eq_neg_of_add_eq_zero_left (hinj hfg).symm ▸ neg_mem hr) s hs
    exact hlt.ne (hs'.symm.trans (totalDegree_mul_of_isDomain hf hg))
  exact NoZeroDivisors.to_isDomain _

/-- A two-sided ideal contains the derivatives of the symbols of its elements. -/
theorem normalOrder_pderiv_mem {I : TwoSidedIdeal (WeylAlgebra k (Fin n))}
    {f : MvPolynomial (Fin n ⊕ Fin n) k} (hf : normalOrder f ∈ I) (i : Fin n ⊕ Fin n) :
    normalOrder (pderiv i f) ∈ I := by
  rcases i with i | i
  · rw [normalOrder_eq_op, ← D_commutator_op, LinearMap.sub_apply, Module.End.mul_apply,
      Module.End.mul_apply, op_ofModule, op_ofModule]
    exact I.sub_mem (I.mul_mem_left _ _ (I.mul_mem_right _ _ hf)) (I.mul_mem_right _ _ hf)
  · rw [normalOrder_eq_op, ← op_commutator_X, LinearMap.sub_apply, Module.End.mul_apply,
      Module.End.mul_apply, op_ofModule, op_ofModule]
    exact I.sub_mem (I.mul_mem_right _ _ hf) (I.mul_mem_left _ _ (I.mul_mem_right _ _ hf))

/-- **The Weyl algebra over a field of characteristic zero is simple.** -/
theorem isSimpleRing_weylAlgebra [CharZero k] : IsSimpleRing (WeylAlgebra k (Fin n)) := by
  have := isDomain_weylAlgebra (k := k) (n := n)
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => or_iff_not_imp_left.2 fun hI => ?_
  obtain ⟨a, ha, ha0⟩ : ∃ a ∈ I, a ≠ 0 := by
    by_contra! h
    exact hI (eq_bot_iff.2 fun a ha => (TwoSidedIdeal.mem_bot _).2 (h a ha))
  obtain ⟨f, rfl⟩ : ∃ f, normalOrder f = a := ⟨_, normalOrder_symbol a⟩
  have hf : f ≠ 0 := fun hf => ha0 (by rw [hf, map_zero])
  have hd : f ∈ degreeLT k n (f.totalDegree + 1) :=
    mem_degreeLT.2 fun s hs => Nat.lt_succ_of_le (le_totalDegree hs)
  clear ha0
  generalize f.totalDegree + 1 = d at hd
  induction d generalizing f with
  | zero =>
    obtain ⟨s, hs⟩ := support_nonempty.2 hf
    exact absurd (mem_degreeLT.1 hd s hs) (Nat.not_lt_zero _)
  | succ d ih =>
    by_cases h : ∀ i, pderiv i f = 0
    · have hC := eq_C_of_pderiv_eq_zero h
      have hc : coeff 0 f ≠ 0 := fun h0 => hf (by rw [hC, h0, map_zero])
      have h1 : normalOrder f = algebraMap k (WeylAlgebra k (Fin n)) (coeff 0 f) := by
        rw [Algebra.algebraMap_eq_smul_one, normalOrder_eq_op, hC, op_C, coeff_zero_C]
        rfl
      have h2 := I.mul_mem_left (algebraMap k _ (coeff 0 f)⁻¹) _ ha
      rwa [h1, ← map_mul, inv_mul_cancel₀ hc, map_one, I.one_mem_iff] at h2
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact ih _ (normalOrder_pderiv_mem ha i) hi (pderiv_mem_degreeLT i hd)

end FurtherNotions
