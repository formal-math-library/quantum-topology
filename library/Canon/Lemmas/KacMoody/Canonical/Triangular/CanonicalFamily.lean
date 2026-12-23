/-
Almost orthonormal positive families of the integral form are the canonical basis.
-/
import Canon.Lemmas.QuantumGroup.IdempotentedTensorCanonical
import Canon.Lemmas.QuantumGroup.Positivity.Basis.Filtered
import Canon.Lemmas.QuantumGroup.IdempotentedCanonicalFamily
import Canon.Lemmas.QuantumGroup.IdempotentedFormExists
import Canon.Lemmas.KacMoody.Canonical.Gamma.PositiveSigns

/-!
# The triangularity of a positive almost orthonormal family of `AU̇`

Let `v` be a family in `1_mu (AU̇) 1_lam` that spans it over `ℤ[q, q⁻¹]`, is fixed by the bar
involution and is almost orthonormal for Lusztig's form, and suppose that the sorted products of
divided powers are positive combinations of `v` and the products of divided powers of `f` are
positive combinations of the canonical basis.  Then in finite type `v` is the canonical basis:
in `f ⊗ f` each member is `± b ⊗ b''` modulo tensors with shorter second factor, and the sign is
`+` by positivity.

## Main results

* `QuantumGroup.AUdot.canonicalBasis_eq_range_of_positive`: the family is the canonical basis.
-/

open scoped TensorProduct RatFunc
open Crystal (regularAtZero evalZero)

namespace QuantumGroup

/-- A product of two functions with nonnegative expansions has a nonnegative expansion. -/
theorem coeff_mul_nonneg {a b : RatFunc ℚ}
    (ha : ∀ t, 0 ≤ (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) a).coeff t)
    (hb : ∀ t, 0 ≤ (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) b).coeff t) (t : ℤ) :
    0 ≤ (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (a * b)).coeff t := by
  rw [map_mul, HahnSeries.coeff_mul]
  exact Finset.sum_nonneg fun ij _ => mul_nonneg (ha _) (hb _)

/-- A power of `q` has a nonnegative expansion. -/
theorem coeff_X_zpow_nonneg (n t : ℤ) :
    0 ≤ (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) ((RatFunc.X : RatFunc ℚ) ^ n)).coeff t := by
  rw [map_zpow₀, show algebraMap (RatFunc ℚ) (LaurentSeries ℚ) RatFunc.X = HahnSeries.single 1 1
    from RatFunc.coe_X, ← RatFunc.single_zpow, HahnSeries.coeff_single]
  split_ifs <;> norm_num

namespace LusztigAlgebraB

variable {I : Type*} {C : CartanDatum I}

/-- A coordinate that is `0` or `1` on the members is nonnegative on their positive span. -/
theorem coeff_nonneg_of_mem_positiveSpan {S : Set (LusztigAlgebraB C)}
    (φ : LusztigAlgebraB C →ₗ[RatFunc ℚ] RatFunc ℚ) (hφ : ∀ z ∈ S, φ z = 0 ∨ φ z = 1)
    {x : LusztigAlgebraB C} (hx : x ∈ positiveSpan S) (t : ℤ) :
    0 ≤ (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (φ x)).coeff t := by
  induction hx using AddSubmonoid.closure_induction with
  | mem v hv =>
    obtain ⟨n, z, hz, rfl⟩ := hv
    rw [map_smul, smul_eq_mul]
    rcases hφ z hz with h | h
    · rw [h, mul_zero, map_zero, HahnSeries.coeff_zero]
    · rw [h, mul_one]
      exact coeff_X_zpow_nonneg n t
  | zero => rw [map_zero, map_zero, HahnSeries.coeff_zero]
  | add a b _ _ ha hb =>
    rw [map_add, map_add, HahnSeries.coeff_add]
    exact add_nonneg ha hb

end LusztigAlgebraB

namespace Udot

namespace TensorRep

open UdotOver

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- The map `u ↦ u (1 ⊗ 1)` on a weight space of `U̇`. -/
noncomputable def homToTensor (hα : ∀ i j, h i (α j) = C.cartan i j) (lam mu : X) :
    Udot.Hom C α h lam mu →ₗ[RatFunc ℚ] LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C :=
  (toTensor C α h hα lam).comp
    (homSubmodule C α h (RatFunc ℚ) indeterminate lam mu).subtype

/-- Lusztig's form is the form of `f ⊗ f` on the images. -/
theorem form_eq_tensorForm_homToTensor (hα : ∀ i j, h i (α j) = C.cartan i j) (lam mu : X)
    (x y : Udot.Hom C α h lam mu) :
    form C α h lam mu x y =
      tensorForm C (homToTensor C α h hα lam mu x) (homToTensor C α h hα lam mu y) := by
  rw [form_eq_lusztigForm hα]
  rfl

/-- The sorted signed sequence of two sequences of divided powers. -/
def sortedDiv (w w' : List (I × ℕ)) : List (ℤˣ × I × ℕ) :=
  w.map (fun p => ((1 : ℤˣ), p.1, p.2)) ++ w'.map (fun p => ((-1 : ℤˣ), p.1, p.2))

/-- The weight of a sorted sequence of divided powers. -/
theorem wtDiv_sortedDiv_add (w w' : List (I × ℕ)) :
    wtDiv α (sortedDiv w w') + Finsupp.linearCombination ℕ α (LusztigFree.divWeight w') =
      Finsupp.linearCombination ℕ α (LusztigFree.divWeight w) := by
  induction w with
  | nil =>
    induction w' with
    | nil => simp [sortedDiv, wtDiv, LusztigFree.divWeight]
    | cons p w' ih =>
      simp only [sortedDiv, wtDiv, LusztigFree.divWeight, List.map_nil, List.nil_append,
        List.map_cons, List.sum_cons, map_add, Finsupp.linearCombination_single] at ih ⊢
      rw [← ih]
      simp
      abel
  | cons p w ih =>
    simp only [sortedDiv, wtDiv, LusztigFree.divWeight, List.map_cons, List.cons_append,
      List.sum_cons, map_add, Finsupp.linearCombination_single] at ih ⊢
    rw [← ih]
    simp
    abel

/-- The sorted products of divided powers as plus-minus elements. -/
theorem mkFrom_divWordFree_sortedDiv (ζ : X) (w w' : List (I × ℕ)) :
    mkFrom C α h (RatFunc ℚ) indeterminate ζ
        (divWordFree C (RatFunc ℚ) indeterminate (sortedDiv w w')) =
      plusMinus C α h ζ (LusztigFree.divMonomial C w) (LusztigFree.divMonomial C w') := by
  rw [plusMinus, LusztigFree.map_divMonomial, LusztigFree.map_divMonomial]
  simp only [side, FreeAlgebra.lift_ι_apply, divWordFree, sortedDiv, List.map_append,
    List.prod_append, List.map_map]
  rfl

end TensorRep

end Udot

namespace AUdot

open Udot.TensorRep

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X}
  {h : I → X →+ ℤ} (hα : ∀ i j, h i (α j) = C.cartan i j) {lam mu : X} {ι : Type*}
  {v : ι → Hom C α h lam mu}

/-- The image in `f ⊗ f` of a combination of the family. -/
theorem homToTensor_linearCombination (c : ι →₀ LaurentPolynomial ℤ) :
    homToTensor C α h hα lam mu (Finsupp.linearCombination (LaurentPolynomial ℤ) v c).1 =
      Finsupp.linearCombination (RatFunc ℚ) (fun a => homToTensor C α h hα lam mu (v a).1)
        (c.mapRange (UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate) (map_zero _)) := by
  induction c using Finsupp.induction_linear with
  | zero =>
    simp only [map_zero, Finsupp.mapRange_zero]
    exact map_zero _
  | add c d hc hd =>
    rw [Finsupp.mapRange_add (map_add _), map_add, map_add, ← hc, ← hd]
    exact map_add (homToTensor C α h hα lam mu) _ _
  | single a r =>
    rw [Finsupp.mapRange_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single]
    exact map_smul (homToTensor C α h hα lam mu) _ _

/-- The image in `f ⊗ f` of the conjugate of a combination of a bar invariant family. -/
theorem homToTensor_bar_linearCombination
    (hbar : ∀ a, Udot.bar C α h lam mu (v a).1 = (v a).1) (c : ι →₀ LaurentPolynomial ℤ) :
    homToTensor C α h hα lam mu
        (Udot.bar C α h lam mu (Finsupp.linearCombination (LaurentPolynomial ℤ) v c).1) =
      Finsupp.linearCombination (RatFunc ℚ) (fun a => homToTensor C α h hα lam mu (v a).1)
        ((c.mapRange (UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate) (map_zero _)).mapRange
          ratFuncBar (map_zero ratFuncBar)) := by
  induction c using Finsupp.induction_linear with
  | zero =>
    simp only [map_zero, Finsupp.mapRange_zero]
    exact (congrArg _ (map_zero (Udot.bar C α h lam mu))).trans (map_zero _)
  | add c d hc hd =>
    rw [Finsupp.mapRange_add (map_add _), Finsupp.mapRange_add (map_add _), map_add, map_add,
      ← hc, ← hd]
    exact (congrArg _ (map_add (Udot.bar C α h lam mu) _ _)).trans
      (map_add (homToTensor C α h hα lam mu) _ _)
  | single a r =>
    rw [Finsupp.mapRange_single, Finsupp.mapRange_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, bar_val_smul, hbar a, ratFuncBar_laurentEval]
    exact map_smul (homToTensor C α h hα lam mu) _ _

/-- The values of Laurent polynomials lie in `ℤ[q, q⁻¹]`. -/
theorem laurentEval_eq_laurentEquiv (r : LaurentPolynomial ℤ) :
    UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate r =
      (KLRAlgebra.laurentEquiv r : RatFunc ℚ) := by
  induction r using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Subalgebra.coe_add, hp, hq]
  | C_mul_T n a =>
    rw [map_mul, map_mul, Subalgebra.coe_mul, KLRAlgebra.coe_laurentEquiv_T,
      UdotOver.laurentEval_T, UdotOver.laurentEval_C, KLRAlgebra.coe_laurentEquiv,
      laurentAEval_C]
    congr 1
    · exact (eq_intCast (algebraMap ℤ (RatFunc ℚ)) a).symm
    · rw [Units.val_zpow_eq_zpow_val]
      rfl

/-- The weight space of `U̇` is spanned over `ℚ(q)` by any family spanning that of `AU̇`. -/
theorem mem_span_range_val (hspan : Submodule.span (LaurentPolynomial ℤ) (Set.range v) = ⊤)
    (x : Udot.Hom C α h lam mu) :
    x ∈ Submodule.span (RatFunc ℚ) (Set.range fun a => (v a).1) := by
  have key : ∀ z : Hom C α h lam mu,
      z.1 ∈ Submodule.span (RatFunc ℚ) (Set.range fun a => (v a).1) := by
    intro z
    have hz : z ∈ Submodule.span (LaurentPolynomial ℤ) (Set.range v) := hspan ▸ Submodule.mem_top
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, rfl⟩ := hz
      exact Submodule.subset_span ⟨a, rfl⟩
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul r a _ ha => exact Submodule.smul_mem _ _ ha
  obtain ⟨x, hx⟩ := x
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    have hw : lam + Udot.wtDiv α (u.map fun s => (s.1, s.2, 1)) = mu := by
      rw [← hu]
      congr 1
      simp [Udot.wtDiv, UdotOver.wt, Function.comp_def]
    have e : UdotOver.divWordFree C (RatFunc ℚ) Udot.indeterminate
        (u.map fun s => (s.1, s.2, 1)) = UdotOver.word (RatFunc ℚ) u := by
      simp [UdotOver.divWordFree, UdotOver.word, Function.comp_def, dividedPower_one]
    have h1 : (⟨UdotOver.mkFrom C α h (RatFunc ℚ) Udot.indeterminate lam
          (UdotOver.word (RatFunc ℚ) u), Submodule.subset_span ⟨u, hu, rfl⟩⟩ :
          Udot.Hom C α h lam mu) =
        (divWord C α h (u.map fun s => (s.1, s.2, 1)) lam mu hw).1 :=
      Subtype.ext (congrArg (UdotOver.mkFrom C α h (RatFunc ℚ) Udot.indeterminate lam) e.symm)
    exact h1 ▸ key _
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul r a _ ha => exact Submodule.smul_mem _ r ha

variable (hspan : Submodule.span (LaurentPolynomial ℤ) (Set.range v) = ⊤)

include hspan in
/-- A tensor of bar invariant homogeneous elements of `A_f` is congruent to a combination of the
family and to the conjugate combination. -/
theorem exists_lift {ν ν' : I →₀ ℕ}
    (hw : lam + Finsupp.linearCombination ℕ α ν = mu + Finsupp.linearCombination ℕ α ν')
    {b b' : LusztigAlgebraB C}
    (hb : b ∈ Submodule.span (laurentSubalgebra ℤ ℚ)
      {y | ∃ w : List (I × ℕ), LusztigFree.divWeight w = ν ∧
        y = LusztigAlgebraB.mk C (LusztigFree.divMonomial C w)})
    (hb' : b' ∈ Submodule.span (laurentSubalgebra ℤ ℚ)
      {y | ∃ w : List (I × ℕ), LusztigFree.divWeight w = ν' ∧
        y = LusztigAlgebraB.mk C (LusztigFree.divMonomial C w)}) :
    ∃ c : ι →₀ LaurentPolynomial ℤ,
      homToTensor C α h hα lam mu (Finsupp.linearCombination (LaurentPolynomial ℤ) v c).1 -
          b ⊗ₜ[RatFunc ℚ] b' ∈ layerSpan C α lam mu ν'.degree ∧
      homToTensor C α h hα lam mu
          (Udot.bar C α h lam mu (Finsupp.linearCombination (LaurentPolynomial ℤ) v c).1) -
          LusztigAlgebraB.bar C b ⊗ₜ[RatFunc ℚ] LusztigAlgebraB.bar C b' ∈
        layerSpan C α lam mu ν'.degree := by
  let T := homToTensor C α h hα lam mu
  let L := Finsupp.linearCombination (LaurentPolynomial ℤ) v
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨w, hwν, rfl⟩ := hb
    induction hb' using Submodule.span_induction with
    | mem b' hb' =>
      obtain ⟨w', hwν', rfl⟩ := hb'
      have hwt : lam + Udot.wtDiv α (sortedDiv w w') = mu := by
        refine add_right_cancel
          (b := Finsupp.linearCombination ℕ α (LusztigFree.divWeight w')) ?_
        rw [add_assoc, wtDiv_sortedDiv_add, hwν, hwν', hw]
      obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1
        (hspan ▸ Submodule.mem_top :
          divWord C α h (sortedDiv w w') lam mu hwt ∈
            Submodule.span (LaurentPolynomial ℤ) (Set.range v))
      have hLc : L c = divWord C α h (sortedDiv w w') lam mu hwt := by
        rw [← hc]
        rfl
      refine ⟨c, ?_⟩
      rw [hLc, bar_val_divWord, LusztigAlgebraB.bar_mk_divMonomial,
        LusztigAlgebraB.bar_mk_divMonomial, and_self]
      have h1 := (toTensor_sub_tmul_mem_layerSpan C α h hα lam
        (hwν ▸ LusztigFree.divMonomial_mem_span C w)
        (hwν' ▸ LusztigFree.divMonomial_mem_span C w') hw).2
      rw [← mkFrom_divWordFree_sortedDiv] at h1
      exact h1
    | zero =>
      refine ⟨0, ?_⟩
      rw [map_zero, map_zero, TensorProduct.tmul_zero, TensorProduct.tmul_zero]
      rw [show Udot.bar C α h lam mu (0 : Hom C α h lam mu).1 = 0 from map_zero _]
      simp only [sub_zero]
      exact ⟨(map_zero T).symm ▸ zero_mem _, (map_zero T).symm ▸ zero_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, hc, hc'⟩ := hx
      obtain ⟨d, hd, hd'⟩ := hy
      refine ⟨c + d, ?_, ?_⟩
      · rw [map_add, TensorProduct.tmul_add]
        rw [show T (L c + L d).1 = T (L c).1 + T (L d).1 from map_add T _ _, add_sub_add_comm]
        exact add_mem hc hd
      · rw [map_add, map_add, TensorProduct.tmul_add,
          show Udot.bar C α h lam mu (L c + L d).1 =
            Udot.bar C α h lam mu (L c).1 + Udot.bar C α h lam mu (L d).1 from map_add _ _ _,
          map_add, add_sub_add_comm]
        exact add_mem hc' hd'
    | smul r x _ hx =>
      obtain ⟨c, hc, hc'⟩ := hx
      have hr : UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate
          (KLRAlgebra.laurentEquiv.symm r) = (r : RatFunc ℚ) := by
        rw [laurentEval_eq_laurentEquiv, RingEquiv.apply_symm_apply]
      refine ⟨KLRAlgebra.laurentEquiv.symm r • c, ?_, ?_⟩
      · rw [map_smul]
        rw [show T (KLRAlgebra.laurentEquiv.symm r • L c).1 = (r : RatFunc ℚ) • T (L c).1 by
          rw [← hr]; exact map_smul T _ _]
        rw [show r • x = (r : RatFunc ℚ) • x from rfl, TensorProduct.tmul_smul, ← smul_sub]
        exact Submodule.smul_mem _ _ hc
      · rw [map_smul, bar_val_smul,
          show r • x = (r : RatFunc ℚ) • x from rfl, LusztigAlgebraB.bar_smul,
          TensorProduct.tmul_smul]
        rw [show T (LaurentPolynomial.invert (KLRAlgebra.laurentEquiv.symm r) •
            Udot.bar C α h lam mu (L c).1) =
            ratFuncBar (r : RatFunc ℚ) • T (Udot.bar C α h lam mu (L c).1) by
          rw [← hr, ratFuncBar_laurentEval]; exact map_smul T _ _, ← smul_sub]
        exact Submodule.smul_mem _ _ hc'
  | zero =>
    refine ⟨0, ?_⟩
    rw [map_zero, map_zero, TensorProduct.zero_tmul, TensorProduct.zero_tmul]
    rw [show Udot.bar C α h lam mu (0 : Hom C α h lam mu).1 = 0 from map_zero _]
    simp only [sub_zero]
    exact ⟨(map_zero T).symm ▸ zero_mem _, (map_zero T).symm ▸ zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, hc'⟩ := hx
    obtain ⟨d, hd, hd'⟩ := hy
    refine ⟨c + d, ?_, ?_⟩
    · rw [map_add, TensorProduct.add_tmul]
      rw [show T (L c + L d).1 = T (L c).1 + T (L d).1 from map_add T _ _, add_sub_add_comm]
      exact add_mem hc hd
    · rw [map_add, map_add, TensorProduct.add_tmul,
        show Udot.bar C α h lam mu (L c + L d).1 =
          Udot.bar C α h lam mu (L c).1 + Udot.bar C α h lam mu (L d).1 from map_add _ _ _,
        map_add, add_sub_add_comm]
      exact add_mem hc' hd'
  | smul r x _ hx =>
    obtain ⟨c, hc, hc'⟩ := hx
    have hr : UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate
        (KLRAlgebra.laurentEquiv.symm r) = (r : RatFunc ℚ) := by
      rw [laurentEval_eq_laurentEquiv, RingEquiv.apply_symm_apply]
    refine ⟨KLRAlgebra.laurentEquiv.symm r • c, ?_, ?_⟩
    · rw [map_smul]
      rw [show T (KLRAlgebra.laurentEquiv.symm r • L c).1 = (r : RatFunc ℚ) • T (L c).1 by
        rw [← hr]; exact map_smul T _ _]
      rw [show r • x = (r : RatFunc ℚ) • x from rfl, ← TensorProduct.smul_tmul', ← smul_sub]
      exact Submodule.smul_mem _ _ hc
    · rw [map_smul, bar_val_smul,
        show r • x = (r : RatFunc ℚ) • x from rfl, LusztigAlgebraB.bar_smul,
        ← TensorProduct.smul_tmul']
      rw [show T (LaurentPolynomial.invert (KLRAlgebra.laurentEquiv.symm r) •
          Udot.bar C α h lam mu (L c).1) =
          ratFuncBar (r : RatFunc ℚ) • T (Udot.bar C α h lam mu (L c).1) by
        rw [← hr, ratFuncBar_laurentEval]; exact map_smul T _ _, ← smul_sub]
      exact Submodule.smul_mem _ _ hc'

variable [Fintype I] (hfin : C.IsFiniteType)
  (hbar : ∀ a, Udot.bar C α h lam mu (v a).1 = (v a).1)

include hα hfin hbar hspan

/-- **A positive almost orthonormal bar invariant spanning family of `AU̇` is the canonical
basis**, in finite type. -/
theorem canonicalBasis_eq_range_of_positive
    (hnorm : ∀ a, ∃ p : PowerSeries ℤ,
      algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (Udot.form C α h lam mu (v a).1 (v a).1) =
        1 + HahnSeries.ofPowerSeries ℤ ℚ
          (PowerSeries.X * PowerSeries.map (Int.castRingHom ℚ) p))
    (hoff : ∀ a b, a ≠ b → ∃ g : PowerSeries ℚ,
      algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (Udot.form C α h lam mu (v a).1 (v b).1) =
        HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.X * g))
    (hpos : ∀ (w w' : List (I × ℕ)) (hw : lam + Udot.wtDiv α (sortedDiv w w') = mu),
      divWord C α h (sortedDiv w w') lam mu hw ∈
        AddSubmonoid.closure {z | ∃ (n : ℤ) (a : ι), z =
          (LaurentPolynomial.T n : LaurentPolynomial ℤ) • v a})
    (hmon : ∀ w : List (I × ℕ), LusztigAlgebraB.mk C (LusztigFree.divMonomial C w) ∈
      LusztigAlgebraB.positiveSpan (LusztigAlgebraB.canonicalBasis C)) :
    canonicalBasis C α h lam mu = Set.range v := by
  classical
  let T := homToTensor C α h hα lam mu
  let t : ι → LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C := fun a => T (v a).1
  choose p hp using hnorm
  choose g hg using hoff
  let G : ι → ι → PowerSeries ℚ := fun a b => if e : a = b then
    1 + PowerSeries.X * PowerSeries.map (Int.castRingHom ℚ) (p a) else PowerSeries.X * g a b e
  have hGF : ∀ a b, algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
      (Udot.form C α h lam mu (v a).1 (v b).1) = HahnSeries.ofPowerSeries ℤ ℚ (G a b) := by
    intro a b
    by_cases e : a = b
    · subst e
      simp only [G, dif_pos]
      rw [map_add, map_one]
      exact hp a
    · simp only [G, dif_neg e]
      exact hg a b e
  have hG : ∀ a b, algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (tensorForm C (t a) (t b)) =
      HahnSeries.ofPowerSeries ℤ ℚ (G a b) := fun a b =>
    (congrArg _ (form_eq_tensorForm_homToTensor C α h hα lam mu _ _)).symm.trans (hGF a b)
  have hGoff : ∀ a b, a ≠ b → PowerSeries.constantCoeff (G a b) = 0 := fun a b e => by
    simp only [G, dif_neg e, map_mul, PowerSeries.constantCoeff_X, zero_mul]
  have hGdiag : ∀ a, PowerSeries.constantCoeff (G a a) = 1 := fun a => by
    simp only [G, dif_pos, map_add, map_one, map_mul, PowerSeries.constantCoeff_X, zero_mul,
      add_zero]
  have hli := PositivityRoute.linearIndependent_of_gram hG hGoff hGdiag
  have hinj : ∀ x : Udot.Hom C α h lam mu, T x = 0 → x = 0 := by
    intro x hx
    let w : ι → Udot.Hom C α h lam mu := fun a => (v a).1
    have hxw : x ∈ Submodule.span (RatFunc ℚ) (Set.range w) := mem_span_range_val hspan x
    obtain ⟨y, hy⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hxw
    have h1 : Finsupp.linearCombination (RatFunc ℚ) t y = 0 :=
      ((Finsupp.apply_linearCombination (RatFunc ℚ) T w y).symm.trans
        (congrArg T hy)).trans hx
    have h0 : y = 0 := linearIndependent_iff.1 hli y h1
    rw [← hy, h0]
    exact Finsupp.sum_zero_index
  -- the filtration
  let D := layerSpan C α lam mu
  let K := pairSet C α lam mu
  have hlift : ∀ m, ∀ x ∈ K m, ∃ c : ι →₀ RatFunc ℚ,
      (∀ a, c a ∈ laurentSubalgebra ℤ ℚ) ∧
      Finsupp.linearCombination (RatFunc ℚ) t c - x ∈ D m ∧
      Finsupp.linearCombination (RatFunc ℚ) t (c.mapRange ratFuncBar (map_zero ratFuncBar)) - x ∈
        D m := by
    rintro m _ ⟨ν, ν', b, b', hb, hb', hbν, hbν', rfl, hw, rfl⟩
    have hB := LusztigAlgebraB.isCanonicalBasisUpToSign_canonicalBasis C
    have hint : ∀ {z}, z ∈ LusztigAlgebraB.canonicalBasis C →
        z ∈ LusztigAlgebraB.integralForm C := fun hz =>
      (LusztigAlgebraB.canonicalBasis_subset_signedBasis C hz).2.1
    obtain ⟨c, h1, h2⟩ := exists_lift hα hspan hw
      (LusztigAlgebraB.mem_span_divMonomial C (hint hb) hbν)
      (LusztigAlgebraB.mem_span_divMonomial C (hint hb') hbν')
    rw [homToTensor_linearCombination hα] at h1
    rw [homToTensor_bar_linearCombination hα hbar, hB.2.2.1 b hb, hB.2.2.1 b' hb'] at h2
    refine ⟨_, fun a => ?_, h1, h2⟩
    rw [Finsupp.mapRange_apply, laurentEval_eq_laurentEquiv]
    exact (KLRAlgebra.laurentEquiv (c a)).2
  have hspanD := PositivityRoute.le_span_filtration hG hGoff hGdiag (D := D) (K := K)
    (layerSpan_zero C α lam mu) (fun m => layerSpan_mono C α lam mu m.le_succ)
    (layerSpan_succ_le C α lam mu) (pairSet_subset C α lam mu)
    (fun m _ hx _ hd => tensorForm_pairSet_eq_zero C α lam mu hx hd)
    (fun m _ hx => tensorForm_pairSet_self C α lam mu hx) hlift
  have hclass := fun m a ha => PositivityRoute.mem_or_exists_sub_mem hG hGoff hGdiag (D := D)
    (K := K) (layerSpan_zero C α lam mu) (fun m => layerSpan_mono C α lam mu m.le_succ)
    (layerSpan_succ_le C α lam mu) (pairSet_subset C α lam mu)
    (fun m _ hx _ hd => tensorForm_pairSet_eq_zero C α lam mu hx hd)
    (fun m _ hx => tensorForm_pairSet_self C α lam mu hx) hlift m (a := a) ha
  -- a member with a prescribed leading tensor is unique
  have huniq : ∀ m a a' (e : RatFunc ℚ), t a' - e • t a ∈ D m → a' ≠ a → t a' ∈ D m := by
    intro m a a' e he hne
    let S : Set ι := {b | t b ∈ D m ∨ b = a}
    have h1 : t a' ∈ Submodule.span (RatFunc ℚ) (t '' S) := by
      have h2 : t a' - e • t a + e • t a ∈ Submodule.span (RatFunc ℚ) (t '' S) :=
        add_mem (Submodule.span_mono (Set.image_mono fun b hb => Or.inl hb) (hspanD m he))
          (Submodule.smul_mem _ e (Submodule.subset_span ⟨a, Or.inr rfl, rfl⟩))
      rwa [sub_add_cancel] at h2
    by_contra hna
    exact hli.notMem_span_image (s := S) (x := a') (fun h => h.elim hna hne) h1
  -- the leading tensors have sign `+`
  have hsign : ∀ m a, t a ∉ D m → ∀ x ∈ K m, t a + x ∈ D m → False := by
    rintro m a hna _ ⟨ν, ν', b, b', hb, hb', hbν, hbν', rfl, hw, rfl⟩ hax
    obtain ⟨φ, hφ1, hφ0, hφν⟩ := LusztigAlgebraB.exists_coordinate C hb hbν
    obtain ⟨φ', hφ1', hφ0', hφν'⟩ := LusztigAlgebraB.exists_coordinate C hb' hbν'
    have h01 : ∀ {ψ : LusztigAlgebraB C →ₗ[RatFunc ℚ] RatFunc ℚ} {z : LusztigAlgebraB C},
        ψ z = 1 → (∀ y ∈ LusztigAlgebraB.canonicalBasis C, y ≠ z → ψ y = 0) →
        ∀ y ∈ LusztigAlgebraB.canonicalBasis C, ψ y = 0 ∨ ψ y = 1 := fun h1 h0 y hy => by
      refine (Classical.em _).imp_right fun hyz => ?_
      exact (not_not.1 fun hne => hyz (h0 y hy hne)).symm ▸ h1
    let ψ : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C →ₗ[RatFunc ℚ] RatFunc ℚ :=
      TensorProduct.lift ((LinearMap.mul (RatFunc ℚ) (RatFunc ℚ)).compl₁₂ φ φ')
    have hψ : ∀ y z, ψ (y ⊗ₜ[RatFunc ℚ] z) = φ y * φ' z := fun _ _ => rfl
    have hψD : ∀ z ∈ D ν'.degree, ψ z = 0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨ρ, ρ', y, y', -, hy', hlt, -, rfl⟩ := hz
        rw [hψ, hφν' ρ' (fun e => by subst e; omega) y' hy', mul_zero]
      | zero => exact map_zero ψ
      | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
      | smul r y _ hy => rw [map_smul, hy, smul_zero]
    have hψa : ψ (t a) = -1 := by
      have h1 := hψD _ hax
      rw [map_add, hψ, hφ1, hφ1', one_mul] at h1
      exact eq_neg_of_add_eq_zero_left h1
    have hψother : ∀ a', t a' ∈ D (ν'.degree + 1) → a' ≠ a → ψ (t a') = 0 := by
      intro a' ha' hne
      rcases hclass _ a' ha' with hl | ⟨x', ⟨ρ, ρ', y, y', hy, hy', hyρ, hyρ', hρd, -, rfl⟩, hx'⟩
      · exact hψD _ hl
      by_cases he : y = b ∧ y' = b'
      · exfalso
        obtain ⟨rfl, rfl⟩ := he
        rcases hx' with hx' | hx'
        · have h1 : t a' - (-1 : RatFunc ℚ) • t a ∈ D ν'.degree := by
            convert add_mem hx' hax using 1
            rw [neg_one_smul]
            abel
          have h2 := hψD _ (huniq _ a a' _ h1 hne)
          have h3 := hψD _ hx'
          rw [map_sub, h2, hψ, hφ1, hφ1'] at h3
          norm_num at h3
        · have h1 : t a' - (1 : RatFunc ℚ) • t a ∈ D ν'.degree := by
            convert sub_mem hx' hax using 1
            rw [one_smul]
            abel
          have h2 := hψD _ (huniq _ a a' _ h1 hne)
          have h3 := hψD _ hx'
          rw [map_add, h2, hψ, hφ1, hφ1'] at h3
          norm_num at h3
      · have h0 : φ y * φ' y' = 0 := by
          rcases not_and_or.1 he with he | he
          · rw [hφ0 y hy he, zero_mul]
          · rw [hφ0' y' hy' he, mul_zero]
        rcases hx' with hx' | hx'
        · have h3 := hψD _ hx'
          rwa [map_sub, hψ, h0, sub_zero] at h3
        · have h3 := hψD _ hx'
          rwa [map_add, hψ, h0, add_zero] at h3
    have hne0 : ∀ (ψ' : LusztigAlgebraB C →ₗ[RatFunc ℚ] RatFunc ℚ) {z : LusztigAlgebraB C}
        {ρ : I →₀ ℕ}, z ∈ LusztigAlgebraB.canonicalBasis C →
        z ∈ LusztigAlgebraB.weightSpace C ρ → ψ' z = 1 →
        ∃ w, LusztigFree.divWeight w = ρ ∧
          ψ' (LusztigAlgebraB.mk C (LusztigFree.divMonomial C w)) ≠ 0 := by
      intro ψ' z ρ hz hzρ hψ'
      by_contra hcon
      push Not at hcon
      have h1 := LusztigAlgebraB.mem_span_divMonomial C
        (LusztigAlgebraB.canonicalBasis_subset_signedBasis C hz).2.1 hzρ
      have h2 : ψ' z = 0 := by
        clear hψ' hz hzρ
        induction h1 using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨w, hwρ, rfl⟩ := hy
          exact hcon w hwρ
        | zero => exact map_zero ψ'
        | add y y' _ _ hy hy' => rw [map_add, hy, hy', add_zero]
        | smul r y _ hy =>
          change ψ' ((r : RatFunc ℚ) • y) = 0
          rw [map_smul, hy, smul_zero]
      rw [hψ'] at h2
      exact one_ne_zero h2
    obtain ⟨w, hwν, hw0⟩ := hne0 φ hb hbν hφ1
    obtain ⟨w', hwν', hw0'⟩ := hne0 φ' hb' hbν' hφ1'
    have hwt : lam + Udot.wtDiv α (sortedDiv w w') = mu := by
      refine add_right_cancel (b := Finsupp.linearCombination ℕ α (LusztigFree.divWeight w')) ?_
      rw [add_assoc, wtDiv_sortedDiv_add, hwν, hwν', hw]
    -- nonnegative coordinates
    obtain ⟨c, hc, hcnn⟩ : ∃ c : ι →₀ RatFunc ℚ,
        Finsupp.linearCombination (RatFunc ℚ) t c =
          T (divWord C α h (sortedDiv w w') lam mu hwt).1 ∧
        ∀ a' s, 0 ≤ (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) (c a')).coeff s := by
      have hz := hpos w w' hwt
      generalize divWord C α h (sortedDiv w w') lam mu hwt = z at hz
      induction hz using AddSubmonoid.closure_induction with
      | mem z hz =>
        obtain ⟨n, a', rfl⟩ := hz
        refine ⟨Finsupp.single a' ((RatFunc.X : RatFunc ℚ) ^ n), ?_, fun b s => ?_⟩
        · rw [Finsupp.linearCombination_single]
          refine Eq.trans ?_ (map_smul T _ _).symm
          congr 1
          exact ((laurentEval_eq_laurentEquiv _).trans (KLRAlgebra.coe_laurentEquiv_T n)).symm
        · rw [Finsupp.single_apply]
          split_ifs
          · exact coeff_X_zpow_nonneg n s
          · rw [map_zero, HahnSeries.coeff_zero]
      | zero => exact ⟨0, by rw [map_zero]; exact (map_zero T).symm, fun _ _ => by simp⟩
      | add y z _ _ hy hz =>
        obtain ⟨cy, hy1, hy2⟩ := hy
        obtain ⟨cz, hz1, hz2⟩ := hz
        refine ⟨cy + cz, by rw [map_add, hy1, hz1]; exact (map_add T _ _).symm, fun b s => ?_⟩
        rw [Finsupp.add_apply, map_add, HahnSeries.coeff_add]
        exact add_nonneg (hy2 b s) (hz2 b s)
    have hmono := (toTensor_sub_tmul_mem_layerSpan C α h hα lam
      (hwν ▸ LusztigFree.divMonomial_mem_span C w)
      (hwν' ▸ LusztigFree.divMonomial_mem_span C w') hw).2
    rw [← mkFrom_divWordFree_sortedDiv] at hmono
    replace hmono : Finsupp.linearCombination (RatFunc ℚ) t c -
        LusztigAlgebraB.mk C (LusztigFree.divMonomial C w) ⊗ₜ[RatFunc ℚ]
          LusztigAlgebraB.mk C (LusztigFree.divMonomial C w') ∈ D ν'.degree := hc ▸ hmono
    have hLD : Finsupp.linearCombination (RatFunc ℚ) t c ∈ D (ν'.degree + 1) := by
      have h1 : LusztigAlgebraB.mk C (LusztigFree.divMonomial C w) ⊗ₜ[RatFunc ℚ]
          LusztigAlgebraB.mk C (LusztigFree.divMonomial C w') ∈ D (ν'.degree + 1) :=
        Submodule.subset_span ⟨ν, ν', _, _,
          hwν ▸ LusztigAlgebraB.mk_divMonomial_mem_weightSpace C w,
          hwν' ▸ LusztigAlgebraB.mk_divMonomial_mem_weightSpace C w', Nat.lt_succ_self _, hw, rfl⟩
      have h2 := add_mem (layerSpan_mono C α lam mu ν'.degree.le_succ hmono) h1
      rwa [sub_add_cancel] at h2
    obtain ⟨u, hu, hLu⟩ :=
      (Finsupp.mem_span_image_iff_linearCombination (RatFunc ℚ)).1 (hspanD _ hLD)
    have huc : u = c := hli hLu
    have hval : ψ (Finsupp.linearCombination (RatFunc ℚ) t c) = -c a := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.sum_eq_single a]
      · rw [map_smul, hψa, smul_eq_mul, mul_neg, mul_one]
      · intro a' ha' hne
        rw [map_smul, hψother a' ((Finsupp.mem_supported _ u).1 hu (huc ▸ ha')) hne, smul_zero]
      · intro ha
        rw [Finsupp.notMem_support_iff.1 ha, zero_smul, map_zero]
    have hval' := hψD _ hmono
    rw [map_sub, hval, hψ, sub_eq_zero] at hval'
    have hnn := coeff_mul_nonneg
      (LusztigAlgebraB.coeff_nonneg_of_mem_positiveSpan φ (h01 hφ1 hφ0) (hmon w))
      (LusztigAlgebraB.coeff_nonneg_of_mem_positiveSpan φ' (h01 hφ1' hφ0') (hmon w'))
    refine mul_ne_zero hw0 hw0' ((algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).injective ?_)
    rw [map_zero]
    refine HahnSeries.ext (funext fun s => le_antisymm ?_ (hnn s))
    rw [← hval', map_neg, HahnSeries.coeff_neg, HahnSeries.coeff_zero, neg_nonpos]
    exact hcnn a s
  -- every member is in the canonical basis
  have hmem : ∀ a, v a ∈ canonicalBasis C α h lam mu := by
    intro a
    have hex : ∃ M, t a ∈ D M := by
      obtain ⟨M, hM⟩ := exists_mem_layerWords C α h lam mu (v a).1.2
      refine ⟨M, ?_⟩
      rw [show D M = layerSpan C α lam mu M from rfl, ← map_layerWords C α h hα lam mu M]
      exact ⟨_, hM, rfl⟩
    obtain ⟨m, hm, hm'⟩ : ∃ m, t a ∈ D (m + 1) ∧ t a ∉ D m := by
      obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := by
        refine Nat.exists_eq_succ_of_ne_zero fun e => ?_
        have h1 := Nat.find_spec hex
        rw [e] at h1
        exact hli.ne_zero a (by rwa [show D 0 = ⊥ from layerSpan_zero C α lam mu,
          Submodule.mem_bot] at h1)
      exact ⟨m, hm ▸ Nat.find_spec hex, Nat.find_min hex (by omega)⟩
    rcases hclass m a hm with hlow | ⟨x, hx, hax | hax⟩
    · exact absurd hlow hm'
    rotate_left
    · exact (hsign m a hm' x hx hax).elim
    obtain ⟨ν, ν', b, b', hb, hb', hbν, hbν', rfl, hw, rfl⟩ := hx
    -- representatives in the free algebra
    have hrep : ∀ {z : LusztigAlgebraB C} {ρ : I →₀ ℕ}, z ∈ LusztigAlgebraB.weightSpace C ρ →
        ∃ x ∈ Submodule.span (RatFunc ℚ)
          {a | ∃ w : List I, LusztigFree.weight w = ρ ∧ a = LusztigFree.word w},
          LusztigAlgebraB.mk C x = z := fun hz =>
      LusztigAlgebraB.weightSpace_induction C (P := fun z => ∃ x ∈ Submodule.span (RatFunc ℚ)
          {a | ∃ w : List I, LusztigFree.weight w = _ ∧ a = LusztigFree.word w},
          LusztigAlgebraB.mk C x = z)
        (fun w hw => ⟨_, Submodule.subset_span ⟨w, hw, rfl⟩, rfl⟩) ⟨0, zero_mem _, map_zero _⟩
        (fun _ _ ⟨x, hx, e⟩ ⟨y, hy, e'⟩ => ⟨x + y, add_mem hx hy, by rw [map_add, e, e']⟩)
        (fun r _ ⟨x, hx, e⟩ => ⟨r • x, Submodule.smul_mem _ r hx, by rw [map_smul, e]⟩) hz
    obtain ⟨x, hx, hxb⟩ := hrep hbν
    obtain ⟨y, hy, hyb⟩ := hrep hbν'
    obtain ⟨hP, hPsub⟩ := toTensor_sub_tmul_mem_layerSpan C α h hα lam hx hy hw
    rw [hxb, hyb] at hPsub
    let P : Udot.Hom C α h lam mu := ⟨_, layerWords_le_homSubmodule C α h lam mu _ hP⟩
    have hd : t a - T P ∈ D ν'.degree := by
      convert sub_mem hax hPsub using 1
      exact (sub_sub_sub_cancel_right _ _ _).symm
    rw [show D ν'.degree = layerSpan C α lam mu ν'.degree from rfl,
      ← map_layerWords C α h hα lam mu] at hd
    obtain ⟨z, hz, hze⟩ := hd
    let Z : Udot.Hom C α h lam mu := ⟨z, layerWords_le_homSubmodule C α h lam mu _ hz⟩
    let Y : Udot.Hom C α h lam mu := (v a).1
    have hval : Y - P - Z = 0 := by
      refine hinj _ ?_
      rw [map_sub, map_sub, show T Z = t a - T P from hze, sub_self]
    have hdiff : (v a).1.1 - Udot.plusMinus C α h lam x y = z :=
      congrArg Subtype.val (sub_eq_zero.1 hval)
    have hlen : ∀ {ρ : I →₀ ℕ} {x : FreeAlgebra (RatFunc ℚ) I},
        x ∈ Submodule.span (RatFunc ℚ)
          {a | ∃ w : List I, LusztigFree.weight w = ρ ∧ a = LusztigFree.word w} →
        x ∈ Submodule.span (RatFunc ℚ)
          {a | ∃ w : List I, w.length = ρ.degree ∧ a = LusztigFree.word w} := fun hx => by
      refine Submodule.span_mono ?_ hx
      rintro _ ⟨w, rfl, rfl⟩
      exact ⟨w, (LusztigFree.degree_weight w).symm, rfl⟩
    refine ⟨hα, hbar a, ⟨p a, hp a⟩, ν.degree, ν'.degree, x, y, hlen hx, hlen hy, hxb.symm ▸ hb,
      hyb.symm ▸ hb', ?_⟩
    rw [hdiff]
    refine Submodule.span_mono ?_ hz
    rintro _ ⟨v', u, hu, hwu, rfl⟩
    refine ⟨v', u, ?_, hu, (plusMinus_word C α h lam v' u).symm⟩
    have h1 : Finsupp.linearCombination ℕ α (LusztigFree.weight v' + ν') =
        Finsupp.linearCombination ℕ α (ν + LusztigFree.weight u) := by
      rw [map_add, map_add, ← wt_sortedWord_add α v' u]
      refine add_left_cancel (a := lam) ?_
      rw [← add_assoc lam (Finsupp.linearCombination ℕ α ν), hw]
      rw [← hwu]
      abel
    have h2 := congrArg Finsupp.degree (hfin.eq_of_linearCombination_eq hα h1)
    rw [map_add, map_add, LusztigFree.degree_weight, LusztigFree.degree_weight] at h2
    omega
  refine Set.Subset.antisymm (fun β hβ => ?_) (Set.range_subset_iff.2 hmem)
  obtain ⟨a, ha⟩ := exists_eq_of_mem_canonicalBasis C α h hmem hspan hGF hGoff hGdiag hβ
  exact ⟨a, ha.symm⟩

end AUdot

end QuantumGroup
