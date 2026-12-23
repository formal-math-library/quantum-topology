/-
The braid symmetries of the proofs along a word are Lusztig's braid operators.
-/
import Canon.Bridge.Proofs.QuantumGroup.QNumber
import Canon.Lemmas.Links2.Proofs.QuantumGroup.SymbolSeries
import Canon.QuantumGroup.RootVector

/-!
# Braid symmetries along a word

The proofs write Lusztig's symmetries `T_i` of the quantum group over formal power series as maps
`Canon.FormalQuantumGroup.braidSymmetry` of series in the symbols `H_i`, `E_i`, `F_i`, and compose
them along a word to `Canon.FormalQuantumGroup.braidWord`.  The official operators
`QuantumGroup.braidSubst` are substitutions in symbols `E_i`, `F_i`, `K_i`, `K_i⁻¹`.  Read in a
complete algebra over `k⟦X⟧` in which the `H_i` commute, with `K_i` the exponential of `H_i`, the
two give the symbols `E_j` and `F_j` the same values along every word.

## Main results

* `Published2.Links.BraidWord.eval_braidWord`: the values along a word.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup Published2.Links.SymbolSeries
open QuantumGroup (CartanDatum braidSubst dividedPowerB)

namespace Published2.Links.BraidWord

variable {I : Type*} [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k] {C : CartanDatum I}
  {d : I → kˣ} {B : Type*} [Ring B] [Algebra k⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]

variable (d) in
/-- The value of the symbols `E_i`, `F_i`, `K_i`, `K_i⁻¹` when `H_i`, `E_i`, `F_i` have the values
`S`, with `K_i` the exponential of `H_i`. -/
def value (S : Free I k →+* B) : FreeAlgebra k⟦X⟧ (I ⊕ I ⊕ I ⊕ I) →ₐ[k⟦X⟧] B :=
  FreeAlgebra.lift k⟦X⟧ (Sum.elim (fun i => S (freeE i)) (Sum.elim (fun i => S (freeF i))
    (Sum.elim (fun i => Hadic.seriesEval (X : k⟦X⟧) S (kSeries d i (freeH i)))
      fun i => Hadic.seriesEval (X : k⟦X⟧) S (kSeries d i (-freeH i)))))

variable (C d) in
/-- The values of the images of the symbols under the symmetry `T_i` of the proofs. -/
def step (S : Free I k →+* B) (i : I) : Free I k →+* B :=
  (Hadic.seriesEval (X : k⟦X⟧) S).comp
    (braidSymmetry C.cartan d i : Free I k →+* PowerSeries (Free I k))

theorem step_apply (S : Free I k →+* B) (i : I) (x : Free I k) :
    step C d S i x = Hadic.seriesEval (X : k⟦X⟧) S (braidSymmetry C.cartan d i x) := rfl

/-- The symmetries are composed by applying the first letter of the word last. -/
theorem eval_braidWord_cons (S : Free I k →+* B) (i : I) (w : List I) (x : Free I k) :
    Hadic.seriesEval (X : k⟦X⟧) S (braidWord C.cartan d (i :: w) x) =
      Hadic.seriesEval (X : k⟦X⟧) (step C d S i) (braidWord C.cartan d w x) := by
  have h : (Hadic.seriesEval (X : k⟦X⟧) S).comp
      (Canon.HAdic.extend (braidSymmetry C.cartan d i) : PowerSeries (Free I k) →+* _) =
      Hadic.seriesEval (X : k⟦X⟧) (step C d S i) :=
    Hadic.ringHom_ext_of_C (X : k⟦X⟧) _ _ (by simp [Canon.HAdic.extend_X]) (by simp) fun a => by
      simp [Canon.HAdic.extend_apply_C, step_apply]
  exact DFunLike.congr_fun h _

/-- The values of `H_j` after one symmetry. -/
theorem step_freeH (S : Free I k →+* B) (i j : I) :
    step C d S i (freeH j) = S (freeH j) - C.cartan j i • S (freeH i) := by
  rw [step_apply, (braidSymmetry_generators C.cartan d i j).1, Hadic.seriesEval_C, map_sub,
    Int.cast_smul_eq_zsmul, map_zsmul]

variable {S : Free I k →+* B}
  (hS : ∀ c : k, S (algebraMap k (Free I k) c) = algebraMap k⟦X⟧ B (PowerSeries.C c))
include hS

theorem step_algebraMap (i : I) (c : k) :
    step C d S i (algebraMap k (Free I k) c) = algebraMap k⟦X⟧ B (PowerSeries.C c) := by
  rw [step_apply, AlgHom.commutes, PowerSeries.algebraMap_apply, Hadic.seriesEval_C, hS]

omit [DecidableEq I] [Algebra ℚ k] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B] in
/-- The value of a multiple. -/
theorem map_smul_eq (c : k) (x : Free I k) : S (c • x) = (PowerSeries.C c : k⟦X⟧) • S x := by
  rw [Algebra.smul_def, map_mul, hS, ← Algebra.smul_def]

omit [DecidableEq I] in
/-- The value of the exponential of an element in the place of `H_j`. -/
theorem eval_kSeries (j : I) (h : Free I k) :
    Hadic.seriesEval (X : k⟦X⟧) S (kSeries d j h) =
      Hadic.exp k ((X : k⟦X⟧) • (PowerSeries.C (half d j) : k⟦X⟧) • S h) := by
  rw [kSeries, eval_expSeries hS, map_smul_eq hS]

section Cartan

variable (hH : ∀ i j, Commute (S (freeH i)) (S (freeH j)))
  (hd : ∀ i j, half d i * (C.cartan i j : k) = half d j * (C.cartan j i : k))
include hH hd

/-- The values of `K_j` and `K_j⁻¹` after one symmetry. -/
theorem step_kSeries (v : k⟦X⟧ˣ) (i j : I) :
    Hadic.seriesEval (X : k⟦X⟧) (step C d S i) (kSeries d j (freeH j)) =
        value d S (braidSubst k⟦X⟧ v C i (FreeAlgebra.ι _ (Sum.inr (Sum.inr (Sum.inl j))))) ∧
      Hadic.seriesEval (X : k⟦X⟧) (step C d S i) (kSeries d j (-freeH j)) =
        value d S (braidSubst k⟦X⟧ v C i (FreeAlgebra.ι _ (Sum.inr (Sum.inr (Sum.inr j))))) := by
  set y : I → B := fun i => (PowerSeries.C (half d i) : k⟦X⟧) • S (freeH i) with hy
  have hc : Commute (y j) (y i) := ((hH j i).smul_left _).smul_right _
  have e : (PowerSeries.C (half d j) : k⟦X⟧) • step C d S i (freeH j) =
      y j + (-C.cartan i j) • y i := by
    have h1 : (PowerSeries.C (half d j) : k⟦X⟧) • C.cartan j i • S (freeH i) =
        C.cartan i j • y i := by
      rw [hy, ← Int.cast_smul_eq_zsmul k⟦X⟧, ← Int.cast_smul_eq_zsmul k⟦X⟧, smul_smul, smul_smul,
        ← map_intCast (PowerSeries.C (R := k)), ← map_intCast (PowerSeries.C (R := k)), ← map_mul,
        ← map_mul, ← hd, mul_comm]
    rw [step_freeH, smul_sub, h1, neg_smul, sub_eq_add_neg]
  have e' : (PowerSeries.C (half d j) : k⟦X⟧) • step C d S i (-freeH j) =
      -y j + (-C.cartan i j) • -y i := by
    rw [map_neg, smul_neg, e, neg_add, smul_neg]
  constructor
  · rw [eval_kSeries (step_algebraMap hS i), e, Hadic.exp_smul_add k (hc.smul_right _),
      exp_smul_zsmul]
    simp [value, braidSubst, eval_kSeries hS, hy, mul_assoc]
  · rw [eval_kSeries (step_algebraMap hS i), e',
      Hadic.exp_smul_add k (hc.neg_left.neg_right.smul_right _), exp_smul_zsmul]
    simp [value, braidSubst, eval_kSeries hS, hy, mul_assoc]

end Cartan

variable {v : k⟦X⟧ˣ} (hv : ∀ i, v ^ C.d i = q d i)
include hv

/-- The values of `E_j` after one symmetry. -/
theorem step_freeE (i j : I) :
    step C d S i (freeE j) = value d S (braidSubst k⟦X⟧ v C i (FreeAlgebra.ι _ (Sum.inl j))) := by
  rw [step_apply, (braidSymmetry_generators C.cartan d i j).2.1, braidSubst,
    FreeAlgebra.lift_ι_apply, Sum.elim_inl]
  split_ifs with h
  · simp [value]
  · simp only [map_sum, eval_scalarSeries_mul hS, Hadic.seriesEval_C, hv]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [value, dividedPowerB, invFactorial, QuantumGroup.otherQFactorial_eq, smul_smul]
    rw [mul_comm (Ring.inverse _) (Ring.inverse _)]

/-- The values of `F_j` after one symmetry. -/
theorem step_freeF (i j : I) :
    step C d S i (freeF j) =
      value d S (braidSubst k⟦X⟧ v C i (FreeAlgebra.ι _ (Sum.inr (Sum.inl j)))) := by
  rw [step_apply, (braidSymmetry_generators C.cartan d i j).2.2, braidSubst,
    FreeAlgebra.lift_ι_apply, Sum.elim_inr, Sum.elim_inl]
  split_ifs with h
  · simp [value]
  · simp only [map_sum, eval_scalarSeries_mul hS, Hadic.seriesEval_C, hv]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [value, dividedPowerB, invFactorial, QuantumGroup.otherQFactorial_eq, smul_smul]
    rw [mul_comm (Ring.inverse _) (Ring.inverse _)]

/-- The values of all symbols after one symmetry. -/
theorem value_step (hH : ∀ i j, Commute (S (freeH i)) (S (freeH j)))
    (hd : ∀ i j, half d i * (C.cartan i j : k) = half d j * (C.cartan j i : k)) (i : I)
    (x : FreeAlgebra k⟦X⟧ (I ⊕ I ⊕ I ⊕ I)) :
    value d (step C d S i) x = value d S (braidSubst k⟦X⟧ v C i x) := by
  refine DFunLike.congr_fun (f := value d (step C d S i)) (g := (value d S).comp
    (braidSubst k⟦X⟧ v C i)) (FreeAlgebra.hom_ext (funext fun j => ?_)) x
  rcases j with j | j | j | j
  · exact (FreeAlgebra.lift_ι_apply _ _).trans (step_freeE hS hv i j)
  · exact (FreeAlgebra.lift_ι_apply _ _).trans (step_freeF hS hv i j)
  · exact (FreeAlgebra.lift_ι_apply _ _).trans (step_kSeries hS hH hd v i j).1
  · exact (FreeAlgebra.lift_ι_apply _ _).trans (step_kSeries hS hH hd v i j).2

/-- The value of a symbol along a word. -/
theorem eval_braidWord (hH : ∀ i j, Commute (S (freeH i)) (S (freeH j)))
    (hd : ∀ i j, half d i * (C.cartan i j : k) = half d j * (C.cartan j i : k)) (w : List I)
    {x : Free I k} {x' : FreeAlgebra k⟦X⟧ (I ⊕ I ⊕ I ⊕ I)}
    (hx : ∀ T : Free I k →+* B, T x = value d T x') :
    Hadic.seriesEval (X : k⟦X⟧) S (braidWord C.cartan d w x) =
      value d S (w.foldr (fun i y => braidSubst k⟦X⟧ v C i y) x') := by
  induction w generalizing S with
  | nil =>
    exact (Hadic.seriesEval_C _ _ x).trans (hx S)
  | cons i w ih =>
    rw [eval_braidWord_cons, ih (step_algebraMap hS i) fun j l => ?_, List.foldr_cons,
      value_step hS hv hH hd]
    rw [step_freeH, step_freeH]
    exact ((hH j l).sub_right ((hH j i).smul_right _)).sub_left
      (((hH i l).sub_right ((hH i i).smul_right _)).smul_left _)

end Published2.Links.BraidWord
