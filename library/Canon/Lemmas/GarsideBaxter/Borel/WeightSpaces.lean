/-
Weight spaces of modules over the Borel algebra.
-/
import Canon.Lemmas.GarsideBaxter.Borel.Action
import Canon.Lemmas.GarsideBaxter.Borel.Weights
import Canon.Lemmas.QuantumGroup.QuantumAffine.Presentation
import Mathlib.LinearAlgebra.Eigenspace.Pi

/-!
# Weight spaces

The weight spaces of a module over the Borel algebra are independent, the Drinfeld modes move
them by simple roots, and the part strictly below a weight meets that weight space in zero.

## Main declarations

* `GarsideBaxter.Borel.iSupIndep_weightSpace`.
* `GarsideBaxter.Borel.strictBelow`, `GarsideBaxter.Borel.disjoint_weightSpace_strictBelow`.
* `GarsideBaxter.Borel.xPlus_apply_mem_weightSpace`, `xMinus_apply_mem_weightSpace`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine

namespace GarsideBaxter

namespace Borel

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V]

/-- The elements `k_i` of the Borel algebra commute. -/
theorem commute_borel_k (i j : I) :
    Commute (QuantumAffine.Borel.k C q 1 i) (QuantumAffine.Borel.k C q 1 j) := by
  refine Subtype.ext ?_
  simp only [QuantumAffine.Borel.k, Subalgebra.coe_mul, ← map_mul, k_mul_k_comm]

variable (C q V) in
/-- The weight spaces of a module over the Borel algebra are independent. -/
theorem iSupIndep_weightSpace : iSupIndep (QuantumAffine.Borel.weightSpace C q V) :=
  ((End.independent_iInf_maxGenEigenspace_of_forall_mapsTo
    (fun i => Algebra.lsmul ℂ ℂ V (QuantumAffine.Borel.k C q 1 i)) fun i j _ =>
      End.mapsTo_maxGenEigenspace_of_comm ((commute_borel_k j i).map _) _).comp
        (f := fun (ω : I → ℂˣ) i => (ω i : ℂ)) fun _ _ h =>
          funext fun i => Units.ext (congrFun h i)).mono fun _ =>
    iInf_mono fun _ => End.eigenspace_le_maxGenEigenspace

variable (C q V) in
/-- The sum of the weight spaces of the weights `ω ᾱ^{-n}`, `n` nonnegative and nonzero. -/
noncomputable def strictBelow (ω : I → ℂˣ) : Submodule ℂ V :=
  ⨆ n ∈ {n : I → ℕ | n ≠ 0},
    QuantumAffine.Borel.weightSpace C q V (ω * rootWeight C q (-fun i => (n i : ℤ)))

/-- A weight space strictly below lies in `strictBelow`. -/
theorem weightSpace_le_strictBelow (ω : I → ℂˣ) {n : I → ℕ} (hn : n ≠ 0) :
    QuantumAffine.Borel.weightSpace C q V (ω * rootWeight C q (-fun i => (n i : ℤ))) ≤
      strictBelow C q V ω :=
  le_biSup (fun n : I → ℕ =>
    QuantumAffine.Borel.weightSpace C q V (ω * rootWeight C q (-fun i => (n i : ℤ)))) hn

/-- Strictly below a lower weight is strictly below. -/
theorem strictBelow_mul_le (ω : I → ℂˣ) (m : I → ℕ) :
    strictBelow C q V (ω * rootWeight C q (-fun i => (m i : ℤ))) ≤ strictBelow C q V ω := by
  refine iSup₂_le fun n hn => ?_
  rw [mul_assoc, ← rootWeight_add]
  have h : (-fun i => (m i : ℤ)) + (-fun i => (n i : ℤ)) = -fun i => (((m + n) i : ℕ) : ℤ) := by
    funext i
    simp only [Pi.add_apply, Pi.neg_apply, Nat.cast_add]
    ring
  rw [h]
  refine weightSpace_le_strictBelow ω fun h0 => hn (funext fun i => ?_)
  have := congrFun h0 i
  simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
  omega

/-- The part strictly below a weight meets its weight space in zero. -/
theorem disjoint_weightSpace_strictBelow (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (ω : I → ℂˣ) :
    Disjoint (QuantumAffine.Borel.weightSpace C q V ω) (strictBelow C q V ω) := by
  refine (iSupIndep_weightSpace C q V ω).mono_right (iSup₂_le fun n hn => ?_)
  refine le_biSup (f := QuantumAffine.Borel.weightSpace C q V) fun h => hn ?_
  have h0 : rootWeight C q (-fun i => (n i : ℤ)) = rootWeight C q 0 := by
    rw [rootWeight_zero]
    exact mul_eq_left.1 h
  funext i
  simpa using congrFun (rootWeight_injective hC hq h0) i

/-- The scalar by which `k_i` passes a mode of the node `j`. -/
theorem toLoop_k_mul_x (s : ℤˣ) (i j : I) (r : ℤ) :
    toLoop C q (QuantumAffine.k C q 1 i) * toLoop C q (x C q s j r) =
      (rootWeight C q (Pi.single j (s : ℤ)) i : ℂ) •
        (toLoop C q (x C q s j r) * toLoop C q (QuantumAffine.k C q 1 i)) := by
  have h : rootWeight C q (Pi.single j (s : ℤ)) i = qPow C q i ^ ((s : ℤ) * C.cartan i j) := by
    simp [rootWeight_apply, C.toWeight_apply, Pi.single_apply]
  rw [h, ← map_mul, k_mul_x, map_smul, map_mul]

/-- The modes of `x^+_j` raise the weight by `α_j`. -/
theorem xPlus_apply_mem_weightSpace {j : I} {r : ℤ}
    (hm : toLoop C q (x C q 1 j r) ∈ borel C q) {ω : I → ℂˣ} {v : V}
    (hv : v ∈ QuantumAffine.Borel.weightSpace C q V ω) :
    xPlus C q V j r v ∈
      QuantumAffine.Borel.weightSpace C q V (ω * rootWeight C q (Pi.single j 1)) :=
  act_apply_mem_weightSpace hm (fun i => toLoop_k_mul_x 1 i j r) hv

/-- The modes of `x^-_j` lower the weight by `α_j`. -/
theorem xMinus_apply_mem_weightSpace {j : I} {r : ℤ}
    (hm : toLoop C q (x C q (-1) j r) ∈ borel C q) {ω : I → ℂˣ} {v : V}
    (hv : v ∈ QuantumAffine.Borel.weightSpace C q V ω) :
    xMinus C q V j r v ∈
      QuantumAffine.Borel.weightSpace C q V (ω * rootWeight C q (-Pi.single j 1)) := by
  rw [← Pi.single_neg]
  exact act_apply_mem_weightSpace hm (fun i => toLoop_k_mul_x (-1) i j r) hv

end Borel

end GarsideBaxter
