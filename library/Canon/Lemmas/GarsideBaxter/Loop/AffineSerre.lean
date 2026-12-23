/-
The affine Serre relations in the Borel algebra.
-/
import Canon.Lemmas.GarsideBaxter.Loop.AffineSerreRankOne
import Canon.Lemmas.GarsideBaxter.Loop.AffineSerreZero
import Canon.Lemmas.GarsideBaxter.Loop.Detection

/-!
# The affine Serre relations in the Borel algebra

The letters `e_a` of the affine nodes satisfy the quantum Serre relations of the affine Cartan
datum in the Borel algebra: between two finite nodes they are Drinfeld's, of `e_i` with `e_0` they
come from the string of the lowest vector of the adjoint module, and of `e_0` with `e_i` from the
multiplicity one of the weight `-2θ + α_i` in its square, or from rank one when `θ = α_i`.

## Main statements

* `GarsideBaxter.Borel.qSerre_nodeLetter`.
-/

open QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine

namespace GarsideBaxter.Borel

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
  (p : {p : List I × I // IsHighestRootPath C p.1 p.2})
include hC hind hq

/-- **The affine Serre relations** of the letters of the affine nodes in the Borel algebra. -/
theorem qSerre_nodeLetter (a b : Option I) (hab : a ≠ b) :
    qSerre ℂ (q ^ (Loop.affineDatum hC hind).d a) ((Loop.affineDatum hC hind).serreExp a b)
      (nodeLetter (q := q) p a) (nodeLetter p b) = 0 := by
  refine Subtype.ext ?_
  change (borel C q).val _ = _
  rw [map_qSerre, ZeroMemClass.coe_zero]
  cases a with
  | some i =>
    cases b with
    | some k =>
      change qSerre ℂ (qPow C q i) (C.serreExp i k) (toLoop C q (x C q 1 i 0))
        (toLoop C q (x C q 1 k 0)) = 0
      rw [← map_qSerre, qSerre_x 1 (fun h => hab (congrArg some h)) 0 0, map_zero]
    | none =>
      change qSerre ℂ (qPow C q i) (1 - -C.toWeight C.highestRoot i).toNat
        (toLoop C q (x C q 1 i 0)) (toLoop C q (eZero C q p.1.1 p.1.2)) = 0
      rw [sub_neg_eq_add]
      exact qSerre_x_eZero hC hind hq p.2 i
  | none =>
    cases b with
    | none => exact absurd rfl hab
    | some i =>
      change qSerre ℂ (q ^ Loop.affineSymmetriser C none)
        (1 - -C.corootPairing C.highestRoot (C.toWeight (Pi.single i 1))).toNat
        (toLoop C q (eZero C q p.1.1 p.1.2)) (toLoop C q (x C q 1 i 0)) = 0
      have hθ := (hC.isGreatest_highestRoot hind).1
      have hL := Loop.rootNorm_highestRoot hC hind
      by_cases hθi : C.highestRoot = Pi.single i 1
      · have h := qSerre_eZero_x_of_highestRoot_eq_single hq p.2 hθi
        rw [hθi, C.rootNorm_single] at hL
        rw [hθi, CartanDatum.corootPairing_toWeight_self (C.single_mem_roots i),
          show Loop.affineSymmetriser C none = C.d i by omega]
        exact h
      by_cases hi : C.toWeight C.highestRoot i = 0
      · have hP := C.corootPairing_mul_rootNorm hθ (C.toWeight (Pi.single i 1))
        rw [C.form_toWeight_comm, C.form_single_left, hi, mul_zero, mul_zero] at hP
        rw [(mul_eq_zero.1 hP).resolve_right (C.rootNorm_pos_of_mem_roots hθ).ne']
        have h := qSerre_x_eZero hC hind hq p.2 i
        rw [hi] at h
        simp [qSerre, Finset.sum_range_succ, qBinomial] at h ⊢
        linear_combination (norm := module) (-1 : ℂ) • h
      · obtain ⟨hP, hp⟩ := two_mul_form_highestRoot_single hC hind hi hθi
        have hsq := Loop.nodeLetter_mul_self_ne_zero hC hind hq
          (pathsProportional hC hind hq) (p := p) none
        have h := qSerre_eZero_x hC hind hq p.2 (fun h0 => hsq (Subtype.ext h0)) hi hθi
        rw [hp]
        refine Eq.trans ?_ h
        congr 1
        rw [qPow, ← zpow_natCast q (C.d i), ← zpow_mul, ← zpow_natCast]
        congr 1
        omega

end GarsideBaxter.Borel
