/-
Terms of layers of loops in another frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.LoopSum
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.MovedTerm

/-!
# Loops and terms in another frame

A sum of terms of layers of loops in one frame of a closed three-manifold gives in every other frame
the term with the same function.  It is a sum of terms of the same layers.

## Main result

* `FurtherProofs.PropertyP.SliceTerm.IsLoopSum.moved`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame matForm)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N]
  {G : Type*} [Group G] [Finite G] [MulAction G N] {q : G → ℍ[ℝ]}
  {o : Manifold.Orientation (𝓡 3) N} {e f : OrientedFrame o} {S : SliceTerm e.isFrame q} {V : Set N}

/-- **The term in the frame `f`** of a sum of terms of layers of loops. -/
theorem SliceTerm.IsLoopSum.moved {ht : IsTwist e.toFun q} (hS : S.IsLoopSum ht V)
    (ht' : IsTwist f.toFun q) : (S.moved ht ht').IsLoopSum ht' V := by
  induction hS with
  | @loops F _ _ c D K b k r W f' hf' hT hc hW h v S hS =>
    have h1 : ∀ y, frameMatrix f.isFrame f' y =
        frameMatrix e.isFrame f' y * f.transition e y := fun y =>
      frameMatrix_eq f.isFrame fun i => by
        have h1 : ∀ m, ∑ n, f.transition e y m n • f.toFun n y = e.toFun m y := fun m =>
          sum_frameMatrix_smul f.isFrame e.toFun m y
        rw [← sum_frameMatrix_smul e.isFrame f' i y]
        simp only [Matrix.mul_apply, Finset.sum_smul, mul_smul, ← h1, Finset.smul_sum]
        exact Finset.sum_comm
    have h2 : ∀ A : Form N, (fun i y => ∑ m, frameMatrix e.isFrame f' y i m •
        matForm (f.transition e) A m y) = fun i y => ∑ m, frameMatrix f.isFrame f' y i m • A m y :=
      fun A => funext₂ fun i y => by
        simp only [h1, InstantonFloer.Closed.matForm, Matrix.mul_apply, Finset.smul_sum,
          Finset.sum_smul, smul_smul]
        exact Finset.sum_comm
    refine .loops hf' (fun g y => by rw [h1, h1, hT, ht'.transition_smul ht]) hc hW h
      (v := fun i y => ∑ l, cofactorField e f y i l * v l y) ⟨fun i => ?_, fun i g y => ?_,
        fun A i y => ?_, fun A a i y => ?_⟩
    · exact contMDiff_finsetSum fun l _ => (contMDiff_cofactorField e f i l).mul (hS.contMDiff l)
    · simp only [ht.cofactorField_smul ht', hS.apply_smul]
    · rw [moved_toFun]
      refine (Finset.sum_congr rfl fun l _ => congrArg _ (hS.toFun_eq _ l y)).trans ?_
      simp only [h2, ← mul_smul, ← Finset.sum_smul]
    · rw [moved_deriv]
      refine (Finset.sum_congr rfl fun l _ => congrArg _ (hS.deriv_eq _ _ l y)).trans ?_
      simp only [h2, ← mul_smul, ← Finset.sum_smul]
  | zero =>
    refine .congr .zero (funext fun A => ?_) (funext₂ fun A a => ?_)
    · rw [moved_toFun]
      exact matForm_zero_right _
    · rw [moved_deriv]
      exact matForm_zero_right _
  | add _ _ h h' =>
    refine .congr (.add h h') (funext fun A => ?_) (funext₂ fun A a => ?_)
    · simp only [moved_toFun, SliceTerm.add_toFun, matForm_add]
    · simp only [moved_deriv, SliceTerm.add_deriv, matForm_add]
  | congr _ h1 h2 h =>
    refine .congr h (funext fun A => ?_) (funext₂ fun A a => ?_)
    · rw [moved_toFun, moved_toFun, h1]
    · rw [moved_deriv, moved_deriv, h2]

end FurtherProofs.PropertyP
