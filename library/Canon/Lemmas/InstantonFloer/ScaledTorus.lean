/-
Multiples of the coordinate frame of the flat torus.
-/
import Canon.Lemmas.InstantonFloer.ConstantFamily

/-!
# The flat tori of all sizes

* `InstantonFloer.Closed.scaledTorus c`: the frame `c ∂₀, c ∂₁, c ∂₂` for `c > 0`.
-/

open scoped Manifold ContDiff Quaternion
open Set Module MeasureTheory

noncomputable section

namespace InstantonFloer.Closed

/-- The fields `c ∂ᵢ` of the torus form a smooth frame for `c ≠ 0`. -/
theorem isLocalFrameOn_smul_torusFrame {c : ℝ} (hc : c ≠ 0) :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i (x : Manifold.FlatTorus 3) => c • Manifold.FlatTorus.torusFrame i x) univ where
  linearIndependent {x} hx :=
    (Manifold.FlatTorus.isLocalFrameOn_torusFrame.linearIndependent hx).units_smul
      fun _ => Units.mk0 c hc
  generating {x} hx := by
    have h := ((Manifold.FlatTorus.isLocalFrameOn_torusFrame.toBasisAt hx).unitsSMul
      fun _ => Units.mk0 c hc).span_eq
    refine le_of_le_of_eq h.ge (congrArg _ (congrArg range (funext fun i => ?_)))
    rw [Basis.unitsSMul_apply]
    exact congrArg (c • ·)
      (IsLocalFrameOn.toBasisAt_coe Manifold.FlatTorus.isLocalFrameOn_torusFrame hx i)
  contMDiffOn i :=
    (contMDiffOn_const (c := c)).smul_section
      (Manifold.FlatTorus.isLocalFrameOn_torusFrame.contMDiffOn i)

/-- The frame of the torus scaled by a positive number. -/
def scaledTorus (c : ℝ) (hc : 0 < c) : OrientedFrame (Manifold.FlatTorus.orientation 3) where
  toFun i x := c • Manifold.FlatTorus.torusFrame i x
  isFrame := isLocalFrameOn_smul_torusFrame hc.ne'
  positive x := by
    rw [← Manifold.FlatTorus.orientation_torusFrame 3 x]
    simp only [Basis.orientation_reindex]
    congr 1
    refine ((Basis.orientation_eq_iff_det_pos _ _).2 ?_).symm
    have e : ⇑((isLocalFrameOn_smul_torusFrame hc.ne').toBasisAt (mem_univ x)) = fun i =>
        c • Manifold.FlatTorus.isLocalFrameOn_torusFrame.toBasisAt (mem_univ x) i := funext fun i => by
      simp [IsLocalFrameOn.toBasisAt_coe]
    rw [e]
    rw [show (fun i => c • Manifold.FlatTorus.isLocalFrameOn_torusFrame.toBasisAt (mem_univ x) i) =
      fun i => ((Manifold.FlatTorus.isLocalFrameOn_torusFrame.toBasisAt (mem_univ x)).unitsSMul
        fun _ => Units.mk0 c hc.ne') i from funext fun i => by rw [Basis.unitsSMul_apply]; rfl,
      Basis.det_unitsSMul_self]
    exact Finset.prod_pos fun _ _ => hc

end InstantonFloer.Closed
