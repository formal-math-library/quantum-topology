import Canon.Lemmas.HigherFusion.Ribbon.Framings.Basic
import Canon.Lemmas.HigherFusion.Ribbon.Framings.Straight

/-!
# Straightened frames over parts of the parameters

Let `B` be a family of constructible bundles of manifolds with walls, with a solid framing.
Straightened frames of `B` consist of frames of the manifolds, of homotopies of frames along the
link maps and of a path of matrices to the identity at every point, which takes the frames to the
solid framing and the homotopies away.  They are defined over any set of parameters.

## Main definitions

* `HigherFusion.WalledBundle.FrameData B`: the matrices.
* `HigherFusion.WalledBundle.FrameData.IsStraight D G A`: they are straightened frames for the solid
  framing `G` over the set `A` of parameters.
-/

open Set
open scoped Matrix

noncomputable section

namespace HigherFusion.WalledBundle

open ParameterSpace (cube)
open Region (face lower)

variable {P : ParameterSpace} {n : ℕ} {B : WalledBundle P n}

/-- Matrices for the manifolds, the link maps and the points of a family of constructible
bundles. -/
@[ext]
structure FrameData (B : WalledBundle P n) where
  /-- The frames of the manifolds. -/
  frame : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim →
    Matrix (Fin 3) (Fin (B.unzip j).dim) ℝ
  /-- The homotopies of frames along the link maps. -/
  homotopy : ∀ i j : Fin (n + 1), i ≤ j → (P.prod (cube j)).Points (B.unzip j).dim →
    unitInterval → Matrix (Fin 3) (Fin 3) ℝ
  /-- The paths to the identity. -/
  straight : ∀ j : Fin (n + 1), (P.prod (cube j)).Points (B.unzip j).dim → unitInterval →
    Matrix (Fin 3) (Fin 3) ℝ

/-- Over the set `A` of parameters the matrices are frames of the manifolds, with homotopies of
frames along the link maps, and they are straightened: the paths to the identity take the homotopies
to each other and, at time zero, the frames to the solid framing `G`. -/
structure FrameData.IsStraight (D : B.FrameData) (G : B.SolidFraming) (A : Set P.Point) :
    Prop where
  continuousOn_frame : ∀ j, ContinuousOn (D.frame j) {w ∈ (B.unzip j).space | w.2.1 ∈ A}
  injOn_frame : ∀ j, ∀ w ∈ (B.unzip j).space, w.2.1 ∈ A →
    InjOn (D.frame j w *ᵥ ·) (tangentConeAt ℝ {y | (y, w.2) ∈ (B.unzip j).space} w.1)
  continuousOn_homotopy : ∀ (i j : Fin (n + 1)) (h : i ≤ j), ContinuousOn
    (fun z : (P.prod (cube j)).Points (B.unzip j).dim × unitInterval => D.homotopy i j h z.1 z.2)
    ({w ∈ (B.unzip j).space | w.2.1 ∈ A ∧ w.2.2 ∈ face i j} ×ˢ univ)
  homotopy_zero : ∀ (i j : Fin (n + 1)) (h : i ≤ j), ∀ x ∈ (B.unzip j).tangents, x.1.2.1 ∈ A →
    x.1.2.2 ∈ face i j → ∀ L : (Fin (B.unzip j).dim → ℝ) →L[ℝ] (Fin (B.unzip i).dim → ℝ),
      HasFDerivWithinAt (fun y => B.link i j h (y, x.1.2)) L {y | (y, x.1.2) ∈ (B.unzip j).space}
        x.1.1 → D.frame i (B.link i j h x.1, x.1.2.1, lower h x.1.2.2) *ᵥ L x.2 =
          D.homotopy i j h x.1 0 *ᵥ (D.frame j x.1 *ᵥ x.2)
  homotopy_one : ∀ (i j : Fin (n + 1)) (h : i ≤ j), ∀ w ∈ (B.unzip j).space, w.2.1 ∈ A →
    w.2.2 ∈ face i j → D.homotopy i j h w 1 = 1
  det_homotopy_pos : ∀ (i j : Fin (n + 1)) (h : i ≤ j), ∀ w ∈ (B.unzip j).space, w.2.1 ∈ A →
    w.2.2 ∈ face i j → ∀ t, 0 < t → 0 < (D.homotopy i j h w t).det
  homotopy_refl : ∀ j, ∀ w ∈ (B.unzip j).space, w.2.1 ∈ A → ∀ t, D.homotopy j j le_rfl w t = 1
  homotopy_trans : ∀ (i j k : Fin (n + 1)) (h : i ≤ j) (h' : j ≤ k), ∀ w ∈ (B.unzip k).space,
    w.2.1 ∈ A → w.2.2 ∈ face i k → w.2.2 ∈ face j k → ∀ t,
      D.homotopy i j h (B.link j k h' w, w.2.1, lower h' w.2.2) t * D.homotopy j k h' w t =
        D.homotopy i k (h.trans h') w t
  continuousOn_straight : ∀ j : Fin (n + 1), ContinuousOn
    (fun z : (P.prod (cube j)).Points (B.unzip j).dim × unitInterval => D.straight j z.1 z.2)
    ({w ∈ (B.unzip j).space | w.2.1 ∈ A} ×ˢ univ)
  straight_zero : ∀ j, ∀ x ∈ (B.unzip j).tangents, x.1.2.1 ∈ A →
    D.straight j x.1 0 *ᵥ (D.frame j x.1 *ᵥ x.2) = G.map j x
  straight_one : ∀ j, ∀ w ∈ (B.unzip j).space, w.2.1 ∈ A → D.straight j w 1 = 1
  det_straight_pos : ∀ j, ∀ w ∈ (B.unzip j).space, w.2.1 ∈ A → ∀ t, 0 < t →
    0 < (D.straight j w t).det
  straight_link : ∀ (i j : Fin (n + 1)) (h : i ≤ j), ∀ w ∈ (B.unzip j).space, w.2.1 ∈ A →
    w.2.2 ∈ face i j → ∀ t, D.straight i (B.link i j h w, w.2.1, lower h w.2.2) t *
      D.homotopy i j h w t = D.straight j w t

end HigherFusion.WalledBundle

end
