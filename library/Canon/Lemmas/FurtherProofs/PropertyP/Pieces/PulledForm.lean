/-
Connections pulled back along parts of pieces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Place
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Turn
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Pullback
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.FrameMap
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PullbackFrame

/-!
# Connections on parts of pieces

A connection on a piece gives one on each part of it, with the components in the frame of the part.

## Main definitions

* `FurtherProofs.PropertyP.Piece.pulledForm f A`: the pull-back of the one-form `A`.

## Main results

* `FurtherProofs.PropertyP.Piece.pulledForm_comp`: two maps.
* `FurtherProofs.PropertyP.Piece.gaugeTransform_pulledForm`: gauge transformations.
* `FurtherProofs.PropertyP.Piece.IsPart.isConnection_pulledForm`: connections.
* `FurtherProofs.PropertyP.Piece.IsPart.curvature_pulledForm_eq_zero`: flat connections.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP.Piece

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y Z : Piece G q} {f : X → Y} {x : X}
  {A : Fin 4 → Y → ℍ[ℝ]}

/-- The components in the frame of `X` of the pull-back of a one-form on `Y`. -/
def pulledForm (f : X → Y) (A : Fin 4 → Y → ℍ[ℝ]) (i : Fin 4) (x : X) : ℍ[ℝ] :=
  ofFrameMap Y.isLocalFrameOn A (f x) (mfderiv (𝓡 4) (𝓡 4) f x (X.frame i x))

/-- The components from the differential in the two frames. -/
theorem pulledForm_eq_sum {i : Fin 4} {c : Fin 4 → ℝ}
    (h : mfderiv (𝓡 4) (𝓡 4) f x (X.frame i x) = ∑ j, c j • Y.frame j (f x)) :
    pulledForm f A i x = ∑ j, c j • A j (f x) := by
  show ∑ j, Y.isLocalFrameOn.coeff j (f x) _ • A j (f x) = _
  rw [h]
  exact Finset.sum_congr rfl fun j _ => by rw [Y.isLocalFrameOn.coeff_sum_smul (mem_univ (f x)) c j]

/-- Where the frames correspond, the components are the same. -/
theorem pulledForm_eq {i : Fin 4} (h : mfderiv (𝓡 4) (𝓡 4) f x (X.frame i x) = Y.frame i (f x)) :
    pulledForm f A i x = A i (f x) := by
  rw [pulledForm_eq_sum (c := Pi.single i 1) (h.trans (by simp [Pi.single_apply]))]
  simp [Pi.single_apply]

/-- The pull-back on a tangent vector. -/
theorem ofFrameMap_pulledForm (v : EuclideanSpace ℝ (Fin 4)) :
    ofFrameMap X.isLocalFrameOn (pulledForm f A) x v =
      ofFrameMap Y.isLocalFrameOn A (f x) (mfderiv (𝓡 4) (𝓡 4) f x v) := by
  let T : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℍ[ℝ] := (ofFrameMap Y.isLocalFrameOn A (f x)).comp
    (mfderiv (𝓡 4) (𝓡 4) f x).toLinearMap
  show ∑ j, X.isLocalFrameOn.coeff j x v • T (X.frame j x) = T v
  refine Eq.trans ?_ (congrArg T (eq_sum_coeff X.isLocalFrameOn (x := x) v)).symm
  refine Eq.trans ?_ (map_sum T _ _).symm
  exact Finset.sum_congr rfl fun j _ => (map_smul T _ _).symm

/-- **The pull-back along two maps.** -/
theorem pulledForm_comp {g : Y → Z} {A : Fin 4 → Z → ℍ[ℝ]}
    (hg : MDifferentiableAt (𝓡 4) (𝓡 4) g (f x)) (hf : MDifferentiableAt (𝓡 4) (𝓡 4) f x)
    (i : Fin 4) : pulledForm (g ∘ f) A i x = pulledForm f (pulledForm g A) i x :=
  (congrArg (ofFrameMap Z.isLocalFrameOn A (g (f x))) (mfderiv_comp_apply x hg hf _)).trans
    (ofFrameMap_pulledForm _).symm

/-- **Gauge transformations** are pulled back as functions. -/
theorem gaugeTransform_pulledForm {u : Y → ℍ[ℝ]} (hf : MDifferentiableAt (𝓡 4) (𝓡 4) f x)
    (hu : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) u (f x)) (i : Fin 4) :
    gaugeTransform X.frame (fun x => u (f x)) (pulledForm f A) i x =
      pulledForm f (gaugeTransform Y.frame u A) i x := by
  have h1 : frameDeriv X.frame i (fun x => u (f x)) x = ∑ j, Y.isLocalFrameOn.coeff j (f x)
      (mfderiv (𝓡 4) (𝓡 4) f x (X.frame i x)) • frameDeriv Y.frame j u (f x) := by
    refine (mfderiv_comp_apply x hu hf _).trans ?_
    refine (congrArg (mfderiv (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) u (f x)) (eq_sum_coeff Y.isLocalFrameOn _)).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
  have h2 (A) : pulledForm f A i x = ∑ j, Y.isLocalFrameOn.coeff j (f x)
      (mfderiv (𝓡 4) (𝓡 4) f x (X.frame i x)) • A j (f x) := rfl
  simp only [gaugeTransform, h1, h2, smul_add, Finset.sum_add_distrib, Finset.mul_sum,
    Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

namespace IsPart

variable (hf : IsPart f)
include hf

/-- The pull-back in a second frame. -/
private theorem exists_frame : ∃ (e : Fin 4 → (x : X) → TangentSpace (𝓡 4) x)
    (he : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ e univ),
    (∀ x i, mfderiv (𝓡 4) (𝓡 4) f x (e i x) = Y.frame i (f x)) ∧
      ∀ A, pulledForm f A = formIn he X.frame fun i x => A i (f x) := by
  have h1 := fun k => mfderiv_mpullback hf.isLocalDiffeomorph (Y.frame k)
  refine ⟨_, isLocalFrameOn_mpullback hf.isLocalDiffeomorph Y.isLocalFrameOn, fun x i => h1 i x,
    fun A => funext₂ fun i x => ?_⟩
  refine pulledForm_eq_sum ?_
  refine (congrArg (mfderiv (𝓡 4) (𝓡 4) f x) (sum_frameMatrix_smul
    (isLocalFrameOn_mpullback hf.isLocalDiffeomorph Y.isLocalFrameOn) X.frame i x).symm).trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [_root_.map_smul, h1]

/-- **Connections** are pulled back to connections. -/
theorem isConnection_pulledForm (hA : IsConnection (𝓡 4) q A) :
    IsConnection (𝓡 4) q (pulledForm f A) := fun i => by
  refine ⟨?_, fun x => ?_, fun g x => ?_⟩
  · obtain ⟨e, he, -, h1⟩ := hf.exists_frame
    rw [h1]
    exact contMDiff_finsetSum fun j _ => (contMDiff_frameMatrix he X.isLocalFrameOn i j).smul
      ((hA j).1.comp hf.contMDiff)
  · refine Finset.sum_induction _ (fun z : ℍ[ℝ] => z.re = 0) (fun a b ha hb => by simp [ha, hb]) rfl
      fun j _ => ?_
    simp [(hA j).2.1]
  · have h1 : mfderiv (𝓡 4) (𝓡 4) f (g • x) (X.frame i (g • x)) =
        ∑ j, Y.isLocalFrameOn.coeff j (f x) (mfderiv (𝓡 4) (𝓡 4) f x (X.frame i x)) •
          Y.frame j (f (g • x)) := by
      have hfd : ∀ x, MDifferentiableAt (𝓡 4) (𝓡 4) f x := hf.contMDiff.mdifferentiable (by simp)
      have h1 : mfderiv (𝓡 4) (𝓡 4) f (g • x) (mfderiv (𝓡 4) (𝓡 4) (g • ·) x (X.frame i x)) =
          mfderiv (𝓡 4) (𝓡 4) (g • ·) (f x) (mfderiv (𝓡 4) (𝓡 4) f x (X.frame i x)) := by
        rw [← mfderiv_comp_apply x (hfd _) ((X.isTwist.contMDiff_smul g).mdifferentiableAt
          (by simp)), ← mfderiv_comp_apply x ((Y.isTwist.contMDiff_smul g).mdifferentiableAt
          (by simp)) (hfd x)]
        exact congrArg (fun F : X → Y =>
          (mfderiv (𝓡 4) (𝓡 4) F x (X.frame i x) : EuclideanSpace ℝ (Fin 4)))
          (funext (hf.map_smul g))
      rw [X.isTwist.mfderiv_smul] at h1
      refine h1.trans ?_
      refine (congrArg _ (eq_sum_coeff Y.isLocalFrameOn _)).trans ((map_sum _ _ _).trans ?_)
      refine Finset.sum_congr rfl fun j _ => (_root_.map_smul _ _ _).trans ?_
      have h2 : (Y.frame j (g • f x) : EuclideanSpace ℝ (Fin 4)) = Y.frame j (f (g • x)) :=
        congrArg (fun y => (Y.frame j y : EuclideanSpace ℝ (Fin 4))) (hf.map_smul g x).symm
      exact congrArg (_ • ·) ((Y.isTwist.mfderiv_smul g j (f x)).trans h2)
    rw [pulledForm_eq_sum h1]
    show _ = q g * (∑ j, _ • A j (f x)) * (q g)⁻¹
    simp only [hf.map_smul, (hA _).2.2 g, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc]

/-- **Flat connections** are pulled back to flat connections. -/
theorem curvature_pulledForm_eq_zero (hA : IsConnection (𝓡 4) q A)
    (h : ∀ i j, curvature Y.isLocalFrameOn A i j (f x) = 0) (i j : Fin 4) :
    curvature X.isLocalFrameOn (pulledForm f A) i j x = 0 := by
  obtain ⟨e, he, hef, h1⟩ := hf.exists_frame
  have hAd : ∀ i, MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) (A i) (f x) := fun i =>
    (hA i).1.mdifferentiableAt (by simp)
  rw [h1, curvature_formIn (A := fun i x => A i (f x)) fun i =>
    (hAd i).comp x (hf.contMDiff.mdifferentiableAt (by simp))]
  simp [rotated, curvature_eq_of_mfderiv Y.isLocalFrameOn he hf.contMDiff hef hAd, h]

end IsPart

end FurtherProofs.PropertyP.Piece
