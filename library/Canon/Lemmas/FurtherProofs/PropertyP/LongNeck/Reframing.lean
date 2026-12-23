/-
Halves of twisted spaces which differ by the frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.CoordinateDuality
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.Charge
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LateHalf

/-!
# Halves with another frame

Two halves of twisted spaces without torus ends, which have the same slices on the neck, may be
isometric though the frames differ by rotations.  Then the connections correspond, and they have the
same slices.

## Main definition

* `FurtherProofs.PropertyP.TwistedHalf.IsReframing`: isometries of halves with the same slices.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsReframing.productForm_push`: the same slices.
* `FurtherProofs.PropertyP.TwistedHalf.IsReframing.isAsymptotic_push_iff`: the same limits.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold Filter
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- **Rotations act on self-dual forms** by a homomorphism. -/
theorem selfDualTurn_mul {R R' : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hR' : R' ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) :
    selfDualTurn (R * R') = selfDualTurn R * selfDualTurn R' := by
  ext i j
  set F : Fin 4 → Fin 4 → ℝ := fun a b =>
    Pi.single (M := fun _ => ℝ) 0 1 a * Pi.single (M := fun _ => ℝ) j.succ 1 b -
      Pi.single (M := fun _ => ℝ) 0 1 b * Pi.single (M := fun _ => ℝ) j.succ 1 a
  have hF : ∀ a b, F a b = -F b a := fun a b => (neg_sub _ _).symm
  have h1 : ∀ k, selfDual F k = Pi.single (M := fun _ => ℝ) j 1 k := fun k => by
    simp [selfDual, F, Pi.single_apply]
  have h2 : ∀ a b, rotated R' F a b = -rotated R' F b a := fun a b => by
    simp only [rotated, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hF l k, smul_neg, mul_comm]
  have h3 := selfDual_rotated_eq (mul_mem hR hR') hF i
  rw [← rotated_rotated, selfDual_rotated_eq hR h2] at h3
  simp only [selfDual_rotated_eq hR' hF, h1, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h3
  rw [Matrix.mul_apply]
  exact h3.symm

namespace TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c c' : N → ℍ[ℝ]}

/-- The isometry `φ` carries the half `L` to the half `L'`, which has the same slices on the neck
and no torus ends.  The frame of `L'` comes from the frame `e'`, which is bounded in that of `L` and
has the same necks. -/
structure IsReframing (L : TwistedHalf f A c) (L' : TwistedHalf f A' c')
    (e' : Fin 4 → (x : L.toPiece) → TangentSpace (𝓡 4) x)
    (φ : L.toPiece ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ L'.toPiece) : Prop
    extends IsIsometry (Fin 2 → ℤˣ) L.toPiece.isLocalFrameOn e' L'.toPiece.frame φ where
  isLocalFrameOn : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ e' univ
  isTwist : IsTwist e' pairTwist
  isBoundedFunction (i j : Fin 4) : IsBoundedFunction L.toPiece.frame fun x =>
    frameMatrix L.toPiece.isLocalFrameOn e' x i j
  isNeck {t : L.toPiece → ℝ} {Z : Set L.toPiece} {T : Set ℝ} :
    IsNeck L.toPiece.isLocalFrameOn t Z T → IsNeck isLocalFrameOn t Z T
  neckTime_eq (x : L.toPiece) : L'.neckTime (φ x) = L.neckTime x
  apply_neck (t : ℝ) (y : N) : 0 < t → φ (L.neck (t, y)) = L'.neck (t, y)
  time_nonpos (y : L'.toPiece) : L'.time y ≤ 0

namespace IsReframing

variable {L : TwistedHalf f A c} {L' : TwistedHalf f A' c'}
  {e' : Fin 4 → (x : L.toPiece) → TangentSpace (𝓡 4) x} {φ : L.toPiece ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ L'.toPiece}
  (h : L.IsReframing L' e' φ)

include h

/-- The frames on the neck. -/
theorem frameMatrix_neck {t : ℝ} (ht : 0 < t) (y : N) :
    frameMatrix L.toPiece.isLocalFrameOn e' (L.neck (t, y)) = (A' y).transpose * A y := by
  have h1 : φ ∘ L.neck =ᶠ[𝓝 (t, y)] L'.neck := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
      (show (0 : ℝ) < (t, y).1 from ht)] with p hp using h.apply_neck p.1 p.2 hp
  refine frameMatrix_eq _ fun i => (φ.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp)
    (L.neck (t, y))).injective ?_
  refine (h.mfderiv_eq _ i).trans ?_
  rw [h.apply_neck t y ht, ← L'.isProductEnd.mfderiv_turnedFrame (p := (t, y)) ht i]
  refine (DFunLike.congr_fun (h1.mfderiv_eq (I := 𝓘(ℝ, ℝ).prod J) (I' := 𝓡 4)) _).symm.trans ?_
  refine (mfderiv_comp_apply (t, y) (φ.contMDiff.mdifferentiableAt (by simp))
    ((L.isProductEnd.contMDiffAt (p := (t, y)) ht).mdifferentiableAt (by simp)) _).trans
      (congrArg (mfderiv (𝓡 4) (𝓡 4) φ (L.neck (t, y))) ?_)
  simp only [turnedFrame, map_sum, map_smul, L.isProductEnd.mfderiv_eq (t, y) _ ht,
    Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

private theorem mul_frameMatrix {t : ℝ} (ht : 0 < t) (y : N) :
    A' y * frameMatrix L.toPiece.isLocalFrameOn e' (L.neck (t, y)) = A y := by
  rw [h.frameMatrix_neck ht, ← mul_assoc, (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 (L'.isProductEnd.turn_mem y)).1, one_mul]

/-- The image of a self-dual form on the neck. -/
theorem sum_selfDualTurn_mul {t : ℝ} (ht : 0 < t) (y : N) (w : Fin 3 → ℍ[ℝ]) (i : Fin 3) :
    ∑ k, selfDualTurn (A' y) i k • ∑ l, selfDualTurn (frameMatrix L.toPiece.isLocalFrameOn e'
      (L.neck (t, y))) k l • w l = ∑ k, selfDualTurn (A y) i k • w k := by
  have h1 := selfDualTurn_mul (L'.isProductEnd.turn_mem y) (h.mem (L.neck (t, y)))
  rw [h.mul_frameMatrix ht] at h1
  simp only [h1, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
  exact Finset.sum_comm

/-- **The slices of the image of a connection.** -/
theorem productForm_push (B : Fin 4 → L.toPiece → ℍ[ℝ]) (i : Fin 4) {t : ℝ} (ht : 0 < t) (y : N) :
    productForm A' L'.neck (pushForm L.toPiece.isLocalFrameOn e' φ B) i (t, y) =
      productForm A L.neck B i (t, y) := by
  simp only [productForm, ← h.apply_neck t y ht, pushForm_apply, formIn, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply, h.mul_frameMatrix ht]

theorem sliceForm_push (B : Fin 4 → L.toPiece → ℍ[ℝ]) {t : ℝ} (ht : 0 < t) :
    sliceForm A' L'.neck (pushForm L.toPiece.isLocalFrameOn e' φ B) t = sliceForm A L.neck B t :=
  funext₂ fun i y => h.productForm_push B i.succ ht y

section Later

variable [Nonempty N] {b b' : ℝ≥0} {t : ℝ} (ht : 0 < t) (y : N)

include ht

/-- The neck of each half may start later. -/
theorem apply_later_neck :
    φ ((L.later b).neck (t + (b' - b), y)) = (L'.later b').neck (t, y) := by
  rw [later_neck, later_neck, ← h.apply_neck _ y (by positivity),
    show t + (b' - b) + 2 + b = t + 2 + b' by ring]

theorem productForm_later_push (B : Fin 4 → L.toPiece → ℍ[ℝ]) (i : Fin 4) :
    productForm A' (L'.later b').neck (pushForm L.toPiece.isLocalFrameOn e' φ B) i (t, y) =
      productForm A (L.later b).neck B i (t + (b' - b), y) := by
  have h1 := h.productForm_push B i (t := t + 2 + b') (by positivity) y
  simp only [productForm] at h1 ⊢
  rwa [later_neck, later_neck, show t + (b' - b) + 2 + b = t + 2 + b' by ring]

end Later

variable [FiniteDimensional ℝ E'] [IsManifold J ∞ N] {hf : IsLocalFrameOn J E' ∞ f univ}
  {B : Fin 4 → L.toPiece → ℍ[ℝ]}

/-- The slices near a connection. -/
theorem isNearSlice_push_iff (hB : IsConnection (𝓡 4) pairTwist B) {X : Fin 3 → N → ℍ[ℝ]} {t : ℝ}
    (ht : 0 < t) {ε : ℝ} : IsNearSlice pairTwist hf (productForm A' L'.neck
      (pushForm L.toPiece.isLocalFrameOn e' φ B)) X t ε ↔
        IsNearSlice pairTwist hf (productForm A L.neck B) X t ε := by
  have hB' := h.isConnection_pushForm (he := L.toPiece.isLocalFrameOn) L.toPiece.isTwist h.isTwist
    h.isLocalFrameOn hB
  have h2 : ∀ y, energyDensity (isLocalFrameOn_cylinderFrame hf) (productForm A' L'.neck
      (pushForm L.toPiece.isLocalFrameOn e' φ B)) (t, y) = energyDensity
        (isLocalFrameOn_cylinderFrame hf) (productForm A L.neck B) (t, y) := fun y => by
    rw [L'.isProductEnd.energyDensity_productForm hf L'.toPiece.isLocalFrameOn ht
      fun i => (hB' i).1.mdifferentiable (by simp) _,
      L.isProductEnd.energyDensity_productForm hf L.toPiece.isLocalFrameOn ht
        fun i => (hB i).1.mdifferentiable (by simp) _, ← h.apply_neck t y ht]
    exact h.energyDensity_pushForm h.isLocalFrameOn (fun i => (hB i).1) _
  constructor <;> rintro ⟨h3, h4⟩
  · exact ⟨by simpa only [h.productForm_push _ _ ht] using h3, fun y => h2 y ▸ h4 y⟩
  · exact ⟨by simpa only [h.productForm_push _ _ ht] using h3, fun y => (h2 y).symm ▸ h4 y⟩

/-- **The limits of the image of a connection.** -/
theorem isAsymptotic_push_iff (hB : IsConnection (𝓡 4) pairTwist B) {X : Fin 3 → N → ℍ[ℝ]} :
    IsAsymptotic pairTwist hf A' L'.neck (pushForm L.toPiece.isLocalFrameOn e' φ B) X ↔
      IsAsymptotic pairTwist hf A L.neck B X :=
  forall₂_congr fun _ _ => exists_congr fun _ => and_congr_right fun ha => forall₂_congr fun _ ht =>
    h.isNearSlice_push_iff hB (ha.trans_le ht)

end IsReframing

end TwistedHalf

end FurtherProofs.PropertyP
