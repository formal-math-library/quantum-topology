/-
Tubes which differ by the frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Chain
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ReflectedHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Reframing
import Canon.Lemmas.FurtherProofs.PropertyP.UniqueContinuation.TwoNecks

/-!
# Tubes with another frame

Two tubes over the same framed three-manifold, with the same ends and different rotations of the
frame, are isometric.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.isBoundedFunction`: functions of the slices.
* `FurtherProofs.PropertyP.TwistedHalf.IsTube.exists_isReframing`: the isometry.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

section Bounded

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {R : N → Matrix (Fin 4) (Fin 4) ℝ}
  {G : Type*} [Group G] [MulAction G N] [MulAction G M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- The coordinates of a product for all times are smooth. -/
private theorem IsProductPart.contMDiff_coord (h : IsProductPart G f e univ τ R j) :
    ContMDiff (𝓘(ℝ, ℝ).prod J) I ∞ j ∧ ContMDiff I (𝓘(ℝ, ℝ).prod J) ∞ j.symm := by
  have h1 := h.contMDiffOn
  have h2 := h.contMDiffOn_symm
  rw [h.source_eq, univ_prod_univ] at h1
  rw [h.target_eq] at h2
  exact ⟨contMDiffOn_univ.1 h1, contMDiffOn_univ.1 h2⟩

variable [IsManifold J ∞ N] [CompactSpace N]

/-- **Functions of the slices** of a product are bounded with all derivatives. -/
theorem IsProductPart.isBoundedFunction (h : IsProductPart G f e univ τ R j)
    (hf : IsLocalFrameOn J E' ∞ f univ) {r : N → ℝ} (hr : ContMDiff J 𝓘(ℝ) ∞ r) :
    IsBoundedFunction e fun x => r (j.symm x).2 := by
  have hj : ContMDiff I J ∞ fun x => (j.symm x).2 := contMDiff_snd.comp h.contMDiff_coord.2
  refine ⟨hr.comp hj, fun l => ?_⟩
  induction l using List.reverseRecOn generalizing r with
  | nil =>
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hr.continuous.continuousOn
    exact ⟨C.toNNReal, fun x => (hC _ trivial).trans (Real.le_coe_toNNReal C)⟩
  | append_singleton l i ih =>
    have h2 : frameDeriv e i (fun x => r (j.symm x).2) =
        fun x => ∑ k : Fin 3, R (j.symm x).2 k.succ i * frameDeriv f k r (j.symm x).2 := by
      funext x
      obtain ⟨y, hy⟩ := h.exists_eq (mem_univ (τ x))
      have h2 : ∀ p, j.symm (j p) = p := fun p => j.left_inv (h.mem_source (mem_univ _))
      have h3 := h.frameDeriv_comp (p := (τ x, y)) (mem_univ _)
        (((hr.comp hj) _).mdifferentiableAt (by simp)) i
      simp only [Function.comp_apply, h2] at h3
      rw [← hy, h2]
      have h4 : frameDeriv (turnedFrame f R) i (fun p : ℝ × N => r p.2) (τ x, y) =
          ∑ l, R y l i * frameDeriv (cylinderFrame f) l (fun p : ℝ × N => r p.2) (τ x, y) := by
        rw [Manifold.frameDeriv, turnedFrame, map_sum]
        exact Finset.sum_congr rfl fun l _ => map_smul _ _ _
      refine h3.symm.trans (h4.trans ((Fin.sum_univ_succ _).trans ?_))
      simp only [frameDeriv_cylinderFrame_comp_snd hr, Fin.cases_zero, Fin.cases_succ,
        Pi.zero_apply, mul_zero, zero_add]
    obtain ⟨C, hC⟩ := ih (r := fun y => ∑ k : Fin 3, R y k.succ i * frameDeriv f k r y)
      (contMDiff_finsetSum fun k _ => (h.contMDiff_turn _ _).mul
        (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn hf k) hr))
    exact ⟨C, fun x => by simpa [h2] using hC x⟩

end Bounded

namespace TwistedHalf

variable {N K E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [J.Boundaryless] [CompactSpace N] [T2Space N] [TopologicalSpace K]
  [ChartedSpace H' K] [MulAction (Fin 2 → ℤˣ) N] [MulAction (Fin 2 → ℤˣ) K]
  {f : Fin 3 → (y : N) → TangentSpace J y}
  {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c c' : N → ℍ[ℝ]} {φ : ℤˣ → N → K}
  {g : Fin 3 → (y : K) → TangentSpace J y} {B B' : K → Matrix (Fin 4) (Fin 4) ℝ} {b b' : K → ℍ[ℝ]}
  {R : TwistedHalf g B b} {R' : TwistedHalf g B' b'} {τ : R.toPiece → ℝ} {τ' : R'.toPiece → ℝ}
  {w : OpenPartialHomeomorph (ℝ × N) R.toPiece} {w' : OpenPartialHomeomorph (ℝ × N) R'.toPiece}

/-- **Tubes with the same ends** are isometric. -/
theorem IsTube.exists_isReframing (h : R.IsTube f A c φ τ w) (h' : R'.IsTube f A' c' φ τ' w')
    (hf : IsLocalFrameOn J E' ∞ f univ) :
    ∃ (e' : Fin 4 → (x : R.toPiece) → TangentSpace (𝓡 4) x)
      (ψ : R.toPiece ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ R'.toPiece), R.IsReframing R' e' ψ ∧ ∀ p, ψ (w p) = w' p := by
  have hw := h.symm_coord
  have hw' := h'.symm_coord
  have h1 : ∀ x, w (w.symm x) = x := fun x => w.right_inv (h.isProductPart.target_eq ▸ mem_univ _)
  have h1' : ∀ x, w' (w'.symm x) = x := fun x =>
    w'.right_inv (h'.isProductPart.target_eq ▸ mem_univ _)
  obtain ⟨h2, h3⟩ := h.isProductPart.contMDiff_coord
  obtain ⟨h2', h3'⟩ := h'.isProductPart.contMDiff_coord
  let ψ : R.toPiece ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ R'.toPiece :=
    { toFun := fun x => w' (w.symm x)
      invFun := fun x => w (w'.symm x)
      left_inv := fun x => (congrArg w (hw' _)).trans (h1 x)
      right_inv := fun x => (congrArg w' (hw _)).trans (h1' x)
      contMDiff_toFun := h2'.comp h3
      contMDiff_invFun := h2.comp h3' }
  have hψ : ∀ p, ψ (w p) = w' p := fun p => congrArg w' (hw p)
  let Q : R.toPiece → Matrix (Fin 4) (Fin 4) ℝ := fun x =>
    (A' (w.symm x).2).transpose * A (w.symm x).2
  have hQ : ∀ x, Q x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := fun x => by
    obtain ⟨h4, h5⟩ :=
      Matrix.mem_specialOrthogonalGroup_iff.1 (h.isProductPart.turn_mem (w.symm x).2)
    obtain ⟨h4', h5'⟩ :=
      Matrix.mem_specialOrthogonalGroup_iff.1 (h'.isProductPart.turn_mem (w.symm x).2)
    refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff' _ _).2 ?_, ?_⟩
    · rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc (A' _), (Matrix.mem_orthogonalGroup_iff _ _).1 h4', Matrix.one_mul,
        (Matrix.mem_orthogonalGroup_iff' _ _).1 h4]
    · rw [Matrix.det_mul, Matrix.det_transpose, h5, h5', mul_one]
  have hQA : ∀ x, A' (w.symm x).2 * Q x = A (w.symm x).2 := fun x => by
    rw [← Matrix.mul_assoc, (Matrix.mem_orthogonalGroup_iff _ _).1
      (Matrix.mem_specialOrthogonalGroup_iff.1 (h'.isProductPart.turn_mem _)).1, Matrix.one_mul]
  let e' : Fin 4 → (x : R.toPiece) → TangentSpace (𝓡 4) x := fun i x =>
    ∑ k, Q x i k • R.toPiece.frame k x
  have he' : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ e' univ :=
    (isLocalFrameOn_sum_smul R.toPiece.isLocalFrameOn (fun i k => by
      simp only [Q, Matrix.mul_apply, Matrix.transpose_apply]
      exact contMDiff_finsetSum fun l _ => ((h'.isProductPart.contMDiff_turn l i).mul
        (h.isProductPart.contMDiff_turn l k)).comp (contMDiff_snd.comp h3)) fun x => by
          rw [(Matrix.mem_specialOrthogonalGroup_iff.1 (hQ x)).2]
          exact one_pos).1
  have hM : ∀ x, frameMatrix R.toPiece.isLocalFrameOn e' x = Q x := fun x =>
    frameMatrix_eq _ fun _ => rfl
  have h4 : IsProductPart (Fin 2 → ℤˣ) f e' univ τ A' w :=
    { h.isProductPart with
      contMDiff_turn := h'.isProductPart.contMDiff_turn
      turn_mem := h'.isProductPart.turn_mem
      mfderiv_eq := fun p i hp => by
        rw [h.isProductPart.mfderiv_eq p i hp]
        simp only [e', Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        have h5 := hQA (w p)
        rw [hw] at h5
        simp only [← Finset.sum_smul, ← Matrix.mul_apply, h5] }
  have h5 : ∀ x i, mfderiv (𝓡 4) (𝓡 4) ψ x (e' i x) = R'.toPiece.frame i (ψ x) := fun x i => by
    rw [← h1 x, ← h4.mfderiv_turnedFrame (mem_univ _) i, hψ,
      ← h'.isProductPart.mfderiv_turnedFrame (mem_univ _) i]
    have h6 := mfderiv_comp (w.symm x) (ψ.contMDiff.mdifferentiableAt (by simp))
      (h2.mdifferentiableAt (by simp))
    rw [show ψ ∘ w = w' from funext hψ] at h6
    exact (DFunLike.congr_fun h6 _).symm
  have h6 : ∀ (g : Fin 2 → ℤˣ) x, ψ (g • x) = g • ψ x := fun g x => by
    rw [← h1 x, hψ]
    refine (congrArg ψ (h.isProductPart.smul g _ _ (mem_univ _)).symm).trans ?_
    rw [hψ]
    exact h'.isProductPart.smul g _ _ (mem_univ _)
  refine ⟨e', ψ, ⟨⟨⟨h6, h5⟩, fun x => hM x ▸ hQ x⟩, he', ?_, fun i k => ?_, fun hN => ?_,
    fun x => ?_, fun t y ht => ?_, R'.time_nonpos h'.card_eq⟩, hψ⟩
  · refine ⟨R.toPiece.isTwist.contMDiff_smul, R.toPiece.isTwist.eq_one_of_smul_eq,
      fun g i x => ?_, R.toPiece.isTwist.norm_eq_one, R.toPiece.isTwist.mul⟩
    refine (ψ.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp) (g • x)).injective ?_
    have h7 := mfderiv_comp x (ψ.contMDiff.mdifferentiableAt (by simp))
      ((R.toPiece.isTwist.contMDiff_smul g).mdifferentiableAt (by simp))
    have h8 := mfderiv_comp x ((R'.toPiece.isTwist.contMDiff_smul g).mdifferentiableAt (by simp))
      (ψ.contMDiff.mdifferentiableAt (by simp))
    rw [show ψ ∘ (fun x => g • x) = (fun y => g • y) ∘ ψ from funext (h6 g)] at h7
    refine (DFunLike.congr_fun (h7.symm.trans h8) _).trans ((congrArg _ (h5 x i)).trans
      ((R'.toPiece.isTwist.mfderiv_smul g i (ψ x)).trans ?_))
    exact (congrArg (fun y => (R'.toPiece.frame i y : EuclideanSpace ℝ (Fin 4)))
      (h6 g x)).symm.trans (h5 (g • x) i).symm
  · simp only [hM]
    exact h.isProductPart.isBoundedFunction hf (r := fun y => ((A' y).transpose * A y) i k) (by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact contMDiff_finsetSum fun l _ => (h'.isProductPart.contMDiff_turn l i).mul
        (h.isProductPart.contMDiff_turn l k))
  · exact hN.change_frame (h.isProductPart.isNeck hf R.toPiece.isLocalFrameOn isOpen_univ
      ordConnected_univ) (subset_univ _) (h4.isNeck hf he' isOpen_univ ordConnected_univ)
  · obtain ⟨t, y, rfl⟩ := h.coord_surjective x
    rw [hψ, h.neckTime_coord, h'.neckTime_coord]
  · obtain ⟨s, z, rfl⟩ := h.exists_end_eq y
    rw [h.neck_eq s t z ht, h'.neck_eq s t z ht, hψ]

end TwistedHalf

end FurtherProofs.PropertyP
