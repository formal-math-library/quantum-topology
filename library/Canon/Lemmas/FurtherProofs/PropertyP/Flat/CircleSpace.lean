/-
The number of solutions on twisted spaces with an action of the circle.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Invariance
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CircleEnd
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CircleFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CircleHalf
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.DegenerateNumber
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.FlatFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.RelatedNumber
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.TurnedSpace

/-!
# Twisted spaces with an action of the circle

Let the line act on a twisted space, and on its ends by translations.  In another frame, which does
not change the number of solutions up to sign, the space has a parallel field along the circles.  So
the theorems about spaces with a parallel field hold for the given frame.

## Main results

* `FurtherProofs.PropertyP.TwistedSpace.IsCircleSpace.exists_isCircleMotion`: the space with the
  other frame, and its flat connections.
* `FurtherProofs.PropertyP.TwistedSpace.IsCircleSpace.number_ne_zero`: the number of solutions is
  not zero if all flat connections are related to the connection zero.
* `FurtherProofs.PropertyP.TwistedSpace.IsCircleSpace.number_eq_zero`: it is zero if there are
  infinitely many classes of flat connections.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold Manifold.ClosedBall Function InnerProductSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- The Gram–Schmidt process changes nothing if the frames differ by a rotation. -/
theorem frameRotation_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
    {e f : Fin n → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ) {x : M}
    (h : frameMatrix he f x ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    frameRotation he f x = frameMatrix he f x := by
  have h1 : ∀ i j, inner ℝ (frameVectors he f x i) (frameVectors he f x j) =
      (1 : Matrix (Fin n) (Fin n) ℝ) i j := fun i j => by
    rw [← (Matrix.mem_orthogonalGroup_iff _ _).1 h, Matrix.mul_apply, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have h2 := gramSchmidt_of_orthogonal ℝ (f := frameVectors he f x) fun i j hij =>
    (h1 i j).trans (Matrix.one_apply_ne hij)
  have h3 : ∀ i, ‖frameVectors he f x i‖ = 1 := fun i => by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, h1,
      Matrix.one_apply_eq, one_pow]
  ext i j
  rw [frameRotation_apply, gramSchmidtNormed_eq_inv_norm_smul, h2, h3, inv_one, one_smul]
  rfl

/-- The speed on a torus end is positive. -/
theorem TorusEnd.IsCircleEnd.pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {G : Type*} [Group G] [MulAction G M]
    {e : Fin 4 → (x : M) → TangentSpace I x} {Φ : TorusEnd e G} {g : G} {Θ : ℝ → M → M} {ζ : M → ℂ}
    {ℓ : ℝ} (hΦ : Φ.IsCircleEnd Θ ζ ℓ) (h : IsCircleAction I g Θ ζ) : 0 < ℓ := by
  obtain ⟨k, a, rfl, hΘ, -⟩ := hΦ
  refine mul_pos (abs_pos.2 fun ha => ?_) (Φ.length_pos k)
  have h1 := h.angle_apply (1 / 2) (Φ.toFun (1, 0))
  rw [hΘ _ 1 0 one_pos, ha, mul_zero, Pi.single_zero, add_zero,
    show 2 * Real.pi * (1 / 2) = Real.pi by ring, Complex.exp_pi_mul_I, neg_one_mul] at h1
  exact norm_ne_zero_iff.1 (by simp [h.norm_angle]) (self_eq_neg.1 h1)

namespace TwistedSpace.IsCircleSpace

variable {X : TwistedSpace} {γ γ' : Fin 2 → ℤˣ} {Θ : ℝ → X → X} {ζ : X → ℂ} {ℓ : ℝ}
  (h : X.IsCircleSpace γ Θ ζ ℓ) (hX : X.IsConnected)
include h hX

/-- **Another frame.**  The space `Y` is the space `X` with another frame, and `F A` are the
components of the form `A` in this frame. -/
theorem exists_isCircleMotion :
    ∃ (Y : TwistedSpace) (F : (Fin 4 → X → ℍ[ℝ]) → Fin 4 → Y → ℍ[ℝ]) (Ξ : ℝ → Y → Y),
      Y.IsConnected ∧ IsCircleMotion (𝓡 4) Y.frame univ 0 ℓ γ Ξ ∧
      IsParallelField Y.isLocalFrameOn 0 ∧ (∃ ε : ℤˣ, number Y [] = ε * number X []) ∧
      (∀ A, IsFlatConnection X A → IsFlatConnection Y (F A)) ∧
      (∀ B, IsFlatConnection Y B → ∃ A, IsFlatConnection X A ∧ F A = B) ∧
      (∀ A B, IsGaugeEquivalent Y.frame pairTwist (F A) (F B) ↔
        IsGaugeEquivalent X.frame pairTwist A B) ∧
      ∀ A w, IsDoubleGauge X.frame pairTwist w 0 A →
        ∃ w', IsDoubleGauge Y.frame pairTwist w' 0 (F A) := by
  have hℓ : 0 < ℓ := (h.isCircleEnd ⟨0, hX.1⟩).pos h.toIsCircleAction
  obtain ⟨f, hf, ht, hΘ, h0, hζ, hdet, hmat⟩ :=
    h.exists_parallelFrame X.isLocalFrameOn X.isTwist hℓ
  have hend : ∀ k y, ∃ R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ, ∀ t, 0 < t →
      frameMatrix X.isLocalFrameOn f ((X.ends k).toFun (t, y)) = R := fun k y =>
    (h.isCircleEnd k).exists_frameMatrix_eq h.toIsCircleAction hℓ X.isLocalFrameOn hΘ hmat y
  have hO : ∀ x, 0 < X.time x →
      frameMatrix X.isLocalFrameOn f x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := fun x hx => by
    obtain ⟨k, y, hy⟩ := X.isEndSystem.exists_eq x hx
    obtain ⟨R, hR, hR'⟩ := hend k y
    rw [← hy, hR' _ hx]
    exact hR
  let D := frameRotation X.isLocalFrameOn f
  have hpos : ∀ x, frameVectors X.isLocalFrameOn f x ∈ PositiveFrames 4 := fun x =>
    mem_positiveFrames_iff.2 (show 0 < (frameMatrix X.isLocalFrameOn f x).det from hdet x)
  have hDf : ∀ x, 0 < X.time x → D x = frameMatrix X.isLocalFrameOn f x := fun x hx =>
    frameRotation_eq X.isLocalFrameOn (Matrix.mem_specialOrthogonalGroup_iff.1 (hO x hx)).1
  have hD : X.IsEndRotation D :=
    { contMDiff := fun i j x => (contMDiffAt_frameRotation X.isLocalFrameOn
        (fun i => contMDiffOn_univ.1 (hf.contMDiffOn i) x) (hpos x)).2 i j
      mem := fun x => frameRotation_mem X.isLocalFrameOn (hpos x)
      smul := fun g x => by
        have h1 : frameVectors X.isLocalFrameOn f (g • x) = frameVectors X.isLocalFrameOn f x :=
          funext fun i => congrArg (WithLp.toLp 2)
            (congrFun (X.isTwist.frameMatrix_smul ht X.isLocalFrameOn g x) i)
        ext i j
        simp only [D, frameRotation_apply, h1]
      apply_toFun := fun k t y ht => by
        obtain ⟨R, -, hR⟩ := hend k y
        rw [hDf _ ((X.isEndSystem.height k t y ht).symm ▸ ht),
          hDf _ ((X.isEndSystem.height k 1 y one_pos).symm ▸ one_pos), hR t ht, hR 1 one_pos] }
  have hfr : ∀ x : X, 0 < X.time x → ∀ i, ∑ j, D x i j • X.frame j x = f i x := fun x hx i => by
    rw [hDf x hx, sum_frameMatrix_smul]
  let Y := (turned hD).reframe hf ht le_rfl hfr
  have hK : IsCompact {x | X.time x ≤ 0} := X.isEndSystem.isCompact_le 0
  have hO' : ∀ x ∉ {x | X.time x ≤ 0}, frameMatrix X.isLocalFrameOn f x ∈
      Matrix.specialOrthogonalGroup (Fin 4) ℝ := fun x hx => hO x (not_le.1 hx)
  refine ⟨Y, formIn X.isLocalFrameOn f, Θ, ?_, ?_, ?_, ?_, fun A hA => ?_, fun B hB => ?_,
    fun A B => isGaugeEquivalent_formIn_iff hf, fun A w hw => ⟨w, ?_⟩⟩
  · exact hX
  · have h1 := h.isCircleMotion hΘ (inv_ne_zero hℓ.ne') h0
    rwa [inv_inv] at h1
  · exact h.isParallelField hf hΘ (inv_ne_zero hℓ.ne') h0 hζ
  · obtain ⟨ε, hε⟩ := isInvariant_number.part (X := X) (Y := Y) (f := id) hX
      (X.toPiece.isPart_reframe_symm hf ht fun x => ⟨_, hdet x, fun i =>
        (sum_frameMatrix_smul X.isLocalFrameOn f i x).symm⟩) surjective_id
      ⟨_, hK, fun x hx => ⟨frameMatrix hf X.frame x, frameMatrix_symm_mem hf (hO' x hx), fun i =>
        (DFunLike.congr_fun (mfderiv_id (M := X)) (X.frame i x)).trans
          (sum_frameMatrix_smul hf X.frame i x).symm⟩⟩
    exact ⟨ε, hε [] [] .nil .nil⟩
  · exact
    { isConnection := hA.isConnection.formIn X.isTwist ht X.isLocalFrameOn hf
      exists_norm_le := exists_norm_formIn_le X.isLocalFrameOn hf hK hO' hA.exists_norm_le
      curvature_eq_zero := fun i j x => curvature_formIn_eq_zero hf hA.isConnection
        (fun i j => hA.curvature_eq_zero i j x) i j
      hasTrivialEnds := hasTrivialEnds_formIn X.isLocalFrameOn hf hK hO' hA.hasTrivialEnds
        X.isEndSystem.isCompact_le Y.isEndSystem.contMDiff.continuous }
  · have hO'' : ∀ x ∉ {x | X.time x ≤ 0}, frameMatrix hf X.frame x ∈
        Matrix.specialOrthogonalGroup (Fin 4) ℝ := fun x hx => frameMatrix_symm_mem hf (hO' x hx)
    exact ⟨formIn hf X.frame B,
      { isConnection := hB.isConnection.formIn ht X.isTwist hf X.isLocalFrameOn
        exists_norm_le := exists_norm_formIn_le hf X.isLocalFrameOn hK hO'' hB.exists_norm_le
        curvature_eq_zero := fun i j x => curvature_formIn_eq_zero X.isLocalFrameOn hB.isConnection
          (fun i j => hB.curvature_eq_zero i j x) i j
        hasTrivialEnds := hasTrivialEnds_formIn hf X.isLocalFrameOn hK hO'' hB.hasTrivialEnds
          Y.isEndSystem.isCompact_le X.isEndSystem.contMDiff.continuous },
      formIn_formIn X.isLocalFrameOn hf B⟩
  · have h1 : formIn X.isLocalFrameOn f 0 = 0 := funext₂ fun i x => by simp [formIn]
    have h2 := hw.formIn (f := f) (he := X.isLocalFrameOn)
    rwa [h1] at h2

/-- **The number is not zero** if double-valued gauge transformations carry the connection zero to
all flat connections with trivial ends. -/
theorem number_ne_zero (hγ : pairTwist γ' * pairTwist γ = -(pairTwist γ * pairTwist γ'))
    (H : ∀ A, IsFlatConnection X A → ∃ w, IsDoubleGauge X.frame pairTwist w 0 A) :
    number X [] ≠ 0 := fun h0 => by
  obtain ⟨Y, F, Ξ, hY, hm, hp, ⟨ε, hε⟩, -, hF, -, hw⟩ := h.exists_isCircleMotion hX
  refine hm.number_ne_zero hY hp hγ (fun B hB => ?_) (by rw [hε, h0, mul_zero])
  obtain ⟨A, hA, rfl⟩ := hF B hB
  obtain ⟨w, hw'⟩ := H A hA
  exact hw A w hw'

/-- **The number is zero** if there are infinitely many classes of flat connections with trivial
ends. -/
theorem number_eq_zero (hγ : pairTwist γ' * pairTwist γ = -(pairTwist γ * pairTwist γ'))
    {κ : Type*} [Infinite κ] {B : κ → Fin 4 → X → ℍ[ℝ]} (hB : ∀ k, IsFlatConnection X (B k))
    (hB' : ∀ k l, IsGaugeEquivalent X.frame pairTwist (B k) (B l) → k = l) : number X [] = 0 := by
  obtain ⟨Y, F, Ξ, hY, hm, hp, ⟨ε, hε⟩, hF, -, hg, -⟩ := h.exists_isCircleMotion hX
  have h0 := hm.number_eq_zero hY hp hγ (fun k => hF _ (hB k)) fun k l hkl =>
    hB' k l ((hg _ _).1 hkl)
  exact (mul_eq_zero.1 (hε.symm.trans h0)).resolve_left ε.ne_zero

end TwistedSpace.IsCircleSpace

end FurtherProofs.PropertyP
