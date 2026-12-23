/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.PointTwisting.Line
import Canon.Lemmas.FurtherProofs.PushForward.PointTwisting.TensorSection

/-!
# The tensor product with a line at a point

## Main results

* `KTheory.CompactOperatorBundle.Pairing.isMatrixEquivariant_lineHom`: the tensor product with the
  entries of an idempotent of rank one is an equivariant map to matrices over a corner.
-/

open InnerProductSpace

noncomputable section

namespace KTheory.CompactOperatorBundle.Pairing

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}
  (μ : Pairing τ₁ τ₂ τ f)

variable {q : P₂} {π : G →* unitary (H₂ →L[ℂ] H₂)} {κ : Type*} [Fintype κ]
  [DecidableEq κ] {ρ : G →* Matrix κ κ ℂ} {e : Matrix κ κ (Unitization ℂ τ₂.sectionAlgebra)}
  {w v : κ → H₂}

/-- The value at a frame of the tensor product with an entry of a line. -/
theorem tensorSection_line (hf : IsHomeomorph f.1) (h : τ₂.IsTrivialLine q π ρ e w v)
    (a : τ₁.Sections) (n m : κ) (p : P₁) :
    μ.tensorSection hf a (e n m).snd (μ.frame p q) =
      μ.left (a p) * μ.right (rankOne ℂ (w n) (v m)) :=
  (μ.tensorSection_frame hf a (e n m).snd p q).trans
    (congrArg (fun T => μ.left (a p) * μ.right T) (h.snd_apply n m))

/-- The tensor product with a line lies in the corner of a subspace that contains its vectors. -/
theorem tensorSection_line_mem (hf : IsHomeomorph f.1) (h : τ₂.IsTrivialLine q π ρ e w v)
    {V : FiniteInvariant ((unitary (H₂ →L[ℂ] H₂)).subtype.comp π)} (hV : ∀ n, w n ∈ V.1 ∧ v n ∈ V.1)
    (a : τ₁.Sections) (n m : κ) : μ.tensorSection hf a (e n m).snd ∈ μ.corner q V := by
  refine μ.mem_corner.2 fun p => ?_
  rw [μ.tensorSection_line hf h]
  have hw : V.1.starProjection * rankOne ℂ (w n) (v m) = rankOne ℂ (w n) (v m) := by
    rw [ContinuousLinearMap.mul_def, comp_rankOne,
      Submodule.starProjection_eq_self_iff.2 (hV n).1]
  have hv : rankOne ℂ (w n) (v m) * V.1.starProjection = rankOne ℂ (w n) (v m) := by
    rw [ContinuousLinearMap.mul_def, rankOne_comp, ← ContinuousLinearMap.star_eq_adjoint,
      (isSelfAdjoint_starProjection V.1).star_eq, Submodule.starProjection_eq_self_iff.2 (hV m).2]
  constructor
  · rw [← mul_assoc, ← (μ.commute_left_right _ _).eq, mul_assoc, ← map_mul, hw]
  · rw [mul_assoc, ← map_mul, hv]

/-- The tensor product with an entry of a line, in a corner. -/
def lineSection (hf : IsHomeomorph f.1) (h : τ₂.IsTrivialLine q π ρ e w v)
    {V : FiniteInvariant ((unitary (H₂ →L[ℂ] H₂)).subtype.comp π)}
    (hV : ∀ n, w n ∈ V.1 ∧ v n ∈ V.1) (n m : κ) (a : τ₁.Sections) : μ.corner q V :=
  ⟨μ.tensorSection hf a (e n m).snd, μ.tensorSection_line_mem hf h hV a n m⟩

section Hom

variable (hf : IsHomeomorph f.1) (h : τ₂.IsTrivialLine q π ρ e w v)
  {V : FiniteInvariant ((unitary (H₂ →L[ℂ] H₂)).subtype.comp π)} (hV : ∀ n, w n ∈ V.1 ∧ v n ∈ V.1)

/-- The values of the tensor product with an entry of a line. -/
theorem lineSection_frame (n m : κ) (a : τ₁.Sections) (p : P₁) :
    (μ.lineSection hf h hV n m a : τ.Sections) (μ.frame p q) =
      μ.left (a p) * μ.right (rankOne ℂ (w n) (v m)) :=
  μ.tensorSection_line hf h a n m p

variable [Subsingleton X₂]

/-- The sum over the products of entries of a line is an entry. -/
theorem lineSection_mul (n m : κ) (a a' : τ₁.Sections) :
    μ.lineSection hf h hV n m (a * a') =
      ∑ k, μ.lineSection hf h hV n k a * μ.lineSection hf h hV k m a' :=
  Subtype.ext (μ.eq_of_frame_eq hf.surjective q fun p => by
    refine (μ.lineSection_frame hf h hV n m _ p).trans (Eq.trans ?_
      (map_sum ((τ.frameEval (μ.frame p q)).comp
        (NonUnitalSubalgebraClass.subtype (μ.corner q V))) _ _).symm)
    have hk : ∀ k, μ.left (a p) * μ.right (rankOne ℂ (w n) (v k)) *
        (μ.left (a' p) * μ.right (rankOne ℂ (w k) (v m))) =
        inner ℂ (v k) (w k) • (μ.left (a p * a' p) * μ.right (rankOne ℂ (w n) (v m))) := fun k => by
      rw [(μ.commute_left_right (a' p) (rankOne ℂ (w n) (v k))).symm.mul_mul_mul_comm, ← map_mul,
        ← map_mul, ContinuousLinearMap.mul_def (rankOne ℂ (w n) (v k)), rankOne_comp_rankOne,
        map_smul, mul_smul_comm]
    calc μ.left (a p * a' p) * μ.right (rankOne ℂ (w n) (v m)) =
          ∑ k, inner ℂ (v k) (w k) • (μ.left (a p * a' p) * μ.right (rankOne ℂ (w n) (v m))) := by
          rw [← Finset.sum_smul, h.sum_inner, one_smul]
      _ = _ := Finset.sum_congr rfl fun k _ => (hk k).symm.trans (congrArg₂ (· * ·)
          (μ.lineSection_frame hf h hV n k a p) (μ.lineSection_frame hf h hV k m a' p)).symm)

/-- The tensor product with a line, as a map to matrices over a corner. -/
def lineHom : τ₁.Sections →ₙₐ[ℂ] Matrix κ κ (Unitization ℂ (μ.corner q V)) where
  toFun a := Matrix.of fun n m => (μ.lineSection hf h hV n m a : Unitization ℂ (μ.corner q V))
  map_smul' z a := Matrix.ext fun n m => by
    have ht : μ.lineSection hf h hV n m (z • a) = z • μ.lineSection hf h hV n m a :=
      Subtype.ext (μ.eq_of_frame_eq hf.surjective q fun p =>
        (μ.lineSection_frame hf h hV n m _ p).trans (Eq.trans (by simp)
          (congrArg (z • ·) (μ.lineSection_frame hf h hV n m a p)).symm))
    exact (congrArg Unitization.inr ht).trans (Unitization.inr_smul ℂ z _)
  map_zero' := Matrix.ext fun n m => by
    have ht : μ.lineSection hf h hV n m 0 = 0 :=
      Subtype.ext (μ.eq_of_frame_eq hf.surjective q fun p =>
        (μ.lineSection_frame hf h hV n m _ p).trans (by simp))
    exact (congrArg Unitization.inr ht).trans (Unitization.inr_zero ℂ)
  map_add' a a' := Matrix.ext fun n m => by
    have ht : μ.lineSection hf h hV n m (a + a') =
        μ.lineSection hf h hV n m a + μ.lineSection hf h hV n m a' :=
      Subtype.ext (μ.eq_of_frame_eq hf.surjective q fun p =>
        (μ.lineSection_frame hf h hV n m _ p).trans (Eq.trans (by simp [add_mul])
          (congrArg₂ (· + ·) (μ.lineSection_frame hf h hV n m a p)
            (μ.lineSection_frame hf h hV n m a' p)).symm))
    exact (congrArg Unitization.inr ht).trans (Unitization.inr_add ℂ _ _)
  map_mul' a a' := Matrix.ext fun n m => by
    rw [Matrix.mul_apply]
    refine (congrArg Unitization.inr (μ.lineSection_mul hf h hV n m a a')).trans
      ((map_sum (Unitization.inrNonUnitalAlgHom ℂ (μ.corner q V)) _ _).trans ?_)
    exact Finset.sum_congr rfl fun k _ => Unitization.inr_mul ℂ _ _

variable [IsTopologicalGroup G] [CompactSpace G]

/-- The translates of the tensor products with the entries of a line. -/
theorem sum_smul_lineSection (g : G) (n m : κ) (a : τ₁.Sections) :
    ∑ k, ρ g n k • (μ.cornerAction h.smul_frame V).toFun g (μ.lineSection hf h hV k m a) =
      ∑ k, ρ g k m • μ.lineSection hf h hV n k (τ₁.sectionsAction.toFun g a) :=
  Subtype.ext (μ.eq_of_frame_eq hf.surjective q fun p => by
    have hs := fun (s : κ → μ.corner q V) => map_sum ((τ.frameEval (μ.frame p q)).comp
      (NonUnitalSubalgebraClass.subtype (μ.corner q V))) s Finset.univ
    refine (hs _).trans (Eq.trans ?_ (hs _).symm)
    have hl : ∀ k, (τ.sectionsTranslate g (μ.lineSection hf h hV k m a)) (μ.frame p q) =
        μ.left (a (g⁻¹ • p)) * μ.right (rankOne ℂ ((π g : H₂ →L[ℂ] H₂) (w k))
          ((π g : H₂ →L[ℂ] H₂) (v m))) := fun k => by
      rw [μ.sectionsTranslate_frame h.smul_frame, μ.lineSection_frame, ← mul_assoc,
        ← (μ.commute_left_right _ _).eq, mul_assoc, mul_assoc, ← map_mul, ← map_mul, ← mul_assoc,
        unitary_mul_rankOne_mul_star]
    calc _ = ∑ k, ρ g n k • (μ.left (a (g⁻¹ • p)) * μ.right (rankOne ℂ
            ((π g : H₂ →L[ℂ] H₂) (w k)) ((π g : H₂ →L[ℂ] H₂) (v m)))) :=
          Finset.sum_congr rfl fun k _ => congrArg (ρ g n k • ·) (hl k)
      _ = μ.left (a (g⁻¹ • p)) * μ.right (rankOne ℂ (w n) ((π g : H₂ →L[ℂ] H₂) (v m))) := by
          rw [← h.sum_smul_left g n]
          simp only [map_sum, map_smul, sum_apply, smul_apply, Finset.mul_sum, mul_smul_comm]
      _ = ∑ k, ρ g k m • (μ.left (a (g⁻¹ • p)) * μ.right (rankOne ℂ (w n) (v k))) := by
          rw [← h.sum_smul_right g m]
          simp only [map_sum, map_smulₛₗ, Complex.conj_conj, Finset.mul_sum, mul_smul_comm,
            RingHom.id_apply]
      _ = _ := Finset.sum_congr rfl fun k _ => congrArg (ρ g k m • ·)
          (μ.lineSection_frame hf h hV n k (τ₁.sectionsAction.toFun g a) p).symm)

/-- The tensor product with a line is equivariant up to the representation of the line. -/
theorem isMatrixEquivariant_lineHom :
    IsMatrixEquivariant τ₁.sectionsAction.unitAction (μ.cornerAction h.smul_frame V).unitAction ρ
      (Unitization.lift (μ.lineHom hf h hV)) :=
  isMatrixEquivariant_lift_inr (μ.lineSection hf h hV) (fun _ _ _ => rfl)
    fun g a n m => μ.sum_smul_lineSection hf h hV g n m a

end Hom

end KTheory.CompactOperatorBundle.Pairing
