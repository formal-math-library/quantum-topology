/-
Small terms on the slices of the ends of the product of pants and a double torus.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Size
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.NeckTerms
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.GradientBound
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.NeckSheets
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.PantsEndTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CompactCover

/-!
# Small terms on the slices

The terms of the loops on the neck of genus two may be chosen as small as one likes.  They vanish at
the trivial connection, which is the critical point without negative signs.

## Main results

* `FurtherProofs.PropertyP.IsFramedNeck.exists_small_neckTerms`: small terms on a neck.
* `FurtherProofs.PropertyP.IsFramedDoubleTorus.exists_small_neckTerms`: small terms on the slices
  of the ends of the product of pants and a double torus.
-/

open scoped ContDiff Manifold Quaternion NNReal
open Set Manifold MeasureTheory
open FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame matForm)

noncomputable section

namespace FurtherProofs.PropertyP

section Neck

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  [MulAction (Fin 2 → ℤˣ) N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N}

/-- **Small terms** on the neck of genus two. -/
theorem IsFramedNeck.exists_small_neckTerms
    (hN : IsFramedNeck (𝓡 3) f.toFun pairTwist d d' up low) {ht : IsTwist f.toFun pairTwist}
    {K₀ : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
      ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))}
    (hK₀ : K₀ ∈ symmOps _) {θ : ℝ≥0} (hθ : 0 < θ) :
    ∃ T : ℤˣ → NeckTerm f.isFrame (Fin 3 → ℤˣ), HasSignLevels T ∧
      (∀ σ, (T σ).IsRegular ht (lowStrip (Fin 2 → ℤˣ) low) K₀ ∧
        (T σ).term.IsFlatSystem (T σ).point (T σ).level) ∧
      (T 1).term.HasSize θ ∧ (T 1).term.HasGradientBound θ ∧ (T 1).term.toFun 0 = 0 ∧
      ∃ v ∈ gaugeGroup (𝓡 3) pairTwist, gaugeTransform f.toFun v ((T 1).point 1) = 0 := by
  obtain ⟨κ, hκ, hκ', hκ0, w, hw0, hw⟩ := hN.exists_isLoopProfile f.isFrame
    (sq_pos_of_pos Real.pi_pos)
  set S := hN.term f.isFrame hκ
  have hs : ∀ k, (hN.layer f.isFrame hκ k).speed = 1 := fun k => rfl
  -- the size of the term
  obtain ⟨c, hc⟩ : ∃ c, S.HasSize c := by
    refine SliceTerm.exists_hasSize (β := ∑ k, 2 * ∫ x, |(hN.layer f.isFrame hκ k).weight x|
      ∂frameVolume f.toFun) fun A hA => ?_
    have h1 := fun k => (hN.layer f.isFrame hκ k).abs_speed_mul_function_le hN.isTwist hA
    simp only [hs, one_mul] at h1
    rw [Fin.sum_univ_two]
    exact (congrArg abs (SliceTerm.add_function _ _ hA)).trans_le
      ((abs_add_le _ _).trans (add_le_add (h1 0) (h1 1)))
  obtain ⟨C, hC0, hC⟩ : ∃ C, 0 ≤ C ∧ S.HasGradientBound C := by
    have h1 : ∀ k x, (hN.layer f.isFrame hκ k).weight x ∈ Icc (-Real.pi ^ 2) 0 := fun k =>
      coordinateWeight_mem ⟨neg_nonpos.2 (sq_nonneg _), le_rfl⟩ fun x => hκ0 k x.1 _
    have h1 : ∀ k, ((hN.layer f.isFrame hκ k).sliceTerm hN.isTwist).HasGradientBound
        (2 * Real.pi ^ 2 * 1) := fun k =>
      ((hN.layer f.isFrame hκ k).hasGradientBound hN.isTwist (c := 1) (W := Real.pi ^ 2)
        zero_lt_one (fun x => (one_mul _).trans_le (h1 k x).2) fun x => (h1 k x).1.trans_eq
          (one_mul _).symm).congr fun A => (one_smul ℝ _).symm
    exact ⟨_, by positivity, (SliceTerm.HasGradientBound.sum Finset.univ fun k _ => h1 k).congr
      fun A => by rw [SliceTerm.sum_toFun, Fin.sum_univ_two]; rfl⟩
  -- the factor
  obtain ⟨b, hb0, hb1, hbc, hbC⟩ : ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ b * c ≤ θ ∧ b * C ≤ θ := by
    have hθ' : (0 : ℝ) < θ := hθ
    have h1 : 0 < 1 + (c : ℝ) + C + θ := by positivity
    refine ⟨θ / (1 + c + C + θ), div_pos hθ' h1, (div_le_one h1).2 (by linarith [c.2]), ?_, ?_⟩
    all_goals
      rw [div_mul_eq_mul_div, div_le_iff₀ h1]
      exact mul_le_mul_of_nonneg_left (by linarith [c.2]) hθ'.le
  obtain ⟨T, hT, h⟩ := hN.exists_neckTerms (ht := ht)
    (hκ := fun σ : ℤˣ => hκ.const_mul fun _ => ((σ : ℤ) : ℝ) * b) (w := b * w)
    (hκ'.const_mul_of_abs_le_one (fun _ => by simp [hb0.ne']) fun _ => by
      simp [abs_of_pos hb0, hb1])
    (fun k t r => by simpa using mul_nonpos_of_nonneg_of_nonpos hb0.le (hκ0 k t r).2)
    (fun k t r => by simp) (fun k => (integral_congr_ae (.of_forall fun y =>
      hN.weight_const_mul (he := f.isFrame) (hκ := hκ) (fun _ => _) k y)).trans
        (by simp [integral_const_mul, hw k])) (by
          rw [abs_mul, abs_of_pos hb0, abs_of_neg hw0.2]
          exact (mul_le_of_le_one_left (neg_pos.2 hw0.2).le hb1).trans (neg_le.1 hw0.1)) hK₀
  obtain ⟨h1, h2, -⟩ := h 1
  -- the term is `b` times the term of the profile
  have hM : f.transition f = fun _ => 1 := funext fun x =>
    frameMatrix_eq f.isFrame fun i => by simp [Matrix.one_apply]
  have hM' : cofactorField f f = fun _ => 1 := funext fun x => by simp [cofactorField, hM]
  have h3 : ∀ A : Form N, matForm (fun _ => 1) A = A := fun A => funext₂ fun i x => by
    simp [InstantonFloer.Closed.matForm, Matrix.one_apply]
  have h4 : ∀ A, (T 1).term.toFun A = (b • S).toFun A := fun A => by
    have h6 : ∀ k i x, (hN.layer f.isFrame (hκ.const_mul fun _ => (((1 : ℤˣ) : ℤ) : ℝ) * b) k).term
        A i x = b • (hN.layer f.isFrame hκ k).term A i x := fun k i x => by
      unfold LoopLayer.term
      rw [hN.weight_const_mul, mul_smul, smul_ite, smul_zero, Units.val_one, Int.cast_one, one_mul]
      rfl
    rw [h1, SliceTerm.moved_toFun, hM, hM', h3, h3]
    exact funext₂ fun i x => (congrArg₂ (· + ·) (h6 0 i x) (h6 1 i x)).trans (smul_add _ _ _).symm
  have h5 : ∀ A a, (T 1).term.deriv A a = (b • S).deriv A a := fun A a => by
    rw [h1, SliceTerm.moved_deriv, hM, hM', h3, h3, h3]
    refine funext₂ fun i x => (hN.term_deriv_const_mul (hκ := hκ) _ i x).trans ?_
    rw [Fin.sum_univ_two, ← smul_add, Units.val_one, Int.cast_one, one_mul]
    rfl
  have h6 : ∀ A, (T 1).term.function A = (b • S).function A := fun A => by
    simp only [SliceTerm.function, h4]
  have h7 : ‖b‖₊ * c ≤ θ := NNReal.coe_le_coe.1 (by simpa [abs_of_pos hb0] using hbc)
  have h8 := (hC.smul hb0.le).congr h4
  obtain ⟨g, g', h9⟩ := h2 1
  refine ⟨T, hT, fun σ => (h σ).2.2, ⟨fun {A} y hA => ?_, fun {A a} hA ha => ?_, fun {A} hA => ?_⟩,
    ⟨h8.nonneg, fun hA => (h8.integral_sq_le hA).trans (mul_le_mul_of_nonneg_right hbC
      (h8.nonneg hA))⟩, ?_, h9.isGaugeEquivalent hN.toIsGenusTwoNeck ht
        (((h 1).2.2.2.isCritical 1).1) (isConnection_zero _)
          (ht.isNeckFrame_zero f.isFrame d d' up low)⟩
  · rw [h4]
    exact ((hc.smul b).formSize_le y hA).trans (ENNReal.coe_le_coe.2 h7)
  · rw [h5]
    exact ((hc.smul b).eLpNorm_deriv_le hA ha).trans (mul_le_mul_left (ENNReal.coe_le_coe.2 h7) _)
  · rw [h6]
    exact ((hc.smul b).abs_function_le hA).trans (NNReal.coe_le_coe.2 h7)
  · rw [h1, SliceTerm.moved_toFun, hM, hM', h3, h3]
    exact hN.term_toFun_zero (hκ := hκ) _

end Neck

variable {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R] [T2Space R]
  [CompactSpace R] {α : Fin 2 → C(R, Circle)} {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r} {up low : ℂ → R}
  [∀ l, MeasurableSpace (circleProductRoots α l).Cover]
  [∀ l, BorelSpace (circleProductRoots α l).Cover]
  {o : ∀ l, Manifold.Orientation (𝓡 3) (circleProductRoots α l).Cover}
  {f : ∀ l, OrientedFrame (o l)} {ht : ∀ l, IsTwist (f l).toFun pairTwist}
  {K₀ : ∀ l, ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume (f l).toFun)) →L[ℝ]
    ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume (f l).toFun))}

/-- **Small terms** on the slices of the ends of the product of pants and a double torus. -/
theorem IsFramedDoubleTorus.exists_small_neckTerms (h : IsFramedDoubleTorus up low α n u)
    (hf : ∀ l, (f l).toFun = (circleProductRoots α l).liftFrame (circleProductFrame n u))
    (hK₀ : ∀ l, K₀ l ∈ symmOps _) {θ : ℝ≥0} (hθ : 0 < θ) :
    ∃ (V : ∀ l, Set (circleProductRoots α l).Cover)
      (T : ∀ l, ℤˣ → NeckTerm (f l).isFrame (Fin 3 → ℤˣ)), ∀ l, HasSignLevels (T l) ∧
        (∀ σ, (T l σ).IsRegular (ht l) (V l) (K₀ l) ∧
          (T l σ).term.IsFlatSystem (T l σ).point (T l σ).level) ∧
        (T l 1).term.HasSize θ ∧ (T l 1).term.HasGradientBound θ ∧ (T l 1).term.toFun 0 = 0 ∧
        (∃ v ∈ gaugeGroup (𝓡 3) pairTwist, gaugeTransform (f l).toFun v ((T l 1).point 1) = 0) ∧
        (∃ (κ : Type) (_ : Finite κ) (Ψ : κ → TorusColumn (𝓡 3) _ (Fin 2 → ℤˣ)),
          IsColumnSystem (V l) Ψ) ∧ IsOpen (V l) ∧ (V l).Nonempty ∧
        ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V l, g • y ∈ V l := by
  choose d d' p q hN _ _ using h.exists_isFramedNeck
  have hN' := fun l => (hf l).symm ▸ hN l
  choose T hT using fun l => (hN' l).exists_small_neckTerms (ht := ht l) (hK₀ l) hθ
  refine ⟨fun l => lowStrip (Fin 2 → ℤˣ) (q l), T, fun l => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hT l
  exact ⟨h1, h2, h3, h4, h5, h6, ⟨Unit, inferInstance, (hN l).exists_isColumnSystem⟩,
    isOpen_lowStrip (hN l).isSheet_low fun g => ((hN l).isTwist.contMDiff_smul g).continuous,
    ⟨q l (columnCoord 0), 1, columnCoord 0, columnCoord_mem 0, (one_smul _ _).symm⟩,
    fun g _ => smul_mem_lowStrip g⟩

end FurtherProofs.PropertyP
