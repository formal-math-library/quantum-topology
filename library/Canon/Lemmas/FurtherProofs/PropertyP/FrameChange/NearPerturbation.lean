/-
A perturbation of the equation of anti-self-duality for all frames which are close to a frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Operator
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Perturbation

/-!
# Perturbations for frames close to a frame

For all frames which are close to a frame `e` and equal to it outside a compact set there are
perturbations which add the same term as a perturbation for `e`, and their majorants have one bound.

## Main result

* `FurtherProofs.PropertyP.exists_forall_isSameTerm`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Filter MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

/-- A matrix with bounded entries in front of four vectors. -/
private theorem sum_enorm_sum_smul_le {r : Fin 4 → Fin 4 → ℝ} {C : ℝ≥0}
    (hr : ∀ i j, ‖r i j‖₊ ≤ C) (v : Fin 4 → ℍ[ℝ]) :
    ∑ i, ‖∑ j, r i j • v j‖ₑ ≤ ((4 * C : ℝ≥0) : ℝ≥0∞) * ∑ j, ‖v j‖ₑ := by
  refine (Finset.sum_le_sum fun i _ => (enorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
    (enorm_smul (r i j) (v j)).trans_le
      (mul_le_mul_left (ENNReal.coe_le_coe.2 (hr i j)) _))).trans_eq ?_
  rw [← Finset.mul_sum]
  simp [mul_assoc]

section Size

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e f : Fin 4 → (x : M) → TangentSpace I x} {x : M} {C : ℝ≥0}

/-- The size of the first derivatives along a second frame. -/
private theorem orderSize_one_le {κ : Type*} [Fintype κ] (he : IsLocalFrameOn I E ∞ e univ)
    (h : ∀ i j, ‖frameMatrix he f x i j‖₊ ≤ C) (a : κ → M → ℍ[ℝ]) :
    orderSize f 1 a x ≤ ((1 + 4 * C : ℝ≥0) : ℝ≥0∞) * orderSize e 1 a x := by
  have h1 : ∑ i, formSize (fun j => frameDeriv f i (a j)) x ≤
      ((4 * C : ℝ≥0) : ℝ≥0∞) * ∑ i, formSize (fun j => frameDeriv e i (a j)) x := by
    simp only [formSize, frameDeriv_eq_sum_frameMatrix_smul he f]
    refine (Finset.sum_comm.trans_le (Finset.sum_le_sum fun j _ =>
      sum_enorm_sum_smul_le h fun k => frameDeriv e k (a j) x)).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
  have h2 : orderSize e 1 a x =
      formSize a x + ∑ i, formSize (fun j => frameDeriv e i (a j)) x := rfl
  refine (add_le_add le_rfl h1 : formSize a x + _ ≤ _).trans ?_
  rw [ENNReal.coe_add, add_mul, ENNReal.coe_one, one_mul, h2]
  exact add_le_add le_self_add (mul_le_mul_right le_add_self _)

/-- The size of the first derivatives of the components in a second frame. -/
private theorem orderSize_one_formIn_le (he : IsLocalFrameOn I E ∞ e univ)
    (hf : IsLocalFrameOn I E ∞ f univ) {D : ℝ≥0} (h : ∀ i j, ‖frameMatrix hf e x i j‖₊ ≤ C)
    (h' : ∀ k i j, ‖frameDeriv e k (fun y => frameMatrix hf e y i j) x‖₊ ≤ D)
    {a : Fin 4 → M → ℍ[ℝ]} (ha : ∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a j)) :
    orderSize e 1 (formIn hf e a) x ≤ ((4 * C + 16 * D : ℝ≥0) : ℝ≥0∞) * orderSize e 1 a x := by
  have h1 : ∀ k, formSize (fun i => frameDeriv e k (formIn hf e a i)) x ≤
      ((4 * C : ℝ≥0) : ℝ≥0∞) * formSize (fun j => frameDeriv e k (a j)) x +
        ((4 * D : ℝ≥0) : ℝ≥0∞) * formSize a x := fun k => by
    have h2 : ∀ i, frameDeriv e k (formIn hf e a i) x =
        ∑ j, frameMatrix hf e x i j • frameDeriv e k (a j) x +
          ∑ j, frameDeriv e k (fun y => frameMatrix hf e y i j) x • a j x := fun i => by
      have h3 : ∀ j, MDifferentiableAt I 𝓘(ℝ) (fun y => frameMatrix hf e y i j) x := fun j =>
        (contMDiff_frameMatrix hf he i j).mdifferentiableAt (by simp)
      have h4 : ∀ j, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (a j) x := fun j =>
        (ha j).mdifferentiableAt (by simp)
      rw [← Finset.sum_add_distrib]
      refine (frameDeriv_finsetSum e k Finset.univ fun j _ => (h3 j).smul (h4 j)).trans
        (Finset.sum_congr rfl fun j _ => frameDeriv_fun_smul e k (h3 j) (h4 j))
    simp only [formSize, h2]
    refine (Finset.sum_le_sum fun i _ => enorm_add_le _ _).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add (sum_enorm_sum_smul_le h _) (sum_enorm_sum_smul_le (h' k) _)
  have h3 : formSize (formIn hf e a) x ≤ ((4 * C : ℝ≥0) : ℝ≥0∞) * formSize a x :=
    sum_enorm_sum_smul_le h _
  refine (add_le_add h3 (Finset.sum_le_sum fun k _ => h1 k) :
    formSize (formIn hf e a) x + _ ≤ _).trans ?_
  set t := ∑ k, formSize (fun j => frameDeriv e k (a j)) x with ht
  have h2 : orderSize e 1 a x = formSize a x + t := rfl
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← ht, h2]
  refine (le_self_add (b := ((16 * D : ℝ≥0) : ℝ≥0∞) * t)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- The derivatives of the inverse matrix. -/
private theorem IsFrameNear.abs_frameDeriv_symm_le {he : IsLocalFrameOn I E ∞ e univ} {K : Set M}
    {δ : ℝ} (h : IsFrameNear he f K δ) (hf : IsLocalFrameOn I E ∞ f univ) (hδ : δ ≤ 1 / 8)
    (k i j : Fin 4) : |frameDeriv e k (fun y => frameMatrix hf e y i j) x| ≤ 4 := by
  set R := frameMatrix he f x
  set S := frameMatrix hf e x
  set T : Matrix (Fin 4) (Fin 4) ℝ :=
    .of fun i j => frameDeriv e k (fun y => frameMatrix he f y i j) x
  set D : Matrix (Fin 4) (Fin 4) ℝ :=
    .of fun i j => frameDeriv e k (fun y => frameMatrix hf e y i j) x
  have h1 : S * T + D * R = 0 := by
    ext i l
    have h3 : ∀ j, MDifferentiableAt I 𝓘(ℝ) (fun y => frameMatrix hf e y i j) x := fun j =>
      (contMDiff_frameMatrix hf he i j).mdifferentiableAt (by simp)
    have h4 : ∀ j, MDifferentiableAt I 𝓘(ℝ) (fun y => frameMatrix he f y j l) x := fun j =>
      (contMDiff_frameMatrix he hf j l).mdifferentiableAt (by simp)
    have h5 : (fun y => ∑ j, frameMatrix hf e y i j • frameMatrix he f y j l) =
        fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ) i l := funext fun y => by
      rw [← frameMatrix_mul_symm hf he y, Matrix.mul_apply]
      rfl
    have h6 := frameDeriv_finsetSum e k Finset.univ fun j _ => (h3 j).smul (h4 j)
    have h7 : frameDeriv e k
        (fun y => ∑ j, frameMatrix hf e y i j • frameMatrix he f y j l) x = 0 := by
      rw [h5]
      exact frameDeriv_fun_const e k _ x
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib,
      Matrix.zero_apply, ← h7]
    exact (h6.trans (Finset.sum_congr rfl fun j _ => frameDeriv_fun_smul e k (h3 j) (h4 j))).symm
  have h2 : D = -(S * T * S) := by
    have h3 : D * R * S = D := by rw [mul_assoc, frameMatrix_mul_symm he hf, mul_one]
    rw [← h3, ← neg_eq_of_add_eq_zero_right h1, neg_mul]
  have h3 : ∀ i j, |S i j| ≤ 5 / 4 := fun i j =>
    ((h.isNearOne_symm hf hδ x).abs_apply_le i j).trans (by linarith)
  have h4 : ∀ i l, |(S * T) i l| ≤ 5 / 8 := fun i l => by
    rw [Matrix.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m _ => ?_).trans_eq
      (by norm_num : ∑ _m : Fin 4, (5 / 32 : ℝ) = 5 / 8))
    rw [abs_mul]
    refine (mul_le_mul (h3 i m) ((h.abs_frameDeriv_le k m l x).trans hδ) (abs_nonneg _)
      (by norm_num)).trans (by norm_num)
  show |D i j| ≤ 4
  rw [h2, Matrix.neg_apply, abs_neg, Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun m _ => ?_).trans_eq
    (by norm_num : ∑ _m : Fin 4, (1 : ℝ) = 4))
  rw [abs_mul]
  exact (mul_le_mul (h4 i m) (h3 m j) (abs_nonneg _) (by norm_num)).trans (by norm_num)

end Size

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

/-- **The same term for all frames close to a frame**, with one bound of the majorants. -/
theorem exists_forall_isSameTerm (P : Perturbation (I := I) e q) (ht : IsTwist e q)
    (he : IsLocalFrameOn I E ∞ e univ) :
    ∃ b : ℝ≥0, ∀ {f : Fin 4 → (x : M) → TangentSpace I x} {K : Set M} {δ : ℝ},
      IsLocalFrameOn I E ∞ f univ → IsTwist f q → IsCompact K → δ ≤ 1 / 8 →
      IsFrameNear he f K δ → ∃ P' : Perturbation (I := I) f q, IsSameTerm he P P' ∧
        P'.support = P.support ∧ (P.HasCompactDomain → P'.HasCompactDomain) ∧
        P'.majorant.bound ≤ b := by
  refine ⟨2 * (2 ^ 10 * 2 ^ 10) * (64 * (P.majorant.bound * 64)),
    fun {f K δ} hf ht' hK hδ h => ?_⟩
  have hR : ∀ x i j, ‖frameMatrix he f x i j‖₊ ≤ 2 := fun x i j =>
    ((h.isNearOne x).abs_apply_le i j).trans (by norm_num; linarith)
  have hR' : ∀ x i j, ‖frameMatrix hf e x i j‖₊ ≤ 2 := fun x i j =>
    ((h.isNearOne_symm hf hδ x).abs_apply_le i j).trans (by norm_num; linarith)
  have hD : ∀ x k i j, ‖frameDeriv e k (fun y => frameMatrix hf e y i j) x‖₊ ≤ 4 :=
    fun x k i j => h.abs_frameDeriv_symm_le hf hδ k i j
  have h1 : ∀ x ∉ K, frameMatrix hf e x = 1 := fun x hx => by
    have h2 := frameMatrix_mul_symm hf he x
    rwa [h.frameMatrix_of_notMem hx, mul_one] at h2
  obtain ⟨P', h2, h3, h4, h5, h6⟩ := P.exists_inFrame_of_le (S := fun _ => 1) (c := 2 ^ 10)
    ht ht' he hf
    (fun i j => IsBoundedFunction.of_isCompact hK (contMDiff_frameMatrix he hf i j) he
      (c := (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) fun x hx => by rw [h.frameMatrix_of_notMem hx])
    (fun i j => IsBoundedFunction.of_isCompact hK (contMDiff_frameMatrix hf he i j) he
      (c := (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) fun x hx => by rw [h1 x hx])
    (fun i j => IsBoundedFunction.of_isCompact hK contMDiff_const he fun x _ => rfl)
    (fun _ _ => rfl) (by norm_num) (by norm_num) (by norm_num) (h.frameVolume_le hf hδ)
    (h.frameVolume_ge hf hδ) (fun m hm w x _ => by
      have h2 : (fun i y => ∑ k, (1 : Matrix (Fin 3) (Fin 3) ℝ) i k • w k y) = w := by
        funext i y
        simp [Matrix.one_apply]
      rw [h2]
      interval_cases m
      · exact le_mul_of_one_le_left' (by norm_num)
      · exact (orderSize_one_le he (hR x) w).trans (mul_le_mul_left (by norm_num) _))
    fun m hm a x ha => by
      interval_cases m
      · exact ⟨le_mul_of_one_le_left' (by norm_num), (sum_enorm_sum_smul_le (hR' x)
          fun j => a j x).trans (mul_le_mul_left (by norm_num) _)⟩
      · have h2 := orderSize_one_le hf (hR' x) a
        refine ⟨h2.trans (mul_le_mul_left (by norm_num) _), (orderSize_one_formIn_le he hf (hR' x)
          (hD x) ha).trans ((mul_le_mul_right h2 _).trans ?_)⟩
        rw [← mul_assoc, ← ENNReal.coe_mul]
        exact mul_le_mul_left (ENNReal.coe_le_coe.2 (by norm_num)) _
  refine ⟨P', ⟨fun hA => ?_, fun hA ha => ?_⟩, h2, h3, h6.le⟩
  · funext i x
    rw [h4 _ hA]
    simp [Matrix.one_apply]
  · funext i x
    rw [h5 _ _ hA ha]
    simp [Matrix.one_apply]

end FurtherProofs.PropertyP
