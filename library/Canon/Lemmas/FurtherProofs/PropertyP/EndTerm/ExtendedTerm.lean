/-
Terms of the equation of critical points on a larger manifold.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.SliceTermSum
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CarriedMajorant
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.LayerMap
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.FrameMap

/-!
# Extensions of slice terms

Let a closed framed three-manifold be an open part of a larger one.  Then it is closed in it, too,
and the extension by zero of a slice term is a slice term of the larger manifold.

## Main results

* `FurtherProofs.PropertyP.IsFrameEmbedding.contMDiff_extend`: extensions of functions.
* `FurtherProofs.PropertyP.SliceTerm.exists_extension`: extensions of slice terms.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {K : Type*} [TopologicalSpace K] [ChartedSpace H K]
  {G : Type*} [Group G] [MulAction G N] [MulAction G K] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 3 → (y : K) → TangentSpace J y} {φ : K → N}

/-- An embedding is an identification with its image. -/
theorem IsFrameEmbedding.exists_identification [Nonempty K] (h : IsFrameEmbedding J J G e f φ) :
    ∃ j : OpenPartialHomeomorph K N, ⇑j = φ ∧ j.source = univ ∧ j.target = range φ ∧
      IsFrameIdentification e f j := by
  have h1 := h.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective h.injective
  refine ⟨h1.toOpenPartialHomeomorph φ, rfl, rfl, by simp,
    h.isLocalDiffeomorph.contMDiff.contMDiffOn, ?_, fun x _ i => h.mfderiv_eq i x⟩
  rintro _ ⟨x, -, rfl⟩
  refine (contMDiffAt_of_comp_isLocalDiffeomorphAt (h.isLocalDiffeomorph x) ?_).contMDiffWithinAt
  exact contMDiffAt_id.congr_of_eventuallyEq (.of_forall fun x =>
    (h1.toOpenPartialHomeomorph φ).left_inv (mem_univ x))

variable [CompactSpace K] [T2Space N]

/-- The image of a closed manifold is closed. -/
theorem IsFrameEmbedding.isClosed_range (h : IsFrameEmbedding J J G e f φ) :
    IsClosed (range φ) :=
  (isCompact_range h.isLocalDiffeomorph.contMDiff.continuous).isClosed

/-- **Functions which are constant off the part.** -/
theorem IsFrameEmbedding.contMDiff_extend (h : IsFrameEmbedding J J G e f φ) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (c : V) {w : ℝ → K → V}
    (hw : ContMDiff (𝓘(ℝ).prod J) 𝓘(ℝ, V) ∞ fun p : ℝ × K => w p.1 p.2) :
    ContMDiff (𝓘(ℝ).prod J) 𝓘(ℝ, V) ∞ fun p : ℝ × N => extend φ (w p.1) (fun _ => c) p.2 := by
  rintro ⟨t, z⟩
  by_cases hz : z ∈ range φ
  · obtain ⟨y, rfl⟩ := hz
    have h1 : IsLocalDiffeomorphAt (𝓘(ℝ).prod J) (𝓘(ℝ).prod J) ∞ (Prod.map (id : ℝ → ℝ) φ)
        (t, y) := ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph t).prodMap
      (h.isLocalDiffeomorph y)
    refine contMDiffAt_of_comp_isLocalDiffeomorphAt (Φ := Prod.map (id : ℝ → ℝ) φ)
      (u := fun p : ℝ × N => extend φ (w p.1) (fun _ => c) p.2) h1
      ((hw (t, y)).congr_of_eventuallyEq (.of_forall fun p => ?_))
    exact h.injective.extend_apply (w p.1) _ p.2
  · refine (contMDiffAt_const (c := c)).congr_of_eventuallyEq ?_
    filter_upwards [(h.isClosed_range.isOpen_compl.preimage continuous_snd).mem_nhds hz] with p hp
    exact extend_apply' (w p.1) _ p.2 hp

/-- Functions on the larger manifold which are constant off the part. -/
theorem IsFrameEmbedding.contMDiff_extend_const (h : IsFrameEmbedding J J G e f φ) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (c : V) {w : K → V} (hw : ContMDiff J 𝓘(ℝ, V) ∞ w) :
    ContMDiff J 𝓘(ℝ, V) ∞ (extend φ w fun _ => c) :=
  (h.contMDiff_extend c (w := fun _ => w) (hw.comp contMDiff_snd)).comp
    ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)

omit [CompactSpace K] [T2Space N] in
/-- Invariant functions which are constant off the part. -/
theorem IsFrameEmbedding.extend_smul (h : IsFrameEmbedding J J G e f φ) {V : Type*} (c : V)
    {w : K → V} (hw : ∀ (g : G) y, w (g • y) = w y) (g : G) (z : N) :
    extend φ w (fun _ => c) (g • z) = extend φ w (fun _ => c) z := by
  by_cases hz : z ∈ range φ
  · obtain ⟨y, rfl⟩ := hz
    rw [← h.map_smul, h.injective.extend_apply, h.injective.extend_apply, hw]
  · have hg : g • z ∉ range φ := by
      rintro ⟨y, hy⟩
      exact hz ⟨g⁻¹ • y, by rw [h.map_smul, hy, inv_smul_smul]⟩
    rw [extend_apply' _ _ _ hz, extend_apply' _ _ _ hg]

/-- **A second frame** of the part is part of a frame of the larger manifold. -/
theorem IsFrameEmbedding.exists_frame [IsManifold J ∞ N] [IsManifold J ∞ K]
    (h : IsFrameEmbedding J J G e f φ) {he : IsLocalFrameOn J E ∞ e univ}
    {e' : Fin 3 → (y : K) → TangentSpace J y} (he' : IsLocalFrameOn J E ∞ e' univ)
    (hf : IsLocalFrameOn J E ∞ f univ)
    (hT : ∀ (g : G) y, frameMatrix he e' (g • y) = frameMatrix he e' y) :
    ∃ f' : Fin 3 → (z : N) → TangentSpace J z, IsLocalFrameOn J E ∞ f' univ ∧
      (∀ (g : G) z, frameMatrix hf f' (g • z) = frameMatrix hf f' z) ∧
        IsFrameEmbedding J J G e' f' φ ∧ ∀ y, frameMatrix hf f' (φ y) = frameMatrix he e' y := by
  set T : N → Matrix (Fin 3) (Fin 3) ℝ := extend φ (frameMatrix he e') fun _ => 1
  have h1 : ∀ y, T (φ y) = frameMatrix he e' y := fun y => h.injective.extend_apply _ _ y
  have hdet : ∀ z, IsUnit (T z).det := fun z => by
    by_cases hz : z ∈ range φ
    · obtain ⟨y, rfl⟩ := hz
      rw [h1]
      exact isUnit_det_frameMatrix he he' y
    · rw [show T z = 1 from extend_apply' _ _ z hz, Matrix.det_one]
      exact isUnit_one
  have h2 : ∀ i m, ContMDiff J 𝓘(ℝ) ∞ fun z => T z i m := fun i m => by
    have h3 := h.contMDiff_extend_const ((1 : Matrix (Fin 3) (Fin 3) ℝ) i m)
      (contMDiff_frameMatrix he he' i m)
    refine h3.congr fun z => ?_
    exact apply_extend (fun A : Matrix (Fin 3) (Fin 3) ℝ => A i m) φ _ z
  have h3 : ∀ z, frameMatrix hf (fun i z => ∑ m, T z i m • f m z) z = T z := fun z =>
    frameMatrix_eq hf fun i => rfl
  refine ⟨fun i z => ∑ m, T z i m • f m z,
    { linearIndependent := fun {z} hz =>
        (isLocalFrameOn_matrix_smul hf (hdet z)).linearIndependent hz
      generating := fun {z} hz => (isLocalFrameOn_matrix_smul hf (hdet z)).generating hz
      contMDiffOn := fun i => ContMDiffOn.sum_section fun m _ =>
        (h2 i m).contMDiffOn.smul_section (hf.contMDiffOn m) }, fun g z => ?_,
    ⟨h.isLocalDiffeomorph, h.injective, h.map_smul, fun i y => ?_⟩, fun y => (h3 _).trans (h1 y)⟩
  · rw [h3, h3]
    exact h.extend_smul 1 hT g z
  · rw [← sum_frameMatrix_smul he e' i y, map_sum, h1]
    exact Finset.sum_congr rfl fun m _ =>
      (_root_.map_smul _ _ _).trans (congrArg _ (h.mfderiv_eq m y))

/-- Paths of forms which vanish off the part. -/
theorem IsFrameEmbedding.isConnectionPath_extend (h : IsFrameEmbedding J J G e f φ)
    {w : ℝ → Fin 3 → K → ℍ[ℝ]} (hw : IsConnectionPath J q w) :
    IsConnectionPath J q fun t i => extend φ (w t i) fun _ => 0 where
  isConnection t i := by
    refine ⟨(h.contMDiff_extend (0 : ℍ[ℝ]) (w := fun t => w t i) (hw.contMDiff i)).comp
      ((contMDiff_const (c := t)).prodMk contMDiff_id), fun z => ?_, fun g z => ?_⟩
    · by_cases hz : z ∈ range φ
      · obtain ⟨y, rfl⟩ := hz
        exact (congrArg _ (h.injective.extend_apply (w t i) _ y)).trans
          ((hw.isConnection t i).2.1 y)
      · exact congrArg _ (extend_apply' (w t i) _ z hz)
    · show extend φ (w t i) (fun _ => 0) (g • z) =
        q g * extend φ (w t i) (fun _ => 0) z * (q g)⁻¹
      by_cases hz : z ∈ range φ
      · obtain ⟨y, rfl⟩ := hz
        rw [← h.map_smul, h.injective.extend_apply, h.injective.extend_apply]
        exact (hw.isConnection t i).2.2 g y
      · have hg : g • z ∉ range φ := by
          rintro ⟨y, hy⟩
          exact hz ⟨g⁻¹ • y, by rw [h.map_smul, hy, inv_smul_smul]⟩
        rw [extend_apply' _ _ _ hz, extend_apply' _ _ _ hg, mul_zero, zero_mul]
  contMDiff i := h.contMDiff_extend (0 : ℍ[ℝ]) (w := fun t => w t i) (hw.contMDiff i)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
  [BorelSpace N] [IsManifold J ∞ N] [MeasurableSpace K] [BorelSpace K] [IsManifold J ∞ K]
  [BoundarylessManifold J K] [BoundarylessManifold J N] [CompactSpace N]
  {he : IsLocalFrameOn J E ∞ e univ}

/-- **The extension of a slice term** by zero. -/
theorem SliceTerm.exists_extension (P : SliceTerm he q) (h : IsFrameEmbedding J J G e f φ)
    (hf : IsLocalFrameOn J E ∞ f univ) : ∃ S : SliceTerm hf q,
      (∀ A i, S.toFun A i = extend φ (P.toFun (fun i y => A i (φ y)) i) fun _ => 0) ∧
        ∀ A a i, S.deriv A a i =
          extend φ (P.deriv (fun i y => A i (φ y)) (fun i y => a i (φ y)) i) fun _ => 0 := by
  rcases isEmpty_or_nonempty K with hK | hK
  · have h0 : ∀ w : K → ℍ[ℝ], (extend φ w fun _ => 0) = 0 := fun w => funext fun z =>
      extend_apply' _ _ _ fun ⟨y, _⟩ => isEmptyElim y
    exact ⟨0, fun A i => (h0 _).symm, fun A a i => (h0 _).symm⟩
  obtain ⟨j, hjφ, hs, ht, hj⟩ := h.exists_identification
  have hr := h.isClosed_range
  have hc : ∀ {A : ℝ → Fin 3 → N → ℍ[ℝ]}, IsConnectionPath J q A →
      IsConnectionPath J q fun t i y => A t i (φ y) := fun hA =>
    ⟨fun t i => ⟨(hA.isConnection t i).1.comp h.isLocalDiffeomorph.contMDiff, fun y =>
      (hA.isConnection t i).2.1 (φ y), fun g y =>
        (congrArg _ (h.map_smul g y)).trans ((hA.isConnection t i).2.2 g (φ y))⟩, fun i =>
      (hA.contMDiff i).comp (contMDiff_id.prodMap h.isLocalDiffeomorph.contMDiff)⟩
  have hc' : ∀ {A : Fin 3 → N → ℍ[ℝ]}, IsConnection J q A →
      IsConnection J q fun i y => A i (φ y) := fun hA => (hc hA.path).isConnection 0
  set M := P.majorant.carry hj MeasurableSet.univ (by rw [hs]) hr.measurableSet (by rw [ht])
  have hM : ∀ F y, M.toFun F (φ y) = P.majorant.toFun (fun y => F (φ y)) y := fun F y => by
    have h1 : j.symm (φ y) = y := by
      rw [← hjφ]
      exact j.left_inv (by rw [hs]; exact mem_univ y)
    refine (indicator_of_mem (mem_range_self y) _).trans ?_
    rw [comp_apply, h1, indicator_univ, hjφ]
    rfl
  have he' : ∀ (w : K → ℍ[ℝ]) y, extend φ w (fun _ => 0) (φ y) = w y := fun w y =>
    h.injective.extend_apply w _ y
  have h0 : ∀ (w : K → ℍ[ℝ]) {z}, z ∉ range φ → extend φ w (fun _ => 0) z = 0 := fun w z hz =>
    extend_apply' w _ z hz
  have hf0 : ∀ (w : Fin 3 → K → ℍ[ℝ]) y,
      formSize (fun i => extend φ (w i) fun _ => 0) (φ y) = formSize w y := fun w y =>
    Finset.sum_congr rfl fun i _ => congrArg _ (he' (w i) y)
  have hf1 : ∀ (w : Fin 3 → K → ℍ[ℝ]) {z}, z ∉ range φ →
      formSize (fun i => extend φ (w i) fun _ => 0) z = 0 := fun w z hz =>
    Finset.sum_eq_zero fun i _ => enorm_eq_zero.2 (h0 (w i) hz)
  have hI : ∀ {F : N → ℝ}, (∀ z ∉ range φ, F z = 0) →
      ∫ z, F z ∂frameVolume f = ∫ y, F (φ y) ∂frameVolume e := fun {F} hF => by
    have h1 := h.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective h.injective
    have h2 := hj.map_restrict
    rw [hs, ht, hjφ, Measure.restrict_univ] at h2
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hF, ← h2,
      h1.measurableEmbedding.integral_map]
  refine ⟨{
    toFun := fun A i => extend φ (P.toFun (fun i y => A i (φ y)) i) fun _ => 0
    deriv := fun A a i =>
      extend φ (P.deriv (fun i y => A i (φ y)) (fun i y => a i (φ y)) i) fun _ => 0
    majorant := M
    bound := P.bound
    isConnectionPath := fun hA => h.isConnectionPath_extend (P.isConnectionPath (hc hA))
    isConnectionPath_deriv := fun hA ha =>
      h.isConnectionPath_extend (P.isConnectionPath_deriv (hc hA) (hc ha))
    hasDerivAt := fun {A} t i z hA => ?_
    deriv_add := fun hA ha hb => ?_
    deriv_smul := fun r hA ha => ?_
    formSize_le := fun {A} z hA => ?_
    formSize_deriv_le := fun {A a} z hA ha => ?_
    formSize_deriv_sub_le := fun {A a b} z hA ha hb => ?_
    formSize_mul_sub_le := fun {A B u} z hA hB hu huq => ?_
    integral_inner_deriv := fun {A a b} hA ha hb => ?_
    covDivergence_eq_zero := fun {A} z hA => ?_ }, fun _ _ => rfl, fun _ _ _ => rfl⟩
  · by_cases hz : z ∈ range φ
    · obtain ⟨y, rfl⟩ := hz
      simp only [he']
      exact P.hasDerivAt t i y (hc hA)
    · simp only [h0 _ hz]
      exact hasDerivAt_const t 0
  · funext i z
    by_cases hz : z ∈ range φ
    · obtain ⟨y, rfl⟩ := hz
      refine (he' _ y).trans ((congrFun₂ (P.deriv_add (hc' hA) (hc' ha) (hc' hb)) i y).trans ?_)
      exact (congrArg₂ (· + ·) (he' _ y) (he' _ y)).symm
    · exact (h0 _ hz).trans ((congrArg₂ (· + ·) (h0 _ hz) (h0 _ hz)).trans (add_zero 0)).symm
  · funext i z
    by_cases hz : z ∈ range φ
    · obtain ⟨y, rfl⟩ := hz
      refine (he' _ y).trans ((congrFun₂ (P.deriv_smul r (hc' hA) (hc' ha)) i y).trans ?_)
      exact (congrArg (r • ·) (he' _ y)).symm
    · exact (h0 _ hz).trans ((congrArg (r • ·) (h0 _ hz)).trans (smul_zero r)).symm
  · by_cases hz : z ∈ range φ
    · obtain ⟨y, rfl⟩ := hz
      exact (hf0 _ y).trans_le (P.formSize_le y (hc' hA))
    · exact (hf1 _ hz).trans_le zero_le
  · by_cases hz : z ∈ range φ
    · obtain ⟨y, rfl⟩ := hz
      rw [hM]
      exact (hf0 _ y).trans_le (P.formSize_deriv_le y (hc' hA) (hc' ha))
    · exact (hf1 _ hz).trans_le zero_le
  · by_cases hz : z ∈ range φ
    · obtain ⟨y, rfl⟩ := hz
      rw [hM, hM]
      refine (Finset.sum_congr rfl fun i _ => congrArg _ ?_).trans_le
        (P.formSize_deriv_sub_le y (hc' hA) (hc' ha) (hc' hb))
      exact congrArg₂ (· - ·) (he' _ y) (he' _ y)
    · refine (Finset.sum_eq_zero fun i _ => enorm_eq_zero.2 ?_).trans_le zero_le
      exact (congrArg₂ (· - ·) (h0 _ hz) (h0 _ hz)).trans (sub_zero 0)
  · by_cases hz : z ∈ range φ
    · obtain ⟨y, rfl⟩ := hz
      rw [hM]
      have h1 : (fun y => formSize (fun i z => frameDeriv f i u z + A i z * u z - u z * B i z)
          (φ y)) = formSize fun i y => frameDeriv e i (fun y => u (φ y)) y +
            A i (φ y) * u (φ y) - u (φ y) * B i (φ y) := funext fun y => by
        refine Finset.sum_congr rfl fun i _ => ?_
        have h2 := hj.frameDeriv_comp (x := y) (by rw [hs]; exact mem_univ y) i (f := u)
          (hu.mdifferentiable (by simp) _)
        rw [hjφ] at h2
        exact congrArg (fun v => ‖v + A i (φ y) * u (φ y) - u (φ y) * B i (φ y)‖ₑ) h2.symm
      rw [h1]
      refine (Finset.sum_congr rfl fun i _ => congrArg _ ?_).trans_le
        (P.formSize_mul_sub_le y (hc' hA) (hc' hB) (hu.comp h.isLocalDiffeomorph.contMDiff)
          fun g y => (congrArg u (h.map_smul g y)).trans (huq g (φ y)))
      exact congrArg₂ (· - ·) (congrArg (u (φ y) * ·) (he' _ y)) (congrArg (· * u (φ y)) (he' _ y))
    · refine (Finset.sum_eq_zero fun i _ => enorm_eq_zero.2 ?_).trans_le zero_le
      exact (congrArg₂ (· - ·) (congrArg (u z * ·) (h0 _ hz)) (congrArg (· * u z) (h0 _ hz))).trans
        (by simp)
  · rw [hI fun z hz => Finset.sum_eq_zero fun i _ => by rw [h0 _ hz, inner_zero_left],
      hI fun z hz => Finset.sum_eq_zero fun i _ => by rw [h0 _ hz, inner_zero_right]]
    simp only [he']
    exact P.integral_inner_deriv (hc' hA) (hc' ha) (hc' hb)
  · have h1 := (h.isConnectionPath_extend (P.isConnectionPath (hc hA.path))).isConnection 0
    by_cases hz : z ∈ range φ
    · obtain ⟨y, rfl⟩ := hz
      refine (Finset.sum_congr rfl fun i _ => ?_).trans (P.covDivergence_eq_zero y (hc' hA))
      have hy : y ∈ j.source := by
        rw [hs]
        exact mem_univ y
      have h2 := hj.frameDeriv_comp hy i ((h1 i).1.mdifferentiable (by simp) _)
      have h3 := hj.frameDivergence_eq (he := hf) (he' := he) hy i
      rw [hjφ] at h2 h3
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (h2.symm.trans (congrArg (frameDeriv e i · y)
        (funext (he' _)))) (congrArg₂ (· • ·) h3.symm (he' _ y)))
          (congrArg (⁅A i (φ y), ·⁆) (he' _ y))
    · refine Finset.sum_eq_zero fun i _ => ?_
      have h2 : (extend φ (P.toFun (fun i y => A i (φ y)) i) fun _ => 0) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hr.isOpen_compl.mem_nhds hz] with x hx
        exact h0 _ hx
      have h3 : frameDeriv f i (extend φ (P.toFun (fun i y => A i (φ y)) i) fun _ => 0) z = 0 := by
        rw [frameDeriv, h2.mfderiv_eq, mfderiv_const]
        rfl
      dsimp only
      rw [h3, h0 _ hz, Ring.lie_def]
      simp

end FurtherProofs.PropertyP
