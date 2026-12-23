/-
The unions of two halves along necks of different lengths.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Counting
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.Forms
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ProductCylinder
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.TimeChange

/-!
# Unions along necks of different lengths

The union of two halves along a neck depends on the length of the neck only by a change of the frame
in the direction of the neck.

## Main results

* `FurtherProofs.PropertyP.posDef_frameMatrix_stretchFrame`: a stretched frame has a positive
  definite matrix.
* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.exists_isFrameDiffeo`: the diffeomorphism between
  two unions.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold Filter

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {ι : Type*} {d : ι → (x : P) → TangentSpace I x} {e : ι → (x : M) → TangentSpace I x}
  {f : ι → (x : N) → TangentSpace I x}

/-- A map which is an identification near a point is smooth there and preserves the frame. -/
theorem IsFrameIdentification.contMDiffAt_of_eventually {j : OpenPartialHomeomorph P M}
    {j' : OpenPartialHomeomorph P N} (hj : IsFrameIdentification d e j)
    (hj' : IsFrameIdentification d f j') {φ : M → N} {z : P} (hz : z ∈ j.source)
    (hz' : z ∈ j'.source) (h : ∀ᶠ w in 𝓝 z, φ (j w) = j' w) :
    ContMDiffAt I I ∞ φ (j z) ∧ ∀ m, mfderiv I I φ (j z) (e m (j z)) = f m (φ (j z)) := by
  have h1 := hj.symm.trans hj'
  have h2 : j z ∈ (j.symm.trans j').source := ⟨j.map_source hz, by
    show j.symm (j z) ∈ j'.source
    rwa [j.left_inv hz]⟩
  have h3 : φ =ᶠ[𝓝 (j z)] j.symm.trans j' := by
    have h4 : Tendsto j.symm (𝓝 (j z)) (𝓝 z) := by
      have := j.continuousAt_symm (j.map_source hz)
      rwa [ContinuousAt, j.left_inv hz] at this
    filter_upwards [h4.eventually h, j.open_target.mem_nhds (j.map_source hz)] with w hw hw'
    rw [j.right_inv hw'] at hw
    exact hw
  refine ⟨(h1.contMDiffOn.contMDiffAt ((j.symm.trans j').open_source.mem_nhds
    h2)).congr_of_eventuallyEq h3, fun m => ?_⟩
  rw [h3.mfderiv_eq, h3.self_of_nhds]
  exact h1.mfderiv_eq _ h2 m

end Manifold

namespace FurtherProofs.PropertyP

section Stretch

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {σ : M → ℝ} {ρ : ℝ → ℝ} {x : M}

/-- The matrix of a stretched frame is positive definite. -/
theorem posDef_frameMatrix_stretchFrame (he : IsLocalFrameOn I E ∞ e univ) (h0 : 0 < ρ (σ x))
    (h1 : ρ (σ x) = 1 ∨ ∑ k, frameDeriv e k σ x * frameDeriv e k σ x = 1) :
    (frameMatrix he (stretchFrame e σ ρ) x).PosDef := by
  set v : Fin 4 → ℝ := fun k => frameDeriv e k σ x
  have h2 : frameMatrix he (stretchFrame e σ ρ) x =
      1 + (ρ (σ x) - 1) • Matrix.vecMulVec v v := frameMatrix_eq he fun i => by
    simp only [stretchFrame, frameGradient, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Matrix.one_apply, add_smul, ite_smul, one_smul, zero_smul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.smul_sum,
      smul_smul, smul_eq_mul, mul_assoc, v]
  rw [h2]
  rcases h1 with h1 | h1
  · rw [h1, sub_self, zero_smul, add_zero]
    exact .one
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun {u} hu => ?_⟩
  · ext a b
    simp [Matrix.vecMulVec_apply, Matrix.one_apply, eq_comm, mul_comm]
  · have h3 : star u ⬝ᵥ (1 + (ρ (σ x) - 1) • Matrix.vecMulVec v v) *ᵥ u =
        u ⬝ᵥ u + (ρ (σ x) - 1) * (v ⬝ᵥ u) ^ 2 := by
      rw [star_trivial, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, Matrix.smul_mulVec,
        dotProduct_smul, Matrix.vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul,
        dotProduct_comm u v, smul_eq_mul, smul_eq_mul, sq]
    have h4 : (v ⬝ᵥ u) ^ 2 ≤ (v ⬝ᵥ v) * (u ⬝ᵥ u) := by
      simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v u
    have h5 : v ⬝ᵥ v = 1 := h1
    have h6 : 0 < u ⬝ᵥ u := by simpa using Matrix.dotProduct_star_self_pos_iff.2 hu
    rw [h3]
    rw [h5, one_mul] at h4
    rcases (sq_nonneg (v ⬝ᵥ u)).eq_or_lt with h7 | h7
    · rwa [← h7, mul_zero, add_zero]
    · linarith [mul_pos h0 h7]

end Stretch

namespace TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {L : TwistedHalf f A c} {R : TwistedHalf f' A' c} {X X' : TwistedSpace}
  {i : OpenPartialHomeomorph L.toPiece X} {k : OpenPartialHomeomorph R.toPiece X} {T r : ℝ}
  {i' : OpenPartialHomeomorph L.toPiece X'} {k' : OpenPartialHomeomorph R.toPiece X'} {T' : ℝ}

/-- The points of a union lie in front of the neck in one of the halves, or in the neck. -/
theorem IsUnion.exists_eq (h : IsUnion L R X i k T) (hr : 0 < r) (x : X) :
    (∃ z, L.neckTime z < r ∧ i z = x) ∨ (∃ z, R.neckTime z < r ∧ k z = x) ∨
      ∃ t y, 0 < t ∧ t < 2 * T ∧ i (L.neck (t, y)) = x := by
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  have hT := h.one_le
  rcases lt_or_ge (σ x) T with h1 | h1
  · have h2 : x ∈ i.target := by rwa [hσ.left.target_eq]
    have h3 := i.map_target h2
    rw [hσ.left.source_eq] at h3
    rcases lt_or_ge (L.neckTime (i.symm x)) r with h4 | h4
    · exact Or.inl ⟨_, h4, i.right_inv h2⟩
    · obtain ⟨y, hy⟩ := L.isProductEnd.isNeckEnd.exists_eq _ (hr.trans_le h4)
      exact Or.inr (Or.inr ⟨_, y, hr.trans_le h4, h3, by rw [hy, i.right_inv h2]⟩)
  · have h2 : x ∈ k.target := by
      rw [hσ.right.target_eq]
      show -σ x < T
      linarith
    have h3 := k.map_target h2
    rw [hσ.right.source_eq] at h3
    have h4 := hσ.right.apply_eq _ h3
    rw [k.right_inv h2] at h4
    exact Or.inr (Or.inl ⟨_, by linarith, k.right_inv h2⟩)

/-- The halves of two unions along necks of different lengths are identified with each other, where
the time on the neck is changed by `b`. -/
theorem IsUnion.exists_map (h : IsUnion L R X i k T) (h' : IsUnion L R X' i' k' T') (hr : r < 1)
    {b : ℝ → ℝ} (hb0 : ∀ t ≤ r, b t = t) (hb1 : ∀ t, 2 * T - r ≤ t → b t = t + 2 * (T' - T)) :
    ∃ φ : X → X', (∀ z, L.neckTime z < r → φ (i z) = i' z) ∧
      (∀ z, R.neckTime z < r → φ (k z) = k' z) ∧
      ∀ t y, 0 < t → t < 2 * T → φ (i (L.neck (t, y))) = i' (L.neck (b t, y)) := by
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  have hT := h.one_le
  have hT' := h'.one_le
  have hL : ∀ z, L.neckTime z < 2 * T → i.symm (i z) = z ∧ σ (i z) + T = L.neckTime z :=
    fun z hz => ⟨i.left_inv (by rwa [hσ.left.source_eq]), by rw [hσ.left.apply_eq z hz]; ring⟩
  have hR : ∀ z, R.neckTime z < 2 * T → k.symm (k z) = z ∧ T - σ (k z) = R.neckTime z :=
    fun z hz => ⟨k.left_inv (by rwa [hσ.right.source_eq]), by linarith [hσ.right.apply_eq z hz]⟩
  refine ⟨fun x => if σ x + T < r then i' (i.symm x) else if T - σ x < r then k' (k.symm x) else
    i' (L.neck (b (σ x + T), (L.neck.symm (i.symm x)).2)), fun z hz => ?_, fun z hz => ?_,
    fun t y ht ht' => ?_⟩
  · obtain ⟨h1, h2⟩ := hL z (by linarith)
    simp only [h1, h2, if_pos hz]
  · obtain ⟨h1, h2⟩ := hR z (by linarith)
    have h3 : ¬ σ (k z) + T < r := by linarith
    simp only [h1, h2, if_neg h3, if_pos hz]
  · have h0 := L.isProductEnd.height (t, y) ht
    obtain ⟨h1, h2⟩ := hL (L.neck (t, y)) (h0.trans_lt ht')
    rw [h0] at h2
    simp only [h1, h2]
    split_ifs with h3 h4
    · rw [hb0 t h3.le]
    · have h5 := R.isProductEnd.height (2 * T - t, y) (sub_pos.2 ht')
      have h6 : k.symm (i (L.neck (t, y))) = R.neck (2 * T - t, y) := by
        rw [h.apply_neck t y ht ht']
        exact (hR _ (h5.trans_lt (by linarith))).1
      have h7 := h'.apply_neck (b t) y (by rw [hb1 t (by linarith)]; linarith)
        (by rw [hb1 t (by linarith)]; linarith)
      rw [h6, h7, hb1 t (by linarith)]
      congr 3
      ring
    · rw [L.neck.left_inv (L.isProductEnd.mem_source ht)]

/-- The neck of a union is a cylinder. -/
theorem isCylinder_neck {σ : X → ℝ} (hσ : IsLongNeck (Fin 2 → ℤˣ) L.toPiece.frame R.toPiece.frame
      X.frame i k L.neckTime R.neckTime σ T) :
    IsCylinder J Eq (fun (g : Fin 2 → ℤˣ) (y : N) => g • y) (sliceFrame f A) X.frame
      (fun x => σ x + T) (fun q => i (L.neck q)) (Ioo 0 (2 * T)) := by
  refine (L.isProductEnd.isProductPart.isCylinder.mono fun t ht => ht.1).map
    hσ.left.identification (fun x hx => ⟨by rw [hσ.left.source_eq]; exact hx.2, ?_,
      fun g => hσ.left.map_smul g x hx.2⟩) fun x hx => ?_
  · rw [hσ.left.apply_eq x hx.2, sub_add_cancel]
  · have h1 : x ∈ i.target := by
      rw [hσ.left.target_eq]
      show σ x < T
      linarith [hx.2]
    refine ⟨i.symm x, ?_, i.right_inv h1⟩
    have h2 := i.map_target h1
    rw [hσ.left.source_eq] at h2
    have h3 := hσ.left.apply_eq _ h2
    rw [i.right_inv h1] at h3
    exact ⟨by linarith [hx.1], h2⟩

/-- The map between two unions is smooth and carries the stretched frame along. -/
theorem IsUnion.exists_contMDiff_map (h : IsUnion L R X i k T) (h' : IsUnion L R X' i' k' T')
    {σ : X → ℝ} (hσ : IsLongNeck (Fin 2 → ℤˣ) L.toPiece.frame R.toPiece.frame X.frame i k L.neckTime
      R.neckTime σ T) (hr0 : 0 < r) (hr : r < 1) {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (hd : ∀ t, 0 < deriv b t) (hb0 : ∀ t ≤ r, b t = t)
    (hb1 : ∀ t, 2 * T - r ≤ t → b t = t + 2 * (T' - T)) :
    ∃ φ : X → X', (∀ z, L.neckTime z < r → φ (i z) = i' z) ∧
      (∀ z, R.neckTime z < r → φ (k z) = k' z) ∧
      (∀ t y, 0 < t → t < 2 * T → φ (i (L.neck (t, y))) = i' (L.neck (b t, y))) ∧
      ContMDiff (𝓡 4) (𝓡 4) ∞ φ ∧ ∀ x m, mfderiv (𝓡 4) (𝓡 4) φ x
        (stretchFrame X.frame (fun x => σ x + T) (fun t => (deriv b t)⁻¹) m x) =
          X'.frame m (φ x) := by
  obtain ⟨φ, h1, h2, h3⟩ := h.exists_map h' hr hb0 hb1
  obtain ⟨σ', hσ'⟩ := h'.exists_isLongNeck
  have hT := h.one_le
  have hT' := h'.one_le
  have hcL : Continuous L.neckTime := L.isNeckTimeFunction.contMDiff.continuous
  have hcR : Continuous R.neckTime := R.isNeckTimeFunction.contMDiff.continuous
  have hbm : StrictMono b := strictMono_of_deriv_pos hd
  have hmem : ∀ t ∈ Ioo 0 (2 * T), b t ∈ Ioo 0 (2 * T') := fun t ht => by
    have h4 := hbm ht.1
    have h5 := hbm ht.2
    rw [hb0 0 hr0.le] at h4
    rw [hb1 (2 * T) (by linarith)] at h5
    exact ⟨h4, by linarith⟩
  suffices key : ∀ x, ContMDiffAt (𝓡 4) (𝓡 4) ∞ φ x ∧ ∀ m, mfderiv (𝓡 4) (𝓡 4) φ x
      (stretchFrame X.frame (fun x => σ x + T) (fun t => (deriv b t)⁻¹) m x) =
        X'.frame m (φ x) from
    ⟨φ, h1, h2, h3, fun x => (key x).1, fun x => (key x).2⟩
  intro x
  rcases h.exists_eq hr0 x with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨t, y, ht, ht', rfl⟩
  · have h4 : z ∈ i.source := by
      rw [hσ.left.source_eq]
      show L.neckTime z < 2 * T
      linarith
    have h5 : z ∈ i'.source := by
      rw [hσ'.left.source_eq]
      show L.neckTime z < 2 * T'
      linarith
    obtain ⟨h6, h7⟩ := hσ.left.identification.contMDiffAt_of_eventually
      hσ'.left.identification h4 h5 (by
        filter_upwards [(isOpen_lt hcL continuous_const).mem_nhds hz] with w hw using h1 w hw)
    refine ⟨h6, fun m => ?_⟩
    rw [stretchFrame_eq_self, h7]
    have h8 : b =ᶠ[𝓝 (σ (i z) + T)] id := by
      rw [hσ.left.apply_eq z (by linarith), sub_add_cancel]
      filter_upwards [Iio_mem_nhds hz] with s hs using hb0 s (le_of_lt hs)
    rw [h8.deriv_eq, deriv_id, inv_one]
  · have h4 : z ∈ k.source := by
      rw [hσ.right.source_eq]
      show R.neckTime z < 2 * T
      linarith
    have h5 : z ∈ k'.source := by
      rw [hσ'.right.source_eq]
      show R.neckTime z < 2 * T'
      linarith
    obtain ⟨h6, h7⟩ := hσ.right.identification.contMDiffAt_of_eventually
      hσ'.right.identification h4 h5 (by
        filter_upwards [(isOpen_lt hcR continuous_const).mem_nhds hz] with w hw using h2 w hw)
    refine ⟨h6, fun m => ?_⟩
    rw [stretchFrame_eq_self, h7]
    have h8 : b =ᶠ[𝓝 (σ (k z) + T)] fun t => t + 2 * (T' - T) := by
      have h9 := hσ.right.apply_eq z (by linarith)
      filter_upwards [Ioi_mem_nhds (show 2 * T - r < σ (k z) + T by linarith)] with s hs
        using hb1 s (le_of_lt hs)
    rw [h8.deriv_eq, ((hasDerivAt_id' _).add_const _).deriv, inv_one]
  · obtain ⟨β, hβs, hβt, hβ, hβ'⟩ := exists_smooth_inverse isOpen_Ioo (convex_Ioo 0 (2 * T))
      hb.contDiffOn fun t _ => hd t
    have hc := (isCylinder_neck hσ).stretch (ρ := fun t => (deriv b t)⁻¹) isOpen_Ioo
      (hσ.time.contMDiff.add contMDiff_const) (sum_sliceFrame L.isProductEnd.turn_mem)
      (hβ ▸ hb.contDiffOn) hβ' hβs (fun t _ => (inv_pos.2 (hd t)).ne') (fun t _ => by
        rw [inv_inv, hβ]
        exact (hb.differentiable (by simp) t).hasDerivAt) (σ' := fun x => b (σ x + T))
      (fun x _ => by rw [hβ]) fun x hx => by
        rw [hβt] at hx
        obtain ⟨s, hs, hsx⟩ := hx
        rwa [← hbm.injective hsx]
    have hbt : b t ∈ β.target := by
      rw [hβt]
      exact mem_image_of_mem b ⟨ht, ht'⟩
    have hβb : β.symm (b t) = t := by
      rw [← hβ]
      exact β.left_inv (by rw [hβs]; exact ⟨ht, ht'⟩)
    obtain ⟨F, hF1, -, hF3, hF4⟩ := (isCylinder_neck hσ').exists_transfer (c := 0) hc hbt
      (by rw [add_zero]; exact hmem t ⟨ht, ht'⟩) y (O := {q | q.1 ∈ β.target})
      ((β.open_target.preimage continuous_fst).mem_nhds hbt)
    rw [hβb] at hF1 hF3 hF4
    simp only [add_zero] at hF3
    have hF : φ =ᶠ[𝓝 (i (L.neck (t, y)))] F := by
      filter_upwards [hF3] with z hz
      obtain ⟨q, hq, rfl, hq'⟩ := hz
      have h5 := β.map_target hq
      rw [hβs] at h5
      rw [h3 _ _ h5.1 h5.2, ← hq', ← hβ, β.right_inv hq]
    refine ⟨hF1.congr_of_eventuallyEq hF, fun m => ?_⟩
    rw [hF.mfderiv_eq, hF.self_of_nhds]
    exact hF4 m

/-- **Unions along necks of different lengths** are the same manifold with the same complex
structure, and the frame is stretched by a positive factor in the direction of the neck. -/
theorem IsUnion.exists_isFrameDiffeo (h : IsUnion L R X i k T) (h' : IsUnion L R X' i' k' T')
    (hr : r < 1) :
    ∃ (φ : X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ X') (e' : Fin 4 → (x : X) → TangentSpace (𝓡 4) x) (K : Set X),
      (IsFrameDiffeo (Fin 2 → ℤˣ) e' X'.frame φ ∧
        IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ e' univ ∧ IsTwist e' pairTwist) ∧
      (IsCompact K ∧ ∀ x ∉ K, ∀ m, e' m x = X.frame m x) ∧
      (∀ x, (frameMatrix X.isLocalFrameOn e' x).PosDef) ∧
      (∀ x, X'.complexField (φ x) = X.complexField x) ∧
      (∀ z, L.neckTime z < r → φ (i z) = i' z) ∧ ∀ z, R.neckTime z < r → φ (k z) = k' z := by
  wlog hr0 : 0 < r generalizing r
  · obtain ⟨φ, e', K, h1, h2, h3, h4, h5, h6⟩ := this (r := 1 / 2) (by norm_num) (by norm_num)
    exact ⟨φ, e', K, h1, h2, h3, h4, fun z hz => h5 z (by linarith), fun z hz => h6 z (by linarith)⟩
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  obtain ⟨σ', hσ'⟩ := h'.exists_isLongNeck
  have hT := h.one_le
  have hT' := h'.one_le
  obtain ⟨b, hbm, hd, hb0, hb1, hb0', hb1'⟩ := SmoothReparam.exists_diffeomorph_eq_affine (a := r)
    (b := 2 * T - r) (α₀ := 1) (β₀ := 0) (α₁ := 1) (β₁ := 2 * (T' - T)) (by linarith) one_pos
    one_pos (by linarith)
  simp only [one_mul, add_zero, sub_zero, div_one] at hb0 hb1 hb0' hb1'
  have hb : ContDiff ℝ ∞ b := contMDiff_iff_contDiff.1 b.contMDiff
  have hbs : ContDiff ℝ ∞ b.symm := contMDiff_iff_contDiff.1 b.symm.contMDiff
  have hd' : ∀ t, 0 < deriv b.symm t := fun t => by
    have h1 := (hb.differentiable (by simp) (b.symm t)).hasDerivAt.comp t
      (hbs.differentiable (by simp) t).hasDerivAt
    have h2 : b ∘ b.symm = id := funext b.apply_symm_apply
    rw [h2] at h1
    have h3 := h1.unique (hasDerivAt_id t)
    exact pos_of_mul_pos_right (h3 ▸ one_pos) (hd _).le
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := h.exists_contMDiff_map h' hσ hr0 hr hb hd hb0 hb1
  obtain ⟨ψ, h1', h2', h3', h4', -⟩ := h'.exists_contMDiff_map h hσ' hr0 hr hbs hd' hb0'
    fun t ht => by rw [hb1' t (by linarith)]; ring
  have hbmem : ∀ t, 0 < t → t < 2 * T → 0 < b t ∧ b t < 2 * T' := fun t ht ht' => by
    have h6 := hbm ht
    have h7 := hbm ht'
    rw [hb0 0 hr0.le] at h6
    rw [hb1 (2 * T) (by linarith)] at h7
    exact ⟨h6, by linarith⟩
  have hbmem' : ∀ t, 0 < t → t < 2 * T' → 0 < b.symm t ∧ b.symm t < 2 * T := fun t ht ht' => by
    have h6 := strictMono_of_deriv_pos hd' ht
    have h7 := strictMono_of_deriv_pos hd' ht'
    rw [hb0' 0 hr0.le] at h6
    rw [hb1' (2 * T') (by linarith)] at h7
    exact ⟨h6, by linarith⟩
  let Φ : X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ X' :=
    { toFun := φ
      invFun := ψ
      left_inv := fun x => by
        rcases h.exists_eq hr0 x with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨t, y, ht, ht', rfl⟩
        · rw [h1 z hz, h1' z hz]
        · rw [h2 z hz, h2' z hz]
        · obtain ⟨h6, h7⟩ := hbmem t ht ht'
          rw [h3 t y ht ht', h3' _ y h6 h7, b.symm_apply_apply]
      right_inv := fun x => by
        rcases h'.exists_eq hr0 x with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨t, y, ht, ht', rfl⟩
        · rw [h1' z hz, h1 z hz]
        · rw [h2' z hz, h2 z hz]
        · obtain ⟨h6, h7⟩ := hbmem' t ht ht'
          rw [h3' t y ht ht', h3 _ y h6 h7, b.apply_symm_apply]
      contMDiff_toFun := h4
      contMDiff_invFun := h4' }
  have hτ : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ fun x => σ x + T := hσ.time.contMDiff.add contMDiff_const
  have hone : ∀ {t}, t < r ∨ 2 * T - r < t → (deriv b t)⁻¹ = 1 := fun {t} ht => by
    rcases ht with ht | ht
    · have h6 : b =ᶠ[𝓝 t] id := by
        filter_upwards [Iio_mem_nhds ht] with s hs using hb0 s (le_of_lt hs)
      rw [h6.deriv_eq, deriv_id, inv_one]
    · have h6 : b =ᶠ[𝓝 t] fun t => t + 2 * (T' - T) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs using hb1 s (le_of_lt hs)
      rw [h6.deriv_eq, ((hasDerivAt_id' _).add_const _).deriv, inv_one]
  have hgrad : ∀ x, (deriv b (σ x + T))⁻¹ = 1 ∨ ∑ m, frameDeriv X.frame m (fun x => σ x + T) x *
      frameDeriv X.frame m (fun x => σ x + T) x = 1 := fun x => by
    by_cases h6 : σ x + T ∈ Ioo 0 (2 * T)
    · exact Or.inr ((isCylinder_neck hσ).sum_frameDeriv_time isOpen_Ioo hτ
        (sum_sliceFrame L.isProductEnd.turn_mem) h6)
    · refine Or.inl (hone ?_)
      rcases lt_or_ge (σ x + T) r with h7 | h7
      · exact Or.inl h7
      · have h8 : ¬ σ x + T < 2 * T := fun h8 => h6 ⟨by linarith, h8⟩
        exact Or.inr (by linarith)
  have hpos : ∀ x, 0 < (deriv b (σ x + T))⁻¹ := fun x => inv_pos.2 (hd _)
  refine ⟨Φ, stretchFrame X.frame (fun x => σ x + T) fun t => (deriv b t)⁻¹,
    i '' {z | r ≤ L.neckTime z ∧ L.neckTime z ≤ 2 * T - r}, ⟨⟨fun g x => ?_, fun x m => h5 x m⟩,
      isLocalFrameOn_stretchFrame X.isLocalFrameOn hτ ?_ hpos hgrad, X.isTwist.stretchFrame hτ ?_⟩,
    ⟨?_, fun x hx m => stretchFrame_eq_self (ρ := fun t => (deriv b t)⁻¹) (hone ?_) m⟩,
    fun x => posDef_frameMatrix_stretchFrame X.isLocalFrameOn (hpos x) (hgrad x), fun x => ?_, h1,
    h2⟩
  · show φ (g • x) = g • φ x
    rcases h.exists_eq hr0 x with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨t, y, ht, ht', rfl⟩
    · rw [← hσ.left.map_smul g z (by linarith), h1 _ (by rwa [L.isNeckTimeFunction.smul]), h1 z hz,
        hσ'.left.map_smul g z (by linarith)]
    · rw [← hσ.right.map_smul g z (by linarith), h2 _ (by rwa [R.isNeckTimeFunction.smul]), h2 z hz,
        hσ'.right.map_smul g z (by linarith)]
    · obtain ⟨h6, h7⟩ := hbmem t ht ht'
      have h8 := L.isProductEnd.height (t, y) ht
      have h9 := L.isProductEnd.height (b t, y) h6
      rw [← hσ.left.map_smul g _ (h8.trans_lt ht'), ← L.isProductEnd.smul g t y ht, h3 _ _ ht ht',
        h3 _ _ ht ht', L.isProductEnd.smul g _ y h6, hσ'.left.map_smul g _ (h9.trans_lt h7)]
  · exact ((contDiff_infty_iff_deriv.1 hb).2.inv fun t => (hd t).ne').comp_contMDiff hτ
  · exact fun g x => by rw [hσ.time.smul]
  · have hc : Continuous L.neckTime := L.isNeckTimeFunction.contMDiff.continuous
    refine ((L.isCompact_le (2 * T)).of_isClosed_subset ((isClosed_le continuous_const hc).inter
      (isClosed_le hc continuous_const)) fun z hz => ⟨?_, ?_⟩).image_of_continuousOn
        (i.continuousOn.mono fun z hz => ?_)
    · rw [L.time_eq_of_neckTime z (hr0.trans_le hz.1)]
      linarith
    · linarith [show L.neckTime z ≤ 2 * T - r from hz.2]
    · rw [hσ.left.source_eq]
      show L.neckTime z < 2 * T
      linarith [show L.neckTime z ≤ 2 * T - r from hz.2]
  · by_contra h6
    push Not at h6
    have h7 : x ∈ i.target := by
      rw [hσ.left.target_eq]
      show σ x < T
      linarith [h6.2]
    have h8 := i.map_target h7
    rw [hσ.left.source_eq] at h8
    have h9 := hσ.left.apply_eq _ h8
    rw [i.right_inv h7] at h9
    exact hx ⟨_, ⟨by linarith [h6.1], by linarith [h6.2]⟩, i.right_inv h7⟩
  · show X'.complexField (φ x) = X.complexField x
    have hL : ∀ z, L.neckTime z < 2 * T → z ∈ i.source := fun z hz => by rwa [hσ.left.source_eq]
    have hL' : ∀ z, L.neckTime z < 2 * T' → z ∈ i'.source := fun z hz => by
      rwa [hσ'.left.source_eq]
    rcases h.exists_eq hr0 x with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨t, y, ht, ht', rfl⟩
    · rw [h1 z hz, h.complexField_left z (hL z (by linarith)),
        h'.complexField_left z (hL' z (by linarith))]
    · have h6 : z ∈ k.source := by
        rw [hσ.right.source_eq]
        exact hz.trans (by linarith)
      have h7 : z ∈ k'.source := by
        rw [hσ'.right.source_eq]
        exact hz.trans (by linarith)
      rw [h2 z hz, h.complexField_right z h6, h'.complexField_right z h7]
    · obtain ⟨h6, h7⟩ := hbmem t ht ht'
      have h8 := L.isProductEnd.height (t, y) ht
      have h9 := L.isProductEnd.height (b t, y) h6
      rw [h3 t y ht ht', h.complexField_left _ (hL _ (h8.trans_lt ht')),
        h'.complexField_left _ (hL' _ (h9.trans_lt h7)), L.complexField_neck t y ht,
        L.complexField_neck _ y h6]

end TwistedHalf

end FurtherProofs.PropertyP
