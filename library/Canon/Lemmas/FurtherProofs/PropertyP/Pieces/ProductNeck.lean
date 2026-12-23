/-
The frame of a four-manifold on a neck which is a cylinder over a closed three-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductPart
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CylinderMap
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Reframe
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Necks with the coordinates of a cylinder

Let a framed four-manifold contain the cylinder over a closed framed three-manifold `N`.  Each part
of this neck which lies between two times becomes a product part in the sense of
`FurtherProofs.PropertyP.IsProductPart` when the frame is changed on a compact set.

## Main results

* `FurtherProofs.PropertyP.IsCylinderMap.exists_isProductPart`
* `FurtherProofs.PropertyP.TwistedSpace.exists_isProductPart_frame`: the same for twisted spaces,
  and the complex structure does not depend on the time, either.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold Manifold.ClosedBall Function
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [BoundarylessManifold J N]
  [CompactSpace N] [Nonempty N] {f : Fin 3 → (y : N) → TangentSpace J y}

section Frame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {Φ : ℝ × N → M}
  {e : Fin 4 → (x : M) → TangentSpace I x} {q q' : G → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- If a frame has the orientation of another one, this one has the orientation of the first. -/
theorem exists_frame_eq_sum {n : ℕ} {e e' : Fin n → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) {x : M} (h : frameVectors he e' x ∈ PositiveFrames n) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, 0 < A.det ∧ ∀ i, e i x = ∑ j, A i j • e' j x := by
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => frameVectors he e' x i j
  have hB : 0 < B.det := mem_positiveFrames_iff.1 h
  have h1 : ∀ k, e' k x = ∑ j, B k j • e j x := fun k => (sum_frameVectors he e' x k).symm
  refine ⟨B⁻¹, by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_pos.2 hB,
    fun i => ?_⟩
  simp only [h1, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul B hB.ne'.isUnit,
    Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ N] [BoundarylessManifold J N] [Nonempty N]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- The part of a cylinder between two times is compact. -/
theorem IsCylinderMap.isCompact_image (h : IsCylinderMap I J G univ Φ) (a b : ℝ) :
    IsCompact (Φ '' {p | p.1 ∈ Icc a b}) := by
  have h1 : {p : ℝ × N | p.1 ∈ Icc a b} = Icc a b ×ˢ univ := by
    ext p
    simp
  rw [h1]
  exact (isCompact_Icc.prod isCompact_univ).image (continuous_iff_continuousAt.2 fun p =>
    (h.contMDiffAt isOpen_univ (mem_univ p.1)).continuousAt)

/-- **A product neck.**  If the coordinates are positively oriented, the frame may be changed between
two times so that the neck becomes a product part between the times `-T` and `T`. -/
theorem IsCylinderMap.exists_isProductPart (h : IsCylinderMap I J G univ Φ)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (hf : IsLocalFrameOn J E' ∞ f univ)
    (ht' : IsTwist f q') (hpos : ∀ p : ℝ × N, 0 < (Matrix.of fun i k =>
      he.coeff k (Φ p) (mfderiv (𝓘(ℝ, ℝ).prod J) I Φ p (cylinderFrame f i p))).det) (T : ℝ) :
    ∃ e' : Fin 4 → (x : M) → TangentSpace I x, IsLocalFrameOn I E ∞ e' univ ∧ IsTwist e' q ∧
      (∀ x, frameVectors he e' x ∈ PositiveFrames 4) ∧
      (∀ x ∉ Φ '' {p | p.1 ∈ Icc (-(T + 1)) (T + 1)}, ∀ i, e' i x = e i x) ∧
      ∃ (τ : M → ℝ) (R : N → Matrix (Fin 4) (Fin 4) ℝ) (j : OpenPartialHomeomorph (ℝ × N) M),
        IsProductPart G f e' (Ioo (-T) T) τ R j ∧ ∀ p, j p = Φ p := by
  have hinj : Injective Φ := fun p p' => h.injOn (mem_univ _) (mem_univ _)
  obtain ⟨e', R, he', ht1, hpos', heq, hR, hR', hturn⟩ := h.exists_frame isOpen_univ convex_univ he
    ht hf ht' (fun p _ => hpos p) (subset_univ _) (h.isCompact_image (-(T + 1)) (T + 1)).isClosed
    (l := fun t => Real.smoothTransition (T + 1 - t) * Real.smoothTransition (T + 1 + t))
    ((Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)))
    (fun t => ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩) (fun t _ ht => by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with ht | ht
      · rw [Real.smoothTransition.zero_of_nonpos (x := T + 1 + t) (by linarith), mul_zero]
      · rw [Real.smoothTransition.zero_of_nonpos (x := T + 1 - t) (by linarith), zero_mul])
    (mem_univ 0)
  obtain ⟨j, hj1, hj2, hj3, hj4, hj5⟩ := (h.mono (subset_univ (Ioo (-T) T))).exists_chart isOpen_Ioo
  refine ⟨e', he', ht1, hpos', heq, extend Φ Prod.fst fun _ => T, R, j,
    ⟨hj1, ?_, hj4, hj5, hR, hR', fun p i hp => ?_, fun p _ => ?_, fun g t y _ => ?_⟩, hj3⟩
  · rw [hj2]
    ext x
    by_cases hx : x ∈ range Φ
    · obtain ⟨p, rfl⟩ := hx
      rw [hinj.mem_set_image, mem_ofPred_eq, mem_ofPred_eq, hinj.extend_apply]
    · refine iff_of_false (fun h1 => hx (image_subset_range _ _ h1)) ?_
      rw [mem_ofPred_eq, extend_apply' _ _ _ hx]
      exact fun h1 => h1.2.false
  · rw [hj3, ← hturn p (mem_univ _) (by
      rw [Real.smoothTransition.one_of_one_le (by linarith [hp.2]),
        Real.smoothTransition.one_of_one_le (by linarith [hp.1]), mul_one]) i,
      show ⇑j = Φ from funext hj3]
  · rw [hj3, hinj.extend_apply]
  · rw [hj3, hj3, h.smul g t y (mem_univ t)]

omit [Nonempty N] in
/-- **The complex structure on a neck** may be changed on a compact set so that it does not depend
on the time between `-T` and `T`. -/
theorem IsCylinderMap.exists_isComplexField (h : IsCylinderMap I J G univ Φ)
    {he : IsLocalFrameOn I E ∞ e univ} {s : M → ℍ[ℝ]} (hs : IsComplexField he G s) (T : ℝ) :
    ∃ s', IsComplexField he G s' ∧ ∀ t ∈ Icc (-T) T, ∀ y, s' (Φ (t, y)) = s (Φ (0, y)) := by
  have hinj : Injective Φ := fun p p' => h.injOn (mem_univ _) (mem_univ _)
  have hloc : ∀ p, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞ Φ p := fun p =>
    h.isLocalDiffeomorphAt isOpen_univ p (mem_univ p.1)
  have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod J) I ∞ Φ := fun p => (hloc p).contMDiffAt
  let g : ℝ → ℝ := fun t =>
    t * (1 - Real.smoothTransition (T + 1 - t) * Real.smoothTransition (T + 1 + t))
  have hg : ContDiff ℝ ∞ g := contDiff_id.mul (contDiff_const.sub
    ((Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id))))
  have hg0 : ∀ t ∈ Icc (-T) T, g t = 0 := fun t ht => by
    simp only [g]
    rw [Real.smoothTransition.one_of_one_le (by linarith [ht.2]),
      Real.smoothTransition.one_of_one_le (by linarith [ht.1]), mul_one, sub_self, mul_zero]
  have hg1 : ∀ t ∉ Icc (-(T + 1)) (T + 1), g t = t := fun t ht => by
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    simp only [g]
    rcases ht with ht | ht
    · rw [Real.smoothTransition.zero_of_nonpos (x := T + 1 + t) (by linarith), mul_zero, sub_zero,
        mul_one]
    · rw [Real.smoothTransition.zero_of_nonpos (x := T + 1 - t) (by linarith), zero_mul, sub_zero,
        mul_one]
  let s' : M → ℍ[ℝ] := extend Φ (fun p => s (Φ (g p.1, p.2))) s
  have h1 : ∀ p, s' (Φ p) = s (Φ (g p.1, p.2)) := fun p => hinj.extend_apply _ _ p
  have hK : IsCompact (Φ '' (Icc (-(T + 1)) (T + 1) ×ˢ univ)) :=
    (isCompact_Icc.prod isCompact_univ).image hΦ.continuous
  have h2 : ∀ x ∉ Φ '' (Icc (-(T + 1)) (T + 1) ×ˢ univ), s' x = s x := fun x hx => by
    by_cases hx' : ∃ p, Φ p = x
    · obtain ⟨p, rfl⟩ := hx'
      rw [h1, hg1 _ fun hp => hx ⟨p, ⟨hp, mem_univ _⟩, rfl⟩]
    · exact extend_apply' _ _ _ hx'
  refine ⟨s', hs.congr (fun x => ?_) (fun x => ?_) (fun a x => ?_) hK h2, fun t ht y => ?_⟩
  · by_cases hx : x ∈ Φ '' (Icc (-(T + 1)) (T + 1) ×ˢ univ)
    · obtain ⟨p, -, rfl⟩ := hx
      have h3 : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × N => s (Φ (g p.1, p.2)) :=
        hs.contMDiff.comp (hΦ.comp ((hg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))
      refine ((h3 _).comp (Φ p) (hloc p).localInverse_contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [(hloc p).localInverse_eventuallyEq_right] with y hy
      exact (congrArg s' hy.symm).trans (h1 _)
    · refine (hs.contMDiff x).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy using h2 y hy
  · by_cases hx : ∃ p, Φ p = x
    · obtain ⟨p, rfl⟩ := hx
      rw [h1, hs.mul_self]
    · rw [show s' x = s x from extend_apply' _ _ _ hx, hs.mul_self]
  · by_cases hx : ∃ p, Φ p = x
    · obtain ⟨p, rfl⟩ := hx
      rw [← h.smul a p.1 p.2 (mem_univ _), h1, h1, h.smul a _ p.2 (mem_univ _), hs.smul]
    · have hx' : ¬ ∃ p, Φ p = a • x := fun ⟨p, hp⟩ => hx ⟨(p.1, a⁻¹ • p.2), by
        rw [h.smul a⁻¹ p.1 p.2 (mem_univ _), hp, inv_smul_smul]⟩
      rw [show s' (a • x) = s (a • x) from extend_apply' _ _ _ hx',
        show s' x = s x from extend_apply' _ _ _ hx, hs.smul]
  · rw [h1, hg0 t ht]

end Frame

variable [MulAction (Fin 2 → ℤˣ) N] {q' : (Fin 2 → ℤˣ) → ℍ[ℝ]}

/-- **A product neck in a twisted space**, on which the complex structure does not depend on the
time, either.  The frame only changes between two times. -/
theorem TwistedSpace.exists_isProductPart_frame (X : TwistedSpace) {Φ : ℝ × N → X}
    (h : IsCylinderMap (𝓡 4) J (Fin 2 → ℤˣ) univ Φ) (hf : IsLocalFrameOn J E' ∞ f univ)
    (ht' : IsTwist f q') (hpos : ∀ p : ℝ × N, 0 < (Matrix.of fun i k =>
      X.isLocalFrameOn.coeff k (Φ p)
        (mfderiv (𝓘(ℝ, ℝ).prod J) (𝓡 4) Φ p (cylinderFrame f i p))).det) (T : ℝ) :
    ∃ (Y : TwistedSpace) (i : X.toPiece → Y.toPiece), Y.card = X.card ∧ Piece.IsPart i ∧
      Surjective i ∧ (∀ x ∉ Φ '' {p | p.1 ∈ Icc (-(T + 1)) (T + 1)}, ∀ k,
        mfderiv (𝓡 4) (𝓡 4) i x (X.toPiece.frame k x) = Y.toPiece.frame k (i x)) ∧
      ∃ (τ : Y → ℝ) (R : N → Matrix (Fin 4) (Fin 4) ℝ) (j : OpenPartialHomeomorph (ℝ × N) Y),
        IsProductPart (Fin 2 → ℤˣ) f Y.frame (Ioo (-T) T) τ R j ∧ (∀ p, j p = i (Φ p)) ∧
          ∀ t ∈ Icc (-T) T, ∀ y, Y.complexField (j (t, y)) = X.complexField (Φ (0, y)) := by
  obtain ⟨s, hs, hsT⟩ := h.exists_isComplexField X.isComplexField T
  obtain ⟨e', he', ht1, hpos', heq, τ, R, j, hj, hjΦ⟩ :=
    h.exists_isProductPart X.isLocalFrameOn X.isTwist hf ht' hpos T
  obtain ⟨r, hr⟩ := (h.isCompact_image (-(T + 1)) (T + 1)).bddAbove_image
    X.isEndSystem.contMDiff.continuous.continuousOn
  let Y := (X.refield hs).reframe he' ht1 (le_max_right r 0) fun x hx i => (heq x (fun hxK =>
    ((hr (mem_image_of_mem _ hxK)).trans (le_max_left r 0)).not_gt hx) i).symm
  exact ⟨Y, id, rfl, Piece.isPart_reframe Y.toPiece X.isLocalFrameOn X.isTwist fun x =>
    exists_frame_eq_sum X.isLocalFrameOn (hpos' x), surjective_id, fun x hx k =>
      (congrArg (fun B => B (X.frame k x)) (mfderiv_id (M := X))).trans (heq x hx k).symm, τ, R, j,
    hj, hjΦ, fun t ht y => (congrArg s (hjΦ _)).trans (hsT t ht y)⟩

/-- **A product neck in a twisted space**, on which the complex structure does not depend on the
time, either. -/
theorem TwistedSpace.exists_isProductPart_complexField (X : TwistedSpace) {Φ : ℝ × N → X}
    (h : IsCylinderMap (𝓡 4) J (Fin 2 → ℤˣ) univ Φ) (hf : IsLocalFrameOn J E' ∞ f univ)
    (ht' : IsTwist f q') (hpos : ∀ p : ℝ × N, 0 < (Matrix.of fun i k =>
      X.isLocalFrameOn.coeff k (Φ p)
        (mfderiv (𝓘(ℝ, ℝ).prod J) (𝓡 4) Φ p (cylinderFrame f i p))).det) (T : ℝ) :
    ∃ (Y : TwistedSpace) (i : X.toPiece → Y.toPiece), Y.card = X.card ∧ Piece.IsPart i ∧
      Surjective i ∧ (∃ K, IsCompact K ∧ ∀ x ∉ K, ∀ k,
        mfderiv (𝓡 4) (𝓡 4) i x (X.toPiece.frame k x) = Y.toPiece.frame k (i x)) ∧
      ∃ (τ : Y → ℝ) (R : N → Matrix (Fin 4) (Fin 4) ℝ) (j : OpenPartialHomeomorph (ℝ × N) Y),
        IsProductPart (Fin 2 → ℤˣ) f Y.frame (Ioo (-T) T) τ R j ∧ (∀ p, j p = i (Φ p)) ∧
          ∀ t ∈ Icc (-T) T, ∀ y, Y.complexField (j (t, y)) = X.complexField (Φ (0, y)) := by
  obtain ⟨Y, i, h1, h2, h3, h4, h5⟩ := X.exists_isProductPart_frame h hf ht' hpos T
  exact ⟨Y, i, h1, h2, h3, ⟨_, h.isCompact_image _ _, h4⟩, h5⟩

/-- **A product neck in a twisted space.** -/
theorem TwistedSpace.exists_isProductPart (X : TwistedSpace) {Φ : ℝ × N → X}
    (h : IsCylinderMap (𝓡 4) J (Fin 2 → ℤˣ) univ Φ) (hf : IsLocalFrameOn J E' ∞ f univ)
    (ht' : IsTwist f q') (hpos : ∀ p : ℝ × N, 0 < (Matrix.of fun i k =>
      X.isLocalFrameOn.coeff k (Φ p)
        (mfderiv (𝓘(ℝ, ℝ).prod J) (𝓡 4) Φ p (cylinderFrame f i p))).det) (T : ℝ) :
    ∃ (Y : TwistedSpace) (i : X.toPiece → Y.toPiece), Y.card = X.card ∧ Piece.IsPart i ∧
      Surjective i ∧ (∃ K, IsCompact K ∧ ∀ x ∉ K, ∀ k,
        mfderiv (𝓡 4) (𝓡 4) i x (X.toPiece.frame k x) = Y.toPiece.frame k (i x)) ∧
      ∃ (τ : Y → ℝ) (R : N → Matrix (Fin 4) (Fin 4) ℝ) (j : OpenPartialHomeomorph (ℝ × N) Y),
        IsProductPart (Fin 2 → ℤˣ) f Y.frame (Ioo (-T) T) τ R j ∧ ∀ p, j p = i (Φ p) := by
  obtain ⟨Y, i, h1, h2, h3, h4, τ, R, j, h5, h6, -⟩ :=
    X.exists_isProductPart_complexField h hf ht' hpos T
  exact ⟨Y, i, h1, h2, h3, h4, τ, R, j, h5, h6⟩

end FurtherProofs.PropertyP
