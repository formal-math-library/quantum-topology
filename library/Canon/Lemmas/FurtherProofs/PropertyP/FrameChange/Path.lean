/-
Smooth paths of frames.
-/
import Canon.Lemmas.Matrix.SmoothSqrt
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Spaces

/-!
# Paths of frames

A path of frames which only changes on a compact set is continuous with respect to the closeness of
frames.  Two frames with one orientation which outside of a compact set are rotations of each other
are joined by such a path up to a rotation at each point.

## Main definitions

* `FurtherProofs.PropertyP.IsFramePath he f K`: the frames `f t` depend smoothly on `t` and are
  equal to `e` outside of `K`.
* `FurtherProofs.PropertyP.frameBetween e P s`: the frames between `e` and the frame with the
  matrix `P` in it.

## Main results

* `FurtherProofs.PropertyP.IsFramePath.eventually_isFrameNear`: continuity.
* `FurtherProofs.PropertyP.exists_isFramePath`: paths between frames up to rotations.
-/

open scoped Manifold ContDiff Matrix Quaternion
open MeasureTheory Set Manifold Filter Topology

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {f : Λ → Fin 4 → (x : M) → TangentSpace I x} {K : Set M}

/-- The frames `f t` depend smoothly on `t` and the point, and they are equal to `e` outside
of `K`.  The parameter `t` may have several components. -/
structure IsFramePath (he : IsLocalFrameOn I E ∞ e univ)
    (f : Λ → Fin 4 → (x : M) → TangentSpace I x) (K : Set M) : Prop where
  isLocalFrameOn (t : Λ) : IsLocalFrameOn I E ∞ (f t) univ
  contMDiff (i j : Fin 4) : ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ) ∞
    fun p : Λ × M => frameMatrix he (f p.1) p.2 i j
  eq_of_notMem (t : Λ) (i : Fin 4) {x : M} : x ∉ K → f t i x = e i x

/-- The derivatives along a field of a smooth family of functions form a smooth family. -/
theorem contMDiff_frameDeriv_family {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (he : IsLocalFrameOn I E ∞ e univ) (i : Fin 4) {F : Λ × M → V}
    (hF : ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, V) ∞ F) :
    ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, V) ∞
      fun p : Λ × M => frameDeriv e i (fun x => F (p.1, x)) p.2 := by
  set X : Fin 1 → (p : Λ × M) → TangentSpace (𝓘(ℝ, Λ).prod I) p := fun _ p => ((0 : Λ), e i p.2)
    with hX
  have hXs : ContMDiff (𝓘(ℝ, Λ).prod I) (𝓘(ℝ, Λ).prod I).tangent ∞
      fun p => (⟨p, X 0 p⟩ : TangentBundle (𝓘(ℝ, Λ).prod I) (Λ × M)) :=
    contMDiff_equivTangentBundleProd_symm.comp
      (((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, Λ) : Λ → Type _)).comp
        contMDiff_fst).prodMk ((contMDiff_totalSpace_of_isLocalFrameOn he i).comp contMDiff_snd))
  refine (contMDiff_frameDeriv hXs hF).congr fun p => ?_
  simp only [frameDeriv]
  rw [mfderiv_prod_eq_add_apply (hF.mdifferentiableAt (by simp))]
  simp only [hX]
  exact ((congrArg (· + _) (map_zero _)).trans (zero_add _)).symm

/-- The matrices of three frames in each other. -/
theorem frameMatrix_mul {f g : Fin 4 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (hf : IsLocalFrameOn I E ∞ f univ) (x : M) :
    frameMatrix hf g x * frameMatrix he f x = frameMatrix he g x := by
  refine (frameMatrix_eq he fun i => ?_).symm
  conv_lhs => rw [← sum_frameMatrix_smul hf g i x]
  simp only [Matrix.mul_apply, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.smul_sum, sum_frameMatrix_smul]

namespace IsFramePath

variable (h : IsFramePath he f K)

include h

/-- The matrices with respect to a frame of the path. -/
theorem contMDiff_frameMatrix (t₀ : Λ) (i j : Fin 4) : ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ) ∞
    fun p : Λ × M => frameMatrix (h.isLocalFrameOn t₀) (f p.1) p.2 i j := by
  have h1 : ∀ p : Λ × M, frameMatrix (h.isLocalFrameOn t₀) (f p.1) p.2 i j =
      ∑ k, frameMatrix he (f p.1) p.2 i k * frameMatrix (h.isLocalFrameOn t₀) e p.2 k j :=
    fun p => by rw [← Matrix.mul_apply, frameMatrix_mul]
  simp_rw [h1]
  exact ContMDiff.sum fun k _ => (h.contMDiff i k).mul
    ((Manifold.contMDiff_frameMatrix (h.isLocalFrameOn t₀) he k j).comp contMDiff_snd)

/-- **Paths of frames are continuous.** -/
theorem eventually_isFrameNear [T2Space M] (hK : IsCompact K) (t₀ : Λ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝 t₀, IsFrameNear (h.isLocalFrameOn t₀) (f t) K δ := by
  set ht₀ := h.isLocalFrameOn t₀
  have key : ∀ {F : Λ × M → ℝ}, Continuous F → (∀ x, F (t₀, x) = 0) →
      ∀ᶠ t in 𝓝 t₀, ∀ x ∈ K, |F (t, x)| ≤ δ := fun {F} hF h0 =>
    hK.eventually_forall_of_forall_eventually fun x _ =>
      (hF.abs.continuousAt.eventually_lt_const (by simpa [h0] using hδ)).mono fun _ h => h.le
  have hone : ∀ x, frameMatrix ht₀ (f t₀) x = 1 := fun x =>
    frameMatrix_eq ht₀ fun i => by simp [Matrix.one_apply]
  have hnot : ∀ t, ∀ x ∉ K, ∀ i, f t i x = f t₀ i x := fun t x hx i =>
    (h.eq_of_notMem t i hx).trans (h.eq_of_notMem t₀ i hx).symm
  have h1 : ∀ᶠ t in 𝓝 t₀, ∀ i j, ∀ x ∈ K,
      |frameMatrix ht₀ (f t) x i j - (1 : Matrix _ _ ℝ) i j| ≤ δ :=
    eventually_all.2 fun i => eventually_all.2 fun j => key
      ((h.contMDiff_frameMatrix t₀ i j).continuous.sub continuous_const) fun x => by
        simp only [Pi.sub_apply]
        rw [hone, sub_self]
  have h2 : ∀ᶠ t in 𝓝 t₀, ∀ k i j, ∀ x ∈ K,
      |frameDeriv (f t₀) k (fun y => frameMatrix ht₀ (f t) y i j) x| ≤ δ :=
    eventually_all.2 fun k => eventually_all.2 fun i => eventually_all.2 fun j => key
      (contMDiff_frameDeriv_family ht₀ k (h.contMDiff_frameMatrix t₀ i j)).continuous fun x => by
        simp_rw [hone]
        exact frameDeriv_fun_const (f t₀) k _ x
  filter_upwards [h1, h2] with t h1 h2
  refine ⟨fun i x hx => hnot t x hx i, fun x i j => ?_, fun k i j x => ?_⟩
  · by_cases hx : x ∈ K
    · exact h1 i j x hx
    · rw [frameMatrix_eq ht₀ (R := 1) fun i => by simp [Matrix.one_apply, hnot t x hx i], sub_self,
        abs_zero]
      exact hδ.le
  · by_cases hx : x ∈ K
    · exact h2 k i j x hx
    · have h3 : (fun y => frameMatrix ht₀ (f t) y i j) =ᶠ[𝓝 x] fun _ => (1 : Matrix _ _ ℝ) i j := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
        rw [frameMatrix_eq ht₀ (R := 1) fun i => by simp [Matrix.one_apply, hnot t y hy i]]
      have h4 := frameDeriv_fun_const (f t₀) k ((1 : Matrix _ _ ℝ) i j) x
      simp only [frameDeriv, h3.mfderiv_eq] at h4 ⊢
      exact ((congrArg abs h4).trans abs_zero).trans_le hδ.le

end IsFramePath

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- Positive definite matrices are determined by their squares. -/
theorem eq_of_posDef_of_mul_self_eq {n : Type*} [Fintype n] [DecidableEq n] {P Q : Matrix n n ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) (h : P * P = Q * Q) : P = Q :=
  (CFC.mul_self_eq_mul_self_iff P Q hP.posSemidef.nonneg hQ.posSemidef.nonneg).1 h

/-- **The positive part** of the matrix of a frame `f` in a frame `e`. -/
theorem exists_positivePart {f : Fin 4 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (hf : IsLocalFrameOn I E ∞ f univ) :
    ∃ P : M → Matrix (Fin 4) (Fin 4) ℝ, (∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => P x i j) ∧
      (∀ x, (P x).PosDef ∧ P x * P x = (frameMatrix he f x)ᵀ * frameMatrix he f x) ∧
      (∀ x y, frameMatrix he f x = frameMatrix he f y → P x = P y) ∧
      ∀ x, frameMatrix he f x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ → P x = 1 := by
  obtain ⟨P, hP, hPA⟩ := Matrix.exists_contMDiffOn_sqrt (I := I) (s := univ)
    (G := fun x => (frameMatrix he f x)ᵀ * frameMatrix he f x)
    (fun i j => ContMDiff.contMDiffOn (by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact ContMDiff.sum fun m _ =>
        (Manifold.contMDiff_frameMatrix he hf m i).mul (Manifold.contMDiff_frameMatrix he hf m j)))
    fun x _ => by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.PosDef.conjTranspose_mul_self (frameMatrix he f x)
          (Matrix.mulVec_injective_iff_isUnit.2
            ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_det_frameMatrix he hf x)))
  replace hPA := fun x => hPA x (mem_univ x)
  refine ⟨P, fun i j => contMDiffOn_univ.1 (hP i j), hPA, fun x y h => ?_, fun x hx => ?_⟩
  · exact eq_of_posDef_of_mul_self_eq (hPA x).1 (hPA y).1 (by rw [(hPA x).2, (hPA y).2, h])
  · refine eq_of_posDef_of_mul_self_eq (hPA x).1 .one ?_
    rw [(hPA x).2, one_mul]
    exact (Matrix.mem_orthogonalGroup_iff' _ _).1 (Matrix.mem_specialOrthogonalGroup_iff.1 hx).1

/-- A frame whose matrix in `e` is the positive part of the matrix of `f` is a rotation of `f` at
each point. -/
theorem frameMatrix_mem_specialOrthogonalGroup {f p : Fin 4 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (hp : IsLocalFrameOn I E ∞ p univ) {x : M}
    (hdet : 0 < (frameMatrix he f x).det) (hP : (frameMatrix he p x).PosDef)
    (hPA : frameMatrix he p x * frameMatrix he p x = (frameMatrix he f x)ᵀ * frameMatrix he f x) :
    frameMatrix hp f x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  have h1 : frameMatrix hp e x * frameMatrix he p x = 1 := frameMatrix_mul_symm hp he x
  have h3 : (frameMatrix hp e x)ᵀ * frameMatrix he p x = 1 := by
    have h4 : (frameMatrix he p x)ᵀ = frameMatrix he p x := by simpa using hP.isHermitian.eq
    rw [← h4, ← Matrix.transpose_mul, mul_eq_one_comm.1 h1, Matrix.transpose_one]
  have h4 : (frameMatrix hp f x)ᵀ * frameMatrix hp f x = 1 := by
    calc _ = (frameMatrix hp e x)ᵀ * ((frameMatrix he f x)ᵀ * frameMatrix he f x) *
          frameMatrix hp e x := by
          rw [← frameMatrix_mul hp he, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = (frameMatrix hp e x)ᵀ * frameMatrix he p x *
          (frameMatrix he p x * frameMatrix hp e x) := by
          rw [← hPA]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_eq_one_comm.1 h1, h3, Matrix.one_mul]
  have h5 : 0 < (frameMatrix hp f x).det := by
    rw [← frameMatrix_mul hp he, Matrix.det_mul]
    refine mul_pos hdet (pos_of_mul_pos_left (b := (frameMatrix he p x).det) ?_ hP.det_pos.le)
    rw [← Matrix.det_mul, h1, Matrix.det_one]
    exact one_pos
  refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff' _ _).2 h4, ?_⟩
  have h6 := congrArg Matrix.det h4
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h6
  nlinarith

/-- The frame which has come the part `s x` of the way from `e` to the frame with the matrix `P`. -/
def frameBetween (e : Fin 4 → (x : M) → TangentSpace I x) (P : M → Matrix (Fin 4) (Fin 4) ℝ)
    (s : M → ℝ) : Fin 4 → (x : M) → TangentSpace I x :=
  fun i x => ∑ j, ((1 - s x) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + s x • P x) i j • e j x

section Between

variable {P : M → Matrix (Fin 4) (Fin 4) ℝ} {s : M → ℝ} {x : M}

theorem frameMatrix_frameBetween (he : IsLocalFrameOn I E ∞ e univ) :
    frameMatrix he (frameBetween e P s) x = (1 - s x) • 1 + s x • P x :=
  frameMatrix_eq he fun _ => rfl

omit [IsManifold I ∞ M] in
theorem frameBetween_of_eq_zero (h : s x = 0) (i : Fin 4) : frameBetween e P s i x = e i x := by
  simp [frameBetween, h, Matrix.one_apply]

omit [IsManifold I ∞ M] in
theorem frameBetween_of_eq_one (h : P x = 1) (i : Fin 4) : frameBetween e P s i x = e i x := by
  simp only [frameBetween, h]
  rw [← add_smul, sub_add_cancel, one_smul]
  simp [Matrix.one_apply]

theorem isLocalFrameOn_frameBetween (he : IsLocalFrameOn I E ∞ e univ)
    (hP : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => P x i j) (hP' : ∀ x, (P x).PosDef)
    (hs : ContMDiff I 𝓘(ℝ) ∞ s) (hs' : ∀ x, s x ∈ Icc 0 1) :
    IsLocalFrameOn I E ∞ (frameBetween e P s) univ := by
  have hdet : ∀ x, 0 < ((1 - s x) • 1 + s x • P x).det := fun x => by
    refine Matrix.PosDef.det_pos ?_
    rcases (hs' x).1.eq_or_lt with h | h
    · simp only [← h, sub_zero, one_smul, zero_smul, add_zero]
      exact .one
    · exact .posSemidef_add (Matrix.PosSemidef.one.smul (sub_nonneg.2 (hs' x).2))
        ((hP' x).smul h)
  exact
    { linearIndependent := fun {x} hx =>
        (isLocalFrameOn_matrix_smul he (hdet x).ne'.isUnit).linearIndependent hx
      generating := fun {x} hx =>
        (isLocalFrameOn_matrix_smul he (hdet x).ne'.isUnit).generating hx
      contMDiffOn := fun i => ContMDiffOn.sum_section fun j _ =>
        (((contMDiff_const.sub hs).mul contMDiff_const).add
          (hs.mul (hP i j))).contMDiffOn.smul_section (he.contMDiffOn j) }

omit [IsManifold I ∞ M] in
theorem IsTwist.frameBetween {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
    (ht : IsTwist e q) (hP : ∀ (g : G) x, P (g • x) = P x) (hs : ∀ (g : G) x, s (g • x) = s x) :
    IsTwist (frameBetween e P s) q := by
  refine { ht with mfderiv_smul := fun g i x => ?_ }
  simp only [PropertyP.frameBetween, map_sum, map_smul, ht.mfderiv_smul, hP, hs]

theorem isFramePath_frameBetween (he : IsLocalFrameOn I E ∞ e univ)
    (hP : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => P x i j) (hP' : ∀ x, (P x).PosDef)
    (h1 : ∀ x ∉ K, P x = 1) {s : Λ → M → ℝ}
    (hs : ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ) ∞ fun p : Λ × M => s p.1 p.2)
    (hs' : ∀ t x, s t x ∈ Icc 0 1) : IsFramePath he (fun t => frameBetween e P (s t)) K where
  isLocalFrameOn t := isLocalFrameOn_frameBetween he hP hP'
    (hs.comp (contMDiff_const.prodMk contMDiff_id)) (hs' t)
  contMDiff i j := by
    simp only [frameMatrix_frameBetween]
    exact ((contMDiff_const.sub hs).mul contMDiff_const).add
      (hs.mul ((hP i j).comp contMDiff_snd))
  eq_of_notMem t i x hx := frameBetween_of_eq_one (h1 x hx) i

end Between

/-- **Two frames with one orientation which are rotations of each other outside of `K` are joined by
a path** up to a rotation at each point. -/
theorem exists_isFramePath {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
    {f : Fin 4 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
    (hf : IsLocalFrameOn I E ∞ f univ)
    (hK : ∀ x ∉ K, frameMatrix he f x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hdet : ∀ x, 0 < (frameMatrix he f x).det) (ht : IsTwist e q) (ht' : IsTwist f q) :
    ∃ p : ℝ → Fin 4 → (x : M) → TangentSpace I x, IsFramePath he p K ∧ (∀ i x, p 0 i x = e i x) ∧
      (∀ t, IsTwist (p t) q) ∧ ∀ (hp : IsLocalFrameOn I E ∞ (p 1) univ) x,
        frameMatrix hp f x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  obtain ⟨P, hP, hPA, hPeq, hP1⟩ := exists_positivePart he hf
  refine ⟨fun t => frameBetween e P fun _ => Real.smoothTransition t,
    isFramePath_frameBetween he hP (fun x => (hPA x).1) (fun x hx => hP1 x (hK x hx))
      (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst)
      fun t _ => ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩,
    fun i x => frameBetween_of_eq_zero (x := x) Real.smoothTransition.zero i,
    fun t => ht.frameBetween (fun g x => hPeq _ _ (ht.frameMatrix_smul ht' he g x)) fun _ _ => rfl,
    fun hp x => ?_⟩
  have h1 : frameMatrix he (frameBetween e P fun _ => Real.smoothTransition 1) x = P x := by
    simp [frameMatrix_frameBetween he]
  exact frameMatrix_mem_specialOrthogonalGroup he hp (hdet x) (by rw [h1]; exact (hPA x).1)
    (by rw [h1]; exact (hPA x).2)

end FurtherProofs.PropertyP
