/-
The normal form of a frame on an open part of a manifold which carries a second frame.
-/
import Canon.Lemmas.Manifold.FrameChange
import Canon.Lemmas.Manifold.FrameCoeff
import Canon.Lemmas.Manifold.PositiveFramesOrthonormal
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Frames in normal form

Let `e` be a frame of a manifold and `f` a frame of an open part `V`, of the same orientation.  A
third frame is equal to `e` off a closed part of `V`, and in the middle of it the fields `f` are
combinations of its fields with the coefficients of a rotation.  This rotation may be taken at
another point `r x`: on a cylinder, where `r` moves all far points to one slice, it does not depend
on the time.

## Main definitions

* `FurtherProofs.PropertyP.frameRotation he f`: the Gram–Schmidt process for the fields `f` in
  the frame `e`.

## Main results

* `FurtherProofs.PropertyP.isLocalFrameOn_sum_smul`: changes of a frame.
* `FurtherProofs.PropertyP.exists_normalForm`: the normal form.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Module InnerProductSpace Manifold Manifold.ClosedBall

noncomputable section

namespace FurtherProofs.PropertyP

/-- The Gram–Schmidt process is smooth. -/
theorem contDiffAt_gramSchmidt {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {v : Fin n → F} (hv : LinearIndependent ℝ v) (i : Fin n) :
    ContDiffAt ℝ ∞ (fun w : Fin n → F => gramSchmidt ℝ w i) v := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hrec : (fun w : Fin n → F => gramSchmidt ℝ w i) = fun w => w i - ∑ j ∈ Finset.Iio i,
        (inner ℝ (gramSchmidt ℝ w j) (w i) / ‖gramSchmidt ℝ w j‖ ^ 2) • gramSchmidt ℝ w j :=
      funext fun w => eq_sub_of_add_eq (by simpa using (gramSchmidt_def'' ℝ w i).symm)
    rw [hrec]
    have hi : ContDiffAt ℝ ∞ (fun w : Fin n → F => w i) v := (contDiff_apply ℝ F i).contDiffAt
    refine hi.sub (ContDiffAt.sum fun j hj => ?_)
    have hj := ih j (Finset.mem_Iio.mp hj)
    exact ((hj.inner ℝ hi).div (hj.norm_sq ℝ)
      (pow_ne_zero 2 (norm_ne_zero_iff.2 (gramSchmidt_ne_zero j hv)))).smul hj

/-- The normalised Gram–Schmidt process is smooth. -/
theorem contDiffAt_gramSchmidtNormed {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {v : Fin n → F} (hv : LinearIndependent ℝ v) (i : Fin n) :
    ContDiffAt ℝ ∞ (fun w : Fin n → F => gramSchmidtNormed ℝ w i) v := by
  simp only [gramSchmidtNormed_eq_inv_norm_smul]
  have h0 := gramSchmidt_ne_zero i hv
  have h := contDiffAt_gramSchmidt hv i
  exact ((h.norm ℝ h0).inv (norm_ne_zero_iff.2 h0)).smul h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
  {e f : Fin n → (x : M) → TangentSpace I x}

/-- The fields `f` at a point as vectors of Euclidean space. -/
def frameVectors (he : IsLocalFrameOn I E ∞ e univ) (f : Fin n → (x : M) → TangentSpace I x)
    (x : M) (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j => he.coeff j x (f i x)

/-- The rotation which the Gram–Schmidt process gives for the fields `f` in the frame `e`. -/
def frameRotation (he : IsLocalFrameOn I E ∞ e univ) (f : Fin n → (x : M) → TangentSpace I x)
    (x : M) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => gramSchmidtNormed ℝ (frameVectors he f x) i j

theorem frameRotation_apply (he : IsLocalFrameOn I E ∞ e univ) (x : M) (i j : Fin n) :
    frameRotation he f x i j = gramSchmidtNormed ℝ (frameVectors he f x) i j := rfl

/-- The fields are combinations of the frame. -/
theorem sum_frameVectors (he : IsLocalFrameOn I E ∞ e univ)
    (f : Fin n → (x : M) → TangentSpace I x) (x : M) (i : Fin n) :
    ∑ j, frameVectors he f x i j • e j x = f i x :=
  (he.coeff_sum_eq (fun x => f i x) (mem_univ x)).symm

/-- The vectors of fields which are given combinations of the frame. -/
theorem frameVectors_eq (he : IsLocalFrameOn I E ∞ e univ) {x : M} {i : Fin n} {a : Fin n → ℝ}
    (h : f i x = ∑ j, a j • e j x) : frameVectors he f x i = WithLp.toLp 2 a := by
  refine congrArg (WithLp.toLp 2) (funext fun j => ?_)
  rw [h]
  exact he.coeff_sum_smul (mem_univ x) a j

/-- The determinant of a tuple of vectors. -/
theorem mem_positiveFrames_iff {w : Fin n → EuclideanSpace ℝ (Fin n)} :
    w ∈ PositiveFrames n ↔ 0 < (Matrix.of fun i j => w i j).det := by
  rw [← Matrix.det_transpose]
  rfl

/-- The Gram–Schmidt process gives a rotation. -/
theorem gramSchmidtNormed_mem {w : Fin n → EuclideanSpace ℝ (Fin n)} (hw : w ∈ PositiveFrames n) :
    (Matrix.of fun i j => gramSchmidtNormed ℝ w i j) ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  have h1 := orthonormal_iff_ite.1 (gramSchmidtNormed_orthonormal
    (PositiveFrames.linearIndependent_and_span_eq_top hw).1)
  have h2 : (Matrix.of fun i j => gramSchmidtNormed ℝ w i j) *
      (Matrix.of fun i j => gramSchmidtNormed ℝ w i j)ᵀ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← h1 i j, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have h3 : 0 < (Matrix.of fun i j => gramSchmidtNormed ℝ w i j).det := mem_positiveFrames_iff.1 (by
    simpa using PositiveFrames.lineMap_gramSchmidtNormed_mem hw zero_le_one le_rfl)
  refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 h2, ?_⟩
  have h4 := congrArg Matrix.det h2
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h4
  nlinarith

/-- The rotation is one. -/
theorem frameRotation_mem (he : IsLocalFrameOn I E ∞ e univ) {x : M}
    (hx : frameVectors he f x ∈ PositiveFrames n) :
    frameRotation he f x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := gramSchmidtNormed_mem hx

/-- The rotation is smooth where the fields are. -/
theorem contMDiffAt_frameRotation (he : IsLocalFrameOn I E ∞ e univ) {x : M}
    (hf : ∀ i, ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, f i x⟩ : TangentBundle I M)) x)
    (hx : frameVectors he f x ∈ PositiveFrames n) :
    ContMDiffAt I 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin n)) ∞ (frameVectors he f) x ∧
      ∀ i j, ContMDiffAt I 𝓘(ℝ) ∞ (fun x => frameRotation he f x i j) x := by
  have h1 : ContMDiffAt I 𝓘(ℝ, Fin n → EuclideanSpace ℝ (Fin n)) ∞ (frameVectors he f) x := by
    refine contMDiffAt_pi_space.2 fun i => ?_
    have h2 : ContMDiffAt I 𝓘(ℝ, Fin n → ℝ) ∞ (fun x j => he.coeff j x (f i x)) x :=
      ContMDiffAt.comp (g := fun p : TangentBundle I M => fun j => he.coeff j p.1 p.2)
        (f := fun x => (⟨x, f i x⟩ : TangentBundle I M)) x
        (contMDiff_frame_coeff_totalSpace he _) (hf i)
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.contMDiff.contMDiffAt.comp x h2
  refine ⟨h1, fun i j => ?_⟩
  have h3 : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (fun x => gramSchmidtNormed ℝ (frameVectors he f x) i) x :=
    ContDiffAt.comp_contMDiffAt (g := fun w => gramSchmidtNormed ℝ w i) (f := frameVectors he f)
      (contDiffAt_gramSchmidtNormed (PositiveFrames.linearIndependent_and_span_eq_top hx).1 i) h1
  exact (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contMDiff.contMDiffAt.comp x h3

/-- **Changes of a frame.**  The combinations of a frame with the coefficients of a smooth matrix of
positive determinant are a frame of the same orientation. -/
theorem isLocalFrameOn_sum_smul (he : IsLocalFrameOn I E ∞ e univ)
    {m : M → Matrix (Fin n) (Fin n) ℝ} (hm : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => m x i j)
    (hdet : ∀ x, 0 < (m x).det) :
    IsLocalFrameOn I E ∞ (fun i x => ∑ j, m x i j • e j x) univ ∧
      ∀ x, frameVectors he (fun i x => ∑ j, m x i j • e j x) x ∈ PositiveFrames n := by
  refine ⟨⟨fun {x} hx => (isLocalFrameOn_matrix_smul he (hdet x).ne'.isUnit).linearIndependent hx,
    fun {x} hx => (isLocalFrameOn_matrix_smul he (hdet x).ne'.isUnit).generating hx,
    fun i => ContMDiffOn.sum_section fun j _ =>
      (hm i j).contMDiffOn.smul_section (he.contMDiffOn j)⟩, fun x => ?_⟩
  refine mem_positiveFrames_iff.2 (lt_of_lt_of_eq (hdet x) (congrArg Matrix.det ?_))
  ext i j
  exact (congrArg (fun v : EuclideanSpace ℝ (Fin n) => v j) (frameVectors_eq he
    (f := fun i x => ∑ j, m x i j • e j x) (i := i) (a := m x i) rfl)).symm

/-- **The normal form of a frame.**  The fields `f` on the open set `V` have the orientation of the
frame `e`, the function `l` has its support in `V`, and `r` maps `V` to itself and fixes the points
off this support.  Then there is a frame which is equal to `e` off the support of `l`, in which the
fields `f` at a point `x` with `l x = 1` have the rotation at `r x` as their matrix.  Every map
which preserves the data preserves it. -/
theorem exists_normalForm (he : IsLocalFrameOn I E ∞ e univ) {V : Set M} (hV : IsOpen V)
    (hf : ∀ i, ∀ x ∈ V,
      ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, f i x⟩ : TangentBundle I M)) x)
    (hpos : ∀ x ∈ V, frameVectors he f x ∈ PositiveFrames n) {l : M → ℝ}
    (hl : ContMDiff I 𝓘(ℝ) ∞ l) (hl1 : ∀ x, l x ∈ Icc (0 : ℝ) 1) (hlV : tsupport l ⊆ V) {r : M → M}
    (hr : ContMDiffOn I I ∞ r V) (hrV : MapsTo r V V) (hr1 : ∀ x ∈ V, x ∉ tsupport l → r x = x) :
    ∃ e' : Fin n → (x : M) → TangentSpace I x, IsLocalFrameOn I E ∞ e' univ ∧
      (∀ x, frameVectors he e' x ∈ PositiveFrames n) ∧
      (∀ x, x ∉ tsupport l → ∀ i, e' i x = e i x) ∧
      (∀ x ∈ V, l x = 1 → ∀ i, f i x = ∑ j, frameRotation he f (r x) i j • e' j x) ∧
      ∀ g : M → M, (∀ i x, mfderiv I I g x (e i x) = e i (g x)) → (∀ x, g x ∈ V ↔ x ∈ V) →
        (∀ i, ∀ x ∈ V, mfderiv I I g x (f i x) = f i (g x)) → (∀ x, l (g x) = l x) →
        (∀ x ∈ V, r (g x) = g (r x)) → ∀ i x, mfderiv I I g x (e' i x) = e' i (g x) := by
  classical
  let O := frameRotation he f
  let W : M → Matrix (Fin n) (Fin n) ℝ := fun x =>
    Matrix.of fun i j => (1 - l x) * O x i j + l x * frameVectors he f x i j
  let m : M → Matrix (Fin n) (Fin n) ℝ := fun x => if x ∈ V then (O (r x))ᵀ * W x else 1
  have hO : ∀ x ∈ V, O x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := fun x hx =>
    frameRotation_mem he (hpos x hx)
  have hO1 : ∀ x ∈ V, (O x)ᵀ * O x = 1 := fun x hx =>
    (Matrix.mem_orthogonalGroup_iff' _ _).1 (Matrix.mem_specialOrthogonalGroup_iff.1 (hO x hx)).1
  have hO2 : ∀ x ∈ V, O x * (O x)ᵀ = 1 := fun x hx =>
    (Matrix.mem_orthogonalGroup_iff _ _).1 (Matrix.mem_specialOrthogonalGroup_iff.1 (hO x hx)).1
  -- the matrix is one off the support
  have hm1 : ∀ x, x ∉ tsupport l → m x = 1 := fun x hx => by
    by_cases h : x ∈ V
    · have h1 : W x = O x := by
        ext i j
        simp [W, image_eq_zero_of_notMem_tsupport hx]
      simp only [m, if_pos h, h1, hr1 x h hx, hO1 x h]
    · exact if_neg h
  -- its determinant is positive
  have hdet : ∀ x, 0 < (m x).det := fun x => by
    by_cases h : x ∈ V
    · have h1 := PositiveFrames.lineMap_gramSchmidtNormed_mem (hpos x h)
        (s := 1 - l x) (by linarith [(hl1 x).2]) (by linarith [(hl1 x).1])
      have h2 : 0 < (W x).det := by
        refine lt_of_lt_of_eq (mem_positiveFrames_iff.1 h1) (congrArg Matrix.det ?_)
        ext i j
        simp [W, O, frameRotation_apply, add_comm]
      simp only [m, if_pos h, Matrix.det_mul, Matrix.det_transpose,
        (Matrix.mem_specialOrthogonalGroup_iff.1 (hO _ (hrV h))).2, one_mul, h2]
    · simp [m, h]
  -- its entries are smooth
  have hsmooth : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => m x i j := fun i j x => by
    by_cases h : x ∈ V
    · have h1 : ∀ k, ContMDiffAt I 𝓘(ℝ) ∞ (fun x => O (r x) k i) x := fun k =>
        ContMDiffAt.comp (g := fun x => O x k i) x
          ((contMDiffAt_frameRotation he (fun i => hf i _ (hrV h)) (hpos _ (hrV h))).2 k i)
          (hr.contMDiffAt (hV.mem_nhds h))
      obtain ⟨h2, h3⟩ := contMDiffAt_frameRotation he (fun i => hf i x h) (hpos x h)
      have h4 : ∀ k, ContMDiffAt I 𝓘(ℝ) ∞ (fun x => frameVectors he f x k j) x := fun k =>
        (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contMDiff.contMDiffAt.comp x
          (contMDiffAt_pi_space.1 h2 k)
      have h5 : ContMDiffAt I 𝓘(ℝ) ∞ (fun x => ∑ k, O (r x) k i *
          ((1 - l x) * O x k j + l x * frameVectors he f x k j)) x :=
        contMDiffAt_finsetSum fun k _ => (h1 k).mul
          (((contMDiffAt_const.sub (hl x)).mul (h3 k j)).add ((hl x).mul (h4 k)))
      refine h5.congr_of_eventuallyEq ?_
      filter_upwards [hV.mem_nhds h] with y hy
      simp only [m, if_pos hy, Matrix.mul_apply]
      rfl
    · have h1 : x ∉ tsupport l := fun h1 => h (hlV h1)
      refine (contMDiffAt_const (c := (1 : Matrix (Fin n) (Fin n) ℝ) i j)).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport l).isOpen_compl.mem_nhds h1] with y hy
      rw [hm1 y hy]
  obtain ⟨he', hpos'⟩ := isLocalFrameOn_sum_smul he hsmooth hdet
  refine ⟨fun i x => ∑ j, m x i j • e j x, he', hpos', fun x hx i => ?_, fun x hx hx1 i => ?_,
    fun g hge hgV hgf hgl hgr i x => ?_⟩
  · simp only [hm1 x hx, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  · have h1 : O (r x) * m x = W x := by
      simp only [m, if_pos hx]
      rw [← Matrix.mul_assoc, hO2 _ (hrV hx), one_mul]
    have h2 : ∑ j, O (r x) i j • ∑ k, m x j k • e k x = ∑ k, W x i k • e k x := by
      simp only [← h1, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
      exact Finset.sum_comm
    rw [h2, ← sum_frameVectors he f x i]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [W, hx1]
  · have h1 : ∀ x ∈ V, frameVectors he f (g x) = frameVectors he f x := fun x hx => by
      funext i
      refine (frameVectors_eq he (a := frameVectors he f x i) ?_).trans rfl
      rw [← hgf i x hx]
      conv_lhs => rw [← sum_frameVectors he f x i]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hge]
    have h2 : ∀ x ∈ V, O (g x) = O x := fun x hx => by
      ext i j
      simp only [O, frameRotation_apply, h1 x hx]
    have h3 : m (g x) = m x := by
      by_cases h : x ∈ V
      · simp only [m, if_pos h, if_pos ((hgV x).2 h), hgr x h, h2 _ (hrV h), W, h2 x h, hgl,
          h1 x h]
      · simp only [m, if_neg h, if_neg fun h' => h ((hgV x).1 h')]
    beta_reduce
    rw [map_sum, h3]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hge]

end FurtherProofs.PropertyP
