/-
Maps which turn only one plane of the frame.
-/
import Canon.Lemmas.Manifold.FrameCoeff
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.OpenCover
import Canon.Lemmas.Manifold.ExpFrame

/-!
# Planar maps

Next to a surface a four-manifold is the product of the surface and a plane, and many maps only
change the plane.  Their derivatives are given by real two by two matrices.  Such a map respects the
spin structures if its complex linear part has a square root up to a positive factor and a small
angle, and the same holds for the functions which define coverings.

## Main definitions

* `FurtherProofs.PropertyP.planeMatrix s B`: the map `B` in the plane of `1` and `s`.
* `FurtherProofs.PropertyP.IsPlaneAt`: the derivative of a map at a point is of this form.

## Main results

* `FurtherProofs.PropertyP.IsLabelling.exists_map_of_plane`: planar maps lift to coverings.
-/

open scoped Manifold ContDiff Quaternion Matrix ComplexConjugate Topology
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- The coordinates of `1` and `s`. -/
def planeBasis (s : ℍ[ℝ]) : Matrix (Fin 4) (Fin 2) ℝ := !![1, 0; 0, s.imI; 0, s.imJ; 0, s.imK]

/-- The linear map of the quaternions which is `B` in the plane of `1` and `s` and does not change
the complement of this plane. -/
def planeMatrix (s : ℍ[ℝ]) (B : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  1 + planeBasis s * (B - 1) * (planeBasis s)ᵀ

/-- Multiplication by a complex number. -/
def complexMatrix (c : ℂ) : Matrix (Fin 2) (Fin 2) ℝ := !![c.re, c.im; -c.im, c.re]

theorem planeMatrix_one (s : ℍ[ℝ]) : planeMatrix s 1 = 1 := by simp [planeMatrix]

theorem complexMatrix_mul (c d : ℂ) :
    complexMatrix (c * d) = complexMatrix c * complexMatrix d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [complexMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem complexMatrix_smul (r : ℝ) (c : ℂ) : complexMatrix (r • c) = r • complexMatrix c := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [complexMatrix]

theorem complexMatrix_one : complexMatrix 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [complexMatrix]

theorem det_complexMatrix (c : ℂ) : (complexMatrix c).det = ‖c‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, complexMatrix, Matrix.det_fin_two_of]
  ring

section Unit

variable {s : ℍ[ℝ]} (hs : s * s = -1)
include hs

theorem im_of_mul_self : s.re = 0 ∧ s.imI * s.imI + s.imJ * s.imJ + s.imK * s.imK = 1 := by
  have h0 := congrArg (fun s : ℍ[ℝ] => s.re) hs
  have h1 := congrArg (fun s : ℍ[ℝ] => s.imI) hs
  have h2 := congrArg (fun s : ℍ[ℝ] => s.imJ) hs
  have h3 := congrArg (fun s : ℍ[ℝ] => s.imK) hs
  simp at h0 h1 h2 h3
  have h4 : s.re = 0 := by nlinarith
  exact ⟨h4, by rw [h4] at h0; linarith⟩

theorem transpose_planeBasis_mul : (planeBasis s)ᵀ * planeBasis s = 1 := by
  have h := (im_of_mul_self hs).2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeBasis, Matrix.mul_apply, Fin.sum_univ_four, h]

theorem planeMatrix_mul (B C : Matrix (Fin 2) (Fin 2) ℝ) :
    planeMatrix s (B * C) = planeMatrix s B * planeMatrix s C := by
  have h := transpose_planeBasis_mul hs
  have h1 : planeBasis s * (B - 1) * (planeBasis s)ᵀ * (planeBasis s * (C - 1) * (planeBasis s)ᵀ) =
      planeBasis s * ((B - 1) * (C - 1)) * (planeBasis s)ᵀ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (planeBasis s)ᵀ (planeBasis s), h, Matrix.one_mul]
  simp only [planeMatrix, add_mul, mul_add, one_mul, mul_one, h1]
  have h2 : B * C - 1 = (B - 1) + (C - 1) + (B - 1) * (C - 1) := by noncomm_ring
  rw [h2]
  simp only [Matrix.mul_add, Matrix.add_mul]
  abel

theorem det_planeMatrix (B : Matrix (Fin 2) (Fin 2) ℝ) : (planeMatrix s B).det = B.det := by
  rw [planeMatrix, Matrix.mul_assoc, Matrix.det_one_add_mul_comm, Matrix.mul_assoc,
    transpose_planeBasis_mul hs, Matrix.mul_one, add_sub_cancel]

/-- The entries in the plane. -/
theorem transpose_planeBasis_mul_planeMatrix_mul (B : Matrix (Fin 2) (Fin 2) ℝ) :
    (planeBasis s)ᵀ * planeMatrix s B * planeBasis s = B := by
  have h := transpose_planeBasis_mul hs
  rw [planeMatrix, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, h]
  simp only [Matrix.mul_assoc]
  rw [h, Matrix.mul_one, ← Matrix.mul_assoc, h, Matrix.one_mul, add_sub_cancel]

/-- **The rotation of the plane** by the square of a complex number of absolute value one, as a
pair of unit quaternions. -/
theorem pairTurn_eq_planeMatrix {c : ℂ} (hc : ‖c‖ = 1) :
    pairTurn (star (c.re • 1 + c.im • s)) (c.re • 1 + c.im • s) =
      planeMatrix s (complexMatrix (c * c)) := by
  obtain ⟨h0, h⟩ := im_of_mul_self hs
  have hc' : c.re * c.re + c.im * c.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hc, one_pow]
  have h1 : complexMatrix (c * c) - 1 =
      !![-(2 * c.im * c.im), 2 * c.re * c.im; -(2 * c.re * c.im), -(2 * c.im * c.im)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [complexMatrix] <;> linarith
  rw [planeMatrix, h1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairTurn, planeBasis, leftMatrix, rightMatrix, Matrix.mul_apply, Fin.sum_univ_four, h0,
      Matrix.vecMul, Matrix.vecHead, Matrix.vecTail] <;>
    first
      | ring1
      | linear_combination hc' - c.im * c.im * h
      | linear_combination hc' + c.im * c.im * h

end Unit

/-- The segment from the identity to a matrix of the plane consists of invertible matrices. -/
theorem det_segment_pos {C : Matrix (Fin 2) (Fin 2) ℝ} (h0 : 0 < C.det) (h1 : 0 ≤ C.trace) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 < ((1 - t) • 1 + t • C).det := by
  rw [Matrix.det_fin_two] at h0
  rw [Matrix.trace_fin_two] at h1
  have h2 : ((1 - t) • 1 + t • C).det = (1 - t) ^ 2 + (1 - t) * t * (C 0 0 + C 1 1) +
      t ^ 2 * (C 0 0 * C 1 1 - C 0 1 * C 1 0) := by
    simp [Matrix.det_fin_two]
    ring
  rw [h2]
  have h3 : 0 ≤ (1 - t) * t * (C 0 0 + C 1 1) :=
    mul_nonneg (mul_nonneg (sub_nonneg.2 ht.2) ht.1) h1
  rcases ht.1.eq_or_lt with h | h
  · rw [← h]
    simp
  · nlinarith [mul_pos (pow_pos h 2) h0, sq_nonneg (1 - t)]

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {s : M → ℍ[ℝ]} {x : M}

theorem contMDiffAt_planeBasis (hs : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ s x) (i : Fin 4) (j : Fin 2) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun x => planeBasis (s x) i j) x := by
  have h : ContDiff ℝ ∞ fun s : ℍ[ℝ] => planeBasis s i j - planeBasis 0 i j :=
    (IsLinearMap.mk' (fun s : ℍ[ℝ] => planeBasis s i j - planeBasis 0 i j) ⟨fun u v => by
      fin_cases i <;> fin_cases j <;> simp [planeBasis], fun c u => by
      fin_cases i <;> fin_cases j <;> simp [planeBasis]⟩).toContinuousLinearMap.contDiff
  exact ((h.contDiffAt.comp_contMDiffAt hs).add
    (contMDiffAt_const (c := planeBasis 0 i j))).congr_of_eventuallyEq (.of_forall fun x => by simp)

theorem contMDiffAt_complexMatrix {c : M → ℂ} (hc : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ c x) (i j : Fin 2) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun x => complexMatrix (c x) i j) x := by
  have h : ContDiff ℝ ∞ fun c : ℂ => complexMatrix c i j :=
    (IsLinearMap.mk' (fun c : ℂ => complexMatrix c i j) ⟨fun u v => by
      fin_cases i <;> fin_cases j <;> simp [complexMatrix, add_comm], fun r u => by
      fin_cases i <;> fin_cases j <;> simp [complexMatrix]⟩).toContinuousLinearMap.contDiff
  exact h.contDiffAt.comp_contMDiffAt hc

theorem contMDiffAt_planeMatrix (hs : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ s x)
    {B : M → Matrix (Fin 2) (Fin 2) ℝ} (hB : ∀ i j, ContMDiffAt I 𝓘(ℝ) ∞ (fun x => B x i j) x)
    (i j : Fin 4) : ContMDiffAt I 𝓘(ℝ) ∞ (fun x => planeMatrix (s x) (B x) i j) x := by
  simp only [planeMatrix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.sub_apply]
  exact contMDiffAt_const.add (ContMDiffAt.sum fun k _ => (ContMDiffAt.sum fun l _ =>
    (contMDiffAt_planeBasis hs i l).mul ((hB l k).sub contMDiffAt_const)).mul
      (contMDiffAt_planeBasis hs j k))

end Smooth

section PlaneAt

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {E'' : Type} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M'']

/-- At the point `x` the map `g` is smooth, and in the frames `e` and `e'` its derivative is the
matrix `B` in the plane of `1` and `s` and the identity on the complement. -/
structure IsPlaneAt (e : Fin 4 → (x : M) → TangentSpace I x)
    (e' : Fin 4 → (x : M') → TangentSpace I' x) (s : ℍ[ℝ]) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (g : M → M') (x : M) : Prop where
  contMDiffAt : ContMDiffAt I I' ∞ g x
  mfderiv_eq (i : Fin 4) : mfderiv I I' g x (e i x) = ∑ j, planeMatrix s B i j • e' j (g x)

namespace IsPlaneAt

variable {e : Fin 4 → (x : M) → TangentSpace I x} {e' : Fin 4 → (x : M') → TangentSpace I' x}
  {e'' : Fin 4 → (x : M'') → TangentSpace I'' x} {s : ℍ[ℝ]} {B C : Matrix (Fin 2) (Fin 2) ℝ}
  {g g' : M → M'} {k : M' → M''} {x : M}

theorem congr (h : IsPlaneAt e e' s B g x) (hg : g' =ᶠ[𝓝 x] g) : IsPlaneAt e e' s B g' x where
  contMDiffAt := h.contMDiffAt.congr_of_eventuallyEq hg
  mfderiv_eq i := by
    have key : ∀ y, g' x = y → (∑ j, planeMatrix s B i j • e' j y : E') =
        ∑ j, planeMatrix s B i j • (e' j (g' x) : E') := by
      rintro _ rfl
      rfl
    exact (DFunLike.congr_fun hg.mfderiv_eq (e i x)).trans
      ((h.mfderiv_eq i).trans (key _ hg.self_of_nhds))

/-- A map which preserves the frames. -/
theorem of_frame (hg : ContMDiffAt I I' ∞ g x) (h : ∀ i, mfderiv I I' g x (e i x) = e' i (g x)) :
    IsPlaneAt e e' s 1 g x :=
  ⟨hg, fun i => by simp [h, planeMatrix_one, Matrix.one_apply]⟩

variable (hs : s * s = -1)
include hs

theorem comp (hk : IsPlaneAt e' e'' s C k (g x)) (hg : IsPlaneAt e e' s B g x) :
    IsPlaneAt e e'' s (B * C) (k ∘ g) x where
  contMDiffAt := hk.contMDiffAt.comp x hg.contMDiffAt
  mfderiv_eq i := by
    rw [mfderiv_comp_apply x (hk.contMDiffAt.mdifferentiableAt (by simp))
      (hg.contMDiffAt.mdifferentiableAt (by simp)), hg.mfderiv_eq, map_sum]
    simp only [_root_.map_smul, hk.mfderiv_eq]
    rw [planeMatrix_mul hs]
    exact sum_smul_sum_smul _ _ _ _

/-- A map out of the target of a local diffeomorphism. -/
theorem of_comp (hg : IsLocalDiffeomorphAt I I' ∞ g x) (hgB : IsPlaneAt e e' s B g x)
    {D : Matrix (Fin 2) (Fin 2) ℝ} (hDB : D * B = 1) (h : IsPlaneAt e e'' s C (k ∘ g) x) :
    IsPlaneAt e' e'' s (D * C) k (g x) := by
  have hk := hg.contMDiffAt_comp_iff.1 h.contMDiffAt
  refine ⟨hk, fun i => ?_⟩
  have h1 : e' i (g x) = ∑ j, planeMatrix s D i j • mfderiv I I' g x (e j x) := by
    simp only [hgB.mfderiv_eq]
    rw [sum_smul_sum_smul, ← planeMatrix_mul hs, hDB, planeMatrix_one]
    simp [Matrix.one_apply]
  have h2 : ∀ j, mfderiv I' I'' k (g x) (mfderiv I I' g x (e j x)) =
      ∑ l, planeMatrix s C j l • e'' l (k (g x)) := fun j =>
    (mfderiv_comp_apply x (hk.mdifferentiableAt (by simp))
      (hg.contMDiffAt.mdifferentiableAt (by simp)) _).symm.trans (h.mfderiv_eq j)
  rw [h1, map_sum]
  simp only [_root_.map_smul, h2]
  rw [sum_smul_sum_smul, planeMatrix_mul hs]

omit hs in
/-- A map into the source of a local diffeomorphism which preserves the frames. -/
theorem of_comp_left (hk : IsLocalDiffeomorphAt I' I'' ∞ k (g x))
    (hke : ∀ i, mfderiv I' I'' k (g x) (e' i (g x)) = e'' i (k (g x))) (hg : ContinuousAt g x)
    (h : IsPlaneAt e e'' s B (k ∘ g) x) : IsPlaneAt e e' s B g x := by
  have hgs := (hk.contMDiffAt_comp_iff_left hg).1 h.contMDiffAt
  refine ⟨hgs, fun i => (hk.mfderivToContinuousLinearEquiv (by simp)).injective ?_⟩
  show mfderiv I' I'' k (g x) _ = mfderiv I' I'' k (g x) _
  rw [← mfderiv_comp_apply x (hk.contMDiffAt.mdifferentiableAt (by simp))
    (hgs.mdifferentiableAt (by simp)), h.mfderiv_eq, map_sum]
  simp only [_root_.map_smul, hke]
  rfl

end IsPlaneAt

end PlaneAt

namespace IsLabelling

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {W : Type} [TopologicalSpace W] [T2Space W] [SigmaCompactSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] {e : Fin 4 → (w : W) → TangentSpace I w}
  {A : Fin 2 → W → ℂ} {U : Opens W} {hA : IsLabelling I A U} {hE : finrank ℝ E = 4}
  {he : IsLocalFrameOn I E ∞ e univ}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] {W' : Type} [TopologicalSpace W'] [T2Space W'] [SigmaCompactSpace W']
  [ChartedSpace H' W'] [IsManifold I' ∞ W'] {e' : Fin 4 → (w : W') → TangentSpace I' w}
  {A' : Fin 2 → W' → ℂ} {U' : Opens W'} {hA' : IsLabelling I' A' U'} {hE' : finrank ℝ E' = 4}
  {he' : IsLocalFrameOn I' E' ∞ e' univ} {g : W → W'} (hg : MapsTo g U U')
  {B : W → Matrix (Fin 2) (Fin 2) ℝ} {s : W → ℍ[ℝ]} {s' : W' → ℍ[ℝ]} {c : W → ℂ}
  (hs : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ s U) (hs1 : ∀ w ∈ U, s w * s w = -1)
  (hB : ∀ w ∈ U, IsPlaneAt e e' (s w) (B w) g w)

include he he' hg hs hs1 hB in
omit [I.Boundaryless] [T2Space W] [SigmaCompactSpace W] [I'.Boundaryless] [T2Space W']
  [SigmaCompactSpace W'] in
/-- The coefficients of a planar map are smooth. -/
theorem contMDiffOn_planeCoeff (i j : Fin 2) : ContMDiffOn I 𝓘(ℝ) ∞ (fun w => B w i j) U := by
  have hgs : ContMDiffOn I I' ∞ g U := fun w hw => (hB w hw).contMDiffAt.contMDiffWithinAt
  let g' : U → U' := fun w => ⟨g w, hg w.2⟩
  have heU := isLocalFrameOn_restrict he U
  have heU' := isLocalFrameOn_restrict he' U'
  have h1 : ∀ i k, ContMDiff I 𝓘(ℝ) ∞ fun w : U => planeMatrix (s w) (B w) i k := fun i k => by
    refine (contMDiff_pi_space.1 ((contMDiff_frame_coeff_totalSpace heU').comp
      (((contMDiff_codRestrict hg hgs).contMDiff_tangentMap (m := ∞) le_rfl).comp
        (contMDiffOn_univ.1 (heU.contMDiffOn i)))) k).congr fun w => ?_
    refine (heU'.coeff_sum_smul (mem_univ (g' w)) (fun k => planeMatrix (s w) (B w) i k)
      k).symm.trans (congrArg (heU'.coeff k (g' w)) ?_)
    exact ((mfderiv_codRestrict hg hgs w _).trans ((hB w w.2).mfderiv_eq i)).symm
  intro w hw
  have h2 : ∀ i k, ContMDiffAt I 𝓘(ℝ) ∞ (fun w => planeMatrix (s w) (B w) i k) w := fun i k =>
    (contMDiffAt_subtype_iff (x := (⟨w, hw⟩ : U))).1 (h1 i k ⟨w, hw⟩)
  have h3 := (hs w hw).contMDiffAt (U.isOpen.mem_nhds hw)
  have h4 : ContMDiffAt I 𝓘(ℝ) ∞ (fun w => ∑ k, (∑ l, planeBasis (s w) l i *
      planeMatrix (s w) (B w) l k) * planeBasis (s w) k j) w :=
    ContMDiffAt.sum fun k _ => (ContMDiffAt.sum fun l _ =>
      (contMDiffAt_planeBasis h3 l i).mul (h2 l k)).mul (contMDiffAt_planeBasis h3 k j)
  refine (h4.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [U.isOpen.mem_nhds hw] with w hw
  conv_lhs => rw [← transpose_planeBasis_mul_planeMatrix_mul (hs1 w hw) (B w)]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]

include hs hs1 hB in
/-- Lifts of planar maps respect the spin structures. -/
theorem carriesField_map_of_plane {r : Fin 2 → W → ℂ}
    (hr : ∀ i, ∀ w ∈ U, A' i (g w) = r i w ^ 2 * A i w) (hrc : ∀ i, ContinuousOn (r i) U)
    (hB0 : ∀ w ∈ U, 0 < (B w).det)
    (hc : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ c U) (hc0 : ∀ w ∈ U, c w ≠ 0)
    (hcB : ∀ w ∈ U, 0 ≤ (B w * complexMatrix (conj (c w * c w))).trace)
    (hs' : ∀ w ∈ U, s' (g w) = s w) :
    Piece.CarriesField (map hA hE he hA' hE' he' hg hr) (fun x => s (hA.base hE he x))
      fun x => s' (hA'.base hE' he' x) := by
  have hU : ∀ {V : Type _} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : W → V},
      ContMDiffOn I 𝓘(ℝ, V) ∞ f U → ∀ w ∈ U, ContMDiffAt I 𝓘(ℝ, V) ∞ f w := fun h w hw =>
    (h w hw).contMDiffAt (U.isOpen.mem_nhds hw)
  let d : W → ℂ := fun w => ‖c w‖⁻¹ • c w
  have hd : ∀ w ∈ U, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ d w := fun w hw =>
    (((contDiffAt_norm ℝ (hc0 w hw)).comp_contMDiffAt (hU hc w hw)).inv₀
      (norm_ne_zero_iff.2 (hc0 w hw))).smul (hU hc w hw)
  have hd1 : ∀ w ∈ U, ‖d w‖ = 1 := fun w hw => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hc0 w hw))]
  let v : W → ℍ[ℝ] := fun w => (d w).re • 1 + (d w).im • s w
  have hv : ∀ w ∈ U, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ v w := fun w hw =>
    ((Complex.reCLM.contDiff.contDiffAt.comp_contMDiffAt (hd w hw)).smul contMDiffAt_const).add
      ((Complex.imCLM.contDiff.contDiffAt.comp_contMDiffAt (hd w hw)).smul (hU hs w hw))
  have hv1 : ∀ w ∈ U, ‖v w‖ = 1 := fun w hw => by
    obtain ⟨h0, h1⟩ := im_of_mul_self (hs1 w hw)
    have h2 := Complex.normSq_eq_norm_sq (d w)
    rw [hd1 w hw, Complex.normSq_apply] at h2
    have h3 : ‖v w‖ * ‖v w‖ = 1 := by
      rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      simp [v, h0]
      linear_combination h2 + (d w).im * (d w).im * h1
    nlinarith [norm_nonneg (v w)]
  have hvs : ∀ w ∈ U, star (star (v w)) * s w * star (v w) = s w := fun w hw => by
    have h1 : v w * s w = s w * v w := by simp [v, add_mul, mul_add]
    rw [star_star, h1, mul_assoc, self_mul_star_of_norm_eq_one (hv1 w hw), mul_one]
  let C : W → Matrix (Fin 2) (Fin 2) ℝ := fun w => B w * complexMatrix (conj (d w * d w))
  have hCs : ∀ i j, ∀ w ∈ U, ContMDiffAt I 𝓘(ℝ) ∞ (fun w => C w i j) w := fun i j w hw => by
    simp only [C, Matrix.mul_apply]
    exact ContMDiffAt.sum fun k _ => (hU (contMDiffOn_planeCoeff (he := he) (he' := he') hg hs
      hs1 hB i k) w hw).mul (contMDiffAt_complexMatrix
        (Complex.conjCLE.contDiff.contDiffAt.comp_contMDiffAt ((contDiff_fst.mul
          contDiff_snd).contDiffAt.comp_contMDiffAt (f := fun w => (d w, d w))
            ((hd w hw).prodMk_space (hd w hw)))) k j)
  have hC0 : ∀ w ∈ U, 0 < (C w).det ∧ 0 ≤ (C w).trace := fun w hw => by
    refine ⟨?_, ?_⟩
    · rw [Matrix.det_mul, det_complexMatrix, RCLike.norm_conj, norm_mul, hd1 w hw]
      simpa using hB0 w hw
    · have h1 : conj (d w * d w) = (‖c w‖⁻¹ * ‖c w‖⁻¹) • conj (c w * c w) := by
        simp [d]
        ring
      show 0 ≤ (B w * complexMatrix (conj (d w * d w))).trace
      rw [h1, complexMatrix_smul, Matrix.mul_smul, Matrix.trace_smul]
      exact mul_nonneg (mul_self_nonneg _) (hcB w hw)
  refine carriesField_map hg hr (fun w hw => (hB w hw).contMDiffAt.contMDiffWithinAt) hrc
    (u := fun w => star (v w)) (v := v)
    (P := fun p => planeMatrix (s p.2) ((1 - Real.smoothTransition p.1) • 1 +
      Real.smoothTransition p.1 • C p.2)) ?_ ?_ ?_ ?_ hv1 ?_ ?_ ?_ ?_
  · exact fun w hw => (conjugation.contDiff.contDiffAt.comp_contMDiffAt
      (hv w hw)).contMDiffWithinAt
  · exact fun w hw => (hv w hw).contMDiffWithinAt
  · intro i j p hp
    have h1 : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × W => Real.smoothTransition p.1) p :=
      Real.smoothTransition.contDiff.contDiffAt.comp_contMDiffAt contMDiffAt_fst
    refine (contMDiffAt_planeMatrix ((hU hs p.2 hp.2).comp p contMDiffAt_snd) (fun i j => ?_) i
      j).contMDiffWithinAt
    exact ((contMDiffAt_const.sub h1).mul contMDiffAt_const).add
      (h1.mul ((hCs i j p.2 hp.2).comp p contMDiffAt_snd))
  · exact fun w hw => (norm_star _).trans (hv1 w hw)
  · intro t w hw
    rw [det_planeMatrix (hs1 w hw)]
    exact (det_segment_pos (hC0 w hw).1 (hC0 w hw).2 ⟨Real.smoothTransition.nonneg _,
      Real.smoothTransition.le_one _⟩).ne'
  · intro w hw
    simp [planeMatrix_one]
  · intro i w hw
    have h1 : complexMatrix (conj (d w * d w)) * complexMatrix (d w * d w) = 1 := by
      rw [← complexMatrix_mul, ← complexMatrix_one, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, norm_mul, hd1 w hw]
      simp
    rw [(hB w hw).mfderiv_eq i]
    simp only [Real.smoothTransition.one_of_one_le le_rfl, sub_self, zero_smul, zero_add, one_smul]
    rw [pairTurn_eq_planeMatrix (hs1 w hw) (hd1 w hw), ← planeMatrix_mul (hs1 w hw), mul_assoc, h1,
      mul_one]
  · exact fun w hw => (hs' w hw).trans (hvs w hw).symm

include hg hs hs1 hB in
/-- **Planar maps lift.**  The function `c` is, up to a positive factor and a small angle, a square
root of the complex linear part of the derivative, and the functions `a` are square roots of the
quotients of the functions which define the coverings. -/
theorem exists_map_of_plane (hgi : InjOn g U) (hB0 : ∀ w ∈ U, 0 < (B w).det)
    (hc : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ c U) (hc0 : ∀ w ∈ U, c w ≠ 0)
    (hcB : ∀ w ∈ U, 0 ≤ (B w * complexMatrix (conj (c w * c w))).trace)
    (hs' : ∀ w ∈ U, s' (g w) = s w) {a : Fin 2 → W → ℂ} (ha : ∀ i, ContinuousOn (a i) U)
    (haA : ∀ i, ∀ w ∈ U, 0 < (A' i (g w) * conj (a i w ^ 2 * A i w)).re) :
    ∃ m : hA.piece hE he → hA'.piece hE' he',
      (∀ x, hA'.base hE' he' (m x) = g (hA.base hE he x)) ∧ Piece.IsPart m ∧
        Piece.CarriesField m (fun x => s (hA.base hE he x)) fun x => s' (hA'.base hE' he' x) := by
  have hgs : ContMDiffOn I I' ∞ g U := fun w hw => (hB w hw).contMDiffAt.contMDiffWithinAt
  let q : Fin 2 → W → ℂ := fun i w => A' i (g w) / (a i w ^ 2 * A i w)
  have h0 : ∀ i, ∀ w ∈ U, a i w ^ 2 * A i w ≠ 0 := fun i w hw h => by
    have h1 := haA i w hw
    simp [h] at h1
  have hq : ∀ i, ∀ w ∈ U, q i w ∈ Complex.slitPlane := fun i w hw => by
    refine Or.inl ?_
    have h1 : q i w = (Complex.normSq (a i w ^ 2 * A i w))⁻¹ •
        (A' i (g w) * conj (a i w ^ 2 * A i w)) := by
      simp only [q]
      rw [div_eq_mul_inv, Complex.inv_def, Complex.real_smul]
      ring
    rw [h1, Complex.smul_re]
    exact smul_pos (inv_pos.2 (Complex.normSq_pos.2 (h0 i w hw))) (haA i w hw)
  have hqc : ∀ i, ContinuousOn (q i) U := fun i => ((hA'.contMDiffOn i).continuousOn.comp
    hgs.continuousOn hg).div (((ha i).pow 2).mul (hA.contMDiffOn i).continuousOn) (h0 i)
  let r : Fin 2 → W → ℂ := fun i w => a i w * q i w ^ (2⁻¹ : ℂ)
  have hrc : ∀ i, ContinuousOn (r i) U := fun i w hw => (ha i w hw).mul
    ((continuousAt_cpow_const (hq i w hw)).comp_continuousWithinAt (hqc i w hw))
  have hr : ∀ i, ∀ w ∈ U, A' i (g w) = r i w ^ 2 * A i w := fun i w hw => by
    have h1 : (q i w ^ (2⁻¹ : ℂ)) ^ 2 = q i w := Complex.cpow_nat_inv_pow (q i w) two_ne_zero
    simp only [r, mul_pow, h1]
    rw [mul_right_comm]
    exact (mul_div_cancel₀ _ (h0 i w hw)).symm
  exact ⟨map hA hE he hA' hE' he' hg hr, base_map hg hr, isPart_map hg hr hgs hrc hgi fun w hw =>
    ⟨_, (det_planeMatrix (hs1 w hw) _).symm ▸ hB0 w hw, (hB w hw).mfderiv_eq⟩,
    carriesField_map_of_plane hg hs hs1 hB hr hrc hB0 hc hc0 hcB hs'⟩

end IsLabelling

end FurtherProofs.PropertyP
