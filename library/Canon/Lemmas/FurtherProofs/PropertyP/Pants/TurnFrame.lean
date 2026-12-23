/-
Frames of the product of pants and a surface whose first field is the rotation about an end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.ParallelField
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Turn
import Canon.Lemmas.FurtherProofs.PropertyP.Index.RelatedFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Half

/-!
# The rotation about an end as a field of a frame

The plane without two points rotates about each of its ends.  The field of the rotation and the
orthogonal field of the same length commute, so that the first is parallel in the frame which they
give on the product with a surface.

## Main definitions

* `FurtherProofs.PropertyP.turnFrame l`: the two fields for the end `l`.
* `FurtherProofs.PropertyP.coverTurnFrame l n u`: the frame of the covering of the product.

## Main results

* `FurtherProofs.PropertyP.isParallelField_coverTurnFrame`
* `FurtherProofs.PropertyP.frameMatrix_coverTurnFrame`: the matrix in the frame of the product.
-/

open scoped Manifold ContDiff
open Set Real Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The sense of the rotation about the end `l`. -/
def endSense : Fin 3 → ℝ := ![-1, -1, 1]

/-- The centre of the rotation about the end `l`. -/
def endCentre : Fin 3 → ℂ := ![0, 1, 0]

theorem sub_endCentre_ne_zero (l : Fin 3) {z : ℂ} (hz : z ∈ pants) : z - endCentre l ≠ 0 := by
  rw [mem_pants] at hz
  fin_cases l
  exacts [sub_ne_zero.2 hz.1, sub_ne_zero.2 hz.2, sub_ne_zero.2 hz.1]

theorem endSense_sq (l : Fin 3) : endSense l ^ 2 = 1 := by
  fin_cases l <;> simp [endSense]

/-- The frame of the plane without two points whose first field is the rotation about the end `l`,
with period one. -/
def turnFrame (l : Fin 3) (i : Fin 2) (z : pants) : TangentSpace 𝓘(ℝ, ℂ) z :=
  (2 * π * endSense l * (z - endCentre l) * Complex.I ^ (i.val + 1) : ℂ)

/-- The factor from the orthonormal frame to this one. -/
def turnFactor (l : Fin 3) (z : ℂ) : ℂ :=
  2 * π * endSense l * (z - endCentre l) * Complex.I / pantsScale z

theorem turnFrame_eq (l : Fin 3) (z : pants) (i : Fin 2) : turnFrame l i z =
    ∑ j, !![(turnFactor l z).re, (turnFactor l z).im;
      -(turnFactor l z).im, (turnFactor l z).re] i j • pantsFrame j z := by
  have h0 : (pantsScale z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (pantsScale_pos z.2).ne'
  have h1 : (turnFactor l z) * pantsScale z =
    2 * π * endSense l * (z - endCentre l) * Complex.I := div_mul_cancel₀ _ h0
  rw [Fin.sum_univ_two]
  generalize turnFactor l z = f at h1 ⊢
  have h2 : ∀ a b : ℝ, (a • (pantsScale z • (![1, Complex.I] 0 : ℂ) : ℂ) +
      b • (pantsScale z • (![1, Complex.I] 1 : ℂ) : ℂ) : ℂ) = (a + b * Complex.I) * pantsScale z :=
    fun a b => by
      simp only [Complex.real_smul]
      simp
      ring
  fin_cases i
  · refine Eq.trans ?_ (h2 f.re f.im).symm
    rw [Complex.re_add_im, h1]
    show (2 * π * endSense l * (z - endCentre l) * Complex.I ^ (0 + 1) : ℂ) = _
    ring
  · refine Eq.trans ?_ (h2 (-f.im) f.re).symm
    have h3 : ((-f.im : ℝ) : ℂ) + f.re * Complex.I = f * Complex.I := by
      apply Complex.ext <;> simp
    rw [h3, mul_right_comm, h1]
    show (2 * π * endSense l * (z - endCentre l) * Complex.I ^ (1 + 1) : ℂ) = _
    ring

theorem turnFrame_zero (l : Fin 3) (z : pants) : turnFrame l 0 z =
    (turnFactor l z).re • pantsFrame 0 z + (turnFactor l z).im • pantsFrame 1 z :=
  (turnFrame_eq l z 0).trans (Fin.sum_univ_two _)

theorem turnFrame_one (l : Fin 3) (z : pants) : turnFrame l 1 z =
    -(turnFactor l z).im • pantsFrame 0 z + (turnFactor l z).re • pantsFrame 1 z :=
  (turnFrame_eq l z 1).trans (Fin.sum_univ_two _)

theorem normSq_turnFactor_pos (l : Fin 3) {z : ℂ} (hz : z ∈ pants) :
    0 < (turnFactor l z).re ^ 2 + (turnFactor l z).im ^ 2 := by
  have h1 : turnFactor l z ≠ 0 := by
    have h2 : (endSense l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 fun h => by
      have := endSense_sq l
      simp [h] at this
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.2 pi_pos.ne')) h2) (sub_endCentre_ne_zero l hz)) Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.2 (pantsScale_pos hz).ne')
  have h2 := Complex.normSq_pos.2 h1
  rwa [Complex.normSq_apply, ← sq, ← sq] at h2

theorem contDiffAt_turnFactor (l : Fin 3) {z : ℂ} (hz : z ∈ pants) :
    ContDiffAt ℝ ∞ (turnFactor l) z :=
  ((contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)).mul contDiffAt_const).mul
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_pantsScale hz)).inv
      (Complex.ofReal_ne_zero.2 (pantsScale_pos hz).ne'))

theorem isLocalFrameOn_turnFrame (l : Fin 3) :
    IsLocalFrameOn 𝓘(ℝ, ℂ) ℂ ∞ (turnFrame l) univ := by
  have h0 : turnFrame l = fun i (z : pants) => ∑ j, !![(turnFactor l z).re, (turnFactor l z).im;
      -(turnFactor l z).im, (turnFactor l z).re] i j • pantsFrame j z :=
    funext fun i => funext fun z => turnFrame_eq l z i
  have h1 : ∀ z : pants, IsUnit (!![(turnFactor l z).re, (turnFactor l z).im;
      -(turnFactor l z).im, (turnFactor l z).re]).det := fun z => by
    rw [Matrix.det_fin_two_of, isUnit_iff_ne_zero]
    have := normSq_turnFactor_pos l z.2
    nlinarith
  have h2 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z : pants => turnFactor l z := fun z =>
    ContMDiffAt.comp (g := turnFactor l) z (contDiffAt_turnFactor l z.2).contMDiffAt
      (contMDiff_subtype_val z)
  have h3 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ fun z : pants => (turnFactor l z).re :=
    Complex.reCLM.contDiff.comp_contMDiff h2
  have h4 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ fun z : pants => (turnFactor l z).im :=
    Complex.imCLM.contDiff.comp_contMDiff h2
  have h5 : ∀ i j, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ fun z : pants => !![(turnFactor l z).re,
      (turnFactor l z).im; -(turnFactor l z).im, (turnFactor l z).re] i j := fun i j => by
    fin_cases i <;> fin_cases j
    exacts [h3, h4, h4.neg, h3]
  rw [h0]
  exact {
    linearIndependent := fun {z} hz =>
      (isLocalFrameOn_matrix_smul isLocalFrameOn_pantsFrame (h1 z)).linearIndependent hz
    generating := fun {z} hz =>
      (isLocalFrameOn_matrix_smul isLocalFrameOn_pantsFrame (h1 z)).generating hz
    contMDiffOn := fun i => ContMDiffOn.sum_section fun j _ =>
      (h5 i j).contMDiffOn.smul_section (isLocalFrameOn_pantsFrame.contMDiffOn j) }

/-- The two fields commute. -/
theorem structureFunction_turnFrame (l : Fin 3) (k : Fin 2) (z : pants) :
    structureFunction (isLocalFrameOn_turnFrame l) 0 1 k z = 0 := by
  have h1 : ∀ i (z : pants), frameDeriv (turnFrame l) i (Subtype.val : pants → ℂ) z =
      2 * π * endSense l * (z - endCentre l) * Complex.I ^ (i.val + 1) := fun i z => by
    rw [frameDeriv, mfderiv_opens_subtype_val]
    rfl
  have h2 : ∀ i j, frameDeriv (turnFrame l) j (frameDeriv (turnFrame l) i (Subtype.val : pants → ℂ))
      z = (2 * π * endSense l) ^ 2 * (z - endCentre l) * Complex.I ^ (i.val + 1 + (j.val + 1)) :=
    fun i j => by
      let L := ContinuousLinearMap.mul ℝ ℂ (2 * π * endSense l * Complex.I ^ (i.val + 1))
      have h3 : frameDeriv (turnFrame l) i (Subtype.val : pants → ℂ) =
          fun z : pants => L ((z : ℂ) + -endCentre l) := funext fun z => by
        rw [h1, ContinuousLinearMap.mul_apply']
        ring
      have h4 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : pants → ℂ) z :=
        (contMDiff_subtype_val (n := ∞) z).mdifferentiableAt (by simp)
      rw [h3, frameDeriv_clm_apply (f := fun z : pants => (z : ℂ) + -endCentre l) _ j L
        (h4.add mdifferentiableAt_const), frameDeriv_fun_add _ j h4 mdifferentiableAt_const,
        frameDeriv_fun_const, add_zero, h1, ContinuousLinearMap.mul_apply']
      ring
  have h3 := frameDeriv_frameDeriv_sub (isLocalFrameOn_turnFrame l) 0 1
    (f := (Subtype.val : pants → ℂ)) contMDiff_subtype_val z
  rw [h2, h2, Fin.sum_univ_two] at h3
  have h4 := eq_zero_of_smul_frameDeriv (isLocalFrameOn_turnFrame l)
    (φ := (Subtype.val : pants → ℂ)) (fun z => by
      rw [mfderiv_opens_subtype_val]
      exact Function.injective_id) (h3.symm.trans (by ring))
  fin_cases k
  exacts [h4.1, h4.2]

section Parallel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P]
  [ChartedSpace H P] [IsManifold I ∞ P] [BoundarylessManifold I P]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H' R] [IsManifold J ∞ R] [BoundarylessManifold J R]
  {p : Fin 2 → (z : P) → TangentSpace I z} {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace J r} (hp : IsLocalFrameOn I E ∞ p univ)
  (hn : IsStableFrame J n u) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : P → V}
  (hφ : ContMDiff I 𝓘(ℝ, V) ∞ φ) (hφ' : ∀ z, Function.Injective (mfderiv I 𝓘(ℝ, V) φ z))
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {ψ : R → V'}
  (hψ : ContMDiff J 𝓘(ℝ, V') ∞ ψ) (hψ' : ∀ r, Function.Injective (mfderiv J 𝓘(ℝ, V') ψ r))

include hφ hφ' hψ hψ' in
/-- The first of two commuting fields on the first factor is parallel on the product. -/
theorem isParallelField_stableFrame (h : ∀ k z, structureFunction hp 0 1 k z = 0) :
    IsParallelField (isLocalFrameOn_stableFrame hp hn) 0 := by
  set he := isLocalFrameOn_stableFrame hp hn
  have hc : ∀ i j k w, structureFunction he i j k w = -structureFunction he j i k w :=
    fun i j k w => by
      rw [structureFunction, structureFunction, VectorField.mlieBracket_swap_apply, map_neg]
  have h1 : ∀ i j w, structureFunction he 0 i j w = 0 := fun i j w => by
    refine Fin.cases (by linarith [hc 0 0 j w]) (fun i => ?_) i
    rw [structureFunction_stableFrame_zero hp hn hφ hφ' hψ hψ' w i j, h, h]
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  refine ⟨h1, fun i j w => Fin.cases (h1 j 0 w) (fun i => Fin.cases ?_ (fun j => ?_) j) i⟩
  · rw [hc, h1, neg_zero]
  · exact (structureFunction_stableFrame_succ hp hn hφ hφ' w i j).1

end Parallel

/-! ### The frame of the covering -/

section Cover

variable {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] {α : Fin 2 → C(R, Circle)}
  {n : Fin 3 → R → ℝ} {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r} {l : Fin 3}

/-- The frame of the covering of the product whose first field is the rotation about the end
`l`. -/
def coverTurnFrame (l : Fin 3) (n : Fin 3 → R → ℝ) (u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r) :
    Fin 4 → (x : (pantsRoots α).Cover) → TangentSpace (𝓡 4) x :=
  (pantsRoots α).liftFrame fun i => VectorField.mpullback (𝓡 4) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
    PantsProduct.proj (stableFrame (turnFrame l) n u i)

variable [IsManifold 𝓘(ℝ, ℂ) ∞ R]

theorem isLocalFrameOn_coverTurnFrame (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) :
    IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ (coverTurnFrame (α := α) l n u) univ :=
  RootData.isLocalFrameOn_liftFrame (isLocalFrameOn_mpullback PantsProduct.isLocalDiffeomorph_proj
    (isLocalFrameOn_stableFrame (isLocalFrameOn_turnFrame l) hn))

theorem mfderiv_pantsProj_coverTurnFrame (i : Fin 4) (x : (pantsRoots α).Cover) :
    mfderiv (𝓡 4) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) pantsProj x (coverTurnFrame l n u i x) =
      stableFrame (turnFrame l) n u i (pantsProj x) :=
  mfderiv_pantsProj_liftFrame _ i x

/-- **The field of the rotation is parallel.** -/
theorem isParallelField_coverTurnFrame [T2Space R] [CompactSpace R]
    (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) :
    IsParallelField (isLocalFrameOn_coverTurnFrame (α := α) (l := l) hn) 0 := by
  obtain ⟨k, ψ, hψ, -, hψ'⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, ℂ)) (M := R)
  have h1 := isParallelField_stableFrame (isLocalFrameOn_turnFrame l) hn
    (φ := (Subtype.val : pants → ℂ)) contMDiff_subtype_val (fun z => by
      rw [mfderiv_opens_subtype_val]
      exact Function.injective_id) hψ hψ' (structureFunction_turnFrame l)
  have h2 := fun (x : (pantsRoots α).Cover) => structureFunction_eq_of_mfderiv
    (isLocalFrameOn_stableFrame (isLocalFrameOn_turnFrame l) hn)
      (isLocalFrameOn_coverTurnFrame (α := α) (l := l) hn) (contMDiff_pantsProj x)
        (.of_forall fun y i => mfderiv_pantsProj_coverTurnFrame i y)
  exact ⟨fun i j x => (h2 x _ _ _).trans (h1.left_eq_zero i j _),
    fun i j x => (h2 x _ _ _).trans (h1.right_eq_zero i j _)⟩

/-- **The frame is a rotation of the frame of the product**, up to the factor of the plane. -/
theorem frameMatrix_coverTurnFrame (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) (x : (pantsRoots α).Cover) :
    frameMatrix (RootData.isLocalFrameOn_liftFrame (isLocalFrameOn_pantsProductFrame hn))
      (coverTurnFrame l n u) x =
        normalRotation (turnFactor l (pantsProj x).1) fun i => n i (pantsProj x).2 := by
  refine frameMatrix_eq _ fun i => ?_
  refine ((isLocalDiffeomorph_pantsProj x).mfderivToContinuousLinearEquiv (by simp)).injective ?_
  refine (mfderiv_pantsProj_coverTurnFrame i x).trans ((hn.stableFrame_eq (p := pantsFrame)
    (turnFrame_zero l _) (turnFrame_one l _) i).trans ?_)
  refine Eq.trans ?_ (map_sum (mfderiv (𝓡 4) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) pantsProj x) _ _).symm
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, mfderiv_pantsProj]

end Cover

end FurtherProofs.PropertyP
