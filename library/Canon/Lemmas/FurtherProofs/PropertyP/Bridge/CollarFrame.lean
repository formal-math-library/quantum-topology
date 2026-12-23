/-
The frame of a neck around a fibre of a map to the circle, in the frame of the cylinder.
-/
import Canon.Lemmas.Manifold.ExpFrame
import Canon.Lemmas.Manifold.FrameCoeff
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CollarNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Pullback
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The frame of a neck

The product of a small annulus with a fibre of a map to the circle lies in the cylinder over the
three-manifold, by a collar of the fibre.  Its frame can be joined to that of the cylinder.

## Main results

* `FurtherProofs.PropertyP.contMDiff_coeff_mfderiv`: the image of a field in a frame.
* `FurtherProofs.PropertyP.IsCollar.exists_framePath`
-/

open scoped Manifold ContDiff
open Set Manifold
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The components in a frame of the images of a smooth field are smooth. -/
theorem contMDiff_coeff_mfderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] {ι : Type*} [Fintype ι]
    {f : ι → (y : M') → TangentSpace I' y} (hf : IsLocalFrameOn I' E' ∞ f univ) {J : M → M'}
    (hJ : ContMDiff I I' ∞ J) {X : (p : M) → TangentSpace I p}
    (hX : ContMDiff I I.tangent ∞ fun p => (⟨p, X p⟩ : TangentBundle I M)) (i : ι) :
    ContMDiff I 𝓘(ℝ) ∞ fun p => hf.coeff i (J p) (mfderiv I I' J p (X p)) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).contMDiff.comp
    ((contMDiff_frame_coeff_totalSpace hf).comp ((hJ.contMDiff_tangentMap (by simp)).comp hX))

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

/-- A field and a function on a surface are a field on the product with a line. -/
theorem contMDiff_prodField {n : S → ℝ} {u : (s : S) → TangentSpace (𝓡 2) s}
    (hn : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ n)
    (hu : ContMDiff (𝓡 2) (𝓡 2).tangent ∞ fun s => (⟨s, u s⟩ : TangentBundle (𝓡 2) S)) :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)).tangent ∞ fun p : S × ℝ =>
      (⟨p, ((u p.1, n p.1) : EuclideanSpace ℝ (Fin 2) × ℝ)⟩ :
        TangentBundle ((𝓡 2).prod 𝓘(ℝ)) (S × ℝ)) := by
  have h1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞ fun t : ℝ => (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ) :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  have h2 := contMDiff_equivTangentBundleProd_symm.comp ((hu.comp contMDiff_fst).prodMk
    ((Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ) (M := ℝ))).comp contMDiff_snd))
  have h3 := contMDiff_equivTangentBundleProd_symm.comp
    (((Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 2) (M := S))).comp contMDiff_fst).prodMk
      (h1.comp contMDiff_snd))
  refine (h2.add_section ((hn.comp contMDiff_fst).smul_section h3)).congr fun p => ?_
  refine congrArg (Bundle.TotalSpace.mk p) (Prod.ext ?_ ?_)
  · exact ((congrArg (u p.1 + ·) (smul_zero (n p.1))).trans (add_zero _)).symm
  · exact ((zero_add _).trans (mul_one (n p.1))).symm

/-- The frame of a neck can be joined to the fields in the coordinates. -/
private theorem sum_smul_eq_zero_of_segment {V : Type*} [AddCommGroup V] [Module ℝ V]
    {U : Fin 3 → V} {n c : Fin 3 → ℝ} {m : V} {l ε φ : ℝ} (hl : (1 - φ) * l + φ * ε ≠ 0)
    (h : ∑ i, c i • ((1 - φ) • (U i, l * n i) + φ • (U i - n i • m, ε * n i)) = (0 : V × ℝ)) :
    ∑ i, c i • (U i, l * n i) = (0 : V × ℝ) := by
  have h1 := congrArg Prod.snd h
  have h2 := congrArg Prod.fst h
  simp only [Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst, Prod.snd_add, Prod.fst_add,
    Prod.snd_zero, Prod.fst_zero, smul_eq_mul] at h1 h2
  have h3 : ∑ i, c i * n i = 0 := by
    refine (mul_eq_zero.1 (Eq.trans ?_ h1)).resolve_left hl
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h4 : ∑ i, c i • U i = 0 := by
    have h5 : ∑ i, c i • U i - φ • (∑ i, c i * n i) • m = 0 := by
      rw [← h2, Finset.sum_smul, Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by module
    rwa [h3, zero_smul, smul_zero, sub_zero] at h5
  refine Prod.ext ?_ ?_
  · simpa [Prod.fst_sum] using h4
  · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, Prod.snd_zero]
    rw [← mul_zero l, ← h3, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- **The neck around a fibre in the frame**: the frame of the neck can be joined to that of the
cylinder. -/
theorem IsCollar.exists_framePath {E : N → ℂ} {J : S × ℝ → N} {ρ : ℝ} (hJ : IsCollar E J ρ)
    {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℝ × (ℂ × S) → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ i j, ContMDiff (𝓘(ℝ).prod (𝓘(ℝ, ℂ).prod (𝓡 2))) 𝓘(ℝ) ∞ fun p => P p i j) ∧
      (∀ t w, |ε * w.1.im| < ρ → (P (t, w)).det ≠ 0) ∧ (∀ w, P (0, w) = 1) ∧
      ∀ i w, mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 3))
        (fun w : ℂ × S => (c + ε * w.1.re, J (w.2, ε * w.1.im))) w
        (stableFrame planeFrame (collarNormal J f) (collarTangent J f) i w) =
          ∑ j, P (1, w) i j • cylinderFrame f j (c + ε * w.1.re, J (w.2, ε * w.1.im)) := by
  let φ : ℝ → ℝ := Real.smoothTransition
  have hφ : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff
  let X : Fin 3 → (p : S × ℝ) → TangentSpace ((𝓡 2).prod 𝓘(ℝ)) p := fun i p =>
    ((collarField J f i p.1).1, (collarField J f i p.1).2)
  let Y : Fin 3 → (p : S × ℝ) → TangentSpace ((𝓡 2).prod 𝓘(ℝ)) p := fun i p =>
    ((collarTangent J f i p.1, ε * collarNormal J f i p.1) : EuclideanSpace ℝ (Fin 2) × ℝ)
  have hs := hJ.isStableFrame hf
  have hX : ∀ i, ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)).tangent ∞ fun p =>
      (⟨p, X i p⟩ : TangentBundle ((𝓡 2).prod 𝓘(ℝ)) (S × ℝ)) := fun i =>
    contMDiff_prodField (hJ.contMDiff_collarField hf i).2 (hJ.contMDiff_collarField hf i).1
  have hY : ∀ i, ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)).tangent ∞ fun p =>
      (⟨p, Y i p⟩ : TangentBundle ((𝓡 2).prod 𝓘(ℝ)) (S × ℝ)) := fun i =>
    contMDiff_prodField (contMDiff_const.mul (hs.contMDiff_normal i)) (hs.contMDiff_tangent i)
  let q : ℝ × (ℂ × S) → S × ℝ := fun p => (p.2.2, φ p.1 * (ε * p.2.1.im))
  have hq : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ, ℂ).prod (𝓡 2))) ((𝓡 2).prod 𝓘(ℝ)) ∞ q := by
    refine (contMDiff_snd.comp contMDiff_snd).prodMk ((hφ.contMDiff.comp contMDiff_fst).mul ?_)
    exact contMDiff_const.mul (Complex.imCLM.contDiff.contMDiff.comp
      (contMDiff_fst.comp contMDiff_snd))
  let A : Fin 3 → Fin 3 → S × ℝ → ℝ := fun i j p =>
    hf.coeff j (J p) (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) J p (X i p))
  let B : Fin 3 → Fin 3 → S × ℝ → ℝ := fun i j p =>
    hf.coeff j (J p) (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) J p (Y i p))
  have hA : ∀ i j, ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (A i j) := fun i j =>
    contMDiff_coeff_mfderiv hf hJ.contMDiff (hX i) j
  have hB : ∀ i j, ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (B i j) := fun i j =>
    contMDiff_coeff_mfderiv hf hJ.contMDiff (hY i) j
  let P : ℝ × (ℂ × S) → Matrix (Fin 4) (Fin 4) ℝ := fun p =>
    Matrix.of (Fin.cons (Fin.cons (1 - φ p.1 + φ p.1 * ε) fun _ => 0) fun i =>
      Fin.cons 0 fun j => (1 - φ p.1) * A i j (q p) + φ p.1 * B i j (q p))
  have hφ1 : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ, ℂ).prod (𝓡 2))) 𝓘(ℝ) ∞ fun p : ℝ × (ℂ × S) => φ p.1 :=
    hφ.contMDiff.comp contMDiff_fst
  refine ⟨P, fun i j => ?_, fun t w hw h0 => ?_, fun w => ?_, fun i w => ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => contMDiff_const) j
      exact (contMDiff_const.sub hφ1).add (hφ1.mul contMDiff_const)
    · refine Fin.cases contMDiff_const (fun j => ?_) j
      exact ((contMDiff_const.sub hφ1).mul ((hA i j).comp hq)).add (hφ1.mul ((hB i j).comp hq))
  · obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    have hφt : φ t ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
    have hpos : ∀ {l : ℝ}, 0 < l → 0 < (1 - φ t) * l + φ t * ε := fun {l} hl => by
      rcases hφt.1.eq_or_lt with h | h
      · simpa [← h] using hl
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hφt.2) hl.le) (mul_pos h hε)
    have h1 : v 0 = 0 := by
      have h2 := congrFun hv 0
      rw [Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h2
      have h3 : v 0 * (1 - φ t + φ t * ε) + ∑ i : Fin 3, v i.succ * 0 = 0 := h2
      rw [Finset.sum_congr rfl fun i _ => mul_zero _, Finset.sum_const_zero, add_zero] at h3
      exact (mul_eq_zero.1 h3).resolve_right (by simpa using (hpos one_pos).ne')
    have hw' : φ t * (ε * w.1.im) ∈ Ioo (-ρ) ρ := abs_lt.1 (by
      rw [abs_mul, abs_of_nonneg hφt.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hφt.2).trans_lt hw)
    let L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) J (q (t, w))
    have hL : Function.Injective L := ((hJ.isLocalDiffeomorphAt w.2 _
      hw').mfderivToContinuousLinearEquiv (by simp)).injective
    let C (j : Fin 3) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := hf.coeff j (J (q (t, w)))
    have h2 : ∀ j (X Y : Fin 3 → EuclideanSpace ℝ (Fin 2) × ℝ),
        C j (L (∑ i, v i.succ • ((1 - φ t) • X i + φ t • Y i))) =
          ∑ i, v i.succ * ((1 - φ t) * C j (L (X i)) + φ t * C j (L (Y i))) := fun j X Y => by
      simp only [map_sum, map_smul, map_add, smul_eq_mul]
    have h3 : ∑ i : Fin 3, v i.succ • ((1 - φ t) • ((collarField J f i w.2).1,
        collarLength J f w.2 * collarNormal J f i w.2) + φ t • ((collarField J f i w.2).1 -
          collarNormal J f i w.2 • ∑ k, collarNormal J f k w.2 • (collarField J f k w.2).1,
            ε * collarNormal J f i w.2)) = (0 : EuclideanSpace ℝ (Fin 2) × ℝ) := by
      refine hL (Eq.trans ?_ (map_zero L).symm)
      refine (eq_sum_coeff hf (x := J (q (t, w))) (L _)).trans
        (Finset.sum_eq_zero fun j _ => smul_eq_zero_of_left ((h2 j _ _).trans ?_) _)
      simp only [← hJ.collarField_snd hf]
      have h3 := congrFun hv j.succ
      rw [Matrix.vecMul, dotProduct, Fin.sum_univ_succ] at h3
      have h4 : v 0 * 0 + ∑ i : Fin 3, v i.succ * ((1 - φ t) * A i j (q (t, w)) +
        φ t * B i j (q (t, w))) = 0 := h3
      rwa [mul_zero, zero_add] at h4
    have h4 := hJ.eq_zero_of_collarField hf w.2 (c := fun i => v i.succ) (by
      rw [← sum_smul_eq_zero_of_segment (hpos (hJ.collarLength_pos hf w.2)).ne' h3]
      exact Finset.sum_congr rfl fun i _ =>
        congrArg (v i.succ • ·) (Prod.ext rfl (hJ.collarField_snd hf i w.2)))
    exact hv0 (funext (Fin.cases h1 (congrFun h4)))
  · have h1 : φ 0 = 0 := Real.smoothTransition.zero
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · show 1 - φ 0 + φ 0 * ε = (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 0
        simp [h1]
      · exact (Matrix.one_apply_ne (Fin.succ_ne_zero j).symm).symm
    · refine Fin.cases ?_ (fun j => ?_) j
      · exact (Matrix.one_apply_ne (Fin.succ_ne_zero i)).symm
      · show (1 - φ 0) * A i j (q (0, w)) + φ 0 * B i j (q (0, w)) =
          (1 : Matrix (Fin 4) (Fin 4) ℝ) i.succ j.succ
        have h2 : q (0, w) = (w.2, 0) := Prod.ext rfl (by simp [q, h1])
        have h3 : A i j (w.2, 0) = hf.coeff j (J (w.2, 0)) (f i (J (w.2, 0))) :=
          congrArg (hf.coeff j (J (w.2, 0))) (hJ.mfderiv_collarField i w.2)
        rw [h1, h2, h3, hf.coeff_self (mem_univ _), Matrix.one_apply, sub_zero, one_mul, zero_mul,
          add_zero]
        simp
  · have h1 : φ 1 = 1 := Real.smoothTransition.one
    have hq1 : q (1, w) = (w.2, ε * w.1.im) := Prod.ext rfl (by simp [q, h1])
    let D : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) J (w.2, ε * w.1.im)
    have hre : HasFDerivAt (fun z : ℂ => c + ε * z.re) (ε • Complex.reCLM) w.1 :=
      (Complex.reCLM.hasFDerivAt.const_mul ε).const_add c
    have him : HasFDerivAt (fun z : ℂ => ε * z.im) (ε • Complex.imCLM) w.1 :=
      Complex.imCLM.hasFDerivAt.const_mul ε
    have h2 := (hre.hasMFDerivAt.comp w (hasMFDerivAt_fst (I := 𝓘(ℝ, ℂ)) (I' := 𝓡 2) w)).prodMk
      (((hJ.contMDiff (w.2, ε * w.1.im)).mdifferentiableAt (by simp)).hasMFDerivAt.comp w
        ((hasMFDerivAt_snd (I := 𝓘(ℝ, ℂ)) (I' := 𝓡 2) w).prodMk (him.hasMFDerivAt.comp w
          (hasMFDerivAt_fst (I := 𝓘(ℝ, ℂ)) (I' := 𝓡 2) w))))
    have h3 : ∀ v : ℂ × EuclideanSpace ℝ (Fin 2), mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 3))
        (fun w : ℂ × S => (c + ε * w.1.re, J (w.2, ε * w.1.im))) w v =
          ((ε * v.1.re, D (v.2, ε * v.1.im)) : ℝ × EuclideanSpace ℝ (Fin 3)) := fun v =>
      DFunLike.congr_fun h2.mfderiv v
    have h4 : ∀ a : Fin 4 → ℝ, ∑ j, a j • cylinderFrame f j (c + ε * w.1.re, J (w.2, ε * w.1.im)) =
        ((a 0, ∑ j : Fin 3, a j.succ • f j (J (w.2, ε * w.1.im))) :
          ℝ × EuclideanSpace ℝ (Fin 3)) := fun a => by
      have h5 : ∀ v : Fin 3 → EuclideanSpace ℝ (Fin 3), ∑ k, a k • (Fin.cons ((1 : ℝ), 0)
          fun i => ((0 : ℝ), v i) : Fin 4 → ℝ × EuclideanSpace ℝ (Fin 3)) k =
            (a 0, ∑ j : Fin 3, a j.succ • v j) := fun v => by
        rw [Fin.sum_univ_succ]
        exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (h5 fun i => f i (J (w.2, ε * w.1.im)))
      exact Fin.cases rfl (fun i => rfl) k
    refine Eq.trans ?_ (h4 fun j => P (1, w) i j).symm
    refine Fin.cases ?_ (fun i => ?_) i
    · refine (h3 (1, 0)).trans (Prod.ext ?_ ?_)
      · show ε * (1 : ℂ).re = 1 - φ 1 + φ 1 * ε
        simp [h1]
      · show D (0, ε * (1 : ℂ).im) = ∑ j : Fin 3, (0 : ℝ) • f j (J (w.2, ε * w.1.im))
        rw [Complex.one_im, mul_zero]
        exact (map_zero D).trans (Finset.sum_eq_zero fun j _ => zero_smul ℝ _).symm
    · refine (h3 _).trans (Prod.ext ?_ ?_)
      · show ε * (collarNormal J f i w.2 • Complex.I).re = 0
        simp
      · show D (collarTangent J f i w.2, ε * (collarNormal J f i w.2 • Complex.I).im) =
          ∑ j : Fin 3, ((1 - φ 1) * A i j (q (1, w)) + φ 1 * B i j (q (1, w))) •
            f j (J (w.2, ε * w.1.im))
        rw [h1, hq1, sub_self, show ε * (collarNormal J f i w.2 • Complex.I).im =
          ε * collarNormal J f i w.2 by simp]
        refine (eq_sum_coeff hf _).trans (Finset.sum_congr rfl fun j _ => ?_)
        rw [zero_mul, zero_add, one_mul]
        rfl

end FurtherProofs.PropertyP
