/-
Planar maps in a collar of a fibre of a map to the circle.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PlaneDeriv
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ProductCollar

/-!
# Planar maps in a collar

Let a closed framed three-manifold be the product of a surface and a line next to a fibre of a map
to the circle.  A map of the plane of the time and the angle, which next to the boundary of the
collar only changes the time, is a planar map of the cylinder.  The product of the circle and the
three-manifold has a frame which turns once in the plane of the circle and the normal, so that the
cylinder covers it by a planar map.

## Main definitions

* `FurtherProofs.PropertyP.collarMap E J q r γ`: the map of the cylinder given by `γ`.

## Main results

* `FurtherProofs.PropertyP.exists_circleFrame`: the frame of the product with the circle.
* `FurtherProofs.PropertyP.IsProductCollar.isPlaneAt_chart`: the coordinates of a collar.
* `FurtherProofs.PropertyP.IsProductCollar.isPlaneAt_collarMap`: maps of the cylinder.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate Topology
open Set Manifold Module
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame contMDiff_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The time and the angle of `E`. -/
def timeAngle {N : Type*} (E : N → ℂ) (p : ℝ × N) : ℂ := p.1 + Complex.arg (E p.2) * Complex.I

theorem timeAngle_re {N : Type*} {E : N → ℂ} (p : ℝ × N) : (timeAngle E p).re = p.1 := by
  simp [timeAngle]

theorem timeAngle_im {N : Type*} {E : N → ℂ} (p : ℝ × N) : (timeAngle E p).im = (E p.2).arg := by
  simp [timeAngle]

/-- The derivative of the exponential map is periodic. -/
theorem mfderiv_circleExp_eq {t t' : ℝ} (h : Circle.exp t = Circle.exp t') (a : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t a : EuclideanSpace ℝ (Fin 1)) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t' a := by
  obtain ⟨c, rfl⟩ : ∃ c, t' = t + c := ⟨t' - t, (add_sub_cancel t t').symm⟩
  have h1 : Circle.exp ∘ (fun s => id s + c) = Circle.exp := funext fun s => by
    rw [Circle.exp_add, left_eq_mul] at h
    rw [Function.comp_apply, Circle.exp_add, h, mul_one, id]
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (t + c) :=
    contMDiff_circleExp.mdifferentiableAt one_ne_zero
  have h3 := (h2.hasMFDerivAt.comp t ((hasFDerivAt_id t).add_const c).hasMFDerivAt).mfderiv
  rw [h1] at h3
  exact DFunLike.congr_fun h3 a

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {v : N → ℍ[ℝ]}

/-- **The frame of the product of the circle and a framed three-manifold**, turned once
in the plane of the first field and `v`. -/
theorem exists_circleFrame [IsManifold (𝓡 3) ∞ N]
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v) (hv1 : ∀ y, v y * v y = -1) :
    ∃ e : Fin 4 → (p : Circle × N) → TangentSpace ((𝓡 1).prod (𝓡 3)) p,
      IsLocalFrameOn ((𝓡 1).prod (𝓡 3)) (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) ∞ e
        univ ∧ ∀ p : ℝ × N, IsPlaneAt (cylinderFrame f) e (v p.2) (complexMatrix (Circle.exp p.1))
          (fun p => (Circle.exp p.1, p.2)) p := by
  let Φ : ℝ × N → Circle × N := fun p => (Circle.exp p.1, p.2)
  let w : Fin 4 → (p : ℝ × N) → TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) p := fun j p =>
    ∑ i, planeMatrix (v p.2) (complexMatrix (conj (Circle.exp p.1 : ℂ))) j i • cylinderFrame f i p
  have hΦ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡 1).prod (𝓡 3)) ∞ Φ :=
    isLocalDiffeomorph_circleExp.prodMap (Diffeomorph.refl (𝓡 3) N ∞).isLocalDiffeomorph
  have hΦ' : ∀ (p : ℝ × N) (a : ℝ × EuclideanSpace ℝ (Fin 3)),
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡 1).prod (𝓡 3)) Φ p a :
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) =
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp p.1 a.1, a.2) := fun p a =>
    DFunLike.congr_fun (((contMDiff_circleExp.mdifferentiableAt one_ne_zero).hasMFDerivAt.comp p
      (hasMFDerivAt_fst p)).prodMk (hasMFDerivAt_snd p)).mfderiv a
  have hc : ContDiff ℝ ∞ fun t : ℝ => conj (Circle.exp t : ℂ) := by
    simp only [Circle.coe_exp]
    exact Complex.conjCLE.contDiff.comp (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  have hw : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)).tangent ∞ fun p =>
      (⟨p, w j p⟩ : TangentBundle (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × N)) := fun j =>
    ContMDiff.sum_section fun i _ => ContMDiff.smul_section (fun p => contMDiffAt_planeMatrix
      (hv.comp contMDiff_snd p) (contMDiffAt_complexMatrix (hc.contMDiff.comp contMDiff_fst p)) j i)
      (contMDiff_cylinderFrame hf i)
  choose e he hes using fun j => exists_descend_field isOpen_univ (fun p _ => hΦ p) (hw j)
    fun p _ p' _ h => by
      obtain ⟨t, y⟩ := p
      obtain ⟨t', y'⟩ := p'
      obtain ⟨h1, rfl⟩ : Circle.exp t = Circle.exp t' ∧ y = y' := Prod.ext_iff.1 h
      refine (hΦ' _ _).trans (Eq.trans ?_ (hΦ' _ _).symm)
      have h2 : (w j (t, y) : ℝ × EuclideanSpace ℝ (Fin 3)) = w j (t', y) := by
        simp only [w, h1]
        rfl
      rw [h2]
      exact Prod.ext (mfderiv_circleExp_eq h1 _) rfl
  have key : ∀ p : ℝ × N, IsPlaneAt (cylinderFrame f) e (v p.2) (complexMatrix (Circle.exp p.1)) Φ
      p := fun p => by
    refine ⟨(hΦ p).contMDiffAt, fun i => ?_⟩
    have h1 : complexMatrix (Circle.exp p.1) * complexMatrix (conj (Circle.exp p.1 : ℂ)) = 1 := by
      rw [← complexMatrix_mul, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one,
        complexMatrix_one]
    simp only [he _ p trivial, ← map_smul, ← map_sum]
    simp only [w]
    rw [sum_smul_sum_smul, ← planeMatrix_mul (hv1 _), h1, planeMatrix_one]
    simp [Matrix.one_apply]
  have hsurj : Function.Surjective Φ := fun x =>
    ⟨(Complex.arg x.1, x.2), Prod.ext (Circle.exp_arg x.1) rfl⟩
  have hgen : ∀ x, ⊤ ≤ Submodule.span ℝ (range fun i => e i x) := fun x => by
    obtain ⟨p, rfl⟩ := hsurj x
    let D := (hΦ p).mfderivToContinuousLinearEquiv (by simp)
    intro a _
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
      ((isLocalFrameOn_cylinderFrame hf).generating (mem_univ p)
        (Submodule.mem_top (x := D.symm a)))
    rw [← D.apply_symm_apply a, ← hc, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (((key p).mfderiv_eq i).symm ▸ Submodule.sum_mem _ fun j _ => ?_)
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨e, ⟨fun {x} _ => ?_, fun {x} _ => hgen x, fun j x _ => ?_⟩, key⟩
  · refine linearIndependent_of_top_le_span_of_card_eq_finrank (hgen x) ?_
    show _ = finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3))
    simp
  · obtain ⟨p, rfl⟩ := hsurj x
    exact (hes j p trivial).contMDiffWithinAt

/-- A map which only changes the length of the first vector. -/
theorem planeMatrix_diagonal (s : ℍ[ℝ]) (c : ℝ) :
    planeMatrix s !![c, 0; 0, 1] = Matrix.diagonal ![c, 1, 1, 1] := by
  ext i j
  simp only [planeMatrix, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two, Matrix.sub_apply]
  fin_cases i <;> fin_cases j <;> simp [planeBasis, Matrix.diagonal]

/-- Maps of the time. -/
theorem isPlaneAt_time {φ : ℝ → ℝ} {p : ℝ × N} (hφ : ContDiffAt ℝ ∞ φ p.1) (s : ℍ[ℝ]) :
    IsPlaneAt (cylinderFrame f) (cylinderFrame f) s !![deriv φ p.1, 0; 0, 1]
      (fun x => (φ x.1, x.2)) p := by
  refine ⟨(hφ.contMDiffAt.comp p contMDiffAt_fst).prodMk contMDiffAt_snd, fun i => ?_⟩
  have h1 : ∀ (x : ℝ) (y : EuclideanSpace ℝ (Fin 3)), (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3))
      (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun x : ℝ × N => (φ x.1, x.2)) p
        ((x, y) : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ × EuclideanSpace ℝ (Fin 3)) =
      (x * deriv φ p.1, y) := fun x y =>
    DFunLike.congr_fun (((hφ.differentiableAt (by simp)).hasDerivAt.hasFDerivAt.hasMFDerivAt.comp p
      (hasMFDerivAt_fst p)).prodMk (hasMFDerivAt_snd p)).mfderiv
        ((x, y) : ℝ × EuclideanSpace ℝ (Fin 3))
  rw [planeMatrix_diagonal]
  simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  refine Fin.cases ((h1 1 0).trans (Prod.ext (mul_comm _ _) (smul_zero (deriv φ p.1)).symm))
    (fun i => (h1 0 (f i p.2)).trans ?_) i
  rw [show (![deriv φ p.1, 1, 1, 1] : Fin 4 → ℝ) i.succ = 1 by fin_cases i <;> rfl, one_smul]
  exact Prod.ext (zero_mul _) rfl

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {a b E : N → ℂ} {J : S × ℝ → N} {r : ℝ}

/-- The coordinates of a collar are a local diffeomorphism. -/
theorem IsCollar.isLocalDiffeomorphAt_chart (hJ : IsCollar E J r) {w : ℂ} (hw : |w.im| < r)
    (s : S) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun p : ℂ × S => (p.1.re, J (p.2, p.1.im))) (w, s) := by
  let Θ : Diffeomorph (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) (ℂ × S)
      (ℝ × (S × ℝ)) ∞ :=
    { toFun := fun p => (p.1.re, (p.2, p.1.im))
      invFun := fun p => (⟨p.1, p.2.2⟩, p.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      contMDiff_toFun := (Complex.reCLM.contMDiff.comp contMDiff_fst).prodMk
        (contMDiff_snd.prodMk (Complex.imCLM.contMDiff.comp contMDiff_fst))
      contMDiff_invFun := (Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp
        (contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd))).prodMk
          (contMDiff_fst.comp contMDiff_snd) }
  exact (Θ.isLocalDiffeomorph (w, s)).comp _ _ (((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ
    ∞).isLocalDiffeomorph w.re).prodMap (hJ.isLocalDiffeomorphAt s w.im (abs_lt.1 hw)))

variable [IsManifold (𝓡 2) ∞ S] {n : Fin 3 → S → ℝ} {u : Fin 3 → (s : S) → TangentSpace (𝓡 2) s}

/-- The coordinates of a collar carry the frame of the product with the plane to that of the
cylinder. -/
theorem IsProductCollar.mfderiv_chart (hJ : IsCollar E J r) (h : IsProductCollar J r n u f v a b)
    {w : ℂ} (hw : |w.im| < r) (s : S) (i : Fin 4) :
    mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p : ℂ × S => (p.1.re, J (p.2, p.1.im)))
      (w, s) (stableFrame planeFrame n u i (w, s)) = cylinderFrame f i (w.re, J (s, w.im)) := by
  have h1 : HasMFDerivAt (𝓘(ℝ, ℂ).prod (𝓡 2)) 𝓘(ℝ, ℝ) (fun p : ℂ × S => p.1.re) (w, s)
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ (EuclideanSpace ℝ (Fin 2)))) :=
    Complex.reCLM.hasMFDerivAt.comp (w, s) (hasMFDerivAt_fst (w, s))
  have h2 : HasMFDerivAt (𝓘(ℝ, ℂ).prod (𝓡 2)) 𝓘(ℝ, ℝ) (fun p : ℂ × S => p.1.im) (w, s)
      (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ (EuclideanSpace ℝ (Fin 2)))) :=
    Complex.imCLM.hasMFDerivAt.comp (w, s) (hasMFDerivAt_fst (w, s))
  have h3 := (hJ.contMDiff.mdifferentiableAt (x := (s, w.im)) (by simp)).hasMFDerivAt.comp (w, s)
    ((hasMFDerivAt_snd (w, s)).prodMk h2)
  have h4 : ∀ (x : ℂ) (y : EuclideanSpace ℝ (Fin 2)), (mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2))
      (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p : ℂ × S => (p.1.re, J (p.2, p.1.im))) (w, s)
        ((x, y) : ℂ × EuclideanSpace ℝ (Fin 2)) : ℝ × EuclideanSpace ℝ (Fin 3)) =
      (x.re, mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J (s, w.im)
        ((y, x.im) : EuclideanSpace ℝ (Fin 2) × ℝ)) := fun x y =>
    DFunLike.congr_fun (h1.prodMk h3).mfderiv ((x, y) : ℂ × EuclideanSpace ℝ (Fin 2))
  refine Fin.cases ((h4 1 0).trans (Prod.ext Complex.one_re ?_)) (fun i =>
    (h4 (n i s • Complex.I) (u i s)).trans (Prod.ext (by simp : (n i s • Complex.I).re = 0) ?_)) i
  · rw [Complex.one_im]
    exact map_zero (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) J (s, w.im))
  · rw [Complex.smul_im, Complex.I_im, smul_eq_mul, mul_one]
    exact h.mfderiv_eq i s w.im (abs_lt.1 hw)

/-- The coordinates of a collar. -/
theorem IsProductCollar.isPlaneAt_chart (hJ : IsCollar E J r) (h : IsProductCollar J r n u f v a b)
    {w : ℂ} (hw : |w.im| < r) (s : S) :
    IsPlaneAt (stableFrame planeFrame n u) (cylinderFrame f) (normalField n s) 1
      (fun p : ℂ × S => (p.1.re, J (p.2, p.1.im))) (w, s) := by
  refine .of_frame ?_ (h.mfderiv_chart hJ hw s)
  exact ((Complex.reCLM.contMDiff.comp contMDiff_fst).prodMk (hJ.contMDiff.comp
    (contMDiff_snd.prodMk (Complex.imCLM.contMDiff.comp contMDiff_fst)))).contMDiffAt

/-- A map of the plane of the time and the angle, in the collar `J` with the projection `q`. -/
def collarMap (E : N → ℂ) (J : S × ℝ → N) (q : N → S) (r : ℝ) (γ : ℂ → ℂ) (p : ℝ × N) : ℝ × N :=
  ((γ (timeAngle E p)).re,
    if |Complex.arg (E p.2)| < r then J (q p.2, (γ (timeAngle E p)).im) else p.2)

variable (hE : IsCircleMap E) (hJ : IsCollar E J r) (hr : r ≤ Real.pi)
  (h : IsProductCollar J r n u f v a b) {q : N → S}
  (hq : (∀ s, ∀ t ∈ Ioo (-r) r, q (J (s, t)) = s) ∧ ∀ x, |Complex.arg (E x)| < r →
      J (q x, Complex.arg (E x)) = x ∧ ContMDiffAt (𝓡 3) (𝓡 2) ∞ q x)
  {γ : ℂ → ℂ} {τ : ℝ → ℝ} {r' : ℝ} (hr' : r' < r)
  (hτ : ∀ w, r' < |w.im| → γ w = τ w.re + w.im * Complex.I) {p p' : ℝ × N}
  (hp : |Complex.arg (E p.2)| < r → |(γ (timeAngle E p)).im| < r)
  (hp' : |Complex.arg (E p'.2)| < r → |(γ (timeAngle E p')).im| < r)

omit [IsManifold (𝓡 2) ∞ S] in
include hq hτ in
/-- Next to the boundary of the collar only the time is changed. -/
theorem collarMap_of_lt (h : r' < |(E p.2).arg|) : collarMap E J q r γ p = (τ p.1, p.2) := by
  have h1 : γ (timeAngle E p) = τ p.1 + (E p.2).arg * Complex.I := by
    rw [hτ _ (by rwa [timeAngle_im]), timeAngle_re, timeAngle_im]
  rw [collarMap, h1]
  refine Prod.ext (by simp) ?_
  show ite _ _ _ = _
  split_ifs with h2
  · simpa using (hq.2 p.2 h2).1
  · rfl

include hJ hq hr' hτ hp

omit [IsManifold (𝓡 2) ∞ S] in
include hp' in
/-- Points with one angle and one image are equal. -/
theorem IsCollar.eq_of_collarMap_eq (h' : collarMap E J q r γ p = collarMap E J q r γ p')
    (hpp : Complex.arg (E p.2) = Complex.arg (E p'.2)) : p.2 = p'.2 := by
  rcases lt_or_ge |(E p.2).arg| r with h1 | h1
  · have h2 : |(E p'.2).arg| < r := hpp ▸ h1
    have h3 : J (q p.2, (γ (timeAngle E p)).im) = J (q p'.2, (γ (timeAngle E p')).im) :=
      (if_pos h1).symm.trans ((congrArg Prod.snd h').trans (if_pos h2))
    have h4 := congrArg Prod.fst (hJ.injOn ⟨mem_univ _, abs_lt.1 (hp h1)⟩
      ⟨mem_univ _, abs_lt.1 (hp' h2)⟩ h3)
    rw [← (hq.2 p.2 h1).1, ← (hq.2 p'.2 h2).1, hpp]
    exact congrArg (fun s => J (s, _)) h4
  · rw [collarMap_of_lt hq hτ (hr'.trans_le h1),
      collarMap_of_lt hq hτ (hr'.trans_le (hpp ▸ h1))] at h'
    exact (Prod.ext_iff.1 h').2

include hE h

/-- The map in the coordinates of the collar. -/
theorem IsProductCollar.apply_collarMap :
    E (collarMap E J q r γ p).2 = Complex.exp ((γ (timeAngle E p)).im * Complex.I) ∧
      v (collarMap E J q r γ p).2 = v p.2 ∧ a (collarMap E J q r γ p).2 = a p.2 ∧
      b (collarMap E J q r γ p).2 = b p.2 := by
  rcases lt_or_ge |(E p.2).arg| r with h1 | h1
  · have h2 : (collarMap E J q r γ p).2 = J (q p.2, (γ (timeAngle E p)).im) := if_pos h1
    have h3 := abs_lt.1 (hp h1)
    have h4 := (hq.2 p.2 h1).1
    rw [h2]
    refine ⟨hJ.apply_eq _ _ h3, ?_, ?_, ?_⟩
    · rw [h.field_eq _ _ h3, ← h.field_eq _ _ (abs_lt.1 h1), h4]
    · rw [h.left_eq _ _ h3, ← h.left_eq _ _ (abs_lt.1 h1), h4]
    · rw [h.right_eq _ _ h3, ← h.right_eq _ _ (abs_lt.1 h1), h4]
  · have h2 := hr'.trans_le h1
    rw [collarMap_of_lt hq hτ h2, hτ _ ((timeAngle_im (E := E) p).symm ▸ h2)]
    refine ⟨?_, rfl, rfl, rfl⟩
    have h3 := Complex.norm_mul_exp_arg_mul_I (E p.2)
    rw [hE.norm_eq_one, Complex.ofReal_one, one_mul] at h3
    simp [timeAngle_im, h3]

include hr

/-- **Maps of the plane** are planar maps of the cylinder. -/
theorem IsProductCollar.isPlaneAt_collarMap (hγ : ContDiffAt ℝ ∞ γ (timeAngle E p)) :
    IsPlaneAt (cylinderFrame f) (cylinderFrame f) (v p.2) (planeDeriv γ (timeAngle E p))
      (collarMap E J q r γ) p := by
  rcases lt_or_ge |(E p.2).arg| r with h1 | h1
  · have h0 := hp h1
    obtain ⟨w, s, hw, rfl⟩ : ∃ (w : ℂ) (s : S), |w.im| < r ∧ (w.re, J (s, w.im)) = p :=
      ⟨timeAngle E p, q p.2, by rwa [timeAngle_im], Prod.ext (timeAngle_re p) (by
        rw [timeAngle_im]
        exact (hq.2 p.2 h1).1)⟩
    have h2 : ∀ (w : ℂ) (s : S), |w.im| < r → timeAngle E (w.re, J (s, w.im)) = w := fun w s hw =>
      Complex.ext (timeAngle_re _) ((timeAngle_im _).trans (hJ.arg_apply hr s (abs_lt.1 hw)))
    rw [h2 w s hw] at hγ h0 ⊢
    have hs := h.isStableFrame.normal_mul_self s
    have h3 := IsPlaneAt.comp (g := fun p : ℂ × S => (γ p.1, p.2)) (x := (w, s)) hs
      (h.isPlaneAt_chart hJ h0 s) (h.isStableFrame.isPlaneAt hγ s)
    rw [mul_one] at h3
    have h4 := IsPlaneAt.of_comp (k := collarMap E J q r γ) hs (hJ.isLocalDiffeomorphAt_chart hw s)
      (h.isPlaneAt_chart hJ hw s) (one_mul 1) (h3.congr ?_)
    · rw [one_mul] at h4
      exact (h.field_eq s w.im (abs_lt.1 hw)).symm ▸ h4
    · filter_upwards [(isOpen_lt (Complex.continuous_im.comp continuous_fst).abs
        continuous_const).mem_nhds (show |(w, s).1.im| < r from hw)] with z hz
      have h5 : |z.1.im| < r := hz
      simp only [Function.comp_apply, collarMap, h2 z.1 z.2 hz, hJ.arg_apply hr z.2 (abs_lt.1 h5),
        if_pos h5, hq.1 z.2 z.1.im (abs_lt.1 h5)]
  · set w := timeAngle E p
    have hw : r' < |w.im| := (hr'.trans_le h1).trans_eq (congrArg abs (timeAngle_im p).symm)
    have hD := (hγ.differentiableAt (by simp)).hasFDerivAt
    have h2 : ∀ z : ℂ, (fderiv ℝ γ w z).im = z.im := fun z => by
      have h3 : Complex.im ∘ γ =ᶠ[𝓝 w] Complex.im := by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_im.abs).mem_nhds hw]
          with z hz
        simp [hτ z hz]
      exact DFunLike.congr_fun ((Complex.imCLM.hasFDerivAt.comp w hD).unique
        (Complex.imCLM.hasFDerivAt.congr_of_eventuallyEq h3)) z
    have h3 : ∀ {c : ℝ → ℂ} {z : ℂ} {t : ℝ}, HasDerivAt c z t → w = c t →
        HasDerivAt (fun t => (γ (c t)).re) (fderiv ℝ γ w z).re t := fun hc h =>
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (hD.comp_hasDerivAt_of_eq _ hc h)
    have h4 : (fderiv ℝ γ w Complex.I).re = 0 := by
      have h5 : HasDerivAt (fun t : ℝ => w + t * Complex.I) Complex.I 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).const_add w
      have h6 : (fun t : ℝ => (γ (w + t * Complex.I)).re) =ᶠ[𝓝 0] fun _ => τ w.re := by
        have h7 : Continuous fun t : ℝ => |(w + t * Complex.I).im| := by fun_prop
        filter_upwards [(isOpen_lt continuous_const h7).mem_nhds
          (show r' < |(w + ((0 : ℝ) : ℂ) * Complex.I).im| by simpa using hw)] with t ht
        simp [hτ _ ht]
      exact (h3 h5 (by simp)).unique ((hasDerivAt_const 0 (τ w.re)).congr_of_eventuallyEq h6)
    have h5 : HasDerivAt (fun t : ℝ => (t : ℂ) + w.im * Complex.I) 1 p.1 := by
      simpa using (hasDerivAt_id p.1).ofReal_comp.add_const (w.im * Complex.I)
    have h6 : w = p.1 + w.im * Complex.I := by
      conv_lhs => rw [← Complex.re_add_im w, timeAngle_re]
    have h7 : planeDeriv γ w =
        !![deriv (fun t : ℝ => (γ (t + w.im * Complex.I)).re) p.1, 0; 0, 1] := by
      rw [(h3 h5 h6).deriv]
      simp [planeDeriv, h2, h4]
    rw [h7]
    refine (isPlaneAt_time ?_ _).congr ?_
    · exact Complex.reCLM.contDiff.contDiffAt.comp p.1
        (ContDiffAt.comp p.1 (h6 ▸ hγ) (Complex.ofRealCLM.contDiff.add contDiff_const).contDiffAt)
    · filter_upwards [(isOpen_lt continuous_const (hE.continuous_abs_arg.comp
        continuous_snd)).mem_nhds (hr'.trans_le h1)] with x hx
      rw [collarMap_of_lt hq hτ hx, hτ (x.1 + w.im * Complex.I) (by simpa using hw)]
      simp

end FurtherProofs.PropertyP
