/-
Twisting the tubes of a concordance, and their existence for a concordance of links.
-/
import Canon.Lemmas.Knot.ConcordanceComplement.EndTube
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Knot.SolidTorusTwist
import Canon.Lemmas.Knot.TubePreservesOrientation

/-!
# Twisted tubes of a concordance

The discs of the tubes of a concordance may be turned any number of times along the components;
so every framing occurs at the lower end.

## Main definitions and results

* `Knot.CylinderTubes.twist`: the twisted tubes; `Knot.CylinderTubes.endTube_twist`: their ends.
* `Knot.Link.Concordant.exists_cylinderTubes`: a concordance has tubes.
-/

open scoped Manifold ContDiff
open Set Metric Filter

namespace Knot

/-- The determinant is unchanged by a rotation of the last two vectors and by adding their
combinations to the second. -/
theorem det₄_rotate (a b c d : ℝ) (h : c ^ 2 + d ^ 2 = 1) (v₀ v₁ v₂ v₃ : EuclideanSpace ℝ (Fin 4)) :
    det₄ v₀ (v₁ + (a • v₂ + b • v₃)) (c • v₂ + d • v₃) (-d • v₂ + c • v₃) =
      det₄ v₀ v₁ v₂ v₃ := by
  have h' : d ^ 2 = 1 - c ^ 2 := by linarith
  simp only [det₄, Tube.det_rows, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring_nf
  rw [h']
  ring

/-- The frame determinant of a map read at a rotating disc coordinate. -/
theorem frameDet_comp_rotate {f : ℝ × ℂ → EuclideanSpace ℝ (Fin 4)} (k : ℝ) (x : ℝ × ℂ)
    (hf : DifferentiableAt ℝ f (x.1, (Circle.exp (k * x.1) : ℂ) * x.2)) :
    Tube.frameDet (fun x => f (x.1, (Circle.exp (k * x.1) : ℂ) * x.2)) x =
      Tube.frameDet f (x.1, (Circle.exp (k * x.1) : ℂ) * x.2) := by
  obtain ⟨t, w⟩ := x
  set e : ℂ := (Circle.exp (k * t) : ℂ) with he
  set D := fderiv ℝ f (t, e * w)
  have hE : HasDerivAt (fun s : ℝ => (Circle.exp (k * s) : ℂ)) (e * (k * Complex.I)) t := by
    have h1 : HasDerivAt (fun s : ℝ => ((k * s : ℝ) : ℂ)) (k : ℂ) t := by
      simpa using ((hasDerivAt_id t).const_mul k).ofReal_comp
    have h2 := (h1.mul_const Complex.I).cexp
    simp only [he, Circle.coe_exp]
    exact h2
  have hfst : HasFDerivAt (fun x : ℝ × ℂ => x.1) (ContinuousLinearMap.fst ℝ ℝ ℂ) (t, w) :=
    (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt
  have hE' : DifferentiableAt ℝ (fun x : ℝ × ℂ => (Circle.exp (k * x.1) : ℂ)) (t, w) :=
    DifferentiableAt.comp (g := fun s : ℝ => (Circle.exp (k * s) : ℂ))
      (f := fun x : ℝ × ℂ => x.1) (t, w) hE.differentiableAt hfst.differentiableAt
  have hM : DifferentiableAt ℝ (fun x : ℝ × ℂ => (x.1, (Circle.exp (k * x.1) : ℂ) * x.2)) (t, w) :=
    differentiableAt_fst.prodMk (hE'.mul differentiableAt_snd)
  have hcomp := (show DifferentiableAt ℝ f
    ((fun x : ℝ × ℂ => (x.1, (Circle.exp (k * x.1) : ℂ) * x.2)) (t, w)) from hf).hasFDerivAt.comp
      (t, w) hM.hasFDerivAt
  set D' := fderiv ℝ (fun x => f (x.1, (Circle.exp (k * x.1) : ℂ) * x.2)) (t, w)
  have hD' : HasFDerivAt (fun x => f (x.1, (Circle.exp (k * x.1) : ℂ) * x.2)) D' (t, w) :=
    hcomp.differentiableAt.hasFDerivAt
  have e1 : D' (1, 0) = D (1, e * (k * Complex.I) * w) := by
    have hl : HasDerivAt (fun s : ℝ => (s, w)) ((1, 0) : ℝ × ℂ) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t w)
    have hr : HasDerivAt (fun s : ℝ => (s, (Circle.exp (k * s) : ℂ) * w))
        ((1, e * (k * Complex.I) * w) : ℝ × ℂ) t :=
      (hasDerivAt_id t).prodMk (hE.mul_const w)
    have h1 := hD'.comp_hasDerivAt t hl
    have h2 := hf.hasFDerivAt.comp_hasDerivAt t hr
    exact h1.unique h2
  have e2 : ∀ v : ℂ, D' (0, v) = D (0, e * v) := by
    intro v
    have hl : HasDerivAt (fun s : ℝ => (t, w + s • v)) ((0, v) : ℝ × ℂ) 0 := by
      refine (hasDerivAt_const (0 : ℝ) t).prodMk ?_
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
    have hr : HasDerivAt (fun s : ℝ => (t, e * (w + s • v))) ((0, e * v) : ℝ × ℂ) 0 := by
      refine (hasDerivAt_const (0 : ℝ) t).prodMk ?_
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w).const_mul e
    have h1 := (show HasFDerivAt _ D' ((fun s : ℝ => (t, w + s • v)) 0) by
      simp only [zero_smul, add_zero]
      exact hD').comp_hasDerivAt 0 hl
    have h2 := (show HasFDerivAt f D ((fun s : ℝ => (t, e * (w + s • v))) 0) by
      simpa using hf.hasFDerivAt).comp_hasDerivAt 0 hr
    exact h1.unique h2
  have hlin : ∀ z : ℂ, D (0, z) = z.re • D (0, 1) + z.im • D (0, Complex.I) := fun z => by
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg D (Prod.ext (by simp) (Complex.ext (by simp) (by simp)))
  have hone : D (1, e * (k * Complex.I) * w) = D (1, 0) + D (0, e * (k * Complex.I) * w) := by
    rw [← map_add]
    simp
  have hnorm : e.re ^ 2 + e.im ^ 2 = 1 := by
    rw [sq, sq, ← Complex.normSq_apply, he, Circle.normSq_coe]
  have := det₄_rotate (e * (k * Complex.I) * w).re (e * (k * Complex.I) * w).im e.re e.im hnorm
    (f (t, e * w)) (D (1, 0)) (D (0, 1)) (D (0, Complex.I))
  simp only [det₄] at this
  change (Matrix.of fun (a b : Fin 4) => (![f (t, e * w), D' (1, 0), D' (0, 1), D' (0, Complex.I)]
    a) b).det = _
  rw [e1, e2, e2, hone, hlin, hlin (e * 1), hlin (e * Complex.I)]
  simpa [Tube.frameDet, D] using this

/-- Turning the discs over the circle is continuous. -/
theorem continuous_twistMap (k : ℤ) :
    Continuous fun x : Circle × ℝ × ℂ => (x.1, x.2.1, ((x.1 ^ k : Circle) : ℂ) * x.2.2) := by
  have h : Continuous fun x : Circle × ℝ × ℂ => x.1 ^ k := (continuous_zpow k).comp continuous_fst
  exact continuous_fst.prodMk (continuous_snd.fst.prodMk
    ((continuous_subtype_val.comp h).mul continuous_snd.snd))

namespace CylinderTubes

variable {m : ℕ} {p q : Fin m → ℝ → EuclideanSpace ℝ (Fin 4)} {C : ConcordanceCylinders p q}

/-- The tubes with their discs turned `k i` times along the `i`-th component. -/
noncomputable def twist (T : CylinderTubes C) (k : Fin m → ℤ) : CylinderTubes C where
  toFun i x := T.toFun i (x.1, x.2.1, ((x.1 ^ k i : Circle) : ℂ) * x.2.2)
  continuous i := (T.continuous i).comp (continuous_twistMap (k i))
  isOpen_image i U hU hU1 := by
    let Φ : Circle × ℝ × ℂ → Circle × ℝ × ℂ :=
      fun x => (x.1, x.2.1, ((x.1 ^ k i : Circle) : ℂ) * x.2.2)
    let Ψ : Circle × ℝ × ℂ → Circle × ℝ × ℂ :=
      fun x => (x.1, x.2.1, ((x.1 ^ (-k i) : Circle) : ℂ) * x.2.2)
    have h1 : ∀ x, Ψ (Φ x) = x ∧ Φ (Ψ x) = x := fun x => by
      constructor <;>
        simp only [Φ, Ψ, ← mul_assoc, ← Circle.coe_mul, ← zpow_add, neg_add_cancel,
          add_neg_cancel, zpow_zero, Circle.coe_one, one_mul]
    have himage : Φ '' U = Ψ ⁻¹' U :=
      image_eq_preimage_of_inverse (fun x => (h1 x).1) (fun x => (h1 x).2) ▸ rfl
    have hopen : IsOpen (Φ '' U) := himage ▸ hU.preimage (continuous_twistMap (-k i))
    have h2 : (fun x => T.toFun i (Φ x)) '' U = T.toFun i '' (Φ '' U) := by
      rw [← image_comp]
      rfl
    rw [show (fun x => T.toFun i (x.1, x.2.1, ((x.1 ^ k i : Circle) : ℂ) * x.2.2)) '' U =
      T.toFun i '' (Φ '' U) from h2]
    refine T.isOpen_image i _ hopen ?_
    rintro _ ⟨x, hx, rfl⟩
    simpa [Φ, Circle.norm_coe] using hU1 x hx
  injective i j x y hx hy h := by
    obtain ⟨h1, h2⟩ := T.injective i j _ _ (by simpa [Circle.norm_coe] using hx)
      (by simpa [Circle.norm_coe] using hy) h
    subst h1
    simp only [Prod.ext_iff] at h2
    obtain ⟨e1, e2, e3⟩ := h2
    refine ⟨rfl, Prod.ext e1 (Prod.ext e2 ?_)⟩
    rw [e1] at e3
    exact mul_left_cancel₀ (Circle.coe_ne_zero _) e3
  ne_zero i x hx := T.ne_zero i _ (by simpa [Circle.norm_coe] using hx)
  core i t u := by simp [T.core]
  apply_of_nonpos i z u w hw hu := T.apply_of_nonpos i z u _ (by simpa [Circle.norm_coe] using hw) hu
  apply_of_one_le i z u w hw hu := T.apply_of_one_le i z u _ (by simpa [Circle.norm_coe] using hw) hu
  contDiff_end i u hu := by
    simp only [← Circle.exp_intCast_mul, Circle.coe_exp]
    have h : ContDiff ℝ ∞ fun x : ℝ × ℂ => (((k i : ℝ) * x.1 : ℝ) : ℂ) * Complex.I :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_fst.const_smul (k i : ℝ))).mul contDiff_const
    have h' : ContDiff ℝ ∞ fun x : ℝ × ℂ =>
        (x.1, Complex.exp ((((k i : ℝ) * x.1 : ℝ) : ℂ) * Complex.I) * x.2) :=
      contDiff_fst.prodMk (h.cexp.mul contDiff_snd)
    exact (T.contDiff_end i u hu).comp h'
  frameDet_pos i u hu x hx := by
    simp only [← Circle.exp_intCast_mul]
    rw [frameDet_comp_rotate (f := fun y : ℝ × ℂ => T.toFun i (Circle.exp y.1, u, y.2)) (k i : ℝ) x
      ((T.contDiff_end i u hu).differentiable (by simp) _)]
    exact T.frameDet_pos i u hu _ (by simpa [Circle.norm_coe] using hx)

/-- The ends of the twisted tubes are the twisted ends. -/
theorem endTube_twist (T : CylinderTubes C) (k : Fin m → ℤ) (i : Fin m) (u : ℝ)
    (x : Circle × closedBall (0 : ℂ) 1) :
    (T.twist k).endTube i u x = T.endTube i u (solidTorusTwist (k i) x) := by
  simp only [endTube, twist, solidTorusTwist, mul_smul_comm]

end CylinderTubes

/-- **A concordance has tubes.** -/
theorem Link.Concordant.exists_cylinderTubes {m : ℕ}
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (h : L.Concordant L') :
    ∃ C : ConcordanceCylinders (fun i t => (L i t : EuclideanSpace ℝ (Fin 4)))
      (fun i t => (L' i t : EuclideanSpace ℝ (Fin 4))), Nonempty (CylinderTubes C) := by
  obtain ⟨C⟩ := h.nonempty_concordanceCylinders
  obtain ⟨T, -, ho, -⟩ := Tube.exists_isZeroFramed_preservesOrientation_sphere L isOpen_univ
    (subset_univ _)
  let f : Fin m → ℝ × ℂ → EuclideanSpace ℝ (Fin 4) := fun i y => (T i y : EuclideanSpace ℝ (Fin 4))
  have hf : ∀ i, ContDiff ℝ ∞ (f i) := T.contDiff_coe
  have hd : ∀ i (v : ℝ × ℂ), ContDiff ℝ ∞ fun t => fderiv ℝ (f i) (t, 0) v := fun i v =>
    (((hf i).fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const).comp
      (contDiff_id.prodMk contDiff_const)
  have hper : ∀ i t (v : ℝ × ℂ),
      fderiv ℝ (f i) (t + 2 * Real.pi, 0) v = fderiv ℝ (f i) (t, 0) v := by
    intro i t v
    have h1 := ThinTube.fderiv_add_int_mul (Φ := f i)
      (fun t w => congrArg Subtype.val (T.periodic i t w)) t 1 (0 : ℂ)
    simpa using DFunLike.congr_fun h1 v
  refine ⟨C, C.nonempty_cylinderTubes (a₀ := fun i t => fderiv ℝ (f i) (t, 0) (0, 1))
    (b₀ := fun i t => fderiv ℝ (f i) (t, 0) (0, Complex.I)) (fun i => hd i _) (fun i => hd i _)
    (fun i t => hper i t _) (fun i t => hper i t _) fun i t => ?_⟩
  have hp : deriv (fun t => (L i t : EuclideanSpace ℝ (Fin 4))) t = fderiv ℝ (f i) (t, 0) (1, 0) := by
    have h1 : HasDerivAt (fun s : ℝ => f i (s, 0)) (fderiv ℝ (f i) (t, 0) (1, 0)) t :=
      ((hf i).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))
    simp only [f, T.core] at h1
    exact h1.deriv
  rw [hp, det₄]
  have := (Tube.preservesOrientation_sphere_iff T).1 ho i (t, 0)
  rw [T.core] at this
  exact this

end Knot
