/-
A generic linear shear makes an immersed surface meet a real hyperplane in a curve on which a
second coordinate is a Morse function.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Generic shears of immersed surfaces

Let `(u, v, a, b)` be an immersion of an open set of the plane in `ℝ⁴`.  For almost every
`q = ((μ₁, μ₂), c, (λ₁, λ₂))` the function `V = v + μ₁ a + μ₂ b + c` has zero as a regular value,
and the function `U = u + λ₁ a + λ₂ b` has only nondegenerate critical points on the curve
`V = 0`.  The exceptional parameters are the image of a critical set of a map between spaces of
the same dimension, so that Sard's theorem in equal dimensions suffices.

## Main results

* `GenericShear.volume_degenerate_eq_zero`: almost every shear has no degenerate point.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace GenericShear

/-- The coefficients `((μ₁, μ₂), c, (λ₁, λ₂))` of a shear. -/
abbrev Coeff : Type := (ℝ × ℝ) × ℝ × (ℝ × ℝ)

/-- Lebesgue measure on the coefficients is an additive Haar measure. -/
theorem isAddHaarMeasure_volume : (volume : Measure Coeff).IsAddHaarMeasure := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have : (volume : Measure (ℝ × (ℝ × ℝ))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  exact Measure.prod.instIsAddHaarMeasure _ _

/-- The vector of the plane in the kernel of a functional, turning it by a right angle. -/
def kernelVector (l : ℝ × ℝ →L[ℝ] ℝ) : ℝ × ℝ :=
  (-(l (0, 1)), l (1, 0))

/-- A functional vanishes on its kernel vector. -/
theorem apply_kernelVector (l : ℝ × ℝ →L[ℝ] ℝ) : l (kernelVector l) = 0 := by
  have h : kernelVector l = (-(l (0, 1))) • ((1, 0) : ℝ × ℝ) + l (1, 0) • ((0, 1) : ℝ × ℝ) := by
    simp [kernelVector]
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- The kernel vector of a functional vanishes only if the functional does. -/
theorem kernelVector_eq_zero {l : ℝ × ℝ →L[ℝ] ℝ} (h : kernelVector l = 0) : l = 0 := by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  refine ContinuousLinearMap.ext fun x => ?_
  have hx : x = x.1 • ((1, 0) : ℝ × ℝ) + x.2 • ((0, 1) : ℝ × ℝ) := by simp
  rw [hx, map_add, map_smul, map_smul]
  simp only [kernelVector, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h1 h2
  simp [h1, h2]

/-- The differential of `v + μ₁ a + μ₂ b + c`. -/
def dHeight (v a b : ℝ × ℝ → ℝ) (μ : ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  fderiv ℝ v p + μ.1 • fderiv ℝ a p + μ.2 • fderiv ℝ b p

/-- The derivative of `u + λ₁ a + λ₂ b` along the level lines of `v + μ₁ a + μ₂ b`. -/
def levelDeriv (u v a b : ℝ × ℝ → ℝ) (μ l : ℝ × ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ u p (kernelVector (dHeight v a b μ p)) +
    l.1 * fderiv ℝ a p (kernelVector (dHeight v a b μ p)) +
    l.2 * fderiv ℝ b p (kernelVector (dHeight v a b μ p))

/-- The point `p` is degenerate for the shear `q`: it lies on the level `V = 0` and either `V` is
critical there or `U` has a degenerate critical point on the level. -/
def Degenerate (u v a b : ℝ × ℝ → ℝ) (q : Coeff) (p : ℝ × ℝ) : Prop :=
  v p + q.1.1 * a p + q.1.2 * b p + q.2.1 = 0 ∧
    (dHeight v a b q.1 p = 0 ∨ levelDeriv u v a b q.1 q.2.2 p = 0 ∧
      fderiv ℝ (levelDeriv u v a b q.1 q.2.2) p (kernelVector (dHeight v a b q.1 p)) = 0)

variable {O : Set (ℝ × ℝ)} {u v a b : ℝ × ℝ → ℝ}

/-- A linear map of the coefficient space whose range misses a vector has determinant zero. -/
theorem det_eq_zero_of_annihilated {L : Coeff →L[ℝ] Coeff} {φ : Coeff →ₗ[ℝ] ℝ} {w : Coeff}
    (hw : φ w ≠ 0) (h : ∀ x, φ (L x) = 0) : L.det = 0 := by
  by_contra hd
  obtain ⟨x, hx⟩ := (LinearMap.equivOfDetNeZero (L : Coeff →ₗ[ℝ] Coeff) hd).surjective w
  have hx' : L x = w := hx
  exact hw (hx' ▸ h x)

/-- A linear map of the coefficient space with a vector in the kernel has determinant zero. -/
theorem det_eq_zero_of_kernel {L : Coeff →L[ℝ] Coeff} {w : Coeff} (hw : w ≠ 0) (h : L w = 0) :
    L.det = 0 := by
  by_contra hd
  exact hw ((LinearMap.equivOfDetNeZero (L : Coeff →ₗ[ℝ] Coeff) hd).injective
    ((show (LinearMap.equivOfDetNeZero (L : Coeff →ₗ[ℝ] Coeff) hd) w = 0 from h).trans
      (map_zero _).symm))

/-- The image of a set on which a map has singular differential is null. -/
theorem volume_image_eq_zero {G : Coeff → Coeff} {s : Set Coeff}
    (hd : ∀ x ∈ s, DifferentiableAt ℝ G x) (h0 : ∀ x ∈ s, (fderiv ℝ G x).det = 0) :
    volume (G '' s) = 0 :=
  have := isAddHaarMeasure_volume
  addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (volume : Measure Coeff)
    (fun x hx => (hd x hx).hasFDerivAt.hasFDerivWithinAt) h0

/-- The derivative of a function with twice differentiable entries. -/
theorem differentiableAt_fderiv_apply (hO : IsOpen O) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f O)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → ℝ × ℝ} {k : E → ℝ × ℝ} {x : E}
    (hg : DifferentiableAt ℝ g x) (hgx : g x ∈ O) (hk : DifferentiableAt ℝ k x) :
    DifferentiableAt ℝ (fun y => fderiv ℝ f (g y) (k y)) x :=
  ((((hf.contDiffAt (hO.mem_nhds hgx)).fderiv_right (m := 1) le_rfl).differentiableAt
    one_ne_zero).comp x hg).clm_apply hk

variable (hO : IsOpen O) (hu : ContDiffOn ℝ 2 u O) (hv : ContDiffOn ℝ 2 v O)
  (ha : ContDiffOn ℝ 2 a O) (hb : ContDiffOn ℝ 2 b O)

include hO hv ha hb in
/-- The shears with a critical point of the height at a place where the first shearing function
varies in a given direction form a null set. -/
theorem volume_critical_eq_zero (e : ℝ × ℝ) :
    volume {q : Coeff | ∃ p ∈ O, fderiv ℝ a p e ≠ 0 ∧
      v p + q.1.1 * a p + q.1.2 * b p + q.2.1 = 0 ∧ dHeight v a b q.1 p = 0} = 0 := by
  let m : Coeff → ℝ := fun x =>
    -(fderiv ℝ v x.1 e + x.2.1 * fderiv ℝ b x.1 e) * (fderiv ℝ a x.1 e)⁻¹
  let c : Coeff → ℝ := fun x => -(v x.1 + m x * a x.1 + x.2.1 * b x.1)
  let G : Coeff → Coeff := fun x => ((m x, x.2.1), c x, x.2.2)
  let s : Set Coeff :=
    {x | x.1 ∈ O ∧ fderiv ℝ a x.1 e ≠ 0 ∧ dHeight v a b (m x, x.2.1) x.1 = 0}
  refine measure_mono_null (t := G '' s) ?_ (volume_image_eq_zero (fun x hx => ?_) fun x hx => ?_)
  · rintro ⟨⟨μ₁, μ₂⟩, c₀, l⟩ ⟨p, hp, hne, hV, hd⟩
    have hm : m (p, μ₂, l) = μ₁ := by
      have h := DFunLike.congr_fun hd e
      simp only [dHeight, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        zero_apply] at h
      simp only [m]
      field_simp
      linarith
    refine ⟨(p, μ₂, l), ⟨hp, hne, by rw [hm]; exact hd⟩, ?_⟩
    simp only [G, c, hm]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    show -(v p + μ₁ * a p + μ₂ * b p) = c₀
    simp only at hV
    exact neg_eq_iff_eq_neg.2 (add_eq_zero_iff_eq_neg.1 hV)
  all_goals
    obtain ⟨hxO, hxne, hxd⟩ := hx
    have h1 : DifferentiableAt ℝ (fun y : Coeff => y.1) x := differentiableAt_fst
    have hb' : DifferentiableAt ℝ (fun y : Coeff => y.2.1) x := differentiableAt_snd.fst
    have hval : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f O →
        DifferentiableAt ℝ (fun y : Coeff => f y.1) x := fun hf =>
      ((hf.contDiffAt (hO.mem_nhds hxO)).differentiableAt two_ne_zero).comp x h1
    have hm : DifferentiableAt ℝ m x :=
      ((differentiableAt_fderiv_apply hO hv h1 hxO (differentiableAt_const e)).fun_add
        (hb'.fun_mul
          (differentiableAt_fderiv_apply hO hb h1 hxO (differentiableAt_const e)))).fun_neg.fun_mul
        ((differentiableAt_fderiv_apply hO ha h1 hxO (differentiableAt_const e)).inv hxne)
    have hc : DifferentiableAt ℝ c x :=
      (((hval hv).fun_add (hm.fun_mul (hval ha))).fun_add (hb'.fun_mul (hval hb))).fun_neg
    have hG : DifferentiableAt ℝ G x :=
      (hm.prodMk hb').prodMk (hc.prodMk differentiableAt_snd.snd)
  · exact hG
  · let P₁ : Coeff →L[ℝ] ℝ × ℝ := ContinuousLinearMap.fst ℝ _ _
    let P₂ : Coeff →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × (ℝ × ℝ)))
    have hd : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f O →
        HasFDerivAt (fun y : Coeff => f y.1) ((fderiv ℝ f x.1).comp P₁) x := fun hf =>
      ((hf.contDiffAt (hO.mem_nhds hxO)).differentiableAt two_ne_zero).hasFDerivAt.comp x
        hasFDerivAt_fst
    have hP₂ : HasFDerivAt (fun y : Coeff => y.2.1) P₂ x := hasFDerivAt_snd.fst
    have hcd := (((hd hv).fun_add (hm.hasFDerivAt.fun_mul (hd ha))).fun_add
      (hP₂.fun_mul (hd hb))).fun_neg
    have hGd := (hm.hasFDerivAt.prodMk hP₂).prodMk
      (hcd.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ × (ℝ × ℝ)) (p := x)).snd)
    rw [show fderiv ℝ G x = _ from hGd.fderiv]
    refine det_eq_zero_of_annihilated (w := ((0, 0), 1, (0, 0)))
      (φ := (LinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (LinearMap.snd ℝ (ℝ × ℝ) (ℝ × (ℝ × ℝ))) +
        a x.1 • (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) (ℝ × (ℝ × ℝ))) +
        b x.1 • (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) (ℝ × (ℝ × ℝ))))
      (by simp) fun y => ?_
    have h := DFunLike.congr_fun hxd y.1
    simp only [dHeight, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, zero_apply] at h
    simp [P₁, P₂]
    linarith

include hO hu hv ha hb in
/-- The shears with a degenerate critical point on the level at a place where the first shearing
function varies along the level form a null set. -/
theorem volume_levelDegenerate_eq_zero :
    volume {q : Coeff | ∃ p ∈ O, fderiv ℝ a p (kernelVector (dHeight v a b q.1 p)) ≠ 0 ∧
      v p + q.1.1 * a p + q.1.2 * b p + q.2.1 = 0 ∧ levelDeriv u v a b q.1 q.2.2 p = 0 ∧
      fderiv ℝ (levelDeriv u v a b q.1 q.2.2) p (kernelVector (dHeight v a b q.1 p)) = 0} = 0 := by
  let kv : Coeff → ℝ × ℝ := fun x => kernelVector (dHeight v a b x.2.2 x.1)
  let l : Coeff → ℝ := fun x =>
    -(fderiv ℝ u x.1 (kv x) + x.2.1 * fderiv ℝ b x.1 (kv x)) * (fderiv ℝ a x.1 (kv x))⁻¹
  let G : Coeff → Coeff := fun x =>
    (x.2.2, -(v x.1 + x.2.2.1 * a x.1 + x.2.2.2 * b x.1), (l x, x.2.1))
  let s : Set Coeff := {x | x.1 ∈ O ∧ fderiv ℝ a x.1 (kv x) ≠ 0 ∧
    fderiv ℝ (levelDeriv u v a b x.2.2 (l x, x.2.1)) x.1 (kv x) = 0}
  refine measure_mono_null (t := G '' s) ?_ (volume_image_eq_zero (fun x hx => ?_) fun x hx => ?_)
  · rintro ⟨μ, c₀, ⟨l₁, l₂⟩⟩ ⟨p, hp, hne, hV, hz, hd⟩
    have hl : l (p, l₂, μ) = l₁ := by
      simp only [levelDeriv] at hz
      simp only [l, kv]
      field_simp
      linarith
    refine ⟨(p, l₂, μ), ⟨hp, hne, by rw [hl]; exact hd⟩, ?_⟩
    simp only [G, hl]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    show -(v p + μ.1 * a p + μ.2 * b p) = c₀
    simp only at hV
    exact neg_eq_iff_eq_neg.2 (add_eq_zero_iff_eq_neg.1 hV)
  all_goals
    obtain ⟨hxO, hxne, hxd⟩ := hx
    have h1 : DifferentiableAt ℝ (fun y : Coeff => y.1) x := differentiableAt_fst
    have hl2 : DifferentiableAt ℝ (fun y : Coeff => y.2.1) x := differentiableAt_snd.fst
    have hμ : DifferentiableAt ℝ (fun y : Coeff => y.2.2) x := differentiableAt_snd.snd
    have hval : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f O →
        DifferentiableAt ℝ (fun y : Coeff => f y.1) x := fun hf =>
      ((hf.contDiffAt (hO.mem_nhds hxO)).differentiableAt two_ne_zero).comp x h1
    have hap : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 2 f O → ∀ e : ℝ × ℝ,
        DifferentiableAt ℝ (fun y : Coeff => fderiv ℝ f y.1 e) x := fun hf e =>
      differentiableAt_fderiv_apply hO hf h1 hxO (differentiableAt_const e)
    have hh : ∀ e : ℝ × ℝ, DifferentiableAt ℝ (fun y : Coeff => dHeight v a b y.2.2 y.1 e) x :=
      fun e => by
        simp only [dHeight, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        exact ((hap hv e).fun_add (hμ.fst.fun_mul (hap ha e))).fun_add
          (hμ.snd.fun_mul (hap hb e))
    have hkv : DifferentiableAt ℝ kv x := (hh (0, 1)).fun_neg.prodMk (hh (1, 0))
    have hl : DifferentiableAt ℝ l x :=
      ((differentiableAt_fderiv_apply hO hu h1 hxO hkv).fun_add
        (hl2.fun_mul (differentiableAt_fderiv_apply hO hb h1 hxO hkv))).fun_neg.fun_mul
        ((differentiableAt_fderiv_apply hO ha h1 hxO hkv).inv hxne)
    have hG : DifferentiableAt ℝ G x :=
      hμ.prodMk ((((hval hv).fun_add (hμ.fst.fun_mul (hval ha))).fun_add
        (hμ.snd.fun_mul (hval hb))).fun_neg.prodMk (hl.prodMk hl2))
  · exact hG
  · set k : ℝ × ℝ := kv x with hk
    refine det_eq_zero_of_kernel (w := ((k, 0) : Coeff)) (fun h => hxne ?_) ?_
    · rw [show k = 0 from congrArg Prod.fst h, map_zero]
    have hι : HasFDerivAt (fun p : ℝ × ℝ => ((p, x.2) : Coeff))
        (ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × (ℝ × ℝ))) x.1 :=
      (hasFDerivAt_id x.1).prodMk (hasFDerivAt_const x.2 x.1)
    have hGι := (hG.hasFDerivAt.comp x.1 hι : HasFDerivAt (fun p => G (p, x.2)) _ x.1)
    -- the derivative of `l` along the level
    have hlι : DifferentiableAt ℝ (fun p : ℝ × ℝ => l (p, x.2)) x.1 :=
      DifferentiableAt.comp (g := l) x.1 hl hι.differentiableAt
    have hD : DifferentiableAt ℝ (fun p : ℝ × ℝ => fderiv ℝ a p (kv (p, x.2))) x.1 :=
      differentiableAt_fderiv_apply hO ha differentiableAt_fun_id hxO
        (DifferentiableAt.comp (g := kv) x.1 hkv hι.differentiableAt)
    have hev : (fun p => levelDeriv u v a b x.2.2 (l x, x.2.1) p +
        (l (p, x.2) - l x) * fderiv ℝ a p (kv (p, x.2))) =ᶠ[𝓝 x.1] fun _ => 0 := by
      filter_upwards [hD.continuousAt.eventually_ne hxne] with p hp
      simp only [levelDeriv, l, kv] at hp ⊢
      field_simp
      ring
    have hzero : fderiv ℝ (fun p : ℝ × ℝ => l (p, x.2)) x.1 k = 0 := by
      have hL : DifferentiableAt ℝ (levelDeriv u v a b x.2.2 (l x, x.2.1)) x.1 := by
        have hk' := DifferentiableAt.comp (g := kv) x.1 hkv hι.differentiableAt
        exact ((differentiableAt_fderiv_apply hO hu differentiableAt_fun_id hxO hk').fun_add
          ((differentiableAt_const (l x)).fun_mul hD)).fun_add
          ((differentiableAt_const x.2.1).fun_mul
            (differentiableAt_fderiv_apply hO hb differentiableAt_fun_id hxO hk'))
      have h := DFunLike.congr_fun ((hL.hasFDerivAt.fun_add
        ((hlι.hasFDerivAt.sub_const (l x)).fun_mul hD.hasFDerivAt)).fderiv.symm.trans
          (hev.fderiv_eq.trans (fderiv_const_apply _))) k
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, zero_apply, sub_self,
        zero_mul, zero_add, Prod.mk.eta, hxd] at h
      exact (mul_eq_zero.1 h).resolve_left hxne
    show fderiv ℝ G x ((k, 0) : Coeff) = 0
    have hV := ((((hv.contDiffAt (hO.mem_nhds hxO)).differentiableAt two_ne_zero).hasFDerivAt.fun_add
      (((ha.contDiffAt (hO.mem_nhds hxO)).differentiableAt two_ne_zero).hasFDerivAt.const_mul
        x.2.2.1)).fun_add
      (((hb.contDiffAt (hO.mem_nhds hxO)).differentiableAt two_ne_zero).hasFDerivAt.const_mul
        x.2.2.2)).fun_neg
    have hfst := (hasFDerivAt_const x.2.2 x.1).prodMk
      (hV.prodMk (hlι.hasFDerivAt.prodMk (hasFDerivAt_const x.2.1 x.1)))
    have huni := DFunLike.congr_fun (hGι.unique hfst) k
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at huni
    rw [huni]
    have hker := apply_kernelVector (dHeight v a b x.2.2 x.1)
    rw [show kernelVector (dHeight v a b x.2.2 x.1) = k from rfl] at hker
    simp only [dHeight, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hker
    simp [hzero]
    linarith

include hO hu hv ha hb in
/-- **Almost every shear has no degenerate point.** -/
theorem volume_degenerate_eq_zero
    (himm : ∀ p ∈ O, ∀ k : ℝ × ℝ, fderiv ℝ u p k = 0 → fderiv ℝ v p k = 0 →
      fderiv ℝ a p k = 0 → fderiv ℝ b p k = 0 → k = 0) :
    volume {q : Coeff | ∃ p ∈ O, Degenerate u v a b q p} = 0 := by
  let σ : Coeff ≃L[ℝ] Coeff := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).prodCongr
    ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ))
  have hσ : ∀ {s : Set Coeff}, volume s = 0 → volume (σ ⁻¹' s) = 0 := fun {s} hs => by
    have := isAddHaarMeasure_volume
    rw [show (σ ⁻¹' s) = σ.symm '' s by
      rw [ContinuousLinearEquiv.image_eq_preimage_symm, ContinuousLinearEquiv.symm_symm],
      Measure.addHaar_image_continuousLinearEquiv, hs, mul_zero]
  have hswap : ∀ μ p, dHeight v b a (μ.2, μ.1) p = dHeight v a b μ p := fun μ p => by
    simp only [dHeight]; abel
  have hswap' : ∀ μ l : ℝ × ℝ,
      levelDeriv u v b a (μ.2, μ.1) (l.2, l.1) = levelDeriv u v a b μ l := fun μ l =>
    funext fun p => by simp only [levelDeriv, hswap]; exact add_right_comm _ _ _
  refine measure_mono_null ?_ (measure_union_null
    (measure_union_null (measure_union_null (volume_critical_eq_zero hO hv ha hb (1, 0))
      (volume_critical_eq_zero hO hv ha hb (0, 1)))
      (measure_union_null (hσ (volume_critical_eq_zero hO hv hb ha (1, 0)))
        (hσ (volume_critical_eq_zero hO hv hb ha (0, 1)))))
    (measure_union_null (volume_levelDegenerate_eq_zero hO hu hv ha hb)
      (hσ (volume_levelDegenerate_eq_zero hO hu hv hb ha))))
  rintro q ⟨p, hp, hV, hd⟩
  by_cases hD : dHeight v a b q.1 p = 0
  · have hcrit := hD
    have hσV : v p + q.1.2 * b p + q.1.1 * a p + q.2.1 = 0 := by linarith
    have hσd : dHeight v b a (q.1.2, q.1.1) p = 0 := (hswap q.1 p).trans hcrit
    by_cases h1 : fderiv ℝ a p (1, 0) ≠ 0
    · exact Or.inl (Or.inl (Or.inl ⟨p, hp, h1, hV, hcrit⟩))
    by_cases h2 : fderiv ℝ a p (0, 1) ≠ 0
    · exact Or.inl (Or.inl (Or.inr ⟨p, hp, h2, hV, hcrit⟩))
    by_cases h3 : fderiv ℝ b p (1, 0) ≠ 0
    · exact Or.inl (Or.inr (Or.inl ⟨p, hp, h3, hσV, hσd⟩))
    by_cases h4 : fderiv ℝ b p (0, 1) ≠ 0
    · exact Or.inl (Or.inr (Or.inr ⟨p, hp, h4, hσV, hσd⟩))
    exfalso
    simp only [not_not] at h1 h2 h3 h4
    have hdec : ∀ (f : ℝ × ℝ →L[ℝ] ℝ), f (1, 0) = 0 → f (0, 1) = 0 → f = 0 := fun f e1 e2 =>
      kernelVector_eq_zero (by simp [kernelVector, e1, e2])
    have hza := hdec _ h1 h2
    have hzb := hdec _ h3 h4
    have hzv : fderiv ℝ v p = 0 := by simpa [dHeight, hza, hzb] using hcrit
    have hk : kernelVector (fderiv ℝ u p) = 0 :=
      himm p hp _ (apply_kernelVector _) (by simp [hzv]) (by simp [hza]) (by simp [hzb])
    simpa using himm p hp (1, 0) (by simp [kernelVector_eq_zero hk]) (by simp [hzv])
      (by simp [hza]) (by simp [hzb])
  · obtain ⟨hz, hd⟩ := hd.resolve_left hD
    set k := kernelVector (dHeight v a b q.1 p) with hk
    by_cases h1 : fderiv ℝ a p k ≠ 0
    · exact Or.inr (Or.inl ⟨p, hp, h1, hV, hz, hd⟩)
    by_cases h2 : fderiv ℝ b p k ≠ 0
    · refine Or.inr (Or.inr ⟨p, hp, ?_, ?_, ?_, ?_⟩)
      · show fderiv ℝ b p (kernelVector (dHeight v b a (q.1.2, q.1.1) p)) ≠ 0
        rw [hswap]; exact h2
      · show v p + q.1.2 * b p + q.1.1 * a p + q.2.1 = 0
        linarith
      · show levelDeriv u v b a (q.1.2, q.1.1) (q.2.2.2, q.2.2.1) p = 0
        rw [hswap']; exact hz
      · show fderiv ℝ (levelDeriv u v b a (q.1.2, q.1.1) (q.2.2.2, q.2.2.1)) p
          (kernelVector (dHeight v b a (q.1.2, q.1.1) p)) = 0
        rw [hswap', hswap]; exact hd
    exfalso
    simp only [not_not] at h1 h2
    have hv0 : fderiv ℝ v p k = 0 := by
      have := apply_kernelVector (dHeight v a b q.1 p)
      rw [← hk] at this
      simpa [dHeight, h1, h2] using this
    have hu0 : fderiv ℝ u p k = 0 := by simpa [levelDeriv, ← hk, h1, h2] using hz
    exact hD (kernelVector_eq_zero (himm p hp k hu0 hv0 h1 h2))

end GenericShear
