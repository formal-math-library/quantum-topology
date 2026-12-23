/-
The conormal of a cylinder, an exact Lagrangian in ℂ³ that bounds discs.
-/
import Canon.Lemmas.FurtherProofs.OoguriVafa.PlaneDisc
import Canon.Lemmas.FurtherProofs.SkeinCount.FlatPair
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Chain
import Canon.Lemmas.FurtherProofs.SkeinCount.TorusWall

/-!
# The conormal of a cylinder

In `ℂ³`, the cotangent bundle of `ℝ³`, the conormal of the cylinder `S¹ × ℝ` is an exact Lagrangian.
The unit disc of `ℝ²` has its boundary on it, so there are classes other than zero.

## Main definitions and results

* `FurtherProofs.OoguriVafa.cylinder`: the conormal.
* `FurtherProofs.OoguriVafa.vanishesOn_cylinder`: it is exact.
* `FurtherProofs.OoguriVafa.isLagrangianEmbedding_cylinder`: it is a Lagrangian.
* `FurtherProofs.OoguriVafa.nonempty_fourChain_cylinder`: it has a four-chain.
* `FurtherProofs.OoguriVafa.exists_class_cylinder_ne_zero`: there are classes other than zero.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount SkeinsOnBranes.Flat
open Homfly (Annulus.region)
open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.OoguriVafa

/-- The one-form `-∑ y dx` of `ℂ³`. -/
def baseForm : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ) [⋀^Fin 1]→L[ℝ] ℝ :=
  form.curryLeft.comp (ContinuousLinearMap.pi fun k =>
    (Complex.imCLM.comp (ContinuousLinearMap.proj k)).smulRight Complex.I)

/-- The values of the one-form `-∑ y dx`. -/
theorem baseForm_apply (z v : Fin 3 → ℂ) : baseForm z ![v] = -∑ k, (v k).re * (z k).im := by
  refine (form_apply _ _).trans ?_
  simp

/-- The one-form is smooth. -/
theorem isSmoothForm_baseForm : IsSmoothForm 𝓘(ℝ, Fin 3 → ℂ) (M := Fin 3 → ℂ) baseForm :=
  (isSmoothForm_self_iff _).2 baseForm.contDiff

/-- The standard symplectic form is the derivative of the one-form. -/
theorem extDeriv_baseForm :
    symplectic.toFun = Manifold.extDeriv 𝓘(ℝ, Fin 3 → ℂ) (M := Fin 3 → ℂ) baseForm := by
  rw [extDeriv_self]
  funext z
  show form = _root_.extDeriv baseForm z
  rw [_root_.extDeriv, baseForm.fderiv]
  ext v
  have h0 : Fin.removeNth 0 v = ![v 1] := funext fun i => by fin_cases i; rfl
  have h1 : Fin.removeNth 1 v = ![v 0] := funext fun i => by fin_cases i; rfl
  have h2 : v = ![v 0, v 1] := funext fun i => by fin_cases i <;> rfl
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two, h0, h1,
    baseForm_apply, baseForm_apply, h2, form_apply]
  simp [Finset.sum_sub_distrib]
  ring

/-- The conormal of the cylinder in the coordinates of a solid torus, moved by `s i` in the last
direction. -/
def cylinderPoint (s : ℝ) (x : ℝ × ℂ) : Fin 3 → ℂ :=
  ![Real.cos x.1 * (1 + x.2.im * Complex.I), Real.sin x.1 * (1 + x.2.im * Complex.I),
    x.2.re + s * Complex.I]

/-- **The conormal of the cylinder**, as a map of the thickened annulus. -/
def cylinder (m : thickening Annulus.region) : Fin 3 → ℂ := cylinderPoint 0 (torusCoord 0 m)

/-- The formula depends smoothly on the coordinates. -/
theorem contDiff_cylinderPoint : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => cylinderPoint q.1 q.2 := by
  have h (f : ℝ × ℝ × ℂ → ℝ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun q => (f q : ℂ) :=
    Complex.ofRealCLM.contDiff.comp hf
  have him : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => q.2.2.im :=
    Complex.imCLM.contDiff.comp contDiff_snd.snd
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => (1 + q.2.2.im * Complex.I : ℂ) :=
    contDiff_const.add ((h _ him).mul contDiff_const)
  refine contDiff_pi.2 fun k => ?_
  fin_cases k
  exacts [(h _ contDiff_snd.fst.cos).mul h1, (h _ contDiff_snd.fst.sin).mul h1,
    (h _ (Complex.reCLM.contDiff.comp contDiff_snd.snd)).add
      ((h _ contDiff_fst).mul contDiff_const)]

/-- The formula is periodic in the angle. -/
theorem cylinderPoint_add (s : ℝ) (x : ℝ × ℂ) :
    cylinderPoint s (x + (2 * Real.pi, 0)) = cylinderPoint s x := by
  simp [cylinderPoint]

/-- The conormal in coordinates. -/
theorem cylinder_torusPoint (x : ℝ × ℂ) : cylinder (torusPoint x) = cylinderPoint 0 x :=
  apply_eq_of_periodic (G := fun q => cylinderPoint 0 q.2)
    (fun q => cylinderPoint_add 0 q.2) 0 (torusPoint_torusCoord 0 (torusPoint x)).symm

/-- The one-form vanishes on the conormal. -/
theorem vanishesOn_cylinder : VanishesOn (X := Fin 3 → ℂ) baseForm (range cylinder) := by
  intro γ hγ hd
  have h1 (k : Fin 3) : HasDerivAt (fun t => (γ t k).re) (fderiv ℝ γ 0 1 k).re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (hasDerivAt_pi.1 hd.differentiableAt.hasFDerivAt.hasDerivAt k)
  have h2 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) _ 0 :=
    (((h1 0).pow 2).add ((h1 1).pow 2)).congr_of_eventuallyEq (hγ.mono fun t ⟨m, hm⟩ => by
      show 1 = (γ t 0).re ^ 2 + (γ t 1).re ^ 2
      simp [← hm, cylinder, cylinderPoint, -Complex.ofReal_cos, -Complex.ofReal_sin])
  have h3 := h2.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
  obtain ⟨m, hm⟩ := hγ.self_of_nhds
  rw [mfderiv_eq_fderiv]
  refine (baseForm_apply _ _).trans ?_
  have h4 : (γ 0 0).im = (torusCoord 0 m).2.im * (γ 0 0).re := by
    simp [← hm, cylinder, cylinderPoint, mul_comm]
  have h5 : (γ 0 1).im = (torusCoord 0 m).2.im * (γ 0 1).re := by
    simp [← hm, cylinder, cylinderPoint, mul_comm]
  have h6 : (γ 0 2).im = 0 := by
    simp [← hm, cylinder, cylinderPoint]
  rw [Fin.sum_univ_three, h4, h5, h6]
  linear_combination (-((torusCoord 0 m).2.im / 2)) * h3

/-- The vertical field along the conormal, turned by `i`. -/
theorem turnedField_cylinder (m : thickening Annulus.region) :
    turnedField complexStructure cylinder (upward _) m = ![0, 0, Complex.I] := by
  obtain ⟨x, rfl⟩ := torusPoint_surjective m
  have hg : ContDiff ℝ ∞ (cylinderPoint 0) :=
    contDiff_cylinderPoint.comp (f := fun x => ((0 : ℝ), x)) (contDiff_const.prodMk contDiff_id)
  have h := (contMDiff_of_torusPoint (i := cylinder)
    (IsSmoothEmbedding.id (I := 𝓘(ℝ, Fin 3 → ℂ)) (M := Fin 3 → ℂ)) hg cylinder_torusPoint).2 x
  rw [mfderiv_id] at h
  have h1 : fderiv ℝ (cylinderPoint 0) x (0, 1) = ![0, 0, 1] :=
    ToricDisc.fderiv_apply_of_line (hg.differentiable (by simp) x) fun t => by
      ext k
      fin_cases k <;> simp [cylinderPoint]
  have h2 : (show Fin 3 → ℂ from mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) cylinder (torusPoint x)
    (upward _ (torusPoint x))) = ![0, 0, 1] := h.trans h1
  refine (congrArg mulI h2).trans ?_
  ext k
  fin_cases k <;> simp [mulI_apply]

/-- The sheets of a four-chain for the conormal. -/
theorem exists_sheet_cylinder {e : ℝ} (he : |e| = 1) :
    ∃ f : wall (thickening Annulus.region) → (Fin 3 → ℂ), ContMDiff (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) ∞ f ∧
      IsProperMap f ∧ (∀ m, f (wallEdge _ m) = cylinder m) ∧
      (∀ p, f p ∈ range cylinder → p.1.1 0 = 0) ∧
      ∀ m, ∃ w, (show Fin 3 → ℂ from mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) f (wallEdge _ m)
        (EuclideanSpace.single 0 1 + edgeLinear w)) = ![0, 0, e * Complex.I] := by
  have hG : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => cylinderPoint (e * q.1) q.2 :=
    contDiff_cylinderPoint.comp (f := fun q : ℝ × ℝ × ℂ => (e * q.1, q.2))
      ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
  obtain ⟨f, hf, hfx, hd⟩ := exists_wallMap
    (IsSmoothEmbedding.id (I := 𝓘(ℝ, Fin 3 → ℂ)) (M := Fin 3 → ℂ)) hG
    (fun q => by simpa using cylinderPoint_add _ q.2) fun _ => mem_range_self _
  have hf2 (p) : (f p 2).im = e * p.1.1 0 := by
    obtain ⟨x, hx⟩ := torusPoint_surjective ⟨edgeInv p.1, p.2⟩
    rw [show f p = _ from hfx p x (congrArg Subtype.val hx).symm]
    simp [cylinderPoint]
  have he0 : e ≠ 0 := abs_pos.1 (he ▸ one_pos)
  refine ⟨f, hf, isProperMap_wall hf.continuous .id fun r => ⟨3 * r, fun p x hx hp => ?_⟩,
    fun m => ?_, fun p ⟨m, hm⟩ => ?_, fun m => ⟨0, ?_⟩⟩
  · have hk (k) : ‖cylinderPoint (e * p.1.1 0) x k‖ ≤ r :=
      (norm_le_pi_norm _ k).trans ((congrArg norm (hfx p x hx)).symm.trans_le hp)
    have h0 : |Real.cos x.1 * x.2.im| ≤ r := by
      simpa [cylinderPoint, -Complex.ofReal_cos] using (Complex.abs_im_le_norm _).trans (hk 0)
    have h1 : |Real.sin x.1 * x.2.im| ≤ r := by
      simpa [cylinderPoint, -Complex.ofReal_sin] using (Complex.abs_im_le_norm _).trans (hk 1)
    have h2 : |p.1.1 0| ≤ r := by
      simpa [cylinderPoint, abs_mul, he] using (Complex.abs_im_le_norm _).trans (hk 2)
    have h3 : |x.2.re| ≤ r := by
      simpa [cylinderPoint] using (Complex.abs_re_le_norm _).trans (hk 2)
    have hr := (abs_nonneg _).trans h2
    have h4 : |x.2.im| ≤ 2 * r := abs_le_of_sq_le_sq (by
      nlinarith [sq_le_sq' (abs_le.1 h0).1 (abs_le.1 h0).2,
        sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2, Real.sin_sq_add_cos_sq x.1, sq_nonneg r])
      (by linarith)
    exact ⟨by linarith [le_abs_self (p.1.1 0)],
      (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)⟩
  · obtain ⟨x, rfl⟩ := torusPoint_surjective m
    refine (hfx _ x (edgeInv_edge _)).trans ?_
    rw [cylinder_torusPoint, show (wallEdge _ (torusPoint x)).1.1 0 = 0 from
      congrFun (edgeLinear_apply _) 0, mul_zero]
  · have h := hf2 p
    rw [← hm] at h
    simpa [cylinder, cylinderPoint, he0] using h
  · obtain ⟨x, rfl⟩ := torusPoint_surjective m
    have h := hd x
    rw [mfderiv_id] at h
    have h1 : fderiv ℝ (fun q : ℝ × ℝ × ℂ => cylinderPoint (e * q.1) q.2) (0, x) (1, 0) =
        ![0, 0, e * Complex.I] :=
      ToricDisc.fderiv_apply_of_line (hG.differentiable (by simp) _) fun t => by
        ext k
        fin_cases k <;> simp [cylinderPoint]
        ring
    have h2 : (EuclideanSpace.single 0 1 + edgeLinear 0 : EuclideanSpace ℝ (Fin 4)) =
        EuclideanSpace.single 0 1 := by rw [map_zero, add_zero]
    exact (congrArg (fun v => (show Fin 3 → ℂ from mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) f
      (wallEdge _ (torusPoint x)) v)) h2).trans (h.trans h1)

/-- The points of the solid torus, read off from those of the conormal. -/
def solidPoint (z : Fin 3 → ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 + Real.sigmoid ((z 0).re * (z 0).im + (z 1).re * (z 1).im)) * (z 0).re,
    (1 + Real.sigmoid ((z 0).re * (z 0).im + (z 1).re * (z 1).im)) * (z 1).re, (z 2).re]

/-- The point of the solid torus is read off smoothly. -/
theorem contDiff_solidPoint : ContDiff ℝ ∞ solidPoint := by
  have hre (k : Fin 3) : ContDiff ℝ ∞ fun z : Fin 3 → ℂ => (z k).re :=
    Complex.reCLM.contDiff.comp (contDiff_apply ℝ ℂ k)
  have him (k : Fin 3) : ContDiff ℝ ∞ fun z : Fin 3 → ℂ => (z k).im :=
    Complex.imCLM.contDiff.comp (contDiff_apply ℝ ℂ k)
  have h := (contDiff_const (c := (1 : ℝ))).add ((contDiff_sigmoid.of_le le_top).comp
    (((hre 0).mul (him 0)).add ((hre 1).mul (him 1))))
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  exacts [h.mul (hre 0), h.mul (hre 1), hre 2]

/-- The map to the conormal is inverted. -/
theorem solidPoint_cylinder (m : thickening Annulus.region) : solidPoint (cylinder m) = m := by
  obtain ⟨x, rfl⟩ := torusPoint_surjective m
  have h : Real.cos x.1 * (Real.cos x.1 * x.2.im) + Real.sin x.1 * (Real.sin x.1 * x.2.im) =
      x.2.im := by linear_combination x.2.im * Real.cos_sq_add_sin_sq x.1
  rw [cylinder_torusPoint]
  ext k
  fin_cases k <;> simp [solidPoint, cylinderPoint, torusPoint, Braid.ClosedBraid.cyl,
    -Complex.ofReal_cos, -Complex.ofReal_sin, h]

/-- The derivative of the coordinates of the conormal. -/
theorem hasDerivAt_cylinderPoint (x a : ℝ × ℂ) :
    HasDerivAt (fun t : ℝ => cylinderPoint 0 (x + t • a))
      ![-(Real.sin x.1 * a.1) * (1 + x.2.im * Complex.I) + Real.cos x.1 * (a.2.im * Complex.I),
        Real.cos x.1 * a.1 * (1 + x.2.im * Complex.I) + Real.sin x.1 * (a.2.im * Complex.I),
        a.2.re] 0 := by
  have h1 (c d : ℝ) : HasDerivAt (fun t : ℝ => c + t * d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add c
  have h2 {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' 0) :
      HasDerivAt (fun t => (f t : ℂ)) f' 0 := hf.ofReal_comp
  have h3 : HasDerivAt (fun t : ℝ => (1 + (x.2.im + t * a.2.im : ℝ) * Complex.I : ℂ))
      (a.2.im * Complex.I) 0 := ((h2 (h1 _ _)).mul_const _).const_add _
  refine hasDerivAt_pi.2 fun k => ?_
  fin_cases k
  · simpa [cylinderPoint] using (h2 (h1 x.1 a.1).cos).fun_mul h3
  · simpa [cylinderPoint] using (h2 (h1 x.1 a.1).sin).fun_mul h3
  · simpa [cylinderPoint] using h2 (h1 x.2.re a.2.re)

/-- **The conormal is a Lagrangian.** -/
theorem isLagrangianEmbedding_cylinder : symplectic.IsLagrangianEmbedding (𝓡 3) cylinder := by
  have hg : ContDiff ℝ ∞ (cylinderPoint 0) :=
    contDiff_cylinderPoint.comp (f := fun x => ((0 : ℝ), x)) (contDiff_const.prodMk contDiff_id)
  have hs := (contMDiff_of_torusPoint (i := cylinder)
    (IsSmoothEmbedding.id (I := 𝓘(ℝ, Fin 3 → ℂ)) (M := Fin 3 → ℂ)) hg cylinder_torusPoint).1
  have hval : solidPoint ∘ cylinder = Subtype.val := funext solidPoint_cylinder
  refine ⟨⟨.of_comp hs.continuous contDiff_solidPoint.continuous (hval ▸ .subtypeVal), hs,
    fun m => ?_⟩, by simp [Module.finrank_pi_fintype], fun m v w => ?_⟩
  · have h := mfderiv_comp m (contDiff_solidPoint.contMDiff.mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))
    rw [hval, mfderiv_opens_subtype_val] at h
    exact Function.LeftInverse.injective fun v => (DFunLike.congr_fun h v).symm
  · obtain ⟨x, rfl⟩ := torusPoint_surjective m
    have h1 : cylinder = (fun p => cylinderPoint 0 (torusCoord x.1 p)) ∘ Subtype.val :=
      funext fun m => by
        rw [Function.comp_apply, ← cylinder_torusPoint, torusPoint_torusCoord]
    have h2 := contDiffAt_torusCoord x
    have h3 := mfderiv_comp (torusPoint x) (I' := 𝓡 3) (f := Subtype.val)
      (g := fun p => cylinderPoint 0 (torusCoord x.1 p))
      ((hg.contDiffAt.comp _ h2).contMDiffAt.mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
    have h4 := fderiv_comp (torusPoint x : EuclideanSpace ℝ (Fin 3))
      (hg.differentiable (by simp) _) (h2.differentiableAt (by simp))
    rw [← h1, mfderiv_opens_subtype_val, mfderiv_eq_fderiv] at h3
    rw [torusCoord_torusPoint] at h4
    have h5 (v : EuclideanSpace ℝ (Fin 3)) : ∃ a : ℝ × ℂ,
        (show Fin 3 → ℂ from mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) cylinder (torusPoint x) v) =
          ![-(Real.sin x.1 * a.1) * (1 + x.2.im * Complex.I) + Real.cos x.1 * (a.2.im * Complex.I),
            Real.cos x.1 * a.1 * (1 + x.2.im * Complex.I) + Real.sin x.1 * (a.2.im * Complex.I),
            a.2.re] := by
      let a := fderiv ℝ (torusCoord x.1) (torusPoint x) v
      refine ⟨a, (DFunLike.congr_fun (h3.trans h4) v).trans ?_⟩
      exact ((hg.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt a).unique
        (hasDerivAt_cylinderPoint x a)
    obtain ⟨a, ha⟩ := h5 v
    obtain ⟨b, hb⟩ := h5 w
    show form ![(show Fin 3 → ℂ from mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) cylinder (torusPoint x) v),
      (show Fin 3 → ℂ from mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) cylinder (torusPoint x) w)] = 0
    rw [ha, hb, form_apply, Fin.sum_univ_three]
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    ring

/-- **The conormal has a four-chain.** -/
theorem nonempty_fourChain_cylinder : Nonempty (FourChain complexStructure cylinder
    (thickeningOrientation Annulus.region) (upward _)) := by
  obtain ⟨f, hf, hfp, hfi, hfr, hfd⟩ := exists_sheet_cylinder abs_one
  obtain ⟨g, hg, hgp, hgi, hgr, hgd⟩ := exists_sheet_cylinder (e := -1) (by simp)
  refine ⟨.ofSheets (isFourChain_sumElim isAlmostComplexStructure isTamed
    isLagrangianEmbedding_cylinder (contMDiff_upward _) (fun _ => field_ne_zero) hf hg hfp hgp hfi
    hgi hfr hgr (fun m => ?_) fun m => ?_)⟩
  · obtain ⟨w, hw⟩ := hfd m
    exact ⟨w, hw.trans (.trans (by simp) (turnedField_cylinder m).symm)⟩
  · obtain ⟨w, hw⟩ := hgd m
    exact ⟨w, hw.trans (.trans (by simp) (congrArg Neg.neg (turnedField_cylinder m)).symm)⟩

/-- **There are classes other than zero**: the unit disc of `ℝ²` has its boundary on the
conormal. -/
theorem exists_class_cylinder_ne_zero :
    ∃ A : relativeHomology ℤ (univ : Set (Fin 3 → ℂ)) (range cylinder) (subset_univ _) 2,
      A ≠ 0 := by
  let u : ℂ → Fin 3 → ℂ := fun z => ![z.re, z.im, 0]
  have hu : Continuous u := by
    refine continuous_pi fun k => ?_
    fin_cases k
    exacts [Complex.continuous_ofReal.comp Complex.continuous_re,
      Complex.continuous_ofReal.comp Complex.continuous_im, continuous_const]
  have hb : MapsTo u (Metric.sphere 0 1) (range cylinder) := fun z hz => by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [mem_sphere_zero_iff_norm.1 hz, Complex.ofReal_one, one_mul] at h
    refine ⟨torusPoint (z.arg, 0), (cylinder_torusPoint _).trans ?_⟩
    have h1 : Real.cos z.arg = z.re := by rw [← Complex.exp_ofReal_mul_I_re, h]
    have h2 : Real.sin z.arg = z.im := by rw [← Complex.exp_ofReal_mul_I_im, h]
    simp [cylinderPoint, u, h1, h2, -Complex.ofReal_cos, -Complex.ofReal_sin]
  let ρ : C(Fin 3 → ℂ, ℂ) := ⟨fun z => (z 0).re + (z 1).re * Complex.I, by fun_prop⟩
  have hρ : MapsTo ρ (range cylinder) {0}ᶜ := by
    rintro _ ⟨m, rfl⟩ (h : ((cylinder m 0).re + (cylinder m 1).re * Complex.I : ℂ) = 0)
    obtain ⟨x, rfl⟩ := torusPoint_surjective m
    have h1 : Real.cos x.1 = 0 := by
      simpa [cylinder_torusPoint, cylinderPoint, -Complex.ofReal_cos, -Complex.ofReal_sin] using
        congrArg Complex.re h
    have h2 : Real.sin x.1 = 0 := by
      simpa [cylinder_torusPoint, cylinderPoint, -Complex.ofReal_cos, -Complex.ofReal_sin] using
        congrArg Complex.im h
    simpa [h1, h2] using Real.sin_sq_add_cos_sq x.1
  refine ⟨JHolomorphic.discClass _ u, fun h0 => ?_⟩
  have h1 := map_discClass ρ hρ hu.continuousOn hb
  rw [h0, map_zero, show ρ ∘ u = fun z => z from funext Complex.re_add_im] at h1
  exact one_ne_zero (bijective_zsmul_discClass.injective (a₁ := 1) (a₂ := 0) (by simp [← h1]))

end FurtherProofs.OoguriVafa
