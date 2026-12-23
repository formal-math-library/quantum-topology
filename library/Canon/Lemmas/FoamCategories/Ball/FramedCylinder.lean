/-
Framed radial cylinders over framed links as framed cobordisms of linked balls.
-/
import Canon.Lemmas.FoamCategories.Ball.BallFraming
import Canon.Lemmas.FoamCategories.Ball.Framing
import Canon.Lemmas.FoamCategories.Ball.RadialCobordism
import Canon.Lemmas.FoamCategories.Ball.StraightenedComposite
import Canon.Lemmas.Lasagna.RescaledFraming

/-!
# Framed radial cylinders

Over a framed link of `ℝ³` the radial annuli, framed by the field scaled with the radius, form a
framed morphism of linked balls.

## Main definitions and results

* `FoamCat.BallCobordism.framedRadial`, `FoamCat.BallCobordism.framedLongRadial`: the framed
  cylinders over the radii from one half and from a quarter to one.
* `FoamCat.BallCobordism.isComposite_framedLongRadial`: the long one is a composite.
* `FoamCat.BallCobordism.isCylinder_framedRadial`: the first one is a cylinder.
* `FoamCat.BallCobordism.growingRadial`: the same annuli with a framing that grows to twice its
  length, so that they form no cylinder.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Module Set Function Manifold Metric

noncomputable section

namespace FoamCat.BallCobordism

open UnitBall

variable {n : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {ν : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsFrame K ν)

include h in
/-- The field over the link in the sphere is a framing of it. -/
theorem isFraming_radialNormals : (BallLink.unitBall K).IsFraming (radialNormals K ν {1}) :=
  ⟨exists_framedLink_radialNormals h, fun _ hv => mem_boundaryTangentSpace_of_mem_radialNormals hv⟩

/-- The radial cylinder over a framed link. -/
def framedRadial : BallCobordism (BallLink.unitBall K) (BallLink.unitBall K) true :=
  { radial K with
    inner := radialNormals K ν {1}
    outer := radialNormals K ν {1}
    framing := radialNormals K ν (Icc (1 / 2) 1)
    isFraming' := by
      refine ⟨isFraming_radialNormals h, isFraming_radialNormals h,
        exists_surface_radialNormals h (by norm_num) (range_annuliMap_eq K), ?_⟩
      refine union_subset ?_ (radialNormals_mono (by norm_num))
      change tangentMap (𝓡∂ 4) (𝓡∂ 4) half '' _ ⊆ _
      rw [image_half_radialNormals (by simp), image_singleton]
      exact radialNormals_mono (by norm_num) }

/-- The long radial cylinder over a framed link. -/
def framedLongRadial : BallCobordism (BallLink.unitBall K) (BallLink.unitBall K) true :=
  { longRadial K with
    inner := radialNormals K ν {1}
    outer := radialNormals K ν {1}
    framing := radialNormals K ν (Icc (1 / 4) 1)
    isFraming' := by
      refine ⟨isFraming_radialNormals h, isFraming_radialNormals h,
        exists_surface_radialNormals h (by norm_num) (image_shrink_radial K).1, ?_⟩
      refine union_subset ?_ (radialNormals_mono (by norm_num))
      change tangentMap (𝓡∂ 4) (𝓡∂ 4) (half ∘ half) '' _ ⊆ _
      rw [tangentMap_comp (contMDiff_half.mdifferentiable (by simp))
        (contMDiff_half.mdifferentiable (by simp)), image_comp,
        image_half_radialNormals (by simp), image_singleton,
        image_half_radialNormals (by norm_num), image_singleton]
      exact radialNormals_mono (by norm_num) }

/-- Two framed radial cylinders have the long one as a composite. -/
theorem isComposite_framedLongRadial :
    (framedLongRadial h).IsComposite (framedRadial h) (framedRadial h) := by
  refine ⟨univ, univ, fun _ => Diffeomorph.refl (𝓡∂ 4) Pt ∞, fun _ => Diffeomorph.refl (𝓡∂ 4) Pt ∞,
    isOpen_univ, subset_univ _, ⟨contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl⟩, isOpen_univ,
    subset_univ _, ⟨contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl⟩, fun _ => rfl, ?_, ?_, ?_⟩
  · change shrink '' range (annuliMap K) = id '' range (annuliMap K) ∪ half '' range (annuliMap K)
    rw [image_id, (image_shrink_radial K).1, Icc_quarter_eq, radialPoints_union,
      ← range_annuliMap_eq, ← (image_half_radial K).1]
  · change Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) shrink) (tangentMap (𝓡∂ 4) (𝓡∂ 4) shrink) ''
        annuliFrames K =
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) id) (tangentMap (𝓡∂ 4) (𝓡∂ 4) id) '' annuliFrames K ∪
        Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) half) (tangentMap (𝓡∂ 4) (𝓡∂ 4) half) '' annuliFrames K
    rw [(image_shrink_radial K).2, Icc_quarter_eq, radialFrames_union, ← annuliFrames_eq,
      ← (image_half_radial K).2]
    simp [tangentMap_id]
  · change radialNormals K ν (Icc (1 / 4) 1) =
      tangentMap (𝓡∂ 4) (𝓡∂ 4) id '' radialNormals K ν (Icc (1 / 2) 1) ∪
        tangentMap (𝓡∂ 4) (𝓡∂ 4) half '' radialNormals K ν (Icc (1 / 2) 1)
    rw [Icc_quarter_eq, radialNormals_union, image_half_radialNormals
      (Icc_subset_Icc_left (by norm_num)), tangentMap_id, image_id]

/-- The framed radial cylinder is a cylinder. -/
theorem isCylinder_framedRadial : FurtherNotions.LinkedBalls.IsCylinder (framedRadial h) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := UnitBall.shell_props
  have hc : ∀ (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      val (UnitBall.shell (p, t)) = (1 / 2 + 1 / 2 * t) • (p : EuclideanSpace ℝ (Fin 4)) :=
    fun p t ht => coe_radialCollar (q := (p, t)) (shell_radius ht).1.le (shell_radius ht).2
  refine ⟨UnitBall.shell, h1, h2, h3, h4, h5, fun p => val_injective ?_,
    fun p t ht => (radial_mem_iff K p ht).2, fun v hv t ht => ?_⟩
  · rw [hc p 0 ⟨le_rfl, zero_le_one⟩]
    refine Eq.trans ?_ (coe_half _).symm
    rw [hc p 1 ⟨zero_le_one, le_rfl⟩, smul_smul]
    norm_num
  · -- the vectors at the radius of `t` are those on the sphere, scaled
    have hd : ∀ t ∈ Icc (0 : ℝ) 1, dVal (UnitBall.shell (v.1, t))
        (tangentMap (𝓡 3) (𝓡∂ 4) (fun p => UnitBall.shell (p, t)) v).2 =
          (1 / 2 + 1 / 2 * t) • (mfderiv (𝓡 3) (𝓡 4)
            (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (p : EuclideanSpace ℝ (Fin 4)))
            v.1 v.2 : EuclideanSpace ℝ (Fin 4)) := fun t ht => by
      have hs : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ fun p => UnitBall.shell (p, t) :=
        h1.comp_contMDiff (contMDiff_id.prodMk contMDiff_const) fun p => ⟨mem_univ _, ht⟩
      refine (dVal_mfderiv (hs.mdifferentiableAt (by simp)) v.2).trans ?_
      rw [show (fun p => val (UnitBall.shell (p, t))) =
        (fun x : EuclideanSpace ℝ (Fin 4) => (1 / 2 + 1 / 2 * t) • x) ∘
          fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (p : EuclideanSpace ℝ (Fin 4)) from
          funext fun p => hc p t ht]
      have hl : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) => (1 / 2 + 1 / 2 * t) • x)
          ((1 / 2 + 1 / 2 * t) • ContinuousLinearMap.id ℝ _)
          (v.1 : EuclideanSpace ℝ (Fin 4)) :=
        (hasFDerivAt_id (𝕜 := ℝ) (v.1 : EuclideanSpace ℝ (Fin 4))).const_smul (1 / 2 + 1 / 2 * t)
      rw [mfderiv_comp v.1 hl.hasMFDerivAt.mdifferentiableAt
        ((contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp)), hl.hasMFDerivAt.mfderiv]
      rfl
    have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    obtain ⟨i, s, ρ, rfl, e1, e2⟩ := hv
    have e1' := (hc v.1 1 hone).symm.trans e1
    have e2' := (hd 1 hone).symm.trans e2
    rw [show (1 / 2 + 1 / 2 * 1 : ℝ) = 1 by norm_num, one_smul, one_smul] at e1' e2'
    refine ⟨i, s, 1 / 2 + 1 / 2 * t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_, ?_⟩
    · exact (hc v.1 t ht).trans (congrArg _ e1')
    · exact (hd t ht).trans (congrArg _ e2')

/-- A function on the ball that grows from one to two between the radii one half and one. -/
def growth (y : Pt) : ℝ := 2 / 3 + 4 / 3 * ‖val y‖ ^ 2

/-- It is smooth. -/
theorem contMDiff_growth : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ growth :=
  (contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).contMDiff.comp contMDiff_val

/-- It has no zeros. -/
theorem growth_ne_zero (y : Pt) : growth y ≠ 0 := by
  unfold growth
  positivity

/-- The radial vectors of a multiple of the field are multiples of those of the field. -/
theorem radialNormals_smul_subset {c ρ : ℝ} (hc : 2 / 3 + 4 / 3 * ρ ^ 2 = c) {I : Set ℝ}
    (hρ : ρ ∈ I) : radialNormals K (fun i t => c • ν i t) {ρ} ⊆
      Lasagna.rescaleVector growth '' radialNormals K ν I := by
  rintro ⟨y, u⟩ ⟨i, t, _, rfl, h1, h2⟩
  have hg : growth y = c := by
    rw [growth, show val y = _ from h1, norm_smul, norm_sphereCurve, mul_one, Real.norm_eq_abs,
      sq_abs, hc]
  refine ⟨⟨y, (growth y)⁻¹ • u⟩, ⟨i, t, _, hρ, h1, ?_⟩,
    congrArg (Bundle.TotalSpace.mk y) (smul_inv_smul₀ (growth_ne_zero y) u)⟩
  refine ((dVal y).map_smul _ u).trans ((congrArg ((growth y)⁻¹ • ·) h2).trans ?_)
  rw [sphereField, map_smul, smul_comm _ c, ← hg]
  exact inv_smul_smul₀ (growth_ne_zero y) _

/-- The radial cylinder with a framing that grows to twice its length. -/
def growingRadial : BallCobordism (BallLink.unitBall K) (BallLink.unitBall K) true :=
  { radial K with
    inner := radialNormals K ν {1}
    outer := radialNormals K (fun i t => (2 : ℝ) • ν i t) {1}
    framing := Lasagna.rescaleVector growth '' radialNormals K ν (Icc (1 / 2) 1)
    isFraming' := by
      obtain ⟨S, h1, h2, h3⟩ := exists_surface_radialNormals h (r := 1 / 2) (by norm_num)
        (T := (radial K).surface) (range_annuliMap_eq K)
      refine ⟨isFraming_radialNormals h, isFraming_radialNormals (h.smul two_ne_zero),
        ⟨S.rescale contMDiff_growth growth_ne_zero, h1, h2, congrArg (_ '' ·) h3⟩,
        union_subset ?_ (radialNormals_smul_subset (by norm_num) (by norm_num))⟩
      change tangentMap (𝓡∂ 4) (𝓡∂ 4) half '' _ ⊆ _
      rw [image_half_radialNormals (by simp), image_singleton]
      simpa using radialNormals_smul_subset (K := K) (ν := ν) (c := 1) (ρ := 1 / 2) (by norm_num)
        (I := Icc (1 / 2) 1) (by norm_num) }

end FoamCat.BallCobordism

end
