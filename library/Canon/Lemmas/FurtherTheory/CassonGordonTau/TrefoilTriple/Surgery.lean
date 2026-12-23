/-
The half-turn bundle is the zero surgery along the lift of the trefoil to its triple cover.
-/
import Canon.Lemmas.FurtherTheory.CassonGordonTau.ReversingSymmetry
import Canon.Lemmas.FurtherTheory.CassonGordonTau.TrefoilTriple.Character
import Canon.Lemmas.FurtherTheory.CassonGordonTau.TrefoilTriple.FillTube
import Canon.Lemmas.FurtherTheory.CassonGordonTau.TrefoilTriple.Frame
import Canon.Lemmas.CassonGordon.Bordism.CharacterCocycle
import Canon.Lemmas.CassonGordon.Trefoil.SurgerySign
import Canon.Lemmas.CassonGordon.ZeroSurgery.Homology

/-!
# The triple cover of the trefoil has a nonzero character with vanishing `τ`

Squeezing the tube and undoing the identification shows that the half-turn bundle is the zero
surgery along the lift.  The character of the bundle vanishes on the meridian, so it comes from
one of the cover; it is not zero.  The symmetry of the bundle reverses the orientation and keeps
the character and the degree, and the character is one along a flow, so `τ` vanishes.

## Main results

* `FurtherTheory.CassonGordonTau.Triple.exists_surgeryModel`: the surgery.
* `FurtherTheory.CassonGordonTau.Triple.exists_hasZero_character`: the character.
-/

open Set Filter Topology Metric AlgebraicTopology SingularHomology
open Knot Knot.IsZeroSurgeryOfLift Knot.CassonGordon
open scoped Manifold ContDiff Real PeriodPair
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj)
open Knot.CassonGordon.Hex (knot cutOut timeDegree timeDegree_mul_self tubeFlip_circleExp
  frameDisc frameDisc_apply norm_frameDisc innerRadius innerRadius_pos)

noncomputable section

namespace FurtherTheory.CassonGordonTau.Triple

/-- The new disc times the circle. -/
def discMap (b : Bool) (q : ℂ × Circle) : Bundle :=
  fillPoint (q.1, (timeDegree b : ℝ) * Complex.arg (q.2 : ℂ) / (4 * π))

theorem discMap_exp (b : Bool) {c : ℂ} (hc : ‖c‖ < 1) (θ : ℝ) :
    discMap b (c, Circle.exp θ) = fillPoint (c, (timeDegree b : ℝ) * θ / (4 * π)) := by
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp θ)).symm
  rw [discMap]
  refine (congrArg (fun t => fillPoint (c, t)) ?_).trans
    (fillPoint_add_int (q := (c, (timeDegree b : ℝ) * θ / (4 * π))) hc (-(timeDegree b * n)))
  show (timeDegree b : ℝ) * Complex.arg (Circle.exp θ : ℂ) / (4 * π) = _
  rw [show Complex.arg (Circle.exp θ : ℂ) = θ - n * (2 * π) by linarith]
  push_cast
  field_simp
  ring

theorem exists_discTube (b : Bool) :
    ∃ ν : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3) (ℂ × Circle) Bundle ∞,
      ν.source = ball (0 : ℂ) 1 ×ˢ (univ : Set Circle) ∧
        ν.target = discMap b '' (ball (0 : ℂ) 1 ×ˢ (univ : Set Circle)) ∧
          (ν : ℂ × Circle → Bundle) = discMap b := by
  refine Manifold.exists_partialDiffeomorph_of_injOn (fun q hq => ?_) (fun q hq q' hq' h => ?_)
    (isOpen_ball.prod isOpen_univ)
  · obtain ⟨c, v⟩ := q
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective v
    have hc : ‖c‖ < 1 := mem_ball_zero_iff.1 hq.1
    set a : ℝ := 4 * π * timeDegree b
    have ha : a ≠ 0 := by
      cases b <;> simp [a, timeDegree, Real.pi_ne_zero]
    let j : ℂ × ℝ → ℂ × Circle := Prod.map id fun t => Circle.exp (a * t)
    have hj : j (c, θ / a) = (c, Circle.exp θ) := by
      simp [j, mul_div_cancel₀ θ ha]
    rw [← hj]
    refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (j' := fillPoint) (w := (c, θ / a))
      (((Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph.prodMap
        (Manifold.isLocalDiffeomorph_circleExp_mul ha)) (c, θ / a)) ?_ ?_
    · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact isLocalDiffeomorphAt_fillPoint (q := (c, θ / a)) hc
    · filter_upwards [(continuous_fst.norm).continuousAt.eventually (gt_mem_nhds
        (show ‖((c, θ / a) : ℂ × ℝ).1‖ < 1 from hc))] with p hp
      show discMap b (p.1, Circle.exp (a * p.2)) = fillPoint p
      rw [discMap_exp b hp]
      refine congrArg fillPoint (Prod.ext rfl ?_)
      show (timeDegree b : ℝ) * (a * p.2) / (4 * π) = p.2
      have hb : (timeDegree b : ℝ) * timeDegree b = 1 := by exact_mod_cast timeDegree_mul_self b
      simp only [a]
      field_simp
      linear_combination p.2 * hb
  · obtain ⟨h1, h2⟩ := fillPoint_inj (mem_ball_zero_iff.1 hq.1) (mem_ball_zero_iff.1 hq'.1) h
    refine Prod.ext h1 ?_
    have he : ∀ t : ℝ, 4 * π * ((timeDegree b : ℝ) * t / (4 * π)) = timeDegree b • t := fun t => by
      rw [zsmul_eq_mul]
      field_simp
    rw [he, he, Circle.exp_zsmul, Circle.exp_zsmul, Circle.exp_arg, Circle.exp_arg] at h2
    cases b <;> simpa [timeDegree] using h2

/-- The new solid torus. -/
def discTube (b : Bool) : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) (𝓡 3) (ℂ × Circle) Bundle ∞ :=
  (exists_discTube b).choose

theorem discTube_source (b : Bool) : (discTube b).source = ball (0 : ℂ) 1 ×ˢ (univ : Set Circle) :=
  (exists_discTube b).choose_spec.1

theorem coe_discTube (b : Bool) : (discTube b : ℂ × Circle → Bundle) = discMap b :=
  (exists_discTube b).choose_spec.2.2

theorem image_discTube_zero (b : Bool) :
    discTube b '' ({0} ×ˢ (univ : Set Circle)) = core := by
  rw [coe_discTube]
  ext y
  constructor
  · rintro ⟨⟨c, v⟩, ⟨hc, -⟩, rfl⟩
    obtain rfl : c = 0 := hc
    exact (fillPoint_mem_core_iff (q := (0, _)) (by simp)).2 rfl
  · intro hy
    obtain ⟨t, rfl⟩ := exists_fillPoint_eq hy
    refine ⟨(0, Circle.exp (timeDegree b * (4 * π * t))), ⟨rfl, mem_univ _⟩, ?_⟩
    rw [discMap_exp b (by simp)]
    have hb : (timeDegree b : ℝ) * timeDegree b = 1 := by exact_mod_cast timeDegree_mul_self b
    refine congrArg fillPoint (Prod.ext rfl ?_)
    show (timeDegree b : ℝ) * (timeDegree b * (4 * π * t)) / (4 * π) = t
    rw [← mul_assoc, hb, one_mul]
    field_simp

/-- The squeeze followed by the inverse of the identification. -/
theorem exists_surgeryMap : ∃ ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) Cover Bundle ∞,
    ψ.source = (coverProj ⁻¹' knot.carrier)ᶜ ∧ ψ.target = coreᶜ ∧
      (∀ (b : Bool) (u v : Circle) (s : ℝ), s ∈ Ioo (0 : ℝ) 1 →
        ψ (frameMap b (u, s • (v : ℂ))) = discMap b (s • (u : ℂ), v)) ∧
      ∀ y ∉ core, coverPoint y ∉ liftPoint '' ((univ : Set Circle) ×ˢ closedBall (0 : ℂ) 1) →
        ψ (coverPoint y) = y := by
  obtain ⟨Φ, hΦs, hΦt, hΦ⟩ := exists_coverDiffeomorph
  obtain ⟨R, hRs, hRt, hR, hRid⟩ := exists_squeeze
  let S : Set Cover := {x | (x : EuclideanSpace ℝ (Fin 4) × ℂ).2 ≠ 0}
  have hsrc : (coverProj ⁻¹' knot.carrier)ᶜ = S := by
    rw [preimage_carrier]
    rfl
  refine ⟨R.trans Φ.symm, ?_, ?_, fun b u v s hs => ?_, fun y hy hK => ?_⟩
  · rw [hsrc]
    ext x
    show x ∈ R.source ∧ R x ∈ Φ.target ↔ x ∈ S
    rw [hRs, hΦt]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    have := R.map_source (hRs.symm.subset h)
    rwa [hRt] at this
  · ext y
    show y ∈ Φ.source ∧ Φ y ∈ R.target ↔ y ∈ coreᶜ
    rw [hΦs, hRt]
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    have := Φ.map_source (hΦs.symm.subset h)
    rwa [hΦt] at this
  swap
  · show Φ.symm (R (coverPoint y)) = y
    rw [hRid _ hK, ← hΦ]
    exact Φ.left_inv (hΦs.symm.subset hy)
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective v
  show Φ.symm (R (frameMap b (u, s • (Circle.exp θ : ℂ)))) = _
  set t : ℝ := (timeDegree b : ℝ) * θ / (4 * π) with ht
  have hn : ‖frameDisc b (s • (Circle.exp θ : ℂ))‖ ≤ innerRadius := by
    rw [norm_frameDisc, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hs.1.le]
    exact mul_le_of_le_one_right innerRadius_pos.le hs.2.le
  rw [frameMap, hR u _ hn, discMap_exp b (by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hs.1.le]; exact hs.2), ← ht]
  have hrot : Hex.rotation ((timeDegree b : ℝ) * θ) = Hex.rotation (2 * π * t) ^ 2 := by
    rw [Hex.rotation, Hex.rotation, ← Complex.exp_nat_mul, ht]
    congr 1
    push_cast
    field_simp
    ring
  have he : ‖frameDisc b (s • (Circle.exp θ : ℂ))‖ • frameDisc b (s • (Circle.exp θ : ℂ)) =
      ((innerRadius * s) ^ 2 : ℝ) * Hex.rotation (2 * π * t) ^ 2 := by
    rw [norm_frameDisc, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hs.1.le,
      frameDisc_apply, map_smul, tubeFlip_circleExp, hrot, smul_smul, smul_smul, Complex.real_smul]
    push_cast
    ring
  rw [he, ← coverPoint_fillPoint u hs.1 hs.2 t, ← hΦ]
  refine Φ.left_inv (hΦs.symm.subset fun h => ?_)
  have hc := (fillPoint_mem_core_iff (q := (s • (u : ℂ), t)) (by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hs.1.le]; exact hs.2)).1 h
  exact smul_ne_zero hs.1.ne' (Circle.coe_ne_zero u) hc

/-- The map of the surgery. -/
def surgeryMap : PartialDiffeomorph (𝓡 3) (𝓡 3) Cover Bundle ∞ := exists_surgeryMap.choose

theorem surgeryMap_source : surgeryMap.source = (coverProj ⁻¹' knot.carrier)ᶜ :=
  exists_surgeryMap.choose_spec.1

theorem surgeryMap_target : surgeryMap.target = coreᶜ := exists_surgeryMap.choose_spec.2.1

theorem surgeryMap_frameMap (b : Bool) (u v : Circle) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    surgeryMap (frameMap b (u, s • (v : ℂ))) = discMap b (s • (u : ℂ), v) :=
  exists_surgeryMap.choose_spec.2.2.1 b u v s hs

/-- The complement of the branch circle in the surgery. -/
def surgeryInclusion : C(↥((coverProj ⁻¹' knot.carrier)ᶜ), Bundle) :=
  ⟨fun x => surgeryMap x, surgeryMap.contMDiffOn_toFun.continuousOn.comp_continuous
    continuous_subtype_val fun x => surgeryMap_source.symm.subset x.2⟩

/-- Away from the squeezed tube the map of the surgery undoes the identification. -/
theorem surgeryMap_coverPoint {y : Bundle} (hy : y ∉ core)
    (hK : coverPoint y ∉ liftPoint '' ((univ : Set Circle) ×ˢ closedBall (0 : ℂ) 1)) :
    surgeryMap (coverPoint y) = y :=
  exists_surgeryMap.choose_spec.2.2.2 y hy hK

/-- The meridian of the lift. -/
theorem exists_meridianCurve (b : Bool) :
    ∃ γ : C(Circle, ↥((coverProj ⁻¹' knot.carrier)ᶜ)),
      ∀ v, (γ v : Cover) = frameTube b (1, (2 : ℂ)⁻¹ * v) := by
  have hlt : ∀ v : Circle, ‖(2 : ℂ)⁻¹ * v‖ < 1 := fun v => by
    rw [norm_mul, Circle.norm_coe, mul_one]
    norm_num
  have hmem : ∀ v : Circle,
      frameTube b (1, (2 : ℂ)⁻¹ * v) ∈ (coverProj ⁻¹' knot.carrier)ᶜ := fun v => by
    rw [coe_frameTube]
    exact mem_preimage_carrier_compl.2 fun h0 =>
      mul_ne_zero (inv_ne_zero two_ne_zero) (Circle.coe_ne_zero v)
        ((frameMap_snd_eq_zero_iff (hlt v)).1 h0)
  exact ⟨⟨fun v => ⟨_, hmem v⟩,
    ((frameTube b).contMDiffOn_toFun.continuousOn.comp_continuous (by fun_prop) fun v =>
      (frameTube_source b).symm.subset ⟨mem_univ _, mem_ball_zero_iff.2 (hlt v)⟩).subtype_mk hmem⟩,
    fun _ => rfl⟩

/-- The values of the character and the degree on the meridian. -/
theorem bundle_values_meridian (b : Bool) (n : ℤ) (γ : C(Circle, ↥((coverProj ⁻¹' knot.carrier)ᶜ)))
    (hγ : ∀ v, (γ v : Cover) = frameTube b (1, (2 : ℂ)⁻¹ * v)) :
    bundleCharacter (chainClass (chainImage surgeryInclusion
        (Finsupp.single (circleSimplex γ) 1))) = 0 ∧
      bundleDegree n (chainClass (chainImage surgeryInclusion
        (Finsupp.single (circleSimplex γ) 1))) = timeDegree b * n := by
  have hc : ‖((2 : ℝ)⁻¹ • ((1 : Circle) : ℂ))‖ < 1 := by
    rw [norm_smul, Circle.norm_coe]
    norm_num
  set c : ℂ := (2 : ℝ)⁻¹ • ((1 : Circle) : ℂ)
  have himg : chainImage surgeryInclusion (Finsupp.single (circleSimplex γ) 1) =
      Finsupp.single (circleSimplex (surgeryInclusion.comp γ)) 1 := by
    rw [chainImage, Finsupp.mapDomain_single]
    rfl
  rw [himg]
  let θ : C(unitInterval, ℝ) := ⟨fun s => (timeDegree b : ℝ) * (s : ℝ) / 2, by fun_prop⟩
  have hL : Continuous fun s : unitInterval => proj (fillLift (c, θ s)) := by
    refine Manifold.FlatTorus.continuous_proj.comp (continuous_iff_continuousAt.2 fun s => ?_)
    exact (injective_fderiv_fillLift (q := (c, θ s)) hc).1.continuousAt.comp
      (f := fun s : unitInterval => ((c, θ s) : ℂ × ℝ)) (by fun_prop)
  let Γ : C(unitInterval, FlatTorus 3) := ⟨_, hL⟩
  have hΓ : ∀ s, toBundle (Γ s) = surgeryInclusion.comp γ (Circle.exp (2 * π * s)) := fun s => by
    show fillPoint (c, θ s) = surgeryMap (γ (Circle.exp (2 * π * s)) : Cover)
    rw [hγ, coe_frameTube, show (2 : ℂ)⁻¹ * (Circle.exp (2 * π * s) : ℂ) =
      (2 : ℝ)⁻¹ • (Circle.exp (2 * π * s) : ℂ) by simp [Complex.real_smul],
      surgeryMap_frameMap b _ _ ⟨by norm_num, by norm_num⟩, discMap_exp b hc]
    refine congrArg fillPoint (Prod.ext rfl ?_)
    show (timeDegree b : ℝ) * (s : ℝ) / 2 = (timeDegree b : ℝ) * (2 * π * (s : ℝ)) / (4 * π)
    field_simp
    ring
  obtain ⟨g, hg1, hg⟩ : ∃ g : Deck, g.1 = 0 ∧ Γ 1 = deck g (Γ 0) := by
    cases b
    · refine ⟨(0, 1), rfl, ?_⟩
      show proj (fillLift (c, θ 1)) = deck (0, 1) (proj (fillLift (c, θ 0)))
      rw [← proj_fillLift_half (q := (c, θ 0)) hc]
      simp [θ, timeDegree]
    · refine ⟨-(0, 1), by simp, ?_⟩
      show proj (fillLift (c, θ 1)) = deck (-(0, 1)) (proj (fillLift (c, θ 0)))
      have h := proj_fillLift_half (q := (c, θ 1)) hc
      rw [show θ 1 + 1 / 2 = θ 0 by simp [θ, timeDegree]; norm_num] at h
      rw [h]
      show _ = Multiplicative.ofAdd (-(0, 1) : Deck) •
        (Multiplicative.ofAdd ((0, 1) : Deck) • proj (fillLift (c, θ 1)))
      rw [smul_smul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, one_smul]
  refine ⟨(bundleCharacter_circleSimplex hΓ hg).trans hg1,
    bundleDegree_circleSimplex n hΓ θ (fun s => ?_) ?_⟩
  · show proj (fillLift (c, θ s)) 2 = _
    rfl
  · simp [θ]

/-- The point of the sign, in these coordinates. -/
def signPoint : EuclideanSpace ℝ (Fin 3) := reparam.symm Hex.signPoint

theorem reparam_signPoint : reparam signPoint = Hex.signPoint := reparam.apply_symm_apply _

theorem torusPoint_signPoint : torusPoint (proj signPoint) ≠ 0 := by
  rw [torusPoint_proj, reparam_signPoint]
  exact Hex.torusPoint_signPoint

/-- **At the point the projection of the identification keeps the standard orientation**, as it
agrees with the one of the double cover in the coordinates of `Knot.CassonGordon.Hex`. -/
theorem preservesAt_coverProj_coverPoint :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.sphereOrientation 3)
      (fun x => coverProj (coverPoint (toBundle (proj x)))) signPoint := by
  have hA : (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      reparam signPoint := by
    refine Manifold.Orientation.euclidean_preservesAt_iff_det_pos.2 ?_
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    simp [Module.Basis.toMatrix_apply, reparam.fderiv, reparam_apply]
    norm_num
  have hne := Hex.torusPoint_signPoint
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3)
      (fun x => Hex.coverProj (Hex.coverPoint (Hex.toBundle (proj x)))) (reparam signPoint) := by
    rw [reparam_signPoint]
    exact ((Hex.cutOut.contMDiff_proj 2).mdifferentiableAt (by simp)).comp Hex.signPoint
      ((Hex.isLocalDiffeomorphAt_coverChart hne).contMDiffAt.mdifferentiableAt (by simp))
  have hcomp := Manifold.Orientation.PreservesAt.comp
    (by rw [reparam_signPoint]; exact Hex.preservesAt_coverProj_coverPoint :
      (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.sphereOrientation 3)
        (fun x => Hex.coverProj (Hex.coverPoint (Hex.toBundle (proj x)))) (reparam signPoint))
    hA hd reparam.differentiableAt.mdifferentiableAt
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_ne.preimage continuous_torusPoint_proj).mem_nhds torusPoint_signPoint]
    with x hx
  refine Subtype.ext ?_
  show (Hex.coverLift (proj (reparam x)) : EuclideanSpace ℝ (Fin 4) × ℂ).1 =
    (coverLift (proj x) : EuclideanSpace ℝ (Fin 4) × ℂ).1
  rw [coe_coverLift hx, Hex.coe_coverLift (by rw [← torusPoint_proj]; exact hx)]
  simp only [coverVal, Hex.coverVal, tripleZ_proj, tripleW_proj]

theorem toBundle_signPoint_notMem_core : toBundle (proj signPoint) ∉ core :=
  fun h => torusPoint_signPoint (toBundle_mem_core.1 h)

theorem coverPoint_signPoint_notMem_tube :
    coverPoint (toBundle (proj signPoint)) ∉
      liftPoint '' ((univ : Set Circle) ×ˢ closedBall (0 : ℂ) 1) := by
  rintro ⟨q, ⟨-, hq⟩, he⟩
  have hq2 : ‖q.2‖ < 3 / 2 := (mem_closedBall_zero_iff.1 hq).trans_lt (by norm_num)
  have h := congrArg (fun x : Cover => Hex.sndC (x : EuclideanSpace ℝ (Fin 4) × ℂ).1) he
  rw [coverPoint_toBundle] at h
  simp only [coe_liftPoint hq2, coe_coverLift torusPoint_signPoint, liftVal, coverVal,
    Hex.unitPoint,
    Hex.sndC_point, tripleW_proj, reparam_signPoint, Hex.tripleW_proj, Hex.tripleWLift,
    Hex.torusCoord_signPoint, Hex.weierstrassP_signPoint, mul_zero] at h
  have hw : liftW ((q.1 : ℂ), q.2) ≠ 0 := liftW_ne_zero (Circle.coe_ne_zero _)
    (liftEta_mem (Circle.norm_coe _) hq2)
  exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.2 (Hex.scale_pos (.inr hw)).ne')) hw h

theorem isConnected_preimage_carrier_compl :
    IsConnected ((coverProj ⁻¹' knot.carrier)ᶜ : Set Cover) :=
  cutOut.isConnected_preimage_compl 3

/-- **The map of the surgery carries the lifted orientation to the standard one.** -/
theorem preservesAt_surgeryMap {o : Manifold.Orientation (𝓡 3) Cover}
    (h : IsSmoothCyclicBranchedCover 3 knot o coverProj)
    {oN : Manifold.Orientation (𝓡 3) Bundle}
    (hN : (Manifold.FlatTorus.orientation 3).Preserves oN toBundle) :
    ∀ x ∈ surgeryMap.source, o.PreservesAt oN surgeryMap x := by
  set y₀ := toBundle (proj signPoint)
  have hy : y₀ ∉ core := toBundle_signPoint_notMem_core
  have hK := coverPoint_signPoint_notMem_tube
  have hproj := Manifold.FlatTorus.preserves_proj 3 signPoint
  have hprojd : MDifferentiableAt (𝓡 3) (𝓡 3) (proj : _ → FlatTorus 3) signPoint :=
    (Manifold.FlatTorus.contMDiff_proj (1 : WithTop ℕ∞)).mdifferentiableAt (by simp)
  have hj : (Manifold.Orientation.euclidean 3).PreservesAt oN (toBundle ∘ proj) signPoint :=
    (hN _).comp hproj (contMDiff_toBundle.mdifferentiableAt (by simp)) hprojd
  have hcd : MDifferentiableAt (𝓡 3) (𝓡 3) coverPoint y₀ :=
    (isLocalDiffeomorphAt_coverPoint hy).contMDiffAt.mdifferentiableAt (by simp)
  have hpd : MDifferentiableAt (𝓡 3) (𝓡 3) coverProj (coverPoint y₀) :=
    (cutOut.contMDiff_proj 3).mdifferentiableAt (by simp)
  have hg : oN.PreservesAt (Manifold.sphereOrientation 3) (coverProj ∘ coverPoint) y₀ :=
    Manifold.Orientation.PreservesAt.of_comp_right (j := toBundle ∘ proj) (w := signPoint)
      (ψ := coverProj ∘ coverPoint) hj preservesAt_coverProj_coverPoint
      (hpd.comp y₀ hcd) ((contMDiff_toBundle.mdifferentiableAt (by simp)).comp signPoint hprojd)
  have hmem : coverPoint y₀ ∈ surgeryMap.source := by
    rw [surgeryMap_source, mem_preimage_carrier_compl]
    exact coverPoint_snd_ne_zero hy
  have hoff : coverProj (coverPoint y₀) ∉ knot.carrier := by
    intro h'
    exact coverPoint_snd_ne_zero hy ((cutOut.proj_mem_carrier_iff 3 _).1 h')
  have hc : oN.PreservesAt o coverPoint y₀ :=
    Manifold.Orientation.PreservesAt.of_comp_left (h.2.2.2 _ hoff) hg hpd hcd
  have hclosed : IsClosed (liftPoint '' ((univ : Set Circle) ×ˢ closedBall (0 : ℂ) 1)) := by
    refine ((isCompact_univ.prod (isCompact_closedBall _ _)).image_of_continuousOn ?_).isClosed
    rw [← coe_liftTube]
    exact liftTube.contMDiffOn_toFun.continuousOn.mono fun q hq =>
      mem_liftTube_source ((mem_closedBall_zero_iff.1 hq.2).trans_lt (by norm_num))
  have hid : (id : Bundle → Bundle) =ᶠ[𝓝 y₀] surgeryMap ∘ coverPoint := by
    filter_upwards [isClosed_core.isOpen_compl.mem_nhds hy,
      hcd.continuousAt.preimage_mem_nhds (hclosed.isOpen_compl.mem_nhds hK)] with y h1 h2
    exact (surgeryMap_coverPoint h1 h2).symm
  have hψ : o.PreservesAt oN surgeryMap (coverPoint y₀) :=
    Manifold.Orientation.PreservesAt.of_comp_right hc
      ((Manifold.Orientation.preservesAt_id oN y₀).congr_of_eventuallyEq hid)
      (surgeryMap.mdifferentiableAt (by simp) hmem) hcd
  intro x hx
  exact Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected surgeryMap.open_source
    (surgeryMap_source.symm ▸ isConnected_preimage_carrier_compl.isPreconnected)
    (surgeryMap.contMDiffOn_toFun.of_le (by simp))
    (fun x hx => (surgeryMap.isLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ hx).bijective_mfderiv (by simp))
    hmem hψ hx

/-- **The half-turn bundle is the zero surgery along the lift.** -/
theorem exists_surgeryModel {o : Manifold.Orientation (𝓡 3) Cover}
    (h : IsSmoothCyclicBranchedCover 3 knot o coverProj)
    {oN : Manifold.Orientation (𝓡 3) Bundle}
    (hN : (Manifold.FlatTorus.orientation 3).Preserves oN toBundle) :
    ∃ (μ : integralH1 Bundle) (n : ℤ),
      IsLiftMeridian knot o coverProj oN surgeryInclusion μ ∧
        bundleCharacter μ = 0 ∧ bundleDegree n μ = 1 := by
  obtain ⟨b, hν⟩ := exists_isZeroFramedTube h
  obtain ⟨γ, hγ⟩ := exists_meridianCurve b
  obtain ⟨hchar, hdeg⟩ := bundle_values_meridian b (timeDegree b) γ hγ
  refine ⟨_, timeDegree b, ⟨⟨3, three_pos, h⟩, frameTube b, surgeryMap, γ, hν,
    ⟨inferInstance, inferInstance, surgeryMap_source, discTube b, discTube_source b, ?_,
      preservesAt_surgeryMap h hN, fun u v s hs => ?_⟩, fun _ => rfl, hγ, rfl⟩, hchar,
    hdeg.trans (timeDegree_mul_self b)⟩
  · rw [surgeryMap_target, image_discTube_zero]
  · rw [coe_frameTube, coe_discTube]
    exact surgeryMap_frameMap b u v hs

/-- **A nonzero character of the cover.** -/
theorem exists_coverCharacter {o : Manifold.Orientation (𝓡 3) Cover}
    (h : IsSmoothCyclicBranchedCover 3 knot o coverProj) {oN : Manifold.Orientation (𝓡 3) Bundle}
    {μ : integralH1 Bundle} (hN : IsLiftMeridian knot o coverProj oN surgeryInclusion μ)
    (hμ : bundleCharacter μ = 0) :
    ∃ χ : integralH1 Cover →+ ZMod 2, χ ≠ 0 ∧
      ∀ x, χ (integralH1.map ⟨Subtype.val, continuous_subtype_val⟩ x) =
        bundleCharacter (integralH1.map surgeryInclusion x) := by
  obtain ⟨Φ, hΦμ, hΦ⟩ := h.exists_addEquiv_zeroSurgery hN
  let χ : integralH1 Cover →+ ZMod 2 :=
    bundleCharacter.comp (Φ.symm.toAddMonoidHom.comp (AddMonoidHom.inl _ _))
  have hsplit : ∀ z, χ (Φ z).1 = bundleCharacter z := fun z => by
    have hz : ((Φ z).1, (0 : ℤ)) = Φ (z - (Φ z).2 • μ) := by
      rw [map_sub, map_zsmul, hΦμ]
      exact Prod.ext (by simp [zsmul_zero]) (by simp)
    show bundleCharacter (Φ.symm ((Φ z).1, 0)) = _
    rw [hz, Φ.symm_apply_apply, map_sub, map_zsmul, hμ, smul_zero, sub_zero]
  refine ⟨χ, fun h0 => ?_, fun x => ?_⟩
  · obtain ⟨z, hz⟩ := exists_bundleCharacter_eq_one
    have := hsplit z
    rw [h0, hz] at this
    exact zero_ne_one this
  · rw [← hΦ x, hsplit]

/-- **The triple cover of the trefoil has a nonzero character with vanishing `τ`.** -/
theorem exists_hasZero_character : ∃ (o : Manifold.Orientation (𝓡 3) Cover)
    (χ : integralH1 Cover →+ ZMod 2), IsSmoothCyclicBranchedCover 3 knot o coverProj ∧ χ ≠ 0 ∧
      HasZeroCassonGordonTau knot o coverProj χ := by
  obtain ⟨o, h⟩ := cutOut.exists_isSmoothCyclicBranchedCover_proj 3
  obtain ⟨oN, hN⟩ := exists_orientation_bundle
  obtain ⟨μ, n, hμN, hchar, hdeg⟩ := exists_surgeryModel h hN
  obtain ⟨χ, hχ, hres⟩ := exists_coverCharacter h hμN hchar
  refine ⟨o, χ, h, hχ, hasZero_of_reversing_symmetry Nat.prime_three.isPrimePow
    Nat.prime_two.isPrimePow h { carrier := Bundle, orientation := oN } hμN mirror
    (preserves_neg_mirror hN) (bundlePair_mem n) hdeg (fun c hc => ?_)
    (fun c hc => linearCombination_mirror n hc) isCocycleCover_bundleLabel flow flow_zero
    (fun q => ?_) (g₀ := (1, 0)) (by simp) (pairCochain_track n)⟩
  · have hfc : singularChainBoundary Bundle 1 (singularChainPush 1 surgeryInclusion c) = 0 := by
      rw [singularChainBoundary_singularChainPush, hc, map_zero]
    show Finsupp.linearCombination ℤ (bundlePair n)
      (chainImage ((ContinuousMap.id Bundle).comp surgeryInclusion) c) = _
    rw [ContinuousMap.id_comp]
    refine (linearCombination_bundlePair n hfc).trans (Prod.ext ?_ rfl)
    show bundleCharacter (chainClass (chainImage surgeryInclusion c)) = χ (chainClass _)
    rw [← map_chainClass_eq _ hc, ← map_chainClass_eq _ hc]
    exact (hres _).symm
  · show toBundle (flow (1, q)) = toBundle q
    rw [flow_one]
    exact toBundle_eq_iff.2 ⟨(1, 0), rfl⟩

end FurtherTheory.CassonGordonTau.Triple
