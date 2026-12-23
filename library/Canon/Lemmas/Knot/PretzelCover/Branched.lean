/-
The glued space is a double cover of the 3-sphere branched along the branch set.
-/
import Canon.Lemmas.BranchedCover.Involution
import Canon.Lemmas.Knot.BranchedCoverUnique
import Canon.Lemmas.Knot.PretzelCover.Cover
import Canon.Manifold3.BranchedCover
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Topology.Covering.AddCircle

/-!
# The double branched cover of a pretzel knot

Round its fixed points the involution of the glued space is a half turn of tubes: on the outer
piece over the equator less the three centres, in the solid tori over their real diameters.  So
the covering map is a double covering branched along the branch set.

## Main results

* `Knot.PretzelCover.isDoubleBranchedCover_cover`.
* `Knot.PretzelCover.nonempty_homeomorph_space`: every double cover of the 3-sphere branched
  along a knot isotopic to one on the branch set is homeomorphic to the glued space.
-/

open Real Metric Set Topology
open Knot.TwoBridgeCover (circle_re_sq_add_im_sq)
open scoped ComplexConjugate Manifold

noncomputable section

namespace Knot.PretzelCover

/-- The half circle about one, parametrised by the line. -/
def arc (t : ℝ) : Circle := Circle.exp (arctan t)

theorem arc_neg (t : ℝ) : arc (-t) = (arc t)⁻¹ := by
  rw [arc, arc, arctan_neg, Circle.exp_neg]

theorem arc_zero : arc 0 = 1 := by simp [arc]

theorem isOpenEmbedding_arc : IsOpenEmbedding arc := by
  have ha : IsOpenEmbedding arctan := by
    have h : arctan = Subtype.val ∘ tanOrderIso.symm := rfl
    rw [h]
    exact isOpen_Ioo.isOpenEmbedding_subtypeVal.comp tanOrderIso.symm.toHomeomorph.isOpenEmbedding
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (Circle.exp.continuous.comp continuous_arctan) ?_
    (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.comp ha.isOpenMap)
  intro s t h
  have hs := arctan_mem_Ioo s
  have ht := arctan_mem_Ioo t
  have h1 := congrArg (fun u : Circle => Complex.arg (u : ℂ)) h
  simp only [arc] at h1
  rw [Circle.arg_exp (by linarith [hs.1, pi_pos]) (by linarith [hs.2, pi_pos]),
    Circle.arg_exp (by linarith [ht.1, pi_pos]) (by linarith [ht.2, pi_pos])] at h1
  exact arctan_injective h1

theorem eq_one_or_of_inv_eq {u : Circle} (h : u⁻¹ = u) : (u : ℂ).im = 0 := by
  have := congrArg (fun z : Circle => (z : ℂ).im) h
  simp only [Circle.coe_inv_eq_conj, Complex.conj_im] at this
  linarith

/-- The band of the sphere over the equator. -/
def bandHomeo : Circle × ℝ ≃ₜ {q : sphereTwo // (q : ℂ × ℝ).1 ≠ 0} where
  toFun x := ⟨⟨(((√(1 + x.2 ^ 2))⁻¹ : ℝ) * (x.1 : ℂ), x.2 / √(1 + x.2 ^ 2)), by
    show ‖((√(1 + x.2 ^ 2))⁻¹ : ℝ) * (x.1 : ℂ)‖ ^ 2 + (x.2 / √(1 + x.2 ^ 2)) ^ 2 = 1
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      div_pow, sq_sqrt (by positivity)]
    field_simp⟩, mul_ne_zero (Complex.ofReal_ne_zero.2 (by positivity)) (Circle.coe_ne_zero _)⟩
  invFun q := (direction q.1.1.1 q.2, q.1.1.2 / ‖q.1.1.1‖)
  left_inv x := by
    have hp : (0 : ℝ) < (√(1 + x.2 ^ 2))⁻¹ := by positivity
    have hn : ‖(((√(1 + x.2 ^ 2))⁻¹ : ℝ) : ℂ) * (x.1 : ℂ)‖ = (√(1 + x.2 ^ 2))⁻¹ := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hp.le]
    refine Prod.ext (Circle.ext ?_) ?_
    · show _ / ((‖_‖ : ℝ) : ℂ) = (x.1 : ℂ)
      rw [hn]
      exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hp.ne')
    · show x.2 / √(1 + x.2 ^ 2) / ‖_‖ = x.2
      rw [hn]
      field_simp
  right_inv q := by
    obtain ⟨⟨⟨ζ, s⟩, hq⟩, hne⟩ := q
    have hn : 0 < ‖ζ‖ := norm_pos_iff.2 hne
    have h1 : √(1 + (s / ‖ζ‖) ^ 2) = ‖ζ‖⁻¹ := by
      have hq' : ‖ζ‖ ^ 2 + s ^ 2 = 1 := hq
      rw [show 1 + (s / ‖ζ‖) ^ 2 = ‖ζ‖⁻¹ ^ 2 by field_simp; linarith, sqrt_sq (by positivity)]
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
    · show (((√(1 + (s / ‖ζ‖) ^ 2))⁻¹ : ℝ) : ℂ) * (ζ / (‖ζ‖ : ℂ)) = ζ
      rw [h1, inv_inv, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hn.ne')]
    · show s / ‖ζ‖ / √(1 + (s / ‖ζ‖) ^ 2) = s
      rw [h1]
      field_simp
  continuous_toFun := by
    have h : ∀ x : Circle × ℝ, √(1 + x.2 ^ 2) ≠ 0 := fun x => by positivity
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
    · exact (Complex.continuous_ofReal.comp ((Continuous.sqrt (by fun_prop)).inv₀ h)).mul
        (continuous_subtype_val.comp continuous_fst)
    · exact continuous_snd.div (by fun_prop) h
  continuous_invFun := by
    have hζ : Continuous fun q : {q : sphereTwo // (q : ℂ × ℝ).1 ≠ 0} => q.1.1.1 := by fun_prop
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_
    · exact hζ.div (Complex.continuous_ofReal.comp hζ.norm) fun q =>
        Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 q.2)
    · exact Continuous.div (by fun_prop) hζ.norm fun q => norm_ne_zero_iff.2 q.2

variable {σ : ℝ} {p : Fin 3 → ℤ} (hσ : 0 < σ) (hσ1 : σ < 1)

/-- The equator less the three centres. -/
def openEquator : Set Circle := {ζ | ∀ i, ζ ≠ bandDirection i}

theorem isOpen_openEquator : IsOpen openEquator := by
  simp only [openEquator, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_ne

include hσ hσ1

/-- A tube round the fixed points of the outer piece over the equator. -/
theorem exists_outer_tube {x : sphereTwo × Circle} (hx : x ∈ outerSet σ)
    (hfix : outerFlip x = x) :
    ∃ Φ : openEquator × ℂ → space σ p, IsOpenEmbedding Φ ∧
      (∀ q, sheetSwap σ p (Φ q) = Φ (q.1, -q.2)) ∧
      ∃ q₀, Φ q₀ = outerChart σ p ⟨x, hx⟩ := by
  have hu : x.2⁻¹ = x.2 := congrArg Prod.snd hfix
  have hs : (x.1 : ℂ × ℝ).2 = 0 := by
    have := congrArg (fun q : sphereTwo × Circle => (q.1 : ℂ × ℝ).2) hfix
    simp only [outerFlip] at this
    linarith
  let swapCoord : openEquator × ℂ ≃ₜ (openEquator × ℝ) × ℝ :=
    ((Homeomorph.refl _).prodCongr Complex.equivRealProdCLM.toHomeomorph).trans
      (Homeomorph.prodAssoc _ _ _).symm
  let f : openEquator × ℂ → sphereTwo × Circle := fun q =>
    ((bandHomeo ((q.1 : Circle), q.2.re)).1, x.2 * arc q.2.im)
  have hf : IsOpenEmbedding f := by
    have h1 : IsOpenEmbedding fun y : openEquator × ℝ => (bandHomeo ((y.1 : Circle), y.2)).1 := by
      have hopen : IsOpen {q : sphereTwo | (q : ℂ × ℝ).1 ≠ 0} :=
        isOpen_ne.preimage (f := fun q : sphereTwo => (q : ℂ × ℝ).1) (by fun_prop)
      exact hopen.isOpenEmbedding_subtypeVal.comp (bandHomeo.isOpenEmbedding.comp
        (isOpen_openEquator.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id))
    exact (h1.prodMap ((Homeomorph.mulLeft x.2).isOpenEmbedding.comp isOpenEmbedding_arc)).comp
      swapCoord.isOpenEmbedding
  have hopen : IsOpen (outerSet σ) := by
    simp only [outerSet, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_ne.preimage ((continuous_discRadius hσ hσ1 i).comp continuous_fst)
  have hmem : ∀ q, f q ∈ outerSet σ := fun q i h => by
    have h1 := (discRadius_eq_zero_iff hσ hσ1 i (f q).1.2).1 h
    refine q.1.2 i ?_
    have h2 : bandHomeo ((q.1 : Circle), q.2.re) = bandHomeo (bandDirection i, 0) := by
      refine Subtype.ext (Subtype.ext (h1.trans ?_))
      simp [bandHomeo, disc, discLongitude, bandDirection]
    exact congrArg Prod.fst (bandHomeo.injective h2)
  refine ⟨fun q => outerChart σ p ⟨f q, hmem q⟩, (isOpenEmbedding_outerChart hσ hσ1).comp
    (IsOpenEmbedding.of_comp _ hopen.isOpenEmbedding_subtypeVal hf), fun q => ?_, ?_⟩
  · refine Subtype.ext ((swapSheets_outerEmb (f q)).trans (congrArg _ ?_))
    refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_
    · simp [f, outerFlip, bandHomeo]
    · simp [f, outerFlip, bandHomeo, neg_div]
    · show (x.2 * arc q.2.im)⁻¹ = x.2 * arc (-q.2).im
      rw [Complex.neg_im, arc_neg, mul_inv, hu]
  · have hn : ‖(x.1 : ℂ × ℝ).1‖ = 1 := by
      have h : ‖(x.1 : ℂ × ℝ).1‖ ^ 2 + (x.1 : ℂ × ℝ).2 ^ 2 = 1 := x.1.2
      rw [hs] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by linarith)
    have hζ : (⟨(x.1 : ℂ × ℝ).1, mem_sphere_zero_iff_norm.2 hn⟩ : Circle) ∈ openEquator :=
      fun i h => by
        refine hx i ((discRadius_eq_zero_iff hσ hσ1 i x.1.2).2 (Prod.ext ?_ ?_))
        · have h' : (x.1 : ℂ × ℝ).1 = (bandDirection i : ℂ) := congrArg Subtype.val h
          rw [h']
          simp [disc, discLongitude, bandDirection]
        · simp [disc, hs]
    refine ⟨(⟨_, hζ⟩, 0), congrArg (outerChart σ p) (Subtype.ext (Prod.ext (Subtype.ext ?_) ?_))⟩
    · refine Prod.ext ?_ ?_
      · simp [f, bandHomeo]
      · simp [f, bandHomeo, hs]
    · simp [f, arc_zero]

/-- A tube round the fixed points of a solid torus. -/
theorem exists_inner_tube (i : Fin 3) {y : ℂ × Circle} (hy : y ∈ tubeSet)
    (hfix : (conj y.1, y.2⁻¹) = y) :
    ∃ Φ : ℝ × ℂ → space σ p, IsOpenEmbedding Φ ∧
      (∀ q, sheetSwap σ p (Φ q) = Φ (q.1, -q.2)) ∧
      ∃ q₀, Φ q₀ = tubeChart σ p i ⟨y, hy⟩ := by
  have hu : y.2⁻¹ = y.2 := congrArg Prod.snd hfix
  let coord : ℝ × ℂ ≃ₜ ℂ × ℝ :=
    (((Homeomorph.refl ℝ).prodCongr Complex.equivRealProdCLM.toHomeomorph).trans
      (Homeomorph.prodAssoc _ _ _).symm).trans
      (Complex.equivRealProdCLM.symm.toHomeomorph.prodCongr (Homeomorph.refl ℝ))
  have hcoord : ∀ (t : ℝ) (z : ℂ), coord (t, z) = (⟨t, z.re⟩, z.im) := fun _ _ => rfl
  let f : ℝ × ℂ → ℂ × Circle := fun q =>
    ((Homeomorph.unitBall (coord q).1 : ℂ), y.2 * arc (coord q).2)
  have hf : IsOpenEmbedding f :=
    ((isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding).prodMap
      ((Homeomorph.mulLeft y.2).isOpenEmbedding.comp isOpenEmbedding_arc)).comp coord.isOpenEmbedding
  have hmem : ∀ q, f q ∈ tubeSet := fun q =>
    mem_ball_zero_iff.1 (Homeomorph.unitBall (coord q).1).2
  have hopen : IsOpen tubeSet := isOpen_lt (by fun_prop) continuous_const
  refine ⟨fun q => tubeChart σ p i ⟨f q, hmem q⟩, (isOpenEmbedding_tubeChart hσ hσ1 i).comp
    (IsOpenEmbedding.of_comp _ hopen.isOpenEmbedding_subtypeVal hf), fun q => ?_, ?_⟩
  · refine Subtype.ext ((swapSheets_tubeEmb i (f q)).trans (congrArg _ ?_))
    have hc : (coord (q.1, -q.2)).1 = conj (coord q).1 ∧ (coord (q.1, -q.2)).2 = -(coord q).2 :=
      ⟨Complex.ext rfl rfl, rfl⟩
    refine Prod.ext ?_ ?_
    · show conj (Homeomorph.unitBall (coord q).1 : ℂ) = Homeomorph.unitBall (coord (q.1, -q.2)).1
      rw [hc.1, Homeomorph.unitBall_apply_coe, Homeomorph.unitBall_apply_coe,
        OpenPartialHomeomorph.univUnitBall_apply, OpenPartialHomeomorph.univUnitBall_apply, RCLike.norm_conj,
        Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]
    · show (y.2 * arc (coord q).2)⁻¹ = y.2 * arc (coord (q.1, -q.2)).2
      rw [hc.2, arc_neg, mul_inv, hu]
  · have him : y.1.im = 0 := Complex.conj_eq_iff_im.1 (congrArg Prod.fst hfix)
    set w := Homeomorph.unitBall.symm (⟨y.1, mem_ball_zero_iff.2 hy⟩ : ball (0 : ℂ) 1)
    have hw : (Homeomorph.unitBall w : ℂ) = y.1 :=
      congrArg Subtype.val (Homeomorph.unitBall.apply_symm_apply _)
    have hwim : w.im = 0 := by
      have h := congrArg Complex.im hw
      rw [Homeomorph.unitBall_apply_coe, OpenPartialHomeomorph.univUnitBall_apply, Complex.smul_im, him, smul_eq_mul, mul_eq_zero] at h
      exact h.resolve_left (by positivity)
    have hcw : coord (w.re, 0) = (w, 0) := by
      rw [hcoord]
      refine Prod.ext (Complex.ext rfl ?_) rfl
      simp [hwim]
    refine ⟨(w.re, 0), congrArg (tubeChart σ p i) (Subtype.ext ?_)⟩
    show f (w.re, 0) = y
    simp [f, hcw, hw, arc_zero]

/-- **The glued space is a double cover branched along the branch set.** -/
theorem isDoubleBranchedCover_cover :
    Manifold3.IsDoubleBranchedCover (cover hσ hσ1 p) (Subtype.val ⁻¹' branchSet σ p) := by
  have : CompactSpace (space σ p) := isCompact_iff_compactSpace.1 (isCompact_space hσ hσ1)
  have hq : IsQuotientMap (cover hσ hσ1 p) :=
    (continuous_cover hσ hσ1).isClosedMap.isQuotientMap (continuous_cover hσ hσ1)
      (surjective_cover hσ hσ1)
  have hτ := continuous_sheetSwap σ p
  have hττ := sheetSwap_sheetSwap σ p
  have hfib := cover_eq_iff (p := p) hσ hσ1
  have himg : cover hσ hσ1 p '' {e | sheetSwap σ p e = e} = Subtype.val ⁻¹' branchSet σ p := by
    rw [← image_cover_fixed hσ hσ1, preimage_image_eq _ Subtype.val_injective]
  rw [← himg]
  refine ⟨fun x hx => BranchedCover.isEvenlyCovered_of_involution hq hτ hττ hfib hx,
    fun b hb => (BranchedCover.exists_charts_sq_iff_polarDouble _ _ b).1 ?_⟩
  obtain ⟨e, he, rfl⟩ := hb
  obtain ⟨a, rfl⟩ := surjective_piece hσ hσ1 e
  rcases a with x | ⟨i, x⟩
  · obtain ⟨Φ, hΦ, hΦτ, q₀, hq₀⟩ := exists_outer_tube (p := p) hσ hσ1
      (outerPart_subset_outerSet x.2)
      (congrArg Subtype.val (piece_inl_inj ((sheetSwap_piece _).symm.trans he)))
    have hY : ∀ ζ : openEquator, ∃ a : OpenPartialHomeomorph openEquator ℝ, ζ ∈ a.source :=
      fun ζ => by
        obtain ⟨a, ha⟩ := BranchedCover.exists_chart_circle ζ.1
        have : Nonempty openEquator := ⟨ζ⟩
        exact ⟨(isOpen_openEquator.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans a,
          by simpa using ha⟩
    have h := BranchedCover.exists_charts_sq_of_involution_at hY hq hτ hττ hfib hΦ hΦτ
      (q₀ := q₀) (by rw [hq₀]; exact he)
    rwa [hq₀] at h
  · have hx := (piece_inr_inj ((sheetSwap_piece _).symm.trans he)).2
    obtain ⟨Φ, hΦ, hΦτ, q₀, hq₀⟩ := exists_inner_tube (p := p) hσ hσ1 i
      (halfPoint_mem_tubeSet x) (by
        conv_rhs => rw [← hx]
        exact Prod.ext (by simp [halfPoint, map_div₀, Complex.conj_ofNat]) rfl)
    have h := BranchedCover.exists_charts_sq_of_involution_at
      (fun y => ⟨OpenPartialHomeomorph.refl ℝ, mem_univ y⟩) hq hτ hττ hfib hΦ hΦτ
      (q₀ := q₀) (by rw [hq₀]; exact he)
    rwa [hq₀] at h

/-- **The glued space is the double branched cover of every knot isotopic to one on the branch
set.** -/
theorem nonempty_homeomorph_space
    {L K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hL : Subtype.val '' L.carrier = branchSet σ p) (hLK : L.IsotopicB K) {M : Type*}
    [TopologicalSpace M] {q : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hq : Manifold3.IsDoubleBranchedCover q K.carrier) : Nonempty (space σ p ≃ₜ M) := by
  refine Link.nonempty_homeomorph_of_isDoubleBranchedCover_of_isotopic
    (p := cover hσ hσ1 p) hLK ?_ hq
  rw [← preimage_image_eq L.carrier Subtype.val_injective, hL]
  exact isDoubleBranchedCover_cover hσ hσ1

end Knot.PretzelCover
