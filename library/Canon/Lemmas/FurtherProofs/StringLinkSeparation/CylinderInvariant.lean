/-
Milnor invariants of string links in the box and in the cylinder.
-/
import Canon.Lemmas.FurtherProofs.StringLinkSeparation.MilnorClassification

/-!
# Milnor invariants in the box and in the cylinder

A string link in the box `[0, 1] × [-1, 1] × [0, 1]`, turned upside down and carried to the
cylinder over the disc, is a smooth string link.  Its invariants without repeated indices, for the
arcs to which the segments from the base point of the box are carried, are those of the string
link in the box.

## Main results

* `FurtherProofs.StringLinkSeparation.isSmoothStringLink_toCylinder`: the smooth string link.
* `FurtherProofs.StringLinkSeparation.isMilnorInvariant_toCylinder_iff`: its invariants.
* `FurtherProofs.StringLinkSeparation.exists_meridian_loops`: its meridians.
-/

open Set Metric unitInterval
open DiscStringLink (centres IsArcSystem IsSmoothStringLink puncturedDisc)
open LinkHomotopy (Config)
open scoped ContDiff

noncomputable section

namespace FurtherProofs.StringLinkSeparation

variable {n : ℕ} {p : Fin n → ℝ} {L : TangleB n 0}

/-- The linear part of the map of the box to the cylinder. -/
def toCylinderCLM : ℝ × ℝ × ℝ →L[ℝ] ℂ × ℝ :=
  (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    (((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (-(1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))).prod
    (-(ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

/-- The map of the box to the cylinder is affine. -/
theorem toCylinder_eq (w : ℝ × ℝ × ℝ) :
    toCylinder w = toCylinderCLM w + toCylinder 0 := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · simp [toCylinder, toCylinderCLM]
    ring
  · simp [toCylinder, toCylinderCLM]
    ring
  · simp [toCylinder, toCylinderCLM]
    ring

/-- The affine map is that of the family that ends in the pinching map. -/
theorem toCylinder_eq_pinch (w : ℝ × ℝ × ℝ) :
    toCylinder w = (pinch 0 w.1 w.2.1, 1 - w.2.2) :=
  Prod.ext (Complex.ext (by simp [toCylinder, pinch]) (by simp [toCylinder, pinch])) rfl

/-- The linear part is injective. -/
theorem toCylinderCLM_injective : Function.Injective toCylinderCLM := by
  refine (injective_iff_map_eq_zero _).2 fun w h => ?_
  have h1 := congrArg (fun z : ℂ × ℝ => z.1.re) h
  have h2 := congrArg (fun z : ℂ × ℝ => z.1.im) h
  have h3 := congrArg Prod.snd h
  simp [toCylinderCLM] at h1 h2 h3
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- **A string link of the box is carried to a smooth string link of the cylinder.** -/
theorem isSmoothStringLink_toCylinder (hL : L.IsStringLink p) (hh : L.height = 1) :
    IsSmoothStringLink (centres (foot hL.point_injective hL.point_mem))
      fun i s => toCylinder (L.arc i s) := by
  have heq : ∀ i, (fun s => toCylinder (L.arc i s)) =
      fun s => toCylinderCLM (L.arc i s) + toCylinder 0 := fun i => funext fun s => toCylinder_eq _
  have hder : ∀ i (s : ℝ), HasDerivAt (fun s => toCylinder (L.arc i s))
      (toCylinderCLM (deriv (L.arc i) s)) s := fun i s => by
    rw [heq]
    exact (toCylinderCLM.hasFDerivAt.comp_hasDerivAt s
      ((L.arc_contDiff i).differentiable (by simp) s).hasDerivAt).add_const _
  refine ⟨fun i => ?_, fun i s hs => ?_, fun i => ⟨?_, ?_⟩, fun i s hs => ⟨?_, ?_⟩,
    fun i j s hs s' hs' h => ?_⟩
  · show ContDiffOn ℝ ∞ (fun s => toCylinder (L.arc i s)) _
    rw [heq]
    exact ((toCylinderCLM.contDiff.comp (L.arc_contDiff i)).add contDiff_const).contDiffOn
  · show derivWithin (fun s => toCylinder (L.arc i s)) _ s ≠ 0
    rw [(hder i s).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
    exact fun h => L.arc_deriv_ne_zero i s hs (toCylinderCLM_injective (h.trans (map_zero _).symm))
  · show toCylinder (L.arc i 0) = _
    rw [(hL.2 i).1, centres_foot]
    exact Prod.ext (Complex.ext (by simp [toCylinder]) (by simp [toCylinder])) (by
      simp [toCylinder, hh])
  · show toCylinder (L.arc i 1) = _
    rw [(hL.2 i).2, centres_foot]
    exact Prod.ext (Complex.ext (by simp [toCylinder]) (by simp [toCylinder])) (by
      simp [toCylinder])
  · have h := arc_mem hL i (Ioo_subset_Icc_self hs)
    have h1 := norm_pinch_lt (s := 0) ⟨le_rfl, zero_le_one⟩ h.1 h.2
    exact mem_ball_zero_iff.2
      ((congrArg (fun z : ℂ × ℝ => ‖z.1‖) (toCylinder_eq_pinch (L.arc i s))).trans_lt h1)
  · obtain ⟨-, -, -, -, h5, h6⟩ := L.arc_mem_openBox i s hs
    rw [hh] at h6
    exact ⟨sub_pos.2 h6, sub_lt_self 1 h5⟩
  · have h' : toCylinder (L.arc i s) = toCylinder (L.arc j s') := h
    rw [toCylinder_eq, toCylinder_eq (L.arc j s'), add_left_inj] at h'
    exact L.arc_injective i j s hs s' hs' (toCylinderCLM_injective h')

open LinkHomotopy in
/-- **The invariants of the box are those of the cylinder.** -/
theorem isMilnorInvariant_toCylinder_iff (hL : L.IsStringLink p) (hh : L.height = 1)
    {J : List (Fin n)} {j : Fin n} (hJ : (J ++ [j]).Nodup) (μ : ℤ) :
    DiscStringLink.IsMilnorInvariant (centres (foot hL.point_injective hL.point_mem))
        (basePt hL.point_injective hL.point_mem) (fun i => footArc (p i))
        (fun i s => toCylinder (L.arc i s)) J j μ ↔
      hL.IsMilnorInvariant J j μ := by
  have hS := isSmoothStringLink_toCylinder hL hh
  have ha : IsArcSystem (centres (foot hL.point_injective hL.point_mem))
      (basePt hL.point_injective hL.point_mem) fun i => footArc (p i) := isArcSystem_footArc
  have hb : ‖(basePt hL.point_injective hL.point_mem : ℂ)‖ = 1 := by
    show ‖pinch 1 (1 / 2) (-1)‖ = 1
    rw [pinch_base, Complex.norm_I]
  have hp : ∀ i, ‖centres (foot hL.point_injective hL.point_mem) i‖ < 1 :=
    fun i => (ha.2.1 i).2 ▸ ha.2.2.2.1 i 1 one_ne_zero
  obtain ⟨e, he⟩ := Plane.exists_isMeridianHom ha
  have key : ∀ {μ μ' : ℤ}, DiscStringLink.IsMilnorInvariant
      (centres (foot hL.point_injective hL.point_mem)) (basePt hL.point_injective hL.point_mem)
      (fun i => footArc (p i)) (fun i s => toCylinder (L.arc i s)) J j μ →
      hL.IsMilnorInvariant J j μ' → μ = μ' := fun {μ μ'} h h' => by
    obtain ⟨w, δ, hδ, hw, hlong, rfl⟩ := exists_word_of_isMilnorInvariant hb ha he hS hp h
    obtain ⟨-, N, w', hN, ⟨hw', d, c, hc, hmem⟩, rfl⟩ := h'
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective
      (FundamentalGroup.toPath (MulOpposite.unop (e w')))
    have hγw : e w' = Plane.loopClass (γ.map continuous_subtype_val) (fun t => (γ t).2) :=
      (congrArg MulOpposite.op hγ.symm :)
    refine magnusSubwordCoeff_eq_of_homotopic hp hb ha he (Config.norm_ofSmooth_lt hS hp)
      (norm_config_lt hL hh 1) ?_ hJ le_rfl hδ (fun t => (γ t).2) hw hγw hlong
      (isLongitudeWord_config hL hh ha he
        ⟨hw', d, c, hc, Subgroup.lowerCentralSeries_antitone _ hN hmem⟩ (fun t => (γ t).2) hγw)
    rw [show Config.ofSmooth hS hp = config hL hh 0 from
      Config.ext fun i t => toCylinder_eq_pinch _]
    exact config_homotopic hL hh
  constructor
  · intro h
    obtain ⟨w, hw⟩ := hL.exists_isZeroFramedLongitudeWord J.length j
    have h' : hL.IsMilnorInvariant J j (FreeGroup.magnusSubwordCoeff J w) :=
      ⟨h.1, J.length, w, le_rfl, hw, rfl⟩
    rwa [key h h']
  · intro h
    obtain ⟨μ', h'⟩ := exists_isMilnorInvariant (basePt hL.point_injective hL.point_mem) hb ha hS
      h.1 j
    rwa [← key h' h]

/-- The end points and the arcs in the disc, given by formulas. -/
theorem eq_centres_and_eq_footArc (hL : L.IsStringLink p) {q : Fin n → ℂ}
    (hq : ∀ i, q i = ((p i - 1 / 2) / 2 : ℝ)) {a : Fin n → C(I, ℂ)}
    (ha : ∀ i t, a i t = ⟨t * (p i - 1 / 2) * (1 - (1 - t) ^ 2) / 2, 1 - t⟩) :
    q = centres (foot hL.point_injective hL.point_mem) ∧ a = fun i => footArc (p i) := by
  refine ⟨funext fun i => (hq i).trans (centres_foot i).symm, funext fun i =>
    ContinuousMap.ext fun t => (ha i t).trans (Complex.ext ?_ (footArc_im _ t).symm)⟩
  show _ = ((1 - (t : ℝ)) * (1 / 2) + t * p i - 1 / 2) *
    (1 - 1 * ((1 - (t : ℝ)) * (-1) + t * 0) ^ 2) / 2
  ring

/-- **The meridians of the box are those of the disc.** The meridian of a string of the box is the
class of a loop in the top face which is carried to a loop in the class of the meridian. -/
theorem exists_meridian_loops (hL : L.IsStringLink p) {q : Fin n → ℂ}
    (hq : ∀ i, q i = ((p i - 1 / 2) / 2 : ℝ)) {b : puncturedDisc q} (hb : (b : ℂ) = Complex.I)
    {a : Fin n → C(I, ℂ)}
    (ha : ∀ i t, a i t = ⟨t * (p i - 1 / 2) * (1 - (1 - t) ^ 2) / 2, 1 - t⟩)
    {e : FreeGroup (Fin n) →* (FundamentalGroup (puncturedDisc q) b)ᵐᵒᵖ}
    (he : DiscStringLink.IsMeridianHom a e) (i : Fin n) :
    ∃ (γ : Path L.basePoint L.basePoint) (δ : Path b b),
      hL.meridianHom (FreeGroup.of i) =
        MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) ∧
      e (FreeGroup.of i) =
        MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) ∧
      ∀ t, (γ t : ℝ × ℝ × ℝ).2.2 = L.height ∧
        (δ t : ℂ) = ⟨((γ t : ℝ × ℝ × ℝ).1 - 1 / 2) * (1 - (γ t : ℝ × ℝ × ℝ).2.1 ^ 2) / 2,
          -(γ t : ℝ × ℝ × ℝ).2.1⟩ := by
  obtain ⟨rfl, rfl⟩ := eq_centres_and_eq_footArc hL hq ha
  obtain rfl : b = basePt hL.point_injective hL.point_mem :=
    Subtype.ext (hb.trans pinch_base.symm)
  have ha' : IsArcSystem (centres (foot hL.point_injective hL.point_mem))
      (basePt hL.point_injective hL.point_mem) fun i => footArc (p i) := isArcSystem_footArc
  choose τ hτ hrect using fun i => exists_meridian_homotopicIn i ha'
  refine ⟨hL.meridianLoop i, (rectLoop p i).subtypeMk (hrect i).mem_right, hL.meridianHom_of i,
    ((LinkHomotopy.Plane.isMeridianHom_iff ha' hτ).1 he i).trans
      (LinkHomotopy.Plane.loopClass_eq (hrect i)),
    fun t => ⟨(hL.meridianLoop_shape i t).1, (pinch_meridianLoop hL i t).symm.trans ?_⟩⟩
  refine Complex.ext ?_ ?_
  · show (_ - 1 / 2) * (1 - 1 * _ ^ 2) / 2 = _
    rw [one_mul]
  · show -(_ * (1 + 1) / 2) = -_
    ring

/-- **The invariants of the box are those of the cylinder**, with the data spelled out. -/
theorem isMilnorInvariant_box_iff (hL : L.IsStringLink p) (hh : L.height = 1) {q : Fin n → ℂ}
    (hq : ∀ i, q i = ((p i - 1 / 2) / 2 : ℝ)) {b : puncturedDisc q} (hb : (b : ℂ) = Complex.I)
    {a : Fin n → C(I, ℂ)}
    (ha : ∀ i t, a i t = ⟨t * (p i - 1 / 2) * (1 - (1 - t) ^ 2) / 2, 1 - t⟩)
    {J : List (Fin n)} {j : Fin n} (hJ : (J ++ [j]).Nodup) (μ : ℤ) :
    DiscStringLink.IsMilnorInvariant q b a
        (fun i s => (⟨((L.arc i s).1 - 1 / 2) / 2, -((L.arc i s).2.1 / 2)⟩, 1 - (L.arc i s).2.2))
        J j μ ↔
      hL.IsMilnorInvariant J j μ := by
  obtain ⟨rfl, rfl⟩ := eq_centres_and_eq_footArc hL hq ha
  obtain rfl : b = basePt hL.point_injective hL.point_mem :=
    Subtype.ext (hb.trans pinch_base.symm)
  exact isMilnorInvariant_toCylinder_iff hL hh hJ μ

end FurtherProofs.StringLinkSeparation
