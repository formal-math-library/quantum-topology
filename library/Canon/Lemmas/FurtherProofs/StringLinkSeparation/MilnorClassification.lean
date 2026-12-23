/-
String links in a box with the same non-repeating Milnor invariants are link homotopic.
-/
import Canon.Lemmas.Kontsevich.MilnorFiniteType.WordExists
import Canon.Lemmas.LinkHomotopy.Milnor.Classify
import Canon.Lemmas.FurtherProofs.StringLinkSeparation.BoxToCylinder
import Canon.Lemmas.FurtherProofs.StringLinkSeparation.SlitDisc
import Canon.Lemmas.Tangle.StrandClass
import Canon.Tangle.MilnorInvariant

/-!
# Milnor invariants of string links in a box and link homotopy

The map of the box to the cylinder sends the meridians of a string link to the meridians along the
arcs from the base point, and the loop of a string in the complement of the others to the strand
closed along its arc.  So the words that represent longitudes in the box represent longitudes in
the cylinder, where the coefficients without repeated letters classify configurations up to link
homotopy.

## Main results

* `FurtherProofs.StringLinkSeparation.exists_meridian_homotopicIn`: the meridians.
* `FurtherProofs.StringLinkSeparation.isLongitudeWord_config`: the longitudes.
* `FurtherProofs.StringLinkSeparation.linkHomotopic_of_isMilnorInvariant`: the classification.
-/

open Set Metric unitInterval
open DiscStringLink (cylinder openDisc centres IsArcSystem puncturedDisc)
open LinkHomotopy (Config)

noncomputable section

namespace FurtherProofs.StringLinkSeparation

variable {n : ℕ} {p : Fin n → ℝ} {L : TangleB n 0} {hp : Function.Injective p}
  {hp' : ∀ i, p i ∈ Ioo (0 : ℝ) 1}

/-- A point of the rectangle goes to a cut disc if it lies off the middle line or over the
interval. -/
theorem pinch_mem_slitDisc {l r x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1)
    (h : y = 0 → (x - 1 / 2) / 2 ∈ Ioo l r) : pinch 1 x y ∈ slitDisc l r := by
  have hy2 : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
  refine ⟨?_, fun him => ?_⟩
  · rw [← sq_le_one_iff₀ (norm_nonneg _)]
    linarith [sq_norm_pinch_le (s := 1) ⟨zero_le_one, le_rfl⟩ hx hy2]
  · have h0 : -(y * (1 + 1) / 2) = 0 := him
    have hy0 : y = 0 := by linarith
    subst hy0
    have e : (pinch 1 x 0).re = (x - 1 / 2) / 2 := by rw [pinch]; ring
    rw [e]
    exact h rfl

/-- The distance in the disc from an end point to the others. -/
theorem gap_le_abs_foot (p : Fin n → ℝ) {i l : Fin n} (h : l ≠ i) :
    TangleB.gap p i ≤ |(p l - 1 / 2) / 2 - (p i - 1 / 2) / 2| := by
  have h1 := TangleB.gap_le p i (x := p l) (Or.inr (Or.inr ⟨l, h, rfl⟩))
  rwa [show (p l - 1 / 2) / 2 - (p i - 1 / 2) / 2 = (p l - p i) / 2 by ring, abs_div,
    abs_of_pos (zero_lt_two' ℝ)]

/-- The gaps next to an end point contain no end point. -/
theorem slitDisc_subset (i : Fin n) {l r : ℝ}
    (h : Ioo l r ⊆ Ioo ((p i - 1 / 2) / 2 - TangleB.gap p i) ((p i - 1 / 2) / 2 + TangleB.gap p i))
    (hi : (p i - 1 / 2) / 2 ∉ Ioo l r) : slitDisc l r ⊆ puncturedDisc (centres (foot hp hp')) := by
  refine fun z hz => ⟨mem_closedBall_zero_iff.2 hz.1, ?_⟩
  rintro ⟨j, rfl⟩
  have h1 : (p j - 1 / 2) / 2 ∈ Ioo l r := hz.2 (Complex.ofReal_im _)
  rcases eq_or_ne j i with rfl | hj
  · exact hi h1
  · have h2 := h h1
    have h3 := gap_le_abs_foot p hj
    have h4 : |(p j - 1 / 2) / 2 - (p i - 1 / 2) / 2| < TangleB.gap p i :=
      abs_lt.2 ⟨by linarith [h2.1], by linarith [h2.2]⟩
    linarith

/-- The image in the disc of a segment of the rectangle. -/
def pinchSeg (x y x' y' : ℝ) : Path (pinch 1 x y) (pinch 1 x' y') where
  toFun t := pinch 1 ((1 - (t : ℝ)) * x + t * x') ((1 - (t : ℝ)) * y + t * y')
  continuous_toFun := continuous_pinch.comp (by fun_prop : Continuous fun t : I =>
    ((1 : ℝ), (1 - (t : ℝ)) * x + t * x', (1 - (t : ℝ)) * y + t * y'))
  source' := by simp
  target' := by simp

/-- Segments of the rectangle parallel to the middle line, and segments across it over the
interval, go to a cut disc. -/
theorem pinchSeg_mem {l r x y x' y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hx' : x' ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (-1 : ℝ) 1) (hy' : y' ∈ Icc (-1 : ℝ) 1)
    (h : (y = y' ∧ y ≠ 0) ∨ (x = x' ∧ (x - 1 / 2) / 2 ∈ Ioo l r)) (t : I) :
    pinchSeg x y x' y' t ∈ slitDisc l r := by
  have hc : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
  refine pinch_mem_slitDisc ((convex_Icc (0 : ℝ) 1) hx hx' hc t.2.1 (by ring))
    ((convex_Icc (-1 : ℝ) 1) hy hy' hc t.2.1 (by ring)) fun h0 => ?_
  rcases h with ⟨rfl, hne⟩ | ⟨rfl, hI⟩
  · exact absurd (by linarith : y = 0) hne
  · rwa [show (1 - (t : ℝ)) * x + t * x = x by ring]

/-- The image in the disc of the meridian loop of a string in the top face of the box. -/
def rectLoop (p : Fin n → ℝ) (i : Fin n) : Path (pinch 1 (1 / 2) (-1)) (pinch 1 (1 / 2) (-1)) :=
  (pinchSeg (1 / 2) (-1) (p i - TangleB.gap p i) (-1)).trans <|
  (pinchSeg (p i - TangleB.gap p i) (-1) (p i - TangleB.gap p i) (1 / 2)).trans <|
  (pinchSeg (p i - TangleB.gap p i) (1 / 2) (p i + TangleB.gap p i) (1 / 2)).trans <|
  (pinchSeg (p i + TangleB.gap p i) (1 / 2) (p i + TangleB.gap p i) (-1)).trans
    (pinchSeg (p i + TangleB.gap p i) (-1) (1 / 2) (-1))

open LinkHomotopy.Plane in
/-- **The meridian loop of the box is the meridian along the arc.** -/
theorem exists_meridian_homotopicIn (i : Fin n)
    (ha : IsArcSystem (centres (foot hp hp')) (pinch 1 (1 / 2) (-1)) fun i => footArc (p i)) :
    ∃ τ : I, IsMeridianAt (centres (foot hp hp')) (footArc (p i)) i τ ∧
      (meridianPath (footArc (p i)) (centres (foot hp hp') i) τ (ha.2.1 i).1).HomotopicIn
        (puncturedDisc (centres (foot hp hp'))) (rectLoop p i) := by
  have hg := TangleB.gap_pos hp hp' i
  have hpi := hp' i
  have hg2 := TangleB.gap_le p i (x := 0) (Or.inl rfl)
  have hg3 := TangleB.gap_le p i (x := 1) (Or.inr (Or.inl rfl))
  rw [zero_sub, abs_neg, abs_of_pos hpi.1] at hg2
  rw [abs_of_pos (sub_pos.2 hpi.2)] at hg3
  set g := TangleB.gap p i with hgdef
  set q : ℝ := (p i - 1 / 2) / 2 with hq
  have hnorm : ∀ j, ‖centres (foot hp hp') j‖ < 1 := fun j =>
    mem_ball_zero_iff.1 (LinkHomotopy.centres_mem_ball _ j)
  obtain ⟨τ, hτ, hr⟩ := exists_isMeridianAt_norm ha i (r := g / 2) (by linarith)
    (closedBall_subset_closedBall' (by
      rw [dist_zero_right, centres_foot, Complex.norm_real, Real.norm_eq_abs]
      have : |q| ≤ 1 / 4 := abs_le.2 ⟨by rw [hq]; linarith, by rw [hq]; linarith⟩
      linarith))
    (fun l hl h => by
      have h1 := gap_le_abs_foot p hl
      rw [mem_closedBall_iff_norm, centres_foot, centres_foot, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs] at h
      linarith)
    (by
      refine le_trans ?_ (Complex.abs_im_le_norm _)
      rw [pinch_base, centres_foot, Complex.sub_im, Complex.I_im, Complex.ofReal_im, sub_zero,
        abs_one]
      linarith)
  refine ⟨τ, hτ, ?_⟩
  have hτ1 : ∀ s ≤ τ, s ≠ 1 := fun s hs e => hτ.ne_one ha (le_antisymm le_one' (e ▸ hs))
  have hI0 : p i - g ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hI1 : p i + g ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hI2 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hJ0 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hJ1 : (1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hL' : slitDisc (q - g) q ⊆ puncturedDisc (centres (foot hp hp')) :=
    slitDisc_subset i (fun x hx => ⟨hx.1, by linarith [hx.2]⟩) fun h => lt_irrefl _ h.2
  have hR' : slitDisc q (q + g) ⊆ puncturedDisc (centres (foot hp hp')) :=
    slitDisc_subset i (fun x hx => ⟨by linarith [hx.1], hx.2⟩) fun h => lt_irrefl _ h.1
  have m0 := pinchSeg_mem (l := q - g) (r := q) hI2 hI0 hJ0 hJ0 (Or.inl ⟨rfl, by norm_num⟩)
  have m1 := pinchSeg_mem (l := q - g) (r := q) hI0 hI0 hJ0 hJ1
    (Or.inr ⟨rfl, by rw [hq]; constructor <;> linarith⟩)
  have m2 := pinchSeg_mem (l := q - g) (r := q) hI0 hI1 hJ1 hJ1 (Or.inl ⟨rfl, by norm_num⟩)
  have m3 := pinchSeg_mem (l := q) (r := q + g) hI1 hI1 hJ1 hJ0
    (Or.inr ⟨rfl, by rw [hq]; constructor <;> linarith⟩)
  have m4 := pinchSeg_mem (l := q) (r := q + g) hI1 hI2 hJ0 hJ0 (Or.inl ⟨rfl, by norm_num⟩)
  refine (meridianPath_homotopicIn_trans (LinkHomotopy.isPathConnected_puncturedDisc hnorm) hL' hR'
    (by rw [hq]; linarith) (by rw [hq]; linarith) (ha.2.1 i).1
    (fun s hs => ?_) (fun s hs => ?_) ?_ ?_ ?_
    (Path.trans_mem m0 (Path.trans_mem m1 m2)) (Path.trans_mem m3 m4)).trans ?_
  · rw [footArc_im]
    exact sub_pos.2 (unitInterval.lt_one_iff_ne_one.2 (hτ1 s hs))
  · exact mem_closedBall_zero_iff.1 (arc_mem_puncturedDisc ha i (hτ1 s hs)).1
  · rw [← centres_foot (hp := hp) (hp' := hp') i, hr]; linarith
  · rw [← centres_foot (hp := hp) (hp' := hp') i, hr]; linarith
  · show -(1 / 2 * (1 + 1) / 2) < (0 : ℝ)
    norm_num
  · have n0 := fun t => hL' (m0 t)
    have n1 := fun t => hL' (m1 t)
    have n2 := fun t => hL' (m2 t)
    have n3 := Path.trans_mem (fun t => hR' (m3 t)) fun t => hR' (m4 t)
    exact (Path.HomotopicIn.assoc n0 (Path.trans_mem n1 n2) n3).trans
      ((Path.HomotopicIn.refl n0).hcomp (Path.HomotopicIn.assoc n1 n2 n3))

/-- A map that sends two paths pointwise to two others does so for their compositions. -/
theorem map_trans_apply {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {g : X → Y}
    {a b c : X} {a' b' c' : Y} {γ : Path a b} {δ : Path b c} {γ' : Path a' b'} {δ' : Path b' c'}
    (hγ : ∀ t, g (γ t) = γ' t) (hδ : ∀ t, g (δ t) = δ' t) (t : I) :
    g (γ.trans δ t) = γ'.trans δ' t := by
  simp only [Path.trans_apply]
  split_ifs
  · exact hγ _
  · exact hδ _

/-- The meridian loop of a string in the top face goes to the loop around its end point. -/
theorem pinch_meridianLoop (hL : L.IsStringLink p) (i : Fin n) (t : I) :
    pinch 1 ((hL.meridianLoop i t : L.complement) : ℝ × ℝ × ℝ).1
      ((hL.meridianLoop i t : L.complement) : ℝ × ℝ × ℝ).2.1 = rectLoop p i t := by
  have hw : L.width = 1 := hL.1
  let g : L.complement → ℂ := fun w => pinch 1 (w : ℝ × ℝ × ℝ).1 (w : ℝ × ℝ × ℝ).2.1
  refine map_trans_apply (g := g) (fun t => ?_) (map_trans_apply (g := g) (fun t => rfl)
    (map_trans_apply (g := g) (fun t => rfl) (map_trans_apply (g := g) (fun t => rfl)
      fun t => ?_))) t
  · exact congrArg (fun w => pinch 1 ((1 - (t : ℝ)) * (w / 2) + t * (p i - TangleB.gap p i))
      ((1 - (t : ℝ)) * (-1) + t * (-1))) hw
  · exact congrArg (fun w => pinch 1 ((1 - (t : ℝ)) * (p i + TangleB.gap p i) + t * (w / 2))
      ((1 - (t : ℝ)) * (-1) + t * (-1))) hw

/-- The complement of the other strings in the box, carried to the cylinder. -/
def othersMap (hL : L.IsStringLink p) (hh : L.height = 1) (j : Fin n) :
    C(L.othersComplement j, (cylinder \ (config hL hh 1).others j : Set (ℂ × ℝ))) where
  toFun w := ⟨(pinch 1 (w : ℝ × ℝ × ℝ).1 (w : ℝ × ℝ × ℝ).2.1, 1 - (w : ℝ × ℝ × ℝ).2.2), by
    obtain ⟨w, ⟨⟨hx, hy, hz⟩, hw⟩⟩ := w
    rw [hL.1] at hx
    rw [hh] at hz
    refine ⟨⟨?_, sub_nonneg.2 hz.2, sub_le_self 1 hz.1⟩, fun h => ?_⟩
    · rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _)]
      have hy2 : w.2.1 ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
      linarith [sq_norm_pinch_le (s := 1) ⟨zero_le_one, le_rfl⟩ hx hy2]
    · obtain ⟨l, hl, t, ht⟩ := Config.mem_others.1 h
      have h1 := pinch_injective (s := 1) ⟨zero_le_one, le_rfl⟩ (arc_mem hL l t.2).2
        (congrArg Prod.fst ht)
      have h2 : 1 - (L.arc l t).2.2 = 1 - w.2.2 := congrArg Prod.snd ht
      exact hw l hl ⟨t, t.2, Prod.ext h1.1 (Prod.ext h1.2 (by linarith))⟩⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (continuous_pinch.comp
      (f := fun w : L.othersComplement j => ((1 : ℝ), (w : ℝ × ℝ × ℝ).1, (w : ℝ × ℝ × ℝ).2.1))
      (by fun_prop)) (by fun_prop)) _

/-- The values of the map. -/
theorem othersMap_apply (hL : L.IsStringLink p) (hh : L.height = 1) (j : Fin n)
    (w : L.othersComplement j) : (othersMap hL hh j w : ℂ × ℝ) =
      (pinch 1 (w : ℝ × ℝ × ℝ).1 (w : ℝ × ℝ × ℝ).2.1, 1 - (w : ℝ × ℝ × ℝ).2.2) :=
  rfl

/-- A continuous map induces a homomorphism of opposite fundamental groups to the group at every
point equal to the image of the base point. -/
theorem exists_op_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {x : X}
    {y : Y} (h : y = f x) :
    ∃ Λ : (FundamentalGroup X x)ᵐᵒᵖ →* (FundamentalGroup Y y)ᵐᵒᵖ,
      ∀ (γ : Path x x) (δ : Path y y), (∀ t, δ t = f (γ t)) →
        Λ (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) =
          MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) := by
  subst h
  refine ⟨(FundamentalGroup.map f x).op, fun γ δ hδ => ?_⟩
  rw [show δ = γ.map f.continuous from Path.ext (funext hδ)]
  rfl

/-- The base point of the punctured disc. -/
def basePt (hp : Function.Injective p) (hp' : ∀ i, p i ∈ Ioo (0 : ℝ) 1) :
    puncturedDisc (centres (foot hp hp')) :=
  ⟨pinch 1 (1 / 2) (-1), by
    have ha := isArcSystem_footArc (hp := hp) (hp' := hp')
    refine ⟨ha.1, fun ⟨i, hi⟩ => ?_⟩
    have h := congrArg Complex.im hi
    rw [centres_foot, Complex.ofReal_im, pinch_base, Complex.I_im] at h
    exact zero_ne_one h⟩

open LinkHomotopy in
/-- **A longitude word in the box is one in the cylinder.** -/
theorem isLongitudeWord_config (hL : L.IsStringLink p) (hh : L.height = 1)
    (ha : IsArcSystem (centres (foot hL.point_injective hL.point_mem))
      (basePt hL.point_injective hL.point_mem) fun i => footArc (p i))
    {e : FreeGroup (Fin n) →*
      (FundamentalGroup (puncturedDisc (centres (foot hL.point_injective hL.point_mem)))
        (basePt hL.point_injective hL.point_mem))ᵐᵒᵖ}
    (he : DiscStringLink.IsMeridianHom (fun i => footArc (p i)) e) {N : ℕ} {j : Fin n}
    {w : FreeGroup (Fin n)} (h : hL.IsZeroFramedLongitudeWord N j w)
    {δ : Path (basePt hL.point_injective hL.point_mem : ℂ) (basePt hL.point_injective hL.point_mem)}
    (hδ : ∀ t, δ t ∈ puncturedDisc (centres (foot hL.point_injective hL.point_mem)))
    (hw : e w = Plane.loopClass δ hδ) :
    (config hL hh 1).IsLongitudeWord j (Plane.arcPath ha j) δ N := by
  set c := config hL hh 1 with hc
  set T : Set (ℂ × ℝ) := cylinder \ c.others j with hT
  set F : C(L.othersComplement j, T) := othersMap hL hh j with hF
  set x : T := F (L.othersInclusion j L.basePoint) with hx
  have hxv : (x : ℂ × ℝ) = (pinch 1 (1 / 2) (-1), 0) := by
    refine Prod.ext ?_ ?_
    · show pinch 1 (L.width / 2) (-1) = _
      rw [hL.1]
    · show 1 - L.height = 0
      rw [hh, sub_self]
  -- the bottom face
  let ι : C(puncturedDisc (centres (foot hL.point_injective hL.point_mem)), T) :=
    ⟨fun z => ⟨(z, 0), ⟨z.2.1, left_mem_Icc.2 zero_le_one⟩, fun hz => by
      obtain ⟨l, -, t, ht⟩ := Config.mem_others.1 hz
      rcases c.eq_zero_or_one_of_height l (t := t) (by rw [ht]; simp) with rfl | rfl
      · rw [Path.source] at ht
        exact z.2.2 ⟨l, congrArg Prod.fst ht⟩
      · rw [Path.target] at ht
        exact one_ne_zero (congrArg Prod.snd ht)⟩, by fun_prop⟩
  have hxι : x = ι (basePt hL.point_injective hL.point_mem) := Subtype.ext hxv
  obtain ⟨ΛF, hΛF⟩ := exists_op_map F (y := x) rfl
  obtain ⟨Λι, hΛι⟩ := exists_op_map ι hxι
  have hlift : ∀ γ : Path (basePt hL.point_injective hL.point_mem : ℂ)
      (basePt hL.point_injective hL.point_mem),
      (∀ t, γ t ∈ puncturedDisc (centres (foot hL.point_injective hL.point_mem))) →
      ∃ ω : Path x x, ∀ t, (ω t : ℂ × ℝ) = (γ t, 0) := fun γ hγ =>
    ⟨{ toFun := fun t => ι ⟨γ t, hγ t⟩
       continuous_toFun := by fun_prop
       source' := by rw [hxι]; exact congrArg ι (Subtype.ext γ.source)
       target' := by rw [hxι]; exact congrArg ι (Subtype.ext γ.target) }, fun t => rfl⟩
  have hhom : ΛF.comp (hL.othersMeridianHom j) = Λι.comp e := by
    choose τ hτ hrect using fun i => exists_meridian_homotopicIn i ha
    refine FreeGroup.ext_hom _ _ fun i => ?_
    obtain ⟨ω, hω⟩ := hlift (rectLoop p i) (hrect i).mem_right
    have h1 := hΛF ((hL.meridianLoop i).map (L.othersInclusion j).continuous) ω fun t =>
      Subtype.ext ((hω t).trans (Prod.ext (pinch_meridianLoop hL i t).symm (by
        show 0 = 1 - ((hL.meridianLoop i t : L.complement) : ℝ × ℝ × ℝ).2.2
        rw [(hL.meridianLoop_shape i t).1, hh, sub_self])))
    have h2 := hΛι ((rectLoop p i).subtypeMk (hrect i).mem_right) ω fun t => Subtype.ext (hω t)
    have h3 : hL.othersMeridianHom j (FreeGroup.of i) =
        MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          ((hL.meridianLoop i).map (L.othersInclusion j).continuous))) := by
      rw [TangleB.IsStringLink.othersMeridianHom, MonoidHom.comp_apply, hL.meridianHom_of]
      rfl
    have h4 : e (FreeGroup.of i) = Plane.loopClass (rectLoop p i) (hrect i).mem_right :=
      ((Plane.isMeridianHom_iff ha hτ).1 he i).trans (Plane.loopClass_eq (hrect i))
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, h3, h4, h1]
    exact h2.symm
  -- the closed string
  let γ : C(I, ℝ × ℝ × ℝ) :=
    ⟨fun t : I => L.arc j t, (L.arc_contDiff j).continuous.comp continuous_subtype_val⟩
  have hγ : ∀ t, γ t ∈ L.othersComplement j := fun t => L.arc_mem_othersComplement j t.2
  have hγ0 : γ 0 = (p j, -0, L.height) := by simp [γ, (hL.2 j).1]
  have hγ1 : γ 1 = (p j, -0, 0) := by simp [γ, (hL.2 j).2]
  let P1 := TangleB.IsStringLink.topSeg (p := p) (L := L) j (le_refl 0) (hγ0 ▸ hγ 0)
  let P2 := TangleB.IsStringLink.curvePath γ hγ hγ0 hγ1
  let P3 := hL.bottomSeg j (le_refl 0) (hγ1 ▸ hγ 1)
  let P4 := hL.frontSeg j
  let l : Path x x := ((P1.map F.continuous).trans (P2.map F.continuous)).trans
    ((P3.map F.continuous).trans (P4.map F.continuous))
  have hl : ((hL.strandLoop j).map F.continuous).Homotopic l := by
    rw [show hL.strandLoop j = P1.trans (P2.trans (P3.trans P4)) from rfl, Path.map_trans,
      Path.map_trans, Path.map_trans]
    exact ⟨(Path.Homotopy.transAssoc _ _ _).symm⟩
  have hlv : ∀ t, (l t : ℂ × ℝ) = c.longitudeLoop j (Plane.arcPath ha j) t := by
    refine map_trans_apply (g := Subtype.val) (map_trans_apply (g := Subtype.val) (fun t => ?_)
      fun t => ?_) (map_trans_apply (g := Subtype.val) (fun t => ?_) fun t => ?_)
    · have e1 : (F (P1 t) : ℂ × ℝ) = (pinch 1 ((1 - (t : ℝ)) * (L.width / 2) + t * p j)
        ((1 - (t : ℝ)) * (-1) + t * (-0)), 1 - ((1 - (t : ℝ)) * L.height + t * L.height)) := rfl
      have e2 : levelPath 0 (Plane.arcPath ha j) t = (pinch 1 ((1 - (t : ℝ)) * (1 / 2) + t * p j)
        ((1 - (t : ℝ)) * (-1) + t * 0), 0) := rfl
      refine e1.trans (Eq.trans ?_ e2.symm)
      rw [hL.1, hh, neg_zero]
      congr 1
      ring
    · rfl
    · have e1 : (F (P3 t) : ℂ × ℝ) = (pinch 1 ((1 - (t : ℝ)) * p j + t * (L.width / 2))
        ((1 - (t : ℝ)) * (-0) + t * (-1)), 1 - ((1 - (t : ℝ)) * 0 + t * 0)) := rfl
      have e2 : levelPath 1 (Plane.arcPath ha j).symm t =
        (pinch 1 ((1 - (1 - (t : ℝ))) * (1 / 2) + (1 - (t : ℝ)) * p j)
          ((1 - (1 - (t : ℝ))) * (-1) + (1 - (t : ℝ)) * 0), 1) := rfl
      refine e1.trans (Eq.trans ?_ e2.symm)
      rw [hL.1, neg_zero]
      congr 1
      · congr 1 <;> ring
      · ring
    · have e1 : (F (P4 t) : ℂ × ℝ) = (pinch 1 ((1 - (t : ℝ)) * (L.width / 2) + t * (L.width / 2))
        ((1 - (t : ℝ)) * (-1) + t * (-1)), 1 - ((1 - (t : ℝ)) * 0 + t * L.height)) := rfl
      refine e1.trans ?_
      rw [hL.1, hh, Path.segment_apply, AffineMap.lineMap_apply_module]
      refine Prod.ext ?_ ?_
      · refine Eq.trans ?_ (Convex.combo_self (by ring) _).symm
        show pinch 1 _ _ = pinch 1 _ _
        congr 1 <;> ring
      · simp
  obtain ⟨ω, hω⟩ := hlift δ hδ
  refine ⟨T, x, l, ω, subset_rfl, hlv, hω, ?_⟩
  have h1 := Subgroup.map_top_lowerCentralSeries_le ΛF N
    (Subgroup.mem_map_of_mem _ h.othersMeridianHom_inv_mul_strandLoop_mem)
  have h2 : ΛF (hL.othersMeridianHom j w) = MulOpposite.op
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ω)) := by
    rw [← MonoidHom.comp_apply, hhom, MonoidHom.comp_apply, hw]
    exact hΛι (δ.subtypeMk hδ) ω fun t => Subtype.ext (hω t)
  rw [map_mul, map_inv, h2,
    hΛF (hL.strandLoop j) ((hL.strandLoop j).map F.continuous) fun t => rfl,
    Path.Homotopic.Quotient.eq.2 hl] at h1
  exact h1

open LinkHomotopy in
/-- **String links with the same non-repeating Milnor invariants are link homotopic**, for string
links in the box of height `1`. -/
theorem config_homotopic_of_isMilnorInvariant {L' : TangleB n 0} (hL : L.IsStringLink p)
    (hL' : L'.IsStringLink p) (hh : L.height = 1) (hh' : L'.height = 1)
    (h : ∀ (J : List (Fin n)) (j : Fin n), J ≠ [] → (J ++ [j]).Nodup → ∀ μ μ' : ℤ,
      hL.IsMilnorInvariant J j μ → hL'.IsMilnorInvariant J j μ' → μ = μ') :
    (config hL hh 0).Homotopic (config hL' hh' 0) := by
  refine (config_homotopic hL hh).trans (Config.Homotopic.trans ?_ (config_homotopic hL' hh').symm)
  have ha : IsArcSystem (centres (foot hL.point_injective hL.point_mem))
      (basePt hL.point_injective hL.point_mem) fun i => footArc (p i) := isArcSystem_footArc
  obtain ⟨e, he⟩ := Plane.exists_isMeridianHom ha
  have hword : ∀ v : FreeGroup (Fin n), ∃ (δ : Path (basePt hL.point_injective hL.point_mem : ℂ)
      (basePt hL.point_injective hL.point_mem))
      (hδ : ∀ t, δ t ∈ puncturedDisc (centres (foot hL.point_injective hL.point_mem))),
      e v = Plane.loopClass δ hδ := fun v => by
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective
      (FundamentalGroup.toPath (MulOpposite.unop (e v)))
    exact ⟨γ.map continuous_subtype_val, fun t => (γ t).2, (congrArg MulOpposite.op hγ.symm :)⟩
  refine homotopic_of_longitudeWords (by
      show ‖pinch 1 (1 / 2) (-1)‖ = 1
      rw [pinch_base, Complex.norm_I]) ha he (norm_config_lt hL hh 1) (norm_config_lt hL' hh' 1)
    fun j => ?_
  obtain ⟨w, hw⟩ := hL.exists_isZeroFramedLongitudeWord (n - 1) j
  obtain ⟨w', hw'⟩ := hL'.exists_isZeroFramedLongitudeWord (n - 1) j
  obtain ⟨δ, hδ, hδw⟩ := hword w
  obtain ⟨δ', hδ', hδw'⟩ := hword w'
  refine ⟨w, w', δ, δ', hδ, hδ', hδw, hδw', isLongitudeWord_config hL hh ha he hw hδ hδw,
    isLongitudeWord_config hL' hh' ha he hw' hδ' hδw', fun v hv hj => ?_⟩
  rcases eq_or_ne v [] with rfl | hv0
  · rw [FreeGroup.magnusCoeff_nil, FreeGroup.magnusCoeff_nil]
  · have hlen : v.length ≤ n - 1 := by
      have := (List.nodup_cons.2 ⟨hj, hv⟩).length_le_card
      rw [List.length_cons, Fintype.card_fin] at this
      omega
    refine h v j hv0 ?_ _ _ ⟨hv0, n - 1, w, hlen, hw, rfl⟩ ⟨hv0, n - 1, w', hlen, hw', rfl⟩
    rw [List.nodup_append]
    exact ⟨hv, List.nodup_singleton j, fun x hx y hy e => hj (by
      rw [List.mem_singleton] at hy; exact hy ▸ e ▸ hx)⟩

/-- The box `[0, 1] × [-1, 1] × [0, 1]` mapped affinely to the cylinder, upside down: the strings of
a string link, which run downwards, go to strands that run upwards. -/
def toCylinder (w : ℝ × ℝ × ℝ) : ℂ × ℝ :=
  (⟨(w.1 - 1 / 2) / 2, -(w.2.1 / 2)⟩, 1 - w.2.2)

/-- **String links with the same non-repeating Milnor invariants are link homotopic** in the
cylinder, for string links in the box of height `1`. -/
theorem linkHomotopic_of_isMilnorInvariant {L' : TangleB n 0} (hL : L.IsStringLink p)
    (hL' : L'.IsStringLink p) (hh : L.height = 1) (hh' : L'.height = 1)
    (h : ∀ (J : List (Fin n)) (j : Fin n), J ≠ [] → (J ++ [j]).Nodup → ∀ μ μ' : ℤ,
      hL.IsMilnorInvariant J j μ → hL'.IsMilnorInvariant J j μ' → μ = μ') :
    DiscStringLink.LinkHomotopic (fun i => ((p i - 1 / 2) / 2 : ℝ))
      (fun i s => toCylinder (L.arc i s)) fun i s => toCylinder (L'.arc i s) := by
  have hcurve : ∀ {L₀ : TangleB n 0} (h₀ : L₀.IsStringLink p) (hh₀ : L₀.height = 1) (i : Fin n)
      (s : ℝ), s ∈ Icc (0 : ℝ) 1 → (config h₀ hh₀ 0).curve i s = toCylinder (L₀.arc i s) :=
    fun {L₀} h₀ hh₀ i s hs => by
      rw [(Config.curve_coe (config h₀ hh₀ 0) i ⟨s, hs⟩ :), config_path]
      refine Prod.ext (Complex.ext ?_ ?_) rfl
      · simp [pinch, toCylinder]
      · simp [pinch, toCylinder]
  obtain ⟨G, h1, h2, h3, h4, h5⟩ := config_homotopic_of_isMilnorInvariant hL hL' hh hh' h
  exact ⟨G, h1, h2, h3, fun i s hs => ⟨(h4 i s hs).1.trans (hcurve hL hh i s hs),
    (h4 i s hs).2.trans (hcurve hL' hh' i s hs)⟩, h5⟩

end FurtherProofs.StringLinkSeparation
