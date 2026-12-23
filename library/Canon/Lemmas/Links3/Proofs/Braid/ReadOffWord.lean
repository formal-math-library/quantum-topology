import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Lemmas.Checks.ClosedBraidStrands
import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Word
import Canon.Published3.Braid.ReadOff

/-!
# The braid word of a braided link

`Canon.Link.IsBraided.braidWord` lists the crossings of a link that winds around the vertical axis
in the order of their angles.  When the crossings lie on different rays from the axis this is the
word that is read off the plane diagram of the link.  When two crossings lie on one ray no word is
read off the diagram officially, and `Canon.Link.IsBraided.braidWord` lists them in the order of
their numbers.

## Main results

* `Published3.Links.ReadOffWord.isReadOff_braidWord_iff`
* `Published3.Links.ReadOffWord.exists_cut`: there is a ray along which to cut.
-/

noncomputable section

open Checks.BraidClosure Diagram Real Set
open scoped Manifold Topology

namespace Published3.Links.ReadOffWord

/-- There is a ray along which to cut: no crossing lies on it, and it comes just before the angle
zero, so that the crossings keep their order. -/
theorem exists_cut {M : Canon.Link} {E : Canon.LinkDiagram}
    (strand : Fin E.numCrossings × Bool → Fin M.numComponents × ℝ) :
    ∃ α < 0, ∀ c, 2 * π * M.crossingAngle strand c ∈ Ioo α (α + 2 * π) := by
  have h2 : 0 < 2 * π := by positivity
  have h : ∀ᶠ β in 𝓝[<] (1 : ℝ), ∀ c, M.crossingAngle strand c < β :=
    Filter.eventually_all.2 fun c =>
      Filter.mem_of_superset (Ioo_mem_nhdsLT (Int.fract_lt_one _)) fun β hβ => hβ.1
  obtain ⟨β, hβ, hβ1⟩ := (h.and self_mem_nhdsWithin).exists
  refine ⟨2 * π * (β - 1), mul_neg_of_pos_of_neg h2 (sub_neg.2 hβ1), fun c => ⟨?_, ?_⟩⟩
  · exact (mul_neg_of_pos_of_neg h2 (sub_neg.2 hβ1)).trans_le
      (mul_nonneg h2.le (Int.fract_nonneg _))
  · have := mul_lt_mul_of_pos_left (hβ c) h2
    linarith

variable {m : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
  {D : PlaneDiagram m} (hD : D.IsProjectionOf L) (hb : L.toPeriodOne.IsBraided)

include hD hb

/-- The polar coordinates of a point of the diagram. -/
theorem apply_eq_polarPoint (i : Fin m) (s : ℝ) : D i (2 * π * s) =
    polarPoint 0 (L.toPeriodOne.radius i s) (2 * π * L.toPeriodOne.turns i s) := by
  have h := hb.exp_logShadow i s
  have ht : 2 * π * L.toPeriodOne.turns i s = (L.toPeriodOne.logShadow i s).im :=
    mul_div_cancel₀ _ (by positivity)
  have hs := shadow_toPeriodOne hD i s
  refine coordPairL_injective (hs.symm.trans (Prod.ext ?_ ?_))
  · have := congrArg Complex.re h
    simpa [Canon.Link.planePoint, Complex.exp_re, polarPoint, ht, Canon.Link.radius] using this.symm
  · have := congrArg Complex.im h
    simpa [Canon.Link.planePoint, Complex.exp_im, polarPoint, ht, Canon.Link.radius] using this.symm

/-- A sheet passes through the point of the diagram at its distance. -/
theorem apply_sheet (a : hb.Sheet) (x : ℝ) :
    D a.1 (2 * π * hb.paramAt a.1 (x + (a.2 : ℕ))) =
      polarPoint 0 (hb.sheetRadius a x) (2 * π * x) := by
  refine (apply_eq_polarPoint hD hb a.1 _).trans ?_
  refine Eq.trans (congrArg (polarPoint 0 _) ?_)
    (polarPoint_add_int_mul_two_pi 0 _ _ ((a.2 : ℕ) : ℤ))
  have h := hb.turns_paramAt a.1 (x + (a.2 : ℕ))
  refine (congrArg (2 * π * ·) h).trans ?_
  push_cast
  ring

/-- A point of the diagram on a ray lies on a sheet. -/
theorem exists_sheet_of_apply_eq {i : Fin m} {t r x : ℝ} (hr : 0 < r)
    (h : D i t = polarPoint 0 r (2 * π * x)) :
    ∃ a : hb.Sheet, Canon.SameParam (hb.pointAt a x) (i, t / (2 * π)) ∧ hb.sheetRadius a x = r := by
  have ht : 2 * π * (t / (2 * π)) = t := mul_div_cancel₀ _ (by positivity)
  have h' := (apply_eq_polarPoint hD hb i (t / (2 * π))).symm.trans ((congrArg (D i) ht).trans h)
  obtain ⟨h1, k, hk⟩ := (polarPoint_eq_iff (L.toPeriodOne.radius_pos _ _) hr).1 h'
  have hk' : L.toPeriodOne.turns i (t / (2 * π)) = x + k :=
    mul_left_cancel₀ (by positivity : 2 * π ≠ 0) (hk.trans (by ring))
  obtain ⟨a, ha⟩ := hb.exists_sheet hk'
  exact ⟨a, ha, (hb.sheetRadius_eq_of_sameParam ha).trans h1⟩

/-- The crossings are the points in which two sheets meet. -/
theorem mem_crossings_iff_sheets {r x : ℝ} (hr : 0 < r) :
    polarPoint 0 r (2 * π * x) ∈ D.crossings ↔
      ∃ a b : hb.Sheet, a ≠ b ∧ hb.sheetRadius a x = r ∧ hb.sheetRadius b x = r := by
  constructor
  · rintro ⟨i, j, s, t, h1, h2, hne⟩
    obtain ⟨a, ha, ha'⟩ := exists_sheet_of_apply_eq hD hb hr h1
    obtain ⟨b, hb', hb''⟩ := exists_sheet_of_apply_eq hD hb hr h2
    refine ⟨a, b, fun e => hne ?_, ha', hb''⟩
    have h := ha.symm.trans (e ▸ hb')
    obtain ⟨hij, k, hk⟩ := h
    refine ⟨hij, -k, ?_⟩
    simp only at hk
    field_simp at hk
    push_cast
    linarith
  · rintro ⟨a, b, hne, ha, hb'⟩
    refine ⟨a.1, b.1, _, _, (apply_sheet hD hb a x).trans (by rw [ha]),
      (apply_sheet hD hb b x).trans (by rw [hb']), fun h => hne (hb.eq_of_sameParam (φ := x) ?_)⟩
    exact (sameParam_two_pi_mul_iff_add.1 h.symm).imp_left Eq.symm

/-- On a ray that meets no crossing beyond the distance `r` the points of the diagram beyond `r` are
those of the sheets. -/
theorem encard_beyond {r x : ℝ} (hr : 0 ≤ r)
    (h : ∀ s, r < s → polarPoint 0 s (2 * π * x) ∉ D.crossings) :
    {s | r < s ∧ ∃ i t, D i t = polarPoint 0 s (2 * π * x)}.encard = hb.numOuter r x := by
  classical
  have he : {s | r < s ∧ ∃ i t, D i t = polarPoint 0 s (2 * π * x)} =
      (fun a : hb.Sheet => hb.sheetRadius a x) '' {a | r < hb.sheetRadius a x} := by
    ext s
    constructor
    · rintro ⟨hs, i, t, ht⟩
      obtain ⟨a, -, ha⟩ := exists_sheet_of_apply_eq hD hb (hr.trans_lt hs) ht
      exact ⟨a, hs.trans_eq ha.symm, ha⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨ha, _, _, apply_sheet hD hb a x⟩
  rw [he, InjOn.encard_image, Canon.Link.IsBraided.numOuter, ← encard_coe_eq_coe_finsetCard]
  · simp
  · intro a ha b _ hab
    by_contra hne
    exact h _ ha ((mem_crossings_iff_sheets hD hb (hr.trans_lt ha)).2 ⟨a, b, hne, rfl, hab.symm⟩)

/-- The diagram of a braided link is a closed braid diagram with one strand for each sheet. -/
theorem isClosedBraidDiagram : D.IsClosedBraidDiagram 0 (Fintype.card hb.Sheet) := by
  have h2 : ∀ t : ℝ, 2 * π * (t / (2 * π)) = t := fun t => mul_div_cancel₀ _ (by positivity)
  refine ⟨fun i => ⟨fun t => L.toPeriodOne.radius i (t / (2 * π)),
    fun t => 2 * π * L.toPeriodOne.turns i (t / (2 * π)), ?_, fun s t hst => ?_, fun t =>
      ⟨L.toPeriodOne.radius_pos _ _, ?_⟩⟩, fun φ hφ => ?_⟩
  · exact continuous_const.mul ((hb.continuous_turns i).comp (continuous_id.div_const _))
  · exact mul_lt_mul_of_pos_left
      (hb.turns_strictMono i (div_lt_div_of_pos_right hst (by positivity))) (by positivity)
  · exact (congrArg (D i) (h2 t)).symm.trans (apply_eq_polarPoint hD hb i (t / (2 * π)))
  · have h := encard_beyond hD hb (x := φ / (2 * π)) le_rfl fun s hs => by
      rw [h2]
      exact hφ s hs
    rw [h2] at h
    have hn : hb.numOuter 0 (φ / (2 * π)) = Fintype.card hb.Sheet := by
      have hp (a : hb.Sheet) : 0 < hb.sheetRadius a (φ / (2 * π)) := L.toPeriodOne.radius_pos _ _
      rw [Canon.Link.IsBraided.numOuter, Finset.filter_true_of_mem fun a _ => hp a]
      rfl
    rw [hn] at h
    rw [← h, ← InjOn.encard_image (f := fun s => polarPoint 0 s φ)]
    · congr 1
      ext q
      constructor
      · rintro ⟨⟨r, hr, rfl⟩, hq⟩
        exact ⟨r, ⟨hr, hq⟩, rfl⟩
      · rintro ⟨r, ⟨hr, hq⟩, rfl⟩
        exact ⟨⟨r, hr, rfl⟩, hq⟩
    · exact fun r hr s hs hrs => ((polarPoint_eq_iff hr.1 hs.1).1 hrs).1

variable {E : Canon.LinkDiagram} {strand : Fin E.numCrossings × Bool → Fin m × ℝ}
  (hV : E.IsVisitPlacement L.toPeriodOne strand)

include hV

/-- The place of a crossing, in polar coordinates. -/
theorem apply_strand (x : Fin E.numCrossings × Bool) : D (strand x).1 (2 * π * (strand x).2) =
    polarPoint 0 (L.toPeriodOne.crossingRadius strand x.1)
      (2 * π * L.toPeriodOne.crossingAngle strand x.1) := by
  obtain ⟨hr, k, hk⟩ := hb.turns_visit hV x
  refine (apply_eq_polarPoint hD hb _ _).trans ?_
  refine Eq.trans ?_ (polarPoint_add_int_mul_two_pi 0 _ _ k)
  rw [hr, hk]
  congr 1
  ring

/-- The crossings of the diagram. -/
theorem crossings_eq_range : D.crossings = range fun c =>
    polarPoint 0 (L.toPeriodOne.crossingRadius strand c)
      (2 * π * L.toPeriodOne.crossingAngle strand c) := by
  have h2 : ∀ t : ℝ, 2 * π * (t / (2 * π)) = t := fun t => mul_div_cancel₀ _ (by positivity)
  ext q
  constructor
  · rintro ⟨i, j, s, t, rfl, h, hne⟩
    have hd : L.toPeriodOne.IsDoublePoint (i, s / (2 * π)) := by
      refine L.toPeriodOne.isDoublePoint_of_eq (q := (j, t / (2 * π))) ?_ ?_
      · refine (shadow_eq_shadow_iff hD).2 ?_
        rw [h2, h2, h]
      · rintro ⟨hij, k, hk⟩
        exact hne (by
          have := sameParam_two_pi_mul_iff_add.2 ⟨hij.symm, k, hk⟩
          rwa [h2, h2] at this)
    obtain ⟨x, hx⟩ := hV.exists_visit hd
    refine ⟨x.1, ((apply_strand hD hb hV x).symm.trans ?_)⟩
    rw [hx]
    exact D.apply_eq_of_sameParam (sameParam_fract i s)
  · rintro ⟨c, rfl⟩
    refine ⟨_, _, _, _, apply_strand hD hb hV (c, true), apply_strand hD hb hV (c, false), fun h =>
      hV.not_sameParam_other (c, false) ?_⟩
    exact (sameParam_two_pi_mul_iff_add.1 h).imp_left Eq.symm

/-- Two crossings lie at different places. -/
theorem eq_of_place_eq {c d : Fin E.numCrossings}
    (hr : L.toPeriodOne.crossingRadius strand c = L.toPeriodOne.crossingRadius strand d)
    (ha : L.toPeriodOne.crossingAngle strand c = L.toPeriodOne.crossingAngle strand d) : c = d := by
  by_contra hne
  have h : hb.level strand c = hb.level strand d := congrArg₂ hb.numOuter hr ha
  have := hb.level_apart hV hD.isGeneric_toPeriodOne ha hne
  omega

/-- **The word of a braided link is read off its diagram** exactly when the crossings lie on
different rays.  The diagram is cut open at an angle `α` such that the angles of the crossings,
taken from `0` to `2π`, lie between `α` and `α + 2π` (`exists_cut`).  The strands marked `true` are
the higher ones, as they are for the codes of the link. -/
theorem isReadOff_braidWord_iff {α : ℝ}
    (hα : ∀ c, 2 * π * L.toPeriodOne.crossingAngle strand c ∈ Ioo α (α + 2 * π))
    (ho : ∀ c, L.toPeriodOne.curve (strand (c, false)).1 (strand (c, false)).2 2 <
      L.toPeriodOne.curve (strand (c, true)).1 (strand (c, true)).2 2) :
    Published3.Braid.IsReadOff (hb.braidWord hV) D 0 α ↔
      Function.Injective (L.toPeriodOne.crossingAngle strand) := by
  have hpos (c) : 0 < L.toPeriodOne.crossingRadius strand c := L.toPeriodOne.radius_pos _ _
  have h2 : 0 < 2 * π := by positivity
  constructor
  · rintro ⟨-, r, θ, hθ, hr, hcr, -⟩ c d hcd
    have key (c) : ∃ l, r l = L.toPeriodOne.crossingRadius strand c ∧
        θ l = 2 * π * L.toPeriodOne.crossingAngle strand c := by
      have hc : polarPoint 0 (L.toPeriodOne.crossingRadius strand c)
          (2 * π * L.toPeriodOne.crossingAngle strand c) ∈ D.crossings :=
        (crossings_eq_range hD hb hV).symm ▸ mem_range_self c
      rw [hcr] at hc
      obtain ⟨l, hl⟩ := hc
      obtain ⟨h1, k, hk⟩ := (polarPoint_eq_iff (hr l).1 (hpos c)).1 hl
      exact ⟨l, h1, eq_of_eq_add_turns (Ioo_subset_Ico_self (hr l).2)
        (Ioo_subset_Ico_self (hα c)) hk⟩
    obtain ⟨l, hl, hl'⟩ := key c
    obtain ⟨l', hm, hm'⟩ := key d
    obtain rfl : l = l' := hθ.injective (hl'.trans ((congrArg (2 * π * ·) hcd).trans hm'.symm))
    exact eq_of_place_eq hD hb hV (hl.symm.trans hm) hcd
  · intro hinj
    let e := hb.letterEquiv hV
    refine ⟨isClosedBraidDiagram hD hb, fun l => L.toPeriodOne.crossingRadius strand (e.symm l),
      fun l => 2 * π * L.toPeriodOne.crossingAngle strand (e.symm l), ?_, fun l =>
        ⟨hpos _, hα _⟩, ?_, fun l => ⟨?_, ?_⟩⟩
    · exact ((hb.monotone_angle hV).strictMono_of_injective
        (hinj.comp e.symm.injective)).const_mul h2
    · rw [crossings_eq_range hD hb hV]
      exact (e.symm.surjective.range_comp fun c =>
        polarPoint 0 (L.toPeriodOne.crossingRadius strand c)
          (2 * π * L.toPeriodOne.crossingAngle strand c)).symm
    · obtain ⟨c, rfl⟩ := e.surjective l
      simp only [Equiv.symm_apply_apply]
      rw [(hb.get_letterEquiv hV c).1]
      refine encard_beyond hD hb (hpos c).le fun s hs hcr => ?_
      rw [crossings_eq_range hD hb hV] at hcr
      obtain ⟨d, hd⟩ := hcr
      obtain ⟨h1, k, hk⟩ := (polarPoint_eq_iff (hpos d) ((hpos c).trans hs)).1 hd
      have h3 := eq_of_eq_add_turns (Ioo_subset_Ico_self (hα d)) (Ioo_subset_Ico_self (hα c)) hk
      obtain rfl := hinj (mul_left_cancel₀ h2.ne' h3)
      exact hs.ne h1
    · obtain ⟨c, rfl⟩ := e.surjective l
      simp only [Equiv.symm_apply_apply]
      have h3 := hV.isPositive_iff c
      rw [planeCross_deriv_shadow hD, mul_pos_iff_of_pos_left (by positivity)] at h3
      have h4 := (apply_strand hD hb hV (c, true)).trans (apply_strand hD hb hV (c, false)).symm
      have h5 := fun h => hV.not_sameParam_other (c, true)
        ((sameParam_two_pi_mul_iff_add.1 (SameParam.symm h)).imp_left Eq.symm)
      rw [(hb.get_letterEquiv hV c).2, ← apply_strand hD hb hV (c, true),
        D.localWrithe_of_over h4 h5 ((hD.2 _ _ _ _ h4 h5).2 (ho c))]
      simp only [h3]

end Published3.Links.ReadOffWord
