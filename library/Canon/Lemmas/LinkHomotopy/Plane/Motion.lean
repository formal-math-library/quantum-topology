/-
The meridians along the arcs of any arc system form a free basis.
-/
import Canon.Lemmas.LinkHomotopy.Plane.Straight
import Canon.Lemmas.Braid.DiscMotion.Follow
import Canon.Lemmas.ConfigurationSpace.StandardLoops

/-!
# Meridian bases of a punctured disc

An arc system is straightened near its base point and then drawn back along itself by an isotopy
of the disc, until it is a straight star.  So its meridians form a free basis of the fundamental
group of the punctured disc.

## Main results

* `LinkHomotopy.Plane.exists_starArcs`: an arc system straight near the base point.
* `LinkHomotopy.Plane.bijective_of_isMeridianHom`: the meridians form a free basis.
-/

open Set unitInterval Metric Filter
open scoped Topology
open DiscStringLink (puncturedDisc meridianCurve IsArcSystem IsMeridianHom)

noncomputable section

namespace LinkHomotopy.Plane

variable {k : ℕ} {p : Fin k → ℂ} {b : ℂ} {a : Fin k → C(I, ℂ)}

/-- An arc system has the meridians of an arc system that starts with segments of one length. -/
theorem exists_starArcs (ha : IsArcSystem p b a) :
    ∃ (δ : ℝ) (t : Fin k → I) (a' : Fin k → C(I, ℂ)) (ha' : IsArcSystem p b a'),
      IsStar (fun j => a' j (t j)) b δ ∧
      (∀ j, t j ≠ 0) ∧
      (∀ j s, a' j (t j * s) = straightArc b (a' j (t j)) s) ∧
      ∀ j, ∃ τ τ', IsMeridianAt p (a j) j τ ∧ IsMeridianAt p (a' j) j τ' ∧
        (meridianPath (a j) (p j) τ (ha.2.1 j).1).HomotopicIn (puncturedDisc p)
          (meridianPath (a' j) (p j) τ' (ha'.2.1 j).1) := by
  classical
  obtain ⟨hb, he, hinj, hnorm, hmeet, hthrough⟩ := ha
  have hpb : ∀ j, 0 < ‖p j - b‖ := fun j => norm_pos_iff.2 (sub_ne_zero.2 fun e => by
    exact one_ne_zero (hinj j ((he j).2.trans (e.trans (he j).1.symm))))
  -- a ball about the base point without punctures
  obtain ⟨R, hRp, hR⟩ : ∃ R, (∀ j, R < ‖p j - b‖) ∧ R ∈ Ioi (0 : ℝ) :=
    ((eventually_all.2 fun j => Eventually.filter_mono nhdsWithin_le_nhds
      (eventually_lt_nhds (hpb j))).and eventually_mem_nhdsWithin).exists
  -- the first times at which the arcs reach its boundary
  have hη : ∀ j, ∃ η : I, η ≠ 0 ∧ (∀ t, t < η → ‖a j t - b‖ < R) := by
    intro j
    have hK : IsCompact {t : I | R ≤ ‖a j t - b‖} :=
      (isClosed_le continuous_const (by fun_prop)).isCompact
    obtain ⟨η, hη, hmin⟩ := hK.exists_isLeast
      ⟨1, show R ≤ ‖a j 1 - b‖ by rw [(he j).2]; exact (hRp j).le⟩
    refine ⟨η, fun e => ?_, fun t ht => not_le.1 fun h => (hmin h).not_gt ht⟩
    have h0 : R ≤ ‖a j η - b‖ := hη
    rw [e, (he j).1, sub_self, norm_zero] at h0
    exact h0.not_gt hR
  choose η hη0 hηR using hη
  -- a radius that the arcs do not meet again afterwards
  have hfar : ∀ j, ∃ m > 0, ∀ t, η j ≤ t → m ≤ ‖a j t - b‖ := by
    intro j
    obtain ⟨t₀, ht₀, hmin⟩ := (isClosed_Ici (a := η j)).isCompact.exists_isMinOn nonempty_Ici
      (f := fun t => ‖a j t - b‖) (by fun_prop : Continuous fun t => ‖a j t - b‖).continuousOn
    refine ⟨_, norm_pos_iff.2 (sub_ne_zero.2 fun e => hη0 j ?_), fun t ht => hmin ht⟩
    have := hinj j (e.trans (he j).1.symm)
    exact le_antisymm (this ▸ ht₀) bot_le
  choose m hm hfar using hfar
  obtain ⟨δ, ⟨hδR, hδm⟩, hδ⟩ : ∃ δ, (δ < R ∧ ∀ j, δ < m j) ∧ δ ∈ Ioi (0 : ℝ) :=
    (((Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds (show (0 : ℝ) < R from hR))
      ).and (eventually_all.2 fun j => Eventually.filter_mono nhdsWithin_le_nhds
        (eventually_lt_nhds (hm j)))).and eventually_mem_nhdsWithin).exists
  have hδ0 : (0 : ℝ) < δ := hδ
  -- the last times in the small disc
  have hlast : ∀ j, ∃ t : I, t < η j ∧ ‖a j t - b‖ = δ ∧ ∀ s, t < s → δ < ‖a j s - b‖ := by
    intro j
    have hK : IsCompact {t : I | ‖a j t - b‖ ≤ δ} :=
      (isClosed_le (by fun_prop) continuous_const).isCompact
    obtain ⟨t, ht, hmax⟩ := hK.exists_isGreatest
      ⟨0, show ‖a j 0 - b‖ ≤ δ by rw [(he j).1, sub_self, norm_zero]; exact hδ0.le⟩
    have hgt : ∀ s, t < s → δ < ‖a j s - b‖ := fun s hs =>
      not_le.1 fun h => (hmax h).not_gt hs
    have htη : t < η j := not_le.1 fun h =>
      ((hfar j t h).trans ht).not_gt (hδm j)
    refine ⟨t, htη, le_antisymm ht (not_lt.1 fun hlt => ?_), hgt⟩
    have hopen : IsOpen {s : I | ‖a j s - b‖ < δ} := isOpen_lt (by fun_prop) continuous_const
    obtain ⟨u, hu⟩ := exists_Ico_subset_of_mem_nhds (hopen.mem_nhds hlt)
      ⟨η j, htη⟩
    obtain ⟨s, hs⟩ := exists_between hu.1
    exact (hgt s hs.1).not_gt (hu.2 ⟨hs.1.le, hs.2⟩)
  choose t htη htn htgt using hlast
  have ht0 : ∀ j, t j ≠ 0 := fun j e => by
    have := htn j
    rw [e, (he j).1, sub_self, norm_zero] at this
    exact hδ0.ne this
  have htpos : ∀ j, (0 : ℝ) < t j := fun j => unitInterval.pos_iff_ne_zero.2 (ht0 j)
  have ht1 : ∀ j, t j ≠ 1 := fun j e => (htη j).not_ge (e ▸ le_top)
  -- the new arcs
  let q : Fin k → ℂ := fun j => a j (t j)
  let a' : Fin k → C(I, ℂ) := fun j =>
    ⟨fun s => if (s : ℝ) ≤ t j then b + ((s : ℝ) / t j) • (q j - b) else a j s,
      Continuous.if_le (by fun_prop) (a j).continuous continuous_subtype_val continuous_const
        fun s hs => by
          rw [hs, div_self (htpos j).ne', one_smul, add_sub_cancel, Subtype.ext hs]⟩
  have hseg : ∀ j (s : I), s ≤ t j → a' j s = b + ((s : ℝ) / t j) • (q j - b) := fun j s hs =>
    if_pos hs
  have htail : ∀ j (s : I), t j ≤ s → a' j s = a j s := by
    intro j s hs
    rcases eq_or_lt_of_le hs with rfl | h
    · rw [hseg j _ le_rfl, div_self (htpos j).ne', one_smul, add_sub_cancel]
    · exact if_neg (not_le.2 (Subtype.coe_lt_coe.2 h))
  have hqn : ∀ j, ‖q j - b‖ = δ := htn
  have hsegn : ∀ j (s : I), s ≤ t j → ‖a' j s - b‖ = (s : ℝ) / t j * δ ∧ ‖a' j s - b‖ ≤ δ := by
    intro j s hs
    have h1 : (s : ℝ) / t j ≤ 1 := (div_le_one (htpos j)).2 hs
    have h2 : ‖a' j s - b‖ = (s : ℝ) / t j * δ := by
      rw [hseg j s hs, add_sub_cancel_left, norm_smul, hqn j,
        Real.norm_of_nonneg (div_nonneg s.2.1 (htpos j).le)]
    exact ⟨h2, h2 ▸ mul_le_of_le_one_left hδ0.le h1⟩
  have he' : ∀ j, a' j 0 = b ∧ a' j 1 = p j := fun j =>
    ⟨by rw [hseg j 0 bot_le]; simp, by rw [htail j 1 le_top, (he j).2]⟩
  have hS : IsStar q b δ :=
    { pos := hδ0
      base := mem_closedBall_zero_iff.1 hb
      norm_lt := fun j => hnorm j _ (ht0 j)
      dist_eq := hqn
      injective := fun i j e => by_contra fun hij => ht0 i (hmeet i j hij _ _ e).1 }
  have hstar := hS.isArcSystem
  have hline : ∀ j (s : I) (hs : (s : ℝ) ≤ t j), a' j s =
      straightArc b (q j) ⟨(s : ℝ) / t j,
        div_nonneg s.2.1 (htpos j).le, (div_le_one (htpos j)).2 hs⟩ :=
    fun j s hs => hseg j s hs
  have ha' : IsArcSystem p b a' := by
    refine ⟨hb, he', fun j s u e => ?_, fun j s hs => ?_, fun j l hjl s u e => ?_,
      fun j l s e => ?_⟩
    · rcases le_or_gt s (t j) with hs | hs <;> rcases le_or_gt u (t j) with hu | hu
      · rw [hline j s hs, hline j u hu] at e
        have := congrArg Subtype.val (hstar.2.2.1 j e)
        exact Subtype.ext ((div_left_inj' (htpos j).ne').1 this)
      · have := (hsegn j s hs).2
        rw [e, htail j u hu.le] at this
        exact absurd this (htgt j u hu).not_ge
      · have := (hsegn j u hu).2
        rw [← e, htail j s hs.le] at this
        exact absurd this (htgt j s hs).not_ge
      · rw [htail j s hs.le, htail j u hu.le] at e
        exact hinj j e
    · rcases le_or_gt s (t j) with h | h
      · rw [hline j s h]
        refine hstar.2.2.2.1 j _ fun e => hs (Subtype.ext ?_)
        exact (div_eq_zero_iff.1 (congrArg Subtype.val e)).resolve_right (htpos j).ne'
      · rw [htail j s h.le]
        exact hnorm j s hs
    · rcases le_or_gt s (t j) with hs | hs <;> rcases le_or_gt u (t l) with hu | hu
      · rw [hline j s hs, hline l u hu] at e
        obtain ⟨h1, h2⟩ := hstar.2.2.2.2.1 j l hjl _ _ e
        exact ⟨Subtype.ext ((div_eq_zero_iff.1 (congrArg Subtype.val h1)).resolve_right
          (htpos j).ne'), Subtype.ext ((div_eq_zero_iff.1 (congrArg Subtype.val h2)).resolve_right
          (htpos l).ne')⟩
      · have := (hsegn j s hs).2
        rw [e, htail l u hu.le] at this
        exact absurd this (htgt l u hu).not_ge
      · have := (hsegn l u hu).2
        rw [← e, htail j s hs.le] at this
        exact absurd this (htgt j s hs).not_ge
      · rw [htail j s hs.le, htail l u hu.le] at e
        exact hmeet j l hjl s u e
    · rcases le_or_gt s (t j) with hs | hs
      · have := (hsegn j s hs).2
        rw [e] at this
        exact absurd (this.trans hδR.le) (hRp l).not_ge
      · rw [htail j s hs.le] at e
        exact hthrough j l s e
  refine ⟨δ, t, a', ha', ?_, ht0, fun j s => ?_, fun j => ?_⟩
  · rw [show (fun j => a' j (t j)) = q from funext fun j => htail j _ le_rfl]
    exact hS
  · have hs : t j * s ≤ t j := mul_le_of_le_one_right bot_le le_top
    rw [htail j (t j) le_rfl, hseg j _ hs, straightArc_apply, Icc.coe_mul,
      mul_div_cancel_left₀ _ (htpos j).ne']
  · have ha : IsArcSystem p b a := ⟨hb, he, hinj, hnorm, hmeet, hthrough⟩
    obtain ⟨τ, hτ⟩ := exists_isMeridianAt ha j
    obtain ⟨τ', hτ'⟩ := exists_isMeridianAt ha' j
    refine ⟨τ, τ', hτ, hτ', ?_⟩
    set T : I := max (max τ τ') (t j) with hT
    have hT1 : T ≠ 1 :=
      (max_lt (max_lt (lt_of_le_of_ne le_top (hτ.ne_one ha))
        (lt_of_le_of_ne le_top (hτ'.ne_one ha'))) (lt_of_le_of_ne le_top (ht1 j))).ne
    have hτT : τ ≤ T := (le_max_left _ _).trans (le_max_left _ _)
    have hτ'T : τ' ≤ T := (le_max_right _ _).trans (le_max_left _ _)
    have htT : t j ≤ T := le_max_right _ _
    refine (hτ.homotopicIn_of_le ha hτT hT1).trans
      (Path.HomotopicIn.trans ?_ (hτ'.homotopicIn_of_le ha' hτ'T hT1).symm)
    let A : I → C(I, ℂ) := fun u => (1 - (u : ℝ)) • a j + (u : ℝ) • a' j
    have hA : ∀ (u s : I), A u s = (1 - (u : ℝ)) • a j s + (u : ℝ) • a' j s := fun u s => rfl
    have hA0 : A 0 = a j := ContinuousMap.ext fun s => by simp [hA]
    have hA1 : A 1 = a' j := ContinuousMap.ext fun s => by simp [hA]
    have hAb : ∀ u, A u 0 = b := fun u => by
      rw [hA, (he j).1, (he' j).1, ← add_smul, sub_add_cancel, one_smul]
    have hAT : ∀ u, A u T = a j T := fun u => by
      rw [hA, htail j T htT, ← add_smul, sub_add_cancel, one_smul]
    have hAc : Continuous fun w : I × I => A w.1 w.2 := by
      simp only [hA]
      fun_prop
    have hmem : ∀ (u s : I), s ≠ 1 → A u s ∈ puncturedDisc p := by
      intro u s hs
      rcases le_or_gt (t j) s with h | h
      · rw [hA, htail j s h, ← add_smul, sub_add_cancel, one_smul]
        exact arc_mem_puncturedDisc ha j hs
      · have hK : A u s ∈ closedBall (0 : ℂ) 1 ∩ ball b R := by
          refine ((convex_closedBall _ _).inter (convex_ball _ _)) ?_ ?_
            (sub_nonneg.2 u.2.2) u.2.1 (sub_add_cancel 1 _)
          · exact ⟨(arc_mem_puncturedDisc ha j hs).1,
              mem_ball_iff_norm.2 (hηR j s (h.trans (htη j)))⟩
          · exact ⟨(arc_mem_puncturedDisc ha' j hs).1,
              mem_ball_iff_norm.2 ((hsegn j s h.le).2.trans_lt hδR)⟩
        refine ⟨hK.1, ?_⟩
        rintro ⟨l, hl⟩
        exact (hRp l).not_gt (mem_ball_iff_norm.1 (hl ▸ hK.2))
    have := meridianPath_homotopicIn (S := puncturedDisc p) A hAc (ContinuousMap.const I (p j))
      (ContinuousMap.const I T) hAb fun u v => by
        refine meridianCurve_mem (fun s hs => hmem u s fun e => hT1 (le_antisymm le_top (e ▸ hs)))
          ?_ v.2
        simp only [ContinuousMap.const_apply, hAT u]
        exact hτ.sphere_subset (norm_pos_iff.2 (sub_ne_zero.2 fun e => hT1
          (hinj j (e.trans (he j).2.symm)))) (mem_closedBall_iff_norm.1 (hτ.2.2.2 T hτT))
    simpa only [hA0, hA1, ContinuousMap.const_apply] using this

/-- An isotopy of the disc follows a motion of points and fixes a further point. -/
theorem exists_isotopy_fixing {c : I → Fin k → ℂ} (hc : Continuous c)
    (hinj : ∀ t, Function.Injective (c t)) (hc1 : ∀ t j, ‖c t j‖ < 1) (hb : ‖b‖ ≤ 1)
    (hne : ∀ t j, c t j ≠ b) :
    ∃ φ, Braid.IsDiscIsotopy φ ∧
      (∀ t j (z : closedBall (0 : ℂ) 1), (z : ℂ) = c 0 j → (φ t z : ℂ) = c t j) ∧
      ∀ t (z : closedBall (0 : ℂ) 1), (z : ℂ) = b → (φ t z : ℂ) = b := by
  rcases hb.lt_or_eq with hb | hb
  · obtain ⟨φ, hφ, hφ'⟩ := Braid.exists_followsTo_one (c := fun t => Fin.cons b (c t))
      (continuous_pi fun i => Fin.cases (by simpa using continuous_const)
        (fun j => by simp only [Fin.cons_succ]; exact (continuous_apply j).comp hc) i)
      (fun t => Fin.cons_injective_iff.2 ⟨fun ⟨j, hj⟩ => hne t j hj, hinj t⟩)
      (fun t i => Fin.cases (by simpa using hb) (fun j => by simpa using hc1 t j) i)
    refine ⟨φ, hφ, fun t j z hz => ?_, fun t z hz => ?_⟩
    · simpa [min_eq_left unitInterval.le_one'] using hφ' t j.succ z (by simpa using hz)
    · simpa [min_eq_left unitInterval.le_one'] using hφ' t 0 z (by simpa using hz)
  · obtain ⟨φ, hφ, hφ'⟩ := Braid.exists_followsTo_one hc hinj hc1
    refine ⟨φ, hφ, fun t j z hz => ?_, fun t z hz => ?_⟩
    · simpa [min_eq_left unitInterval.le_one'] using hφ' t j z hz
    · rw [hφ.boundary t z (hz ▸ hb), hz]

/-- A map of punctured discs carries the class of a loop to the class of its image. -/
theorem mapOfEq_loopClass {q : Fin k → ℂ} {bs : puncturedDisc p} {bq : puncturedDisc q}
    (f : C(puncturedDisc p, puncturedDisc q)) (h : f bs = bq) {l : Path (bs : ℂ) bs}
    (hl : ∀ t, l t ∈ puncturedDisc p) {l' : Path (bq : ℂ) bq} (hl' : ∀ t, l' t ∈ puncturedDisc q)
    (hll : ∀ t, (f ⟨l t, hl t⟩ : ℂ) = l' t) :
    MonoidHom.op (FundamentalGroup.mapOfEq f h) (loopClass l hl) = loopClass l' hl' := by
  refine congrArg MulOpposite.op ?_
  show FundamentalGroup.mapOfEq f h (MulOpposite.unop (loopClass l hl)) = _
  rw [loopClass, MulOpposite.unop_op, FundamentalGroup.mapOfEq_apply]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => Subtype.ext (hll t)))

/-- A motion of the punctures gives a homeomorphism of the disc that moves them along, fixes the
base point and restricts to a homeomorphism of punctured discs; this carries the meridians of
arcs, at parameters near their ends, to the meridians of the moved arcs. -/
theorem exists_homeomorph_of_motion {c : I → Fin k → ℂ} (hc : Continuous c)
    (hinj : ∀ t, Function.Injective (c t)) (hc1 : ∀ t j, ‖c t j‖ < 1) (hb : ‖b‖ ≤ 1)
    (hne : ∀ t j, c t j ≠ b) :
    ∃ (Φ : puncturedDisc (c 0) ≃ₜ puncturedDisc (c 1))
      (Ψ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1),
      (∀ z : puncturedDisc (c 0), (Φ z : ℂ) = Ψ ⟨z, z.2.1⟩) ∧
      (∀ j (z : closedBall (0 : ℂ) 1), (z : ℂ) = c 0 j → (Ψ z : ℂ) = c 1 j) ∧
      (∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = b → (Ψ z : ℂ) = b) ∧
      (∀ z : puncturedDisc (c 0), (z : ℂ) = b → (Φ z : ℂ) = b) ∧
      ∀ (j : Fin k) (A : I → C(I, ℂ)), Continuous (fun w : I × I => A w.1 w.2) →
        ∀ hA : ∀ u, A u 0 = b, (∀ u, A u 1 = c u j) →
        (∀ u s, s ≠ 1 → A u s ∈ puncturedDisc (c u)) →
        ∀ T₀ : I, T₀ ≠ 1 → ∃ T, T₀ ≤ T ∧ T ≠ 1 ∧
          ∃ (hm : ∀ t, meridianPath (A 0) (c 0 j) T (hA 0) t ∈ puncturedDisc (c 0))
            (l : Path b b), (∀ t, l t = (Φ ⟨_, hm t⟩ : ℂ)) ∧
            l.HomotopicIn (puncturedDisc (c 1)) (meridianPath (A 1) (c 1 j) T (hA 1)) := by
  obtain ⟨φ, hφ, hmove, hfix⟩ := exists_isotopy_fixing hc hinj hc1 hb hne
  obtain ⟨G, hG, hG1, hG2⟩ := DiscPush.exists_continuous_inverse hφ.continuous
    fun t => (φ t).bijective
  have hrange : ∀ t (z : closedBall (0 : ℂ) 1),
      (φ t z : ℂ) ∈ range (c t) ↔ (z : ℂ) ∈ range (c 0) := by
    intro t z
    constructor
    · rintro ⟨j, hj⟩
      have hmem : c 0 j ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 (hc1 0 j).le
      have h := (φ t).injective (Subtype.ext ((hmove t j ⟨_, hmem⟩ rfl).trans hj))
      exact ⟨j, congrArg Subtype.val h⟩
    · rintro ⟨j, hj⟩
      exact ⟨j, (hmove t j z hj.symm).symm⟩
  let Φ : puncturedDisc (c 0) ≃ₜ puncturedDisc (c 1) :=
    { toFun := fun z => ⟨φ 1 ⟨z, z.2.1⟩, (φ 1 ⟨z, z.2.1⟩).2,
        fun h => z.2.2 ((hrange 1 _).1 h)⟩
      invFun := fun z => ⟨(φ 1).symm ⟨z, z.2.1⟩, ((φ 1).symm ⟨z, z.2.1⟩).2,
        fun h => z.2.2 (by simpa using (hrange 1 _).2 h)⟩
      left_inv := fun z => by simp
      right_inv := fun z => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨Φ, φ 1, fun z => rfl, hmove 1, hfix 1, fun z hz => hfix 1 _ hz, fun j A hA hAb hA1 hAmem T₀ hT₀ => ?_⟩
  obtain ⟨ε, hε, hsep, hin⟩ := Braid.exists_safe_radius hc hinj hc1
  obtain ⟨T, hT, hT01⟩ : ∃ T : I, (∀ u : I, ‖A u T - c u j‖ < ε) ∧ T ∈ Ico T₀ 1 := by
    have h : ∀ᶠ T in 𝓝 (1 : I), ∀ u ∈ (univ : Set I), ‖A u T - c u j‖ < ε := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun u _ => ?_
      refine (Continuous.tendsto (f := fun w : I × I => ‖A w.2 w.1 - c w.2 j‖) (by fun_prop)
        (1, u)).eventually (eventually_lt_nhds ?_)
      simpa [hA1 u] using hε
    have hlt : T₀ < 1 := lt_of_le_of_ne le_top hT₀
    obtain ⟨l, hl, hsub⟩ := exists_Ioc_subset_of_mem_nhds h ⟨T₀, hlt⟩
    obtain ⟨T, hT⟩ := exists_between (max_lt hl hlt)
    exact ⟨T, fun u => hsub ⟨(le_max_left _ _).trans_lt hT.1, hT.2.le⟩ u (mem_univ u),
      ((le_max_right _ _).trans hT.1.le), hT.2⟩
  have hmem : ∀ u t : I, meridianCurve (A u) (c u j) T t ∈ puncturedDisc (c u) := fun u t => by
    refine meridianCurve_mem (fun s hs => hAmem u s fun e => hT01.2.not_ge (e ▸ hs)) ?_ t.2
    intro z hz
    rw [mem_sphere_iff_norm] at hz
    refine ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩
    · linarith [norm_le_norm_add_norm_sub' z (c u j), hin u j, hT u, norm_sub_rev z (c u j)]
    · rintro ⟨i, rfl⟩
      rcases eq_or_ne i j with rfl | hij
      · rw [sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at hz
        exact (hAmem u T hT01.2.ne).2 ⟨i, hz.symm⟩
      · linarith [hsep u i j hij, hT u]
  let m : I → Path b b := fun u => meridianPath (A u) (c u j) T (hAb u)
  have hm : ∀ u t, m u t ∈ puncturedDisc (c u) := hmem
  let F : I × I → ℂ := fun w => φ 1 (G (w.1, ⟨m w.1 w.2, (hm w.1 w.2).1⟩))
  have hmc : Continuous fun w : I × I => m w.1 w.2 :=
    (continuous_meridianCurve hA ((continuous_apply j).comp hc) continuous_const).comp
      (by fun_prop : Continuous fun w : I × I => (w.1, (w.2 : ℝ)))
  have hF : Continuous F :=
    continuous_subtype_val.comp ((φ 1).continuous.comp (hG.comp
      (continuous_fst.prodMk (hmc.subtype_mk _))))
  have hFmem : ∀ w, F w ∈ puncturedDisc (c 1) := fun w => by
    refine ⟨(φ 1 _).2, fun h => (hm w.1 w.2).2 ?_⟩
    have := (hrange w.1 _).2 ((hrange 1 _).1 h)
    rwa [hG2] at this
  have hF1 : ∀ t, F (1, t) = m 1 t := fun t => by simp only [F, hG2]
  have hF0 : ∀ t, F (0, t) = (Φ ⟨m 0 t, hm 0 t⟩ : ℂ) := fun t => by
    show (φ 1 _ : ℂ) = (φ 1 _ : ℂ)
    rw [← hφ.zero (G (0, _)), hG2]
  have hFb : ∀ u t : I, m u t = b → F (u, t) = b := fun u t h => by
    refine hfix 1 _ ?_
    have e : G (u, ⟨m u t, (hm u t).1⟩) = ⟨b, mem_closedBall_zero_iff.2 hb⟩ := by
      refine (φ u).injective (Subtype.ext ?_)
      rw [hG2, hfix u _ rfl]
      exact h
    rw [e]
  let l : Path b b :=
    { toFun := fun t => F (0, t)
      continuous_toFun := hF.comp (by fun_prop)
      source' := hFb 0 0 (m 0).source
      target' := hFb 0 1 (m 0).target }
  refine ⟨T, hT01.1, hT01.2.ne, hm 0, l, hF0, Path.HomotopicIn.of_homotopy
    { toFun := F
      continuous_toFun := hF
      map_zero_left := fun t => rfl
      map_one_left := hF1
      prop' := fun u t ht => ?_ } hFmem⟩
  rcases ht with rfl | rfl
  · exact (hFb u 0 (m u).source).trans l.source.symm
  · exact (hFb u 1 (m u).target).trans l.target.symm

/-- **The meridians along an arc system form a free basis of the fundamental group of the
punctured disc.** -/
theorem bijective_of_isMeridianHom {bs : puncturedDisc p} (ha : IsArcSystem p bs a)
    {e : FreeGroup (Fin k) →* (FundamentalGroup (puncturedDisc p) bs)ᵐᵒᵖ}
    (he : IsMeridianHom a e) : Function.Bijective e := by
  obtain ⟨δ, t, a', ha', hS, ht0, hline, hmer⟩ := exists_starArcs ha
  have he' : IsMeridianHom a' e := by
    choose τ τ' hτ hτ' h using hmer
    refine (isMeridianHom_iff ha' hτ').2 fun j => ?_
    rw [(isMeridianHom_iff ha hτ).1 he j]
    exact loopClass_eq (h j)
  let ρ : I → Fin k → I := fun u j => Icc.convexComb 1 (t j) u
  have hρ : ∀ u j, ρ u j ≠ 0 := by
    intro u j
    have hu : 0 ≤ (u : ℝ) := u.2.1
    have hu' : (u : ℝ) ≤ 1 := u.2.2
    have ht : (0 : ℝ) < t j := unitInterval.pos_iff_ne_zero.2 (ht0 j)
    rw [← unitInterval.pos_iff_ne_zero, ← Subtype.coe_lt_coe]
    simp only [ρ, Icc.coe_convexComb, Icc.coe_zero, Icc.coe_one]
    nlinarith [mul_nonneg (sub_nonneg.2 hu') (sub_nonneg.2 (t j).2.2)]
  obtain ⟨c, hc⟩ : ∃ c : I → Fin k → ℂ, c = fun u j => a' j (ρ u j) := ⟨_, rfl⟩
  have hc0 : c 0 = p := by simp [hc, ρ, (ha'.2.1 _).2]
  have hc1 : c 1 = fun j => a' j (t j) := by simp [hc, ρ]
  have hcc : Continuous c := by rw [hc]; fun_prop
  have hinj : ∀ u, Function.Injective (c u) := fun u i j e => by
    subst hc
    exact by_contra fun hij => hρ u i (ha'.2.2.2.2.1 i j hij _ _ e).1
  have hnorm : ∀ u j, ‖c u j‖ < 1 := fun u j => by
    subst hc
    exact ha'.2.2.2.1 j _ (hρ u j)
  have hne : ∀ u j, c u j ≠ bs := fun u j e => by
    subst hc
    exact hρ u j (ha'.2.2.1 j (e.trans (ha'.2.1 j).1.symm))
  subst hc0
  obtain ⟨Φ, -, -, -, -, hΦb, hΦ⟩ :=
    exists_homeomorph_of_motion hcc hinj hnorm (mem_closedBall_zero_iff.1 ha'.1) hne
  have hS' : IsStar (c 1) (bs : ℂ) δ := hc1 ▸ hS
  have hΦbs : (Φ bs : ℂ) = bs := hΦb bs rfl
  let bq : puncturedDisc (c 1) := ⟨bs, hΦbs ▸ (Φ bs).2⟩
  have hbq : Φ bs = bq := Subtype.ext hΦbs
  let f := FundamentalGroup.mapOfEq (Φ : C(puncturedDisc (c 0), puncturedDisc (c 1))) hbq
  have haq := hS'.isArcSystem
  choose τp hτp using exists_isMeridianAt ha'
  choose τq hτq using exists_isMeridianAt (b := (bq : ℂ)) haq
  have key : IsMeridianHom (fun j => straightArc (bs : ℂ) (c 1 j))
      ((MonoidHom.op f).comp e) := by
    refine (isMeridianHom_iff (bs := bq) haq hτq).2 fun j => ?_
    let A : I → C(I, ℂ) := fun u => (a' j).comp ⟨fun s => ρ u j * s, by fun_prop⟩
    have hcu : ∀ u i, c u i = a' i (ρ u i) := fun u i => congrFun (congrFun hc u) i
    have hAmem : ∀ u s, s ≠ 1 → A u s ∈ puncturedDisc (c u) := fun u s hs => by
      refine ⟨?_, ?_⟩
      · rcases eq_or_ne (ρ u j * s) 0 with h | h
        · simpa [A, h, (ha'.2.1 j).1] using ha'.1
        · exact mem_closedBall_zero_iff.2 (ha'.2.2.2.1 j _ h).le
      · rintro ⟨i, hi⟩
        rw [hcu] at hi
        replace hi : a' i (ρ u i) = a' j (ρ u j * s) := hi
        rcases eq_or_ne i j with rfl | hij
        · have := congrArg Subtype.val (ha'.2.2.1 i hi)
          rw [Icc.coe_mul] at this
          refine hs (Subtype.ext (mul_left_cancel₀
            (unitInterval.coe_ne_zero.2 (hρ u i)) ?_))
          rw [Icc.coe_one, mul_one]
          exact this.symm
        · exact hρ u i (ha'.2.2.2.2.1 i j hij _ _ hi).1
    obtain ⟨T, hT, hT1, hm, l, hl, hh⟩ := hΦ j A
      (by show Continuous fun w : I × I => a' j (ρ w.1 j * w.2); fun_prop)
      (fun u => by simp [A, (ha'.2.1 j).1]) (fun u => by simp [A, hcu])
      hAmem (max (τp j) (τq j))
      (max_lt (lt_of_le_of_ne le_top ((hτp j).ne_one ha'))
        (lt_of_le_of_ne le_top ((hτq j).ne_one haq))).ne
    have hA0 : A 0 = a' j := ContinuousMap.ext fun s => by simp [A, ρ]
    have hA1 : A 1 = straightArc bs (c 1 j) := ContinuousMap.ext fun s => by
      simp [A, ρ, hline j s, hcu]
    have h0 := (hτp j).homotopicIn_of_le ha' ((le_max_left _ _).trans hT) hT1
    have h1 := (hτq j).homotopicIn_of_le haq ((le_max_right _ _).trans hT) hT1
    simp only [hA0, hA1] at hm hl hh
    show MonoidHom.op f (e (FreeGroup.of j)) = _
    rw [(isMeridianHom_iff ha' hτp).1 he' j, loopClass_eq h0, loopClass_eq (bs := bq) h1,
      mapOfEq_loopClass (bs := bs) (bq := bq) _ hbq _ hh.mem_left fun t => (hl t).symm]
    exact loopClass_eq (bs := bq) hh
  have hbij := hS'.bijective (bs := bq) rfl key
  have hf : Function.Bijective (MonoidHom.op f) := by
    have hΦf : Function.Bijective f := Φ.bijective_mapOfEq hbq
    exact MulOpposite.op_bijective.comp (hΦf.comp MulOpposite.unop_bijective)
  exact (hf.of_comp_iff' e).1 hbij

end LinkHomotopy.Plane

end
