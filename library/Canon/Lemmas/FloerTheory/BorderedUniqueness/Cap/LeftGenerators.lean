/-
The capped left piece of a glued diagram: generators, base region and admissibility.
-/
import Canon.Lemmas.BorderedFloer.CurveArcs
import Canon.Lemmas.BorderedFloer.Gluing.Generators
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.Admissible
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.LeftBased

/-!
# The capped left piece

All crossings of the capped left piece are crossings of the left diagram, so its generators are the
generators of that diagram that occupy the arc it holds.  Outside the left core it has one curve,
half of that glued arc, whose complement there is connected, so there is only the region of the
basepoint.  Hence a periodic domain is its part in the left piece and vanishes when the left
diagram is admissible.

## Main results

* `FloerTheory.BorderedUniqueness.Cap.exists_leftGenerator_equiv`: the bijection, which keeps the
  points.
* `FloerTheory.BorderedUniqueness.Cap.mem_baseRegion_leftBased`: outside the left core there is only
  the region of the basepoint.
* `FloerTheory.BorderedUniqueness.Cap.isAdmissible_leftBased`: the admissibility.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Metric HeegaardFloer FloerAnalysis Manifold3 BorderedFloer BorderedFloer.Gluing
open FarFloer.Based

noncomputable section

namespace FloerTheory.BorderedUniqueness.Cap

variable {W : PointedMatchedCircle 1} (L : AnalyticBorderedDiagram W.reverse)
  (H : AnalyticBorderedDiagram W) (i : Fin 2)

/-- A set of crossings of the left diagram is matched on the capped left piece exactly when it is
a generator that occupies the arc of this piece. -/
theorem isMatched_left_image {x : Set L.Surface} (hx : x ⊆ crossings L) :
    IsMatched (fun k => range ((leftBased L H i).lower k))
        (fun j => range ((leftBased L H i).upper j)) (left L H '' x) ↔
      ∃ g : L.IsGenerator x, Fin.rev i ∈ L.occupied ⟨x, g⟩ := by
  classical
  have hd : ∀ y ∈ x, y ∉ L.endChart.symm '' ball 0 (1 / 2) := fun y hy =>
    notMem_disc L (crossings_notMem L (hx hy)) (ball_subset_ball (by norm_num))
  have hkey : ∀ (C : Set (GluedSurface L H)) (A : Set L.Surface),
      (∀ y ∈ x, (left L H y ∈ C ↔ y ∈ A)) →
      ((∃! p, p ∈ left L H '' x ∧ p ∈ C) ↔ ∃! y, y ∈ x ∧ y ∈ A) := by
    intro C A hA
    have := existsUnique_union_iff L H (x₂ := ∅) hx (empty_subset _) (A₂ := ∅) (C := C) (A₁ := A)
      hA (fun _ h => h.elim)
    simpa using this
  have halpha : ∀ a, ∀ y ∈ x, (left L H y ∈ range (lowerCircle L H (.inl (.inl a))) ↔
      y ∈ range (L.alpha a)) := fun a y hy =>
    ⟨fun ⟨s, hs⟩ => ⟨s, (left L H).injOn (mem_piece L H (notMem_disc L (alpha_notMem L a s)
      (ball_subset_ball (by norm_num)))) (mem_piece L H (hd y hy)) hs⟩,
      fun ⟨s, hs⟩ => ⟨s, congrArg (left L H) hs⟩⟩
  have hbeta : ∀ j, ∀ y ∈ x, (left L H y ∈ range (upperCircle L H (.inl j)) ↔
      y ∈ range (L.beta j)) := fun j y hy =>
    ⟨fun ⟨s, hs⟩ => ⟨s, (left L H).injOn (mem_piece L H (notMem_disc L (beta_notMem L j s)
      (ball_subset_ball (by norm_num)))) (mem_piece L H (hd y hy)) hs⟩,
      fun ⟨s, hs⟩ => ⟨s, congrArg (left L H) hs⟩⟩
  have harc : ∀ l, ∀ y ∈ x, (left L H y ∈ range (lowerCircle L H (.inr l)) ↔
      y ∈ range (L.arc l)) := by
    intro l y hy
    show left L H y ∈ range (gluedArcCircle L H l) ↔ _
    rw [range_gluedArcCircle]
    exact ⟨mem_arc_of_left L H (hd y hy),
      fun h => (mem_gluedArc_iff L H l _).2 (.inl ⟨y, ⟨h, hd y hy⟩, rfl⟩)⟩
  constructor
  · rintro ⟨hsub, hlo, hup⟩
    have hi : ∃! y, y ∈ x ∧ y ∈ range (L.arc (Fin.rev i)) := by
      have := hlo (finSumFinEquiv (.inl 0))
      simp only [leftLower, lowerPlace, Sum.elim_inl, Equiv.symm_apply_apply] at this
      exact (hkey _ _ (harc (Fin.rev i))).1 this
    have hnone : ∀ l, l ≠ Fin.rev i → x ∩ range (L.arc l) = ∅ := fun l hl => by
      refine eq_empty_of_forall_notMem fun y ⟨hy, hyl⟩ => ?_
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hsub ⟨y, hy, rfl⟩).1
      refine disjoint_left.1 ((lowerCircle_spec L H).2 (fun e => ?_)) ((harc l y hy).2 hyl) hk
      revert e
      simp only [lowerPlace, Sum.elim_inl]
      rcases finSumFinEquiv.symm k with u | a <;> simp [hl]
    refine ⟨⟨hx, fun j => ?_, fun a => ?_, fun l => ?_⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hi.exists⟩⟩
    · exact (hkey _ _ (hbeta j)).1 (hup j)
    · have := hlo (finSumFinEquiv (.inr a))
      simp only [leftLower, lowerPlace, Sum.elim_inl, Equiv.symm_apply_apply, Sum.elim_inr] at this
      exact (hkey _ _ (halpha a)).1 this
    · rcases eq_or_ne l (Fin.rev i) with rfl | hl
      · exact fun p hp q hq => hi.unique hp hq
      · simp [hnone l hl]
  · rintro ⟨g, hocc⟩
    obtain ⟨l, hl⟩ := Finset.card_eq_one.1 (CurveArcs.card_occupied (⟨x, g⟩ : L.Generator))
    obtain rfl : Fin.rev i = l := by simpa [hl] using hocc
    refine ⟨?_, fun k => ?_, fun j => (hkey _ _ (hbeta j)).2 (g.2.1 j)⟩
    · rintro _ ⟨y, hy, rfl⟩
      refine ⟨?_, ?_⟩
      · rcases (hx hy).1.1 with (h | h) | h
        · exact absurd h (hx hy).1.2
        · obtain ⟨a, ha⟩ := mem_iUnion.1 h
          refine mem_iUnion.2 ⟨finSumFinEquiv (.inr a), ?_⟩
          simp only [leftLower, lowerPlace, Sum.elim_inl, Equiv.symm_apply_apply, Sum.elim_inr]
          exact (halpha a y hy).2 ha
        · obtain ⟨l', hl'⟩ := mem_iUnion.1 h
          have hmem : l' ∈ L.occupied ⟨x, g⟩ :=
            Finset.mem_filter.2 ⟨Finset.mem_univ _, y, hy, hl'⟩
          obtain rfl : l' = Fin.rev i := by simpa [hl] using hmem
          refine mem_iUnion.2 ⟨finSumFinEquiv (.inl 0), ?_⟩
          simp only [leftLower, lowerPlace, Sum.elim_inl, Equiv.symm_apply_apply]
          exact (harc _ y hy).2 hl'
      · obtain ⟨j, hj⟩ := mem_iUnion.1 (hx hy).2
        exact mem_iUnion.2 ⟨j, (hbeta j y hy).2 hj⟩
    · obtain ⟨u, rfl⟩ := finSumFinEquiv.surjective k
      simp only [leftLower, lowerPlace, Sum.elim_inl, Equiv.symm_apply_apply]
      rcases u with u | a
      · rw [Sum.elim_inl]
        refine (hkey _ _ (harc _)).2 ?_
        obtain ⟨y, hy⟩ := (Finset.mem_filter.1 hocc).2
        exact ⟨y, hy, fun y' hy' => g.2.2.2 _ hy' hy⟩
      · rw [Sum.elim_inr]
        exact (hkey _ _ (halpha a)).2 (g.2.2.1 a)

/-- **The generators of the capped left piece** are the generators of the left diagram that occupy
its arc; a tuple of a generator runs over the points of this. -/
theorem exists_leftGenerator_equiv :
    ∃ e : (leftBased L H i).Generator ≃ {x : L.Generator // Fin.rev i ∈ L.occupied x},
      ∀ z t, SymmetricProductSpace.mk t = z.1 → range t = left L H '' (e z).1.1 := by
  obtain ⟨e, he⟩ := nonempty_torus_equiv (leftBased L H i).lower_disjoint
    (leftBased L H i).upper_disjoint
  let f : {x : L.Generator // Fin.rev i ∈ L.occupied x} → (leftBased L H i).Generator := fun x =>
    e.symm ⟨left L H '' x.1.1,
      (isMatched_left_image L H i (generator_subset L x.1)).2 ⟨x.1.2, x.2⟩⟩
  have hsrc : ∀ x : L.Generator, x.1 ⊆ (left L H).source := fun x p hp => mem_piece L H
    (notMem_disc L (crossings_notMem L (generator_subset L x hp)) (ball_subset_ball (by norm_num)))
  have hinj : Injective f := fun x x' h => Subtype.ext (Subtype.ext
    (((left L H).injOn.image_eq_image_iff (hsrc x.1) (hsrc x'.1)).1
      (congrArg Subtype.val (e.symm.injective h))))
  have hsurj : Surjective f := fun z => by
    set X : Set (GluedSurface L H) := (e z).1
    have hm := (e z).2
    set x := crossings L ∩ left L H ⁻¹' X
    have hX : left L H '' x = X := by
      refine subset_antisymm (image_subset_iff.2 inter_subset_right) fun p hp => ?_
      obtain ⟨j, s, rfl⟩ := mem_iUnion.1 (hm.1 hp).2
      have hd := notMem_disc L (beta_notMem L j s)
        (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1))
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hm.1 hp).1
      refine ⟨L.beta j s, ⟨⟨⟨(left_mem_lower_iff L H hd).1 (mem_iUnion.2 ⟨_, hk⟩), fun h => ?_⟩,
        mem_iUnion.2 ⟨j, s, rfl⟩⟩, hp⟩, rfl⟩
      exact hd (h.symm ▸ puncture_mem L (by norm_num))
    obtain ⟨g, hocc⟩ := (isMatched_left_image L H i inter_subset_left).1
      (by rw [show left L H '' x = (e z).1 from hX]; exact hm)
    exact ⟨⟨⟨x, g⟩, hocc⟩, e.injective ((e.apply_symm_apply _).trans (Subtype.ext hX))⟩
  refine ⟨(Equiv.ofBijective f ⟨hinj, hsurj⟩).symm, fun z t ht => ?_⟩
  obtain ⟨x, rfl⟩ := hsurj z
  rw [show (Equiv.ofBijective f ⟨hinj, hsurj⟩).symm (f x) = x from
    Equiv.ofBijective_symm_apply_apply f ⟨hinj, hsurj⟩ x]
  exact (he _ t ht).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))

/-- A point of the neck, in the chart of the right diagram. -/
theorem neckAt_eq_right_symm {r : ℝ} (hr : r ∈ Ioo (1 / 16 : ℝ) 1) (θ : ℝ) :
    neckAt L H r θ = right L H (H.endChart.symm
      (((1 / (16 * r) : ℝ) : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I))) := by
  have hn := norm_neckAt (θ := θ) (show 0 ≤ r by linarith [hr.1])
  rw [neckAt, left_symm_eq_right L H (hn.symm ▸ hr.1) (hn.symm ▸ hr.2)]
  congr 2
  push_cast
  rw [neg_mul, Complex.exp_neg]
  field_simp

/-- Between two curves of the neck its end at the right diagram is off the lower circles. -/
theorem notMem_lower_neckAt_eighth {θ : ℝ} (hθ : θ ∈ Ioc (-(2 * π)) 0)
    (h : ∀ q, θ ≠ neckAngle L H q (1 / 8)) :
    neckAt L H (1 / 8) θ ∉ circleSet (lowerCircle L H) := by
  rw [neckAt_eq_right_symm L H ⟨by norm_num, by norm_num⟩,
    show (1 : ℝ) / (16 * (1 / 8)) = 1 / 2 by norm_num,
    right_mem_lower_iff L H (halfPoint_notMem H _)]
  intro hA
  set z := ((1 / 2 : ℝ) : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)
  have hn : ‖z‖ = 1 / 2 := norm_neckAt (by norm_num)
  obtain ⟨q, hq⟩ := (DomainFiniteness.symm_mem_curves_iff H
    (mem_ball_zero_iff.2 (hn.trans_lt (by norm_num)))
    (norm_ne_zero_iff.1 (by rw [hn]; norm_num))).1 (.inl hA)
  rw [hn] at hq
  have hexp := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by norm_num : (1 / 2 : ℝ) ≠ 0)) hq
  obtain ⟨p, rfl⟩ := Fin.rev_surjective q
  refine h p ?_
  rw [neckAngle, bend_of_le (by norm_num), sub_self, zero_mul, one_mul, zero_add]
  refine eq_of_exp_eq' hθ ⟨?_, ?_⟩ ?_
  · linarith [(H.angle_spec.2 p.rev).2]
  · linarith [(H.angle_spec.2 p.rev).1]
  · have hinv := congrArg (fun w : ℂ => w⁻¹) hexp
    simp only [← Complex.exp_neg] at hinv
    push_cast at hinv ⊢
    rw [neg_mul, neg_neg] at hinv
    rw [hinv, show (-(H.angle p.rev : ℂ) - 2 * (π : ℂ)) * Complex.I =
        -((H.angle p.rev : ℂ) * Complex.I) + -(2 * (π : ℂ) * Complex.I) by ring,
      Complex.exp_add, Complex.exp_neg (2 * (π : ℂ) * Complex.I), Complex.exp_two_pi_mul_I,
      inv_one, mul_one]

/-- Outside a disc of radius between `1/8` and `1/2` of the right piece and off sets that miss
this part, the points off the lower circles of the capped left piece are joined to the
basepoint. -/
theorem basepoint_mem_connectedComponentIn_left {ρ : ℝ} (hρ : ρ ∈ Ico (1 / 8 : ℝ) (1 / 4))
    {X : Set (GluedSurface L H)}
    (hX : Disjoint X (right L H '' (H.endChart.symm '' closedBall 0 ρ)ᶜ)) {p : GluedSurface L H}
    (hpO : p ∈ right L H '' (H.endChart.symm '' closedBall 0 ρ)ᶜ)
    (hp : p ∈ (circleSet (leftLower L H i) ∪ X)ᶜ) :
    gluedBasepoint L H ∈ connectedComponentIn (circleSet (leftLower L H i) ∪ X)ᶜ p := by
  set O : Set (GluedSurface L H) := right L H '' (H.endChart.symm '' closedBall 0 ρ)ᶜ
  have hρ16 : (1 / 16 : ℝ) ≤ ρ := by linarith [hρ.1]
  have hO : IsOpen O := (right L H).isOpen_image_of_subset_source
    (isCompact_disc H (by linarith [hρ.2])).isClosed.isOpen_compl
    fun x hx => mem_right_of_notMem L H hρ16 hx
  -- the radii of the neck in the part
  have hb : 1 / 4 < 1 / (16 * ρ) := by
    rw [lt_div_iff₀ (by linarith [hρ.1])]
    linarith [hρ.2]
  have hb' : 1 / (16 * ρ) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith [hρ.1])]
    linarith [hρ.1]
  have hneckO : ∀ r ∈ Ico (1 / 8 : ℝ) (1 / (16 * ρ)), ∀ θ : ℝ, neckAt L H r θ ∈ O := by
    intro r hr θ
    have hr16 : r < 1 := by linarith [hr.2, hb']
    rw [neckAt_eq_right_symm L H ⟨by linarith [hr.1], hr16⟩]
    refine ⟨_, fun h => ?_, rfl⟩
    have hn := norm_neckAt (θ := -θ) (show (0 : ℝ) ≤ 1 / (16 * r) by
      exact div_nonneg zero_le_one (by linarith [hr.1]))
    rw [symm_mem_disc_iff H (hn.trans_lt (by
      rw [div_lt_one (by linarith [hr.1])]; linarith [hr.1])) (by linarith [hρ.2]), hn,
      div_le_iff₀ (by linarith [hr.1])] at h
    have := hr.2
    rw [lt_div_iff₀ (by linarith [hρ.1])] at this
    nlinarith
  -- the part off the glued lower circles is connected
  set U := O \ circleSet (lowerCircle L H) with hU
  set P := right L H '' ((H.endChart.symm '' ball 0 (1 / 2))ᶜ \ H.alphaSet)
  have hP : IsPreconnected P := by
    refine (isPreconnected_outside H (alphaSet_radial H) ?_).image _
      ((right L H).continuousOn.mono fun x hx => mem_piece' L H hx.1)
    rw [union_eq_right.2 (singleton_subset_iff.2 (.inl (.inl rfl)))]
    exact H.connected.1.isPreconnected
  have hPU : P ⊆ U := fun _ ⟨x, hx, he⟩ => he ▸
    ⟨⟨x, notMem_disc_of_ball (by linarith [hρ.2]) hx.1, rfl⟩,
      fun h => hx.2 ((right_mem_lower_iff L H hx.1).1 h)⟩
  have hend : ∀ θ, neckAt L H (1 / 8) θ ∉ circleSet (lowerCircle L H) →
      neckAt L H (1 / 8) θ ∈ P := fun θ h => by
    have he := neckAt_eq_right_symm L H (r := 1 / 8) ⟨by norm_num, by norm_num⟩ θ
    rw [show (1 : ℝ) / (16 * (1 / 8)) = 1 / 2 by norm_num] at he
    rw [he] at h ⊢
    exact ⟨_, ⟨halfPoint_notMem H _, fun hA =>
      h ((right_mem_lower_iff L H (halfPoint_notMem H _)).2 hA)⟩, rfl⟩
  have hjoin : ∀ q ∈ U, ∃ T ⊆ U, IsPreconnected T ∧ q ∈ T ∧ P ⊆ T := by
    rintro _ ⟨⟨x, hx, rfl⟩, hq⟩
    by_cases hd : x ∈ H.endChart.symm '' ball 0 (1 / 2)
    · obtain ⟨z, hz, rfl⟩ := hd
      rw [mem_ball_zero_iff] at hz
      have hzρ : ρ < ‖z‖ :=
        not_le.1 fun h => hx ((symm_mem_disc_iff H (by linarith) (by linarith [hρ.2])).2 h)
      set r := 1 / (16 * ‖z‖) with hr
      have hz0 : 0 < ‖z‖ := by linarith [hρ.1]
      have hr8 : 1 / 8 < r := by
        rw [hr, lt_div_iff₀ (by linarith)]
        linarith
      have hrρ : r < 1 / (16 * ρ) :=
        one_div_lt_one_div_of_lt (by linarith [hρ.1]) (by linarith)
      obtain ⟨θ, hθ, he⟩ := exists_neck_angle L H r (-Complex.arg z)
      have he' : neckAt L H r θ = right L H (H.endChart.symm z) := by
        rw [he, neckAt_eq_right_symm L H ⟨by linarith, by linarith [hb']⟩, neg_neg,
          show 1 / (16 * r) = ‖z‖ by rw [hr]; field_simp, Complex.norm_mul_exp_arg_mul_I]
      rw [← he'] at hq ⊢
      obtain ⟨f, hf, hfr, hfs⟩ := exists_between (fun q => (contDiff_neckAngle L H q).continuous)
        (neckAngle_mem L H) (neckAngle_strictAnti L H) hθ fun q' hq' => hq (mem_iUnion.2
          ⟨.inr (W.reverse.matching q'), (range_gluedArcCircle L H _).symm ▸
            (mem_gluedArc_iff L H _ _).2
              (.inr (.inr ⟨q', rfl, r, ⟨hr8, by linarith [hb']⟩, hq' ▸ rfl⟩))⟩)
      have h8 : neckAt L H (1 / 8) (f (1 / 8)) ∉ circleSet (lowerCircle L H) :=
        notMem_lower_neckAt_eighth L H (hfs _).1 (hfs _).2
      set Q := (fun s => neckAt L H s (f s)) '' Icc (1 / 8) r
      have hQ : Q ⊆ U := fun _ ⟨s, hs, hse⟩ => hse ▸
        ⟨hneckO s ⟨hs.1, hs.2.trans_lt hrρ⟩ _, by
          rcases hs.1.eq_or_lt with rfl | h
          · exact h8
          · exact neckAt_notMem_lower L H ⟨h, by linarith [hs.2, hb']⟩ (hfs s).1 (hfs s).2⟩
      exact ⟨Q ∪ P, union_subset hQ hPU, IsPreconnected.union _
        ⟨1 / 8, left_mem_Icc.2 hr8.le, rfl⟩ (hend _ h8)
        (isPreconnected_Icc.image _ ((continuousOn_neckAt L H hf).mono fun s hs =>
          ⟨by linarith [hs.1], by linarith [hs.2, hb']⟩)) hP,
        .inl ⟨r, right_mem_Icc.2 hr8.le, by simp only [hfr]⟩, subset_union_right⟩
    · exact ⟨P, hPU, hP, ⟨x, ⟨hd, fun h => hq ((right_mem_lower_iff L H hd).2 h)⟩, rfl⟩,
        subset_rfl⟩
  have hzero : neckAt L H (1 / 8) 0 ∈ P := hend 0 fun h =>
    neckAt_zero_notMem L H ⟨by norm_num, by norm_num⟩ (.inl h)
  have hUc : IsPreconnected U := isPreconnected_of_forall (neckAt L H (1 / 8) 0) fun q hq => by
    obtain ⟨T, hT, hTc, hqT, hPT⟩ := hjoin q hq
    exact ⟨T, hT, hPT hzero, hqT, hTc⟩
  -- it is dense in the part off the circles of the capped left piece
  set S := O ∩ (circleSet (leftLower L H i) ∪ X)ᶜ
  have hUS : U ⊆ S := fun q hq => ⟨hq.1, fun h => h.elim
    (fun h => hq.2
      ((iUnion_subset fun k => subset_iUnion (fun a => range (lowerCircle L H a)) _) h))
    fun h => disjoint_left.1 hX h hq.1⟩
  have hS : IsPreconnected S := hUc.subset_closure hUS
    fun q hq => (dense_compl_lower L H).open_subset_closure_inter hO hq.1
  have hw : gluedBasepoint L H ∈ S := hUS ⟨hneckO _ ⟨by norm_num, hb⟩ 0,
    (isPreconnected_compl_lowerCircle L H).2⟩
  exact hS.subset_connectedComponentIn ⟨hpO, hp⟩ inter_subset_right hw

/-- **Outside the left core there is only the region of the basepoint of the capped left
piece.** -/
theorem mem_baseRegion_leftBased {p : GluedSurface L H}
    (hp : p ∈ offCurves (range ∘ (leftBased L H i).lower) (range ∘ (leftBased L H i).upper))
    (hK : p ∉ interior (leftCore L H)) : p ∈ (leftBased L H i).baseRegion := by
  have hpO : p ∈ right L H '' (H.endChart.symm '' closedBall 0 (5 / 32))ᶜ := by
    rcases exists_outer_or_neck L H p with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨r, hr, θ, -, rfl⟩
    · exact absurd (left_mem_interior_leftCore L H (notMem_disc_of_ball (by norm_num) hx)) hK
    · exact ⟨y, notMem_disc_of_ball (by norm_num) hy, rfl⟩
    have hr3 : r ≤ 1 / 3 := not_lt.1 fun h => hK (left_mem_interior_leftCore L H fun h' => by
      have hn := norm_neckAt (θ := θ) (show 0 ≤ r by linarith [hr.1])
      rw [symm_mem_disc_iff L (hn.trans_lt (by linarith [hr.2])) (by norm_num), hn] at h'
      linarith)
    rw [neckAt_eq_right_symm L H ⟨by linarith [hr.1], by linarith [hr.2]⟩]
    refine ⟨_, fun h => ?_, rfl⟩
    have hn := norm_neckAt (θ := -θ) (show (0 : ℝ) ≤ 1 / (16 * r) by
      exact div_nonneg zero_le_one (by linarith [hr.1]))
    rw [symm_mem_disc_iff H (hn.trans_lt (by
      rw [div_lt_one (by linarith [hr.1])]; linarith [hr.1])) (by norm_num), hn,
      div_le_iff₀ (by linarith [hr.1])] at h
    linarith
  have hX : Disjoint (circleSet (leftBased L H i).upper)
      (right L H '' (H.endChart.symm '' closedBall 0 (5 / 32))ᶜ) := by
    refine disjoint_left.2 ?_
    rintro q hq ⟨y, hy, rfl⟩
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 hq
    exact left_ne_right L H (beta_notMem L j s) (mem_right_of_notMem L H (by norm_num) hy) hs
  have h := basepoint_mem_connectedComponentIn_left L H i ⟨by norm_num, by norm_num⟩ hX hpO hp
  exact mem_iUnion.2 ⟨0, connectedComponentIn_eq h ▸ mem_connectedComponentIn hp⟩

/-- The circles of the capped left piece with the other glued arc are, on the left piece outside
the disc of radius `1/2`, those of the left diagram. -/
theorem left_mem_leftBased_iff {x : L.Surface} (hx : x ∉ L.endChart.symm '' ball 0 (1 / 2)) :
    (left L H x ∈ circleSet (leftBased L H i).lower ∪ range (lowerCircle L H (.inr i)) ↔
        x ∈ L.alphaSet) ∧
      (left L H x ∈ circleSet (leftBased L H i).upper ↔ x ∈ L.betaSet) := by
  rw [← left_mem_lower_iff L H hx, ← left_mem_upper_iff L H (mem_piece L H hx)]
  refine ⟨⟨?_, fun h => ?_⟩, ⟨?_, fun h => ?_⟩⟩
  · rintro (h | h)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨_, hk⟩
    · exact mem_iUnion.2 ⟨_, h⟩
  · obtain ⟨a, ha⟩ := mem_iUnion.1 h
    obtain ⟨c, rfl⟩ := (lowerPlace_bijective L H i).2 a
    rcases c with c | c
    · exact .inl (mem_iUnion.2 ⟨c, ha⟩)
    · rcases hc : finSumFinEquiv.symm c with u | a
      · exact .inr (by simpa [lowerPlace, cappedIndex, hc] using ha)
      · obtain ⟨s, hs⟩ := (by simpa [lowerPlace, cappedIndex, hc] using ha :
          left L H x ∈ range (lowerCircle L H (.inl (.inr a))))
        exact absurd hs.symm (right_ne_left L H (alpha_notMem H a s) (mem_piece L H hx))
  · intro h
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨Sum.inl k, hk⟩
  · obtain ⟨j | j, hj⟩ := mem_iUnion.1 h
    · exact mem_iUnion.2 ⟨j, hj⟩
    · obtain ⟨s, hs⟩ := hj
      exact absurd hs.symm (right_ne_left L H (beta_notMem H j s) (mem_piece L H hx))

/-- **The capped left piece of an admissible diagram is admissible.** -/
theorem isAdmissible_leftBased (h : L.IsAdmissible) : (leftBased L H i).IsAdmissible := by
  intro P hP hpos
  set A := circleSet (leftBased L H i).lower
  set U := circleSet (leftBased L H i).upper
  set G := circleSet (lowerCircle L H) ∪ circleSet (upperCircle L H)
  have hclosed : ∀ a, IsClosed (range (lowerCircle L H a)) := fun a =>
    (isCompact_range ((lowerCircle_spec L H).1 a).contMDiff.continuous).isClosed
  have hA : IsClosed A := isClosed_iUnion_of_finite fun _ => hclosed _
  have hsubA : A ⊆ circleSet (lowerCircle L H) :=
    iUnion_subset fun k => subset_iUnion (fun a => range (lowerCircle L H a)) _
  have hsubU : U ⊆ circleSet (upperCircle L H) :=
    iUnion_subset fun k => subset_iUnion (fun a => range (upperCircle L H a)) (Sum.inl k)
  have hoff : (univ : Set (GluedSurface L H)) \ (A ∪ U) =
      offCurves (range ∘ (leftBased L H i).lower) (range ∘ (leftBased L H i).upper) :=
    (compl_eq_univ_sdiff _).symm
  have hsub : Gᶜ ⊆ univ \ (A ∪ U) := fun p hp =>
    ⟨mem_univ _, fun h => hp (h.imp (fun h => hsubA h) fun h => hsubU h)⟩
  -- outside the core
  have hbase : ∀ p ∈ univ \ (A ∪ U), p ∉ interior (leftCore L H) → P p = 0 := by
    intro p hp hK
    have hb := mem_baseRegion_leftBased L H i (hoff ▸ hp) hK
    rw [(leftBased L H i).baseRegion_eq rfl 0, ← hoff] at hb
    rw [hP.1 _ ⟨mem_univ _, (leftBased L H i).w_notMem 0⟩ p hb]
    exact hP.2.1 _ ⟨0, rfl⟩
  -- the part in the left piece
  set E := range (lowerCircle L H (.inr i))
  have hdisj : Disjoint (E ∩ U) A := disjoint_left.2 fun p hp hpA => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hpA
    refine disjoint_left.1 ((lowerCircle_spec L H).2 fun e => ?_) hp.1 hk
    have h' : lowerPlace L H i (.inr (finSumFinEquiv (.inl 0))) = lowerPlace L H i (.inl k) := by
      simpa [lowerPlace, cappedIndex] using e
    exact Sum.inr_ne_inl ((lowerPlace_bijective L H i).1 h')
  have hd : ∀ x ∉ L.endChart.symm '' ball 0 (1 / 2), x ∈ (left L H).source :=
    fun x hx => mem_piece L H hx
  have hL := fun x hx => (left_mem_leftBased_iff L H i (x := x) hx).1
  have hU := fun x hx => (left_mem_leftBased_iff L H i (x := x) hx).2
  have hzero : ∀ r ∈ Ico (1 / 2 : ℝ) 1, P (left L H (L.endChart.symm (r : ℂ))) = 0 := by
    intro r hr
    rw [show left L H (L.endChart.symm (r : ℂ)) = neckAt L H r 0 by simp [neckAt]]
    rw [hP.1 _ ⟨mem_univ _, (leftBased L H i).w_notMem 0⟩ _
      (connectedComponentIn_mono _ hsub
        (neckAt_zero_mem_component L H ⟨by linarith [hr.1], hr.2⟩))]
    exact hP.2.1 _ ⟨0, rfl⟩
  have hper := isPeriodicDomain_restrict L (left L H)
    (isPeriodicDomain_union hP hA (hclosed _) hdisj) hd hL hU hzero
  have hz := h _ hper fun x hx => hpos _ ⟨mem_univ _, fun h' =>
    restrict_notMem L (left L H) hL hU hx (h'.imp_left Or.inl)⟩
  -- off all the glued curves the domain is zero, so everywhere
  have hall : ∀ p ∉ G, P p = 0 := by
    intro p hp
    rcases exists_outer_or_neck L H p with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨r, hr, θ, hθ, rfl⟩
    · have hx' : x ∉ L.alphaSet ∪ L.betaSet := fun h' => hp (h'.imp
        (left_mem_lower_iff L H hx).2 (left_mem_upper_iff L H (hd x hx)).2)
      have := hz x hx'
      rwa [restrictDomain, radialPush_of_notMem L hx] at this
    · refine hbase _ (hsub hp) fun hI => ?_
      obtain ⟨x, hx, he⟩ := interior_subset hI
      obtain ⟨z, hz, -, rfl, rfl⟩ := (left_eq_right_iff L H
        (mem_left_of_notMem L H le_rfl (notMem_disc_of_ball (by norm_num) hx))
        (mem_piece' L H hy)).1 he
      have h3 : 1 / 3 ≤ ‖z‖ := not_lt.1 fun h => hx ⟨z, mem_ball_zero_iff.2 h, rfl⟩
      refine hy ⟨_, mem_ball_zero_iff.2 ?_, rfl⟩
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, div_lt_iff₀ (by linarith)]
      linarith
    · obtain ⟨f, hf, hfr, hfs⟩ := exists_between (fun q => (contDiff_neckAngle L H q).continuous)
        (neckAngle_mem L H) (neckAngle_strictAnti L H) hθ fun q hq => hp (.inl (mem_iUnion.2
          ⟨.inr (W.reverse.matching q), (range_gluedArcCircle L H _).symm ▸
            (mem_gluedArc_iff L H _ _).2 (.inr (.inr ⟨q, rfl, r, hr, hq ▸ rfl⟩))⟩))
      have hI : uIcc r (1 / 4) ⊆ Ioc (1 / 8 : ℝ) (1 / 2) := ordConnected_Ioc.uIcc_subset
        ⟨hr.1, hr.2.le⟩ ⟨by norm_num, by norm_num⟩
      have hmem : neckAt L H (1 / 4) (f (1 / 4)) ∈
          connectedComponentIn Gᶜ (neckAt L H r θ) :=
        (isPreconnected_uIcc.image (fun s => neckAt L H s (f s)) ((continuousOn_neckAt L H hf).mono
          fun s hs => ⟨by linarith [(hI hs).1], by linarith [(hI hs).2]⟩)
          ).subset_connectedComponentIn ⟨r, left_mem_uIcc, by simp only [hfr]⟩
          (fun _ ⟨s, hs, hse⟩ => hse ▸ fun h => h.elim
            (neckAt_notMem_lower L H (hI hs) (hfs s).1 (hfs s).2)
            (neckAt_notMem_upper L H (hI hs) _))
          ⟨1 / 4, right_mem_uIcc, rfl⟩
      rw [← hP.1 _ (hsub hp) _ (connectedComponentIn_mono _ hsub hmem)]
      refine hbase _ (hsub (connectedComponentIn_subset _ _ hmem)) fun hI' => ?_
      obtain ⟨x, hx, he⟩ := interior_subset hI'
      have := (left L H).injOn
        (mem_left_of_notMem L H le_rfl (notMem_disc_of_ball (by norm_num) hx))
        (neckAt_mem L H ⟨by norm_num, by norm_num⟩) he
      exact hx ⟨_, mem_ball_zero_iff.2 ((norm_neckAt (by norm_num)).trans_lt (by norm_num)),
        this.symm⟩
  intro p hp
  have : LocallyConnectedSpace (GluedSurface L H) :=
    ChartedSpace.locallyConnectedSpace ℂ (GluedSurface L H)
  have hcl : IsClosed U := isClosed_iUnion_of_finite fun j =>
    (isCompact_range ((upperCircle_spec L H).1 (Sum.inl j)).contMDiff.continuous).isClosed
  have hopen := (hA.union hcl).isOpen_compl.connectedComponentIn (x := p)
  rw [compl_eq_univ_sdiff] at hopen
  have hdense : Dense Gᶜ := by
    show Dense (circleSet (lowerCircle L H) ∪ circleSet (upperCircle L H))ᶜ
    rw [compl_union]
    exact (dense_compl_lower L H).inter_of_isOpen_left (dense_compl_upper L H)
      (isClosed_iUnion_of_finite hclosed).isOpen_compl
  obtain ⟨q, hqC, hqG⟩ := hdense.inter_open_nonempty _ hopen ⟨p, mem_connectedComponentIn hp⟩
  rw [← hP.1 p hp q hqC]
  exact hall q hqG

end FloerTheory.BorderedUniqueness.Cap

end
