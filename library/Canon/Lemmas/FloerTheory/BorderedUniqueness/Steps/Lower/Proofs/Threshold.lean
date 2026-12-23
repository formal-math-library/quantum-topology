/-
Lemmas only: triangles of the halves of a slide of lower circles over shielded generators.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Quotient.LowerBackTriangles
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Quotient.NeckPoints
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Map
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.NeckZero
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Setting

/-!
# Thresholds of a lower slide

Let a triangle of one half of a slide be non-negative and zero at the basepoint, and let it end
over a shielded generator: between the lower circles and the upper ones on the way back, near one
between the wave and the upper circles on the way to the wave.  Then it starts over a shielded
generator and vanishes outside the band cores of an occupied arc.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.isPreconnected_compl_circle`: complements in the circle.
* `FloerTheory.BorderedUniqueness.Lower.part_of_mem_arc`: the point of a pair on an arc.
* `FloerTheory.BorderedUniqueness.Lower.eq_left_of_mem_closure_window`: crossings in windows.
* `FloerTheory.BorderedUniqueness.Lower.eventually_exists_windows_generator`: windows of a tuple.
* `FloerTheory.BorderedUniqueness.Lower.eventually_lowerThreshold`: the threshold.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open FloerAnalysis.Isotopy (bandCurve wave)
open FloerTheory.BorderedPairing
open FloerTheory.BorderedUniqueness.Cap
open FloerTheory.BorderedUniqueness.Glue (fixedSide)
open FloerTheory.BorderedMoves (AlphaCurves BetaCurves)
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

/-- The complement of a compact connected subset of the circle is connected. -/
theorem isPreconnected_compl_circle {P : Set Circle} (hP : IsCompact P) (hPc : IsPreconnected P) :
    IsPreconnected Pᶜ := by
  by_cases hne : P.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.1 hne, compl_empty]
    exact isPreconnected_univ
  by_cases hu : P = univ
  · rw [hu, compl_univ]
    exact isPreconnected_empty
  obtain ⟨z, hz⟩ := (ne_univ_iff_exists_notMem P).1 hu
  obtain ⟨φ, rfl⟩ := Circle.exp_surjective z
  have hlift : ∀ w : Circle, ∃ t ∈ Ico φ (φ + 2 * π), Circle.exp t = w := fun w => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    obtain ⟨t', ht', he⟩ := Circle.periodic_exp.exists_mem_Ico Real.two_pi_pos t φ
    exact ⟨t', ht', he.symm⟩
  set B := Icc φ (φ + 2 * π) ∩ Circle.exp ⁻¹' P with hB
  have hBc : IsCompact B :=
    isCompact_Icc.inter_right (hP.isClosed.preimage Circle.exp.continuous)
  have hBne : B.Nonempty := by
    obtain ⟨w, hw⟩ := hne
    obtain ⟨t, ht, rfl⟩ := hlift w
    exact ⟨t, Ico_subset_Icc_self ht, hw⟩
  obtain ⟨a, ha, hamin⟩ := hBc.exists_isLeast hBne
  obtain ⟨b, hb, hbmax⟩ := hBc.exists_isGreatest hBne
  have hφ' : Circle.exp (φ + 2 * π) ∉ P := by
    rw [Circle.periodic_exp φ]
    exact hz
  have hend : ∀ t ∈ B, φ < t ∧ t < φ + 2 * π := fun t ht =>
    ⟨ht.1.1.lt_of_ne fun h => hz (h ▸ ht.2), ht.1.2.lt_of_ne fun h => hφ' (h ▸ ht.2)⟩
  have hmid : ∀ t ∈ Icc a b, Circle.exp t ∈ P := by
    intro t ht
    by_contra hnot
    have hopen : ∀ c d : ℝ, IsOpen (Circle.exp '' Ioo c d) := fun c d =>
      isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo
    obtain ⟨w, -, ⟨c, hc, hcw⟩, ⟨d, hd, hdw⟩⟩ := hPc _ _ (hopen φ t) (hopen t (φ + 2 * π))
      (fun w hw => by
        obtain ⟨v, hv, rfl⟩ := hlift w
        have hv' : φ < v := hv.1.lt_of_ne fun h => hz (h ▸ hw)
        rcases lt_trichotomy v t with h | rfl | h
        exacts [.inl ⟨v, ⟨hv', h⟩, rfl⟩, absurd hw hnot, .inr ⟨v, ⟨h, hv.2⟩, rfl⟩])
      ⟨_, ha.2, a, ⟨(hend a ha).1, ht.1.lt_of_ne fun h => hnot (h ▸ ha.2)⟩, rfl⟩
      ⟨_, hb.2, b, ⟨ht.2.lt_of_ne fun h => hnot (h.symm ▸ hb.2), (hend b hb).2⟩, rfl⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hcw.trans hdw.symm)
    have h1 : (m : ℝ) < 0 := by
      by_contra h
      nlinarith [hc.2, hd.1, Real.two_pi_pos]
    have h2 : (-1 : ℝ) < m := by
      by_contra h
      nlinarith [hc.1, hd.2, Real.two_pi_pos]
    have h1' : m < 0 := by exact_mod_cast h1
    have h2' : -1 < m := by exact_mod_cast h2
    omega
  have hPeq : Pᶜ = Circle.exp '' Ioo b (a + 2 * π) := by
    ext w
    constructor
    · intro hw
      obtain ⟨t, ht, rfl⟩ := hlift w
      rcases lt_or_ge t a with h | h
      · refine ⟨t + 2 * π, ⟨?_, by linarith⟩, Circle.periodic_exp t⟩
        linarith [ht.1, (hend b hb).2]
      · exact ⟨t, ⟨not_le.1 fun hle => hw (hmid t ⟨h, hle⟩),
          by linarith [ht.2, (hend a ha).1]⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩ hw
      rcases le_or_gt t (φ + 2 * π) with h | h
      · exact ht.1.not_ge (hbmax ⟨⟨by linarith [(hend b hb).1, ht.1], h⟩, hw⟩)
      · have hw' : Circle.exp (t - 2 * π) ∈ P := by rwa [Circle.periodic_exp.sub_eq t]
        have := hamin ⟨⟨by linarith, by linarith [ht.2, (hend a ha).2]⟩, hw'⟩
        linarith [ht.2]
  rw [hPeq]
  exact isPreconnected_Ioo.image _ Circle.exp.continuous.continuousOn

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- The left side is fixed. -/
private theorem leftPart_subset_fixedSide : leftPart L H ⊆ fixedSide L H := by
  rintro _ ⟨x, hx, rfl⟩
  by_cases hs : x ∈ L.endChart.source
  · have hz : L.endChart x ∈ ball (0 : ℂ) 1 := L.endChart_spec.2.2.1 ▸ L.endChart.map_source hs
    rw [← L.endChart.left_inv hs] at hx ⊢
    refine Glue.left_symm_mem_fixedSide ?_ (mem_ball_zero_iff.1 hz)
    have : ¬‖L.endChart x‖ ≤ 1 / 4 := fun h => hx ⟨_, mem_closedBall_zero_iff.2 h, rfl⟩
    linarith
  · exact Glue.left_mem_fixedSide L H hs

/-- **The point of a pair on an arc**: on the right if the arc is occupied there, else on the
left. -/
theorem part_of_mem_arc {z : (gluedBased L H).Generator} {x : L.Generator} {y : H.Generator}
    (hz : IsGluedPair L H z x y) {i : Fin 2} (hi : i ∈ H.occupied y) {l : Fin 2}
    {p : GluedSurface L H} (hp : p ∈ points z.1) (hpl : p ∈ range (lowerCircle L H (.inr l))) :
    (l = i → p ∈ rightPart L H) ∧ (l ≠ i → p ∈ leftPart L H) := by
  classical
  obtain ⟨t, ht, htz⟩ := z.2.1
  have hrange := hz t htz
  have hp' : p ∈ range t := by
    have h : p ∈ points (SymmetricProductSpace.mk t) := by rw [htz]; exact hp
    exact SymmetricProductSpace.mem_points_mk.1 h
  have hone : ∀ l', ∀ q ∈ range t, ∀ q' ∈ range t, q ∈ range (lowerCircle L H (.inr l')) →
      q' ∈ range (lowerCircle L H (.inr l')) → q = q' := by
    rintro l' _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ ha hb
    have hk : ∀ c, t c ∈ range (lowerCircle L H (.inr l')) →
        c = (lowerIndex L H).symm (.inr l') := fun c hc => by
      refine (lowerIndex L H).eq_symm_apply.2 (by_contra fun hne => ?_)
      exact disjoint_left.1 ((lowerCircle_spec L H).2 hne) (ht c) hc
    rw [hk a ha, hk b hb]
  have hright : ∀ {b : H.Surface}, b ∈ y.1 → right L H b ∈ rightPart L H := fun {b} hb =>
    ⟨b, notMem_disc H (crossings_notMem H (generator_subset H y hb))
      (closedBall_subset_ball (by norm_num)), rfl⟩
  have hdisc : ∀ {b : H.Surface}, b ∈ y.1 → b ∉ H.endChart.symm '' ball 0 (1 / 2) := fun {b} hb =>
    notMem_disc H (crossings_notMem H (generator_subset H y hb)) (ball_subset_ball (by norm_num))
  refine ⟨fun hl => ?_, fun hl => ?_⟩
  · obtain ⟨b, hb, hba⟩ := (Finset.mem_filter.1 (hl ▸ hi : l ∈ H.occupied y)).2
    have hmem : right L H b ∈ range t := hrange.ge (.inr ⟨b, hb, rfl⟩)
    rw [hone l p hp' _ hmem hpl ((range_gluedArcCircle L H l).symm ▸
      (mem_gluedArc_iff L H l _).2 (.inr (.inl ⟨b, ⟨hba, hdisc hb⟩, rfl⟩)))]
    exact hright hb
  · rcases hrange.le hp' with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact ⟨a, notMem_disc L (crossings_notMem L (generator_subset L x ha))
        (closedBall_subset_ball (by norm_num)), rfl⟩
    · refine absurd ?_ hl
      obtain ⟨i', hi'⟩ := Finset.card_eq_one.1 (CurveArcs.card_occupied y)
      have hl' : l ∈ H.occupied y := Finset.mem_filter.2 ⟨Finset.mem_univ _, b, hb,
        mem_arc_of_right L H (hdisc hb) (range_gluedArcCircle L H l ▸ hpl)⟩
      rw [hi', Finset.mem_singleton] at hl' hi
      rw [hl', hi]

/-- The points of a tuple of the torus of a family are on it. -/
private theorem mem_circleSet_of_mem_torus {S : Type*} [TopologicalSpace S] {d : ℕ}
    {c : Fin d → Circle → S} {z : SymmetricProductSpace S d} (hz : z ∈ torus (range ∘ c))
    {q : S} (hq : q ∈ points z) : q ∈ circleSet c := by
  obtain ⟨t, ht, rfl⟩ := hz
  obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hq
  exact mem_iUnion.2 ⟨k, ht k⟩

/-- The upper circles of the glued diagram as a set. -/
private theorem circleSet_upper :
    circleSet (gluedBased L H).upper = circleSet (upperCircle L H) :=
  circleSet_comp (upperCircle L H) (upperIndex L H)

/-- The lower circles of the glued diagram as a set. -/
private theorem circleSet_lower :
    circleSet (gluedBased L H).lower = circleSet (lowerCircle L H) :=
  circleSet_comp (lowerCircle L H) (lowerIndex L H)

variable {Q : Set (GluedSurface L H)} {G : Fin (L.genus + H.genus) → ℝ × ℝ → GluedSurface L H}

/-- Small waves miss a closed set off the lower circles. -/
private theorem eventually_disjoint_wave (hG : IsNeckBands L H Q G)
    {X : Set (GluedSurface L H)} (hX : IsClosed X)
    (hd : Disjoint X (circleSet (lowerCircle L H))) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), Disjoint (circleSet (bandCurve G (τ, 0))) X := by
  choose r hr hmiss using fun k => HS.exists_pos_forall_notMem (hG.bands.isBand k) hX fun s h =>
    disjoint_left.1 hd h (mem_iUnion.2 ⟨_, (hG.core k).subset ⟨s, rfl⟩⟩)
  filter_upwards [eventually_all.2 fun k => nhdsWithin_le_nhds (Iio_mem_nhds (hr k)),
    self_mem_nhdsWithin] with τ hτ hτ0
  refine disjoint_left.2 fun q hq => ?_
  obtain ⟨k, hk⟩ := mem_iUnion.1 hq
  rw [hG.bands.range_bandCurve] at hk
  obtain ⟨s, rfl⟩ := hk
  exact hmiss k s _ ((Isotopy.abs_wave_le (τ, 0) s).trans_lt
    (by simpa [abs_of_pos (show (0 : ℝ) < τ from hτ0)] using hτ k))

/-- A crossing in the closure of a window is the one of the window. -/
theorem eq_left_of_mem_closure_window {V : Set (GluedSurface L H)} {p : L.Surface}
    (hV : V ⊆ left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ)
    (hVp : ∀ p' ∈ L.alphaSet ∩ L.betaSet, left L H p' ∈ closure V → p' = p)
    {c : GluedSurface L H} (hcl : c ∈ circleSet (lowerCircle L H))
    (hcu : c ∈ circleSet (upperCircle L H)) (hc : c ∈ closure V) : c = left L H p := by
  have : T2Space (GluedSurface L H) := RiemannSurface.toT2Space
  have hclosed : IsClosed (left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ) :=
    (((L.endChart.symm.isOpen_image_of_subset_source isOpen_ball fun z hz =>
        mem_endChart_target L ((mem_ball_zero_iff.1 hz).trans (by norm_num))).isClosed_compl
      ).isCompact.image_of_continuousOn ((left L H).continuousOn.mono fun x hx =>
        mem_piece L H hx)).isClosed
  obtain ⟨x, hx, rfl⟩ := closure_minimal hV hclosed hc
  rw [hVp x ⟨(left_mem_lower_iff L H hx).1 hcl,
    (left_mem_upper_iff L H (mem_piece L H hx)).1 hcu⟩ hc]

/-- Windows round the left crossings. -/
private abbrev IsWindows (V : L.Surface → Set (GluedSurface L H)) : Prop :=
  ∀ p ∈ L.alphaSet ∩ L.betaSet, IsOpen (V p) ∧ left L H p ∈ V p ∧
    V p ⊆ left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ ∧
    ∀ p' ∈ L.alphaSet ∩ L.betaSet, left L H p' ∈ closure (V p) → p' = p

/-- Two choices of windows meet small waves on the upper circles alike. -/
private theorem eventually_windows_iff (hG : IsNeckBands L H Q G)
    {U V : L.Surface → Set (GluedSurface L H)} (hU : IsWindows U) (hV : IsWindows V) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ q ∈ circleSet (bandCurve G (τ, 0)) ∩ circleSet (upperCircle L H),
      ∀ p ∈ L.alphaSet ∩ L.betaSet, q ∈ U p ↔ q ∈ V p := by
  set X := circleSet (upperCircle L H) ∩
    ⋃ p ∈ L.alphaSet ∩ L.betaSet, (closure (U p) \ V p ∪ closure (V p) \ U p) with hXdef
  have hX : IsClosed X := (isClosed_iUnion_of_finite fun a =>
    (isCompact_range ((upperCircle_spec L H).1 a).isEmbedding.continuous).isClosed).inter
      ((BorderedFloer.finite_crossings L).isClosed_biUnion fun p hp =>
        (isClosed_closure.sdiff (hV p hp).1).union (isClosed_closure.sdiff (hU p hp).1))
  have hd : Disjoint X (circleSet (lowerCircle L H)) := by
    refine disjoint_left.2 fun c hc hcl => ?_
    obtain ⟨hcu, hc⟩ := hc
    obtain ⟨p, hp, hc⟩ := mem_iUnion₂.1 hc
    rcases hc with ⟨hc, hn⟩ | ⟨hc, hn⟩
    · exact hn (eq_left_of_mem_closure_window (hU p hp).2.2.1 (hU p hp).2.2.2 hcl hcu hc ▸
        (hV p hp).2.1)
    · exact hn (eq_left_of_mem_closure_window (hV p hp).2.2.1 (hV p hp).2.2.2 hcl hcu hc ▸
        (hU p hp).2.1)
  filter_upwards [eventually_disjoint_wave hG hX hd] with τ hτ q hq p hp
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> by_contra hn
  · exact disjoint_left.1 hτ hq.1 ⟨hq.2, mem_iUnion₂.2 ⟨p, hp, .inl ⟨subset_closure h, hn⟩⟩⟩
  · exact disjoint_left.1 hτ hq.1 ⟨hq.2, mem_iUnion₂.2 ⟨p, hp, .inr ⟨subset_closure h, hn⟩⟩⟩

/-- **Tuples on a small wave and the upper circles meet the windows of a left generator.** -/
theorem eventually_exists_windows_generator (hG : IsNeckBands L H Q G)
    {U : L.Surface → Set (GluedSurface L H)}
    (hU : ∀ p ∈ L.alphaSet ∩ L.betaSet, IsOpen (U p) ∧ left L H p ∈ U p ∧
      U p ⊆ left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ ∧
      ∀ p' ∈ L.alphaSet ∩ L.betaSet, left L H p' ∈ closure (U p) → p' = p) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ x ∈ torus (range ∘ bandCurve G (τ, 0)) ∩
        torus (range ∘ (gluedBased L H).upper),
      ∃ x₀ : L.Generator,
        ∀ p ∈ L.alphaSet ∩ L.betaSet, (∃ q ∈ points x, q ∈ U p) ↔ p ∈ x₀.1 := by
  classical
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  have : T2Space (GluedSurface L H) := RiemannSurface.toT2Space
  set D := gluedBased L H with hD
  set C := circleSet D.lower ∩ circleSet D.upper with hCdef
  have hC : C.Finite := finite_curves_inter D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
  have hS := hG.bands.isBandSystem
  set CL := L.alphaSet ∩ L.betaSet with hCL
  have hCLf : CL.Finite := BorderedFloer.finite_crossings L
  set bad : GluedSurface L H → Set (GluedSurface L H) := fun c =>
    (⋃ k, ⋃ _ : c ∉ range (D.lower k),
      G k '' (Icc 0 (2 * π) ×ˢ Icc (-(1 / 2)) (1 / 2))) ∪
    (⋃ k, ⋃ _ : c ∉ range (D.upper k), range (D.upper k)) ∪
    ⋃ p ∈ {p ∈ CL | c ∉ closure (U p)}, closure (U p) with hbad
  have hbadc : ∀ c, IsClosed (bad c) := fun c =>
    ((isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ =>
      ((isCompact_Icc.prod isCompact_Icc).image
        (hG.bands.isBand k).contMDiff.continuous).isClosed).union
      (isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ =>
        (isCompact_range (D.isCurveFamily_upper.continuous k)).isClosed)).union
      ((hCLf.sep _).isClosed_biUnion fun p _ => isClosed_closure)
  have hcbad : ∀ c ∈ C, c ∉ bad c := by
    rintro c hc ((h | h) | h)
    · obtain ⟨k, hk, ⟨s, v⟩, ⟨-, hv⟩, rfl⟩ := mem_iUnion₂.1 h
      obtain ⟨k', hk'⟩ := mem_iUnion.1 hc.1
      obtain ⟨s', hs'⟩ := (hG.core k').superset hk'
      obtain ⟨rfl, -⟩ := hS.eq_of_apply_eq k' k (s', 0) (s, v) ⟨mem_univ _, by norm_num⟩
        ⟨mem_univ _, by linarith [hv.1], by linarith [hv.2]⟩ hs'
      exact hk hk'
    · obtain ⟨k, hk, h⟩ := mem_iUnion₂.1 h
      exact hk h
    · obtain ⟨p, hp, h⟩ := mem_iUnion₂.1 h
      exact hp.2 h
  set N : GluedSurface L H → Set (GluedSurface L H) := fun c =>
    (bad c)ᶜ ∩ ⋂ p ∈ {p ∈ CL | left L H p = c}, U p with hN
  have hX : IsClosed (circleSet D.upper \ ⋃ c ∈ C, N c) :=
    (isClosed_iUnion_of_finite fun k =>
      (isCompact_range (D.isCurveFamily_upper.continuous k)).isClosed).sdiff
      (isOpen_biUnion fun c _ => (hbadc c).isOpen_compl.inter
        ((hCLf.sep _).isOpen_biInter fun p hp => (hU p hp.1).1))
  have hXd : Disjoint (circleSet D.upper \ ⋃ c ∈ C, N c) (circleSet (lowerCircle L H)) := by
    refine disjoint_left.2 fun c hc hcl => hc.2 (mem_iUnion₂.2 ⟨c, ?_, ?_, ?_⟩)
    · exact ⟨circleSet_lower.ge hcl, hc.1⟩
    · exact hcbad c ⟨circleSet_lower.ge hcl, hc.1⟩
    · refine mem_iInter₂.2 fun p hp => ?_
      rw [← hp.2]
      exact (hU p hp.1).2.1
  filter_upwards [eventually_disjoint_wave hG hX hXd, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with τ hτ hτ0 hτ2 x hx
  have hτ0' : 0 < τ := hτ0
  have hτ2' : τ < 1 / 2 := hτ2
  have hsome : ∀ q, ∃ c, q ∈ circleSet (bandCurve G (τ, 0)) → q ∈ circleSet D.upper →
      c ∈ C ∧ q ∈ N c := fun q => by
    by_cases h : q ∈ circleSet (bandCurve G (τ, 0)) ∧ q ∈ circleSet D.upper
    · have : q ∈ ⋃ c ∈ C, N c := by_contra fun hn => disjoint_left.1 hτ h.1 ⟨h.2, hn⟩
      obtain ⟨c, hc, hq⟩ := mem_iUnion₂.1 this
      exact ⟨c, fun _ _ => ⟨hc, hq⟩⟩
    · exact ⟨q, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose f hf using hsome
  obtain ⟨t, ht, htx⟩ := hx.1
  obtain ⟨t', ht', ht'x⟩ := hx.2
  have hon : ∀ q ∈ points x,
      q ∈ circleSet (bandCurve G (τ, 0)) ∧ q ∈ circleSet D.upper := fun q hq =>
    ⟨mem_circleSet_of_mem_torus hx.1 hq, mem_circleSet_of_mem_torus hx.2 hq⟩
  have hfq : ∀ q ∈ points x, f q ∈ C ∧ q ∈ N (f q) := fun q hq =>
    hf q (hon q hq).1 (hon q hq).2
  have hpts : ∀ k, t k ∈ points x ∧ t' k ∈ points x := fun k =>
    ⟨htx ▸ SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩,
      ht'x ▸ SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩⟩
  have hlow : ∀ k, f (t k) ∈ range (D.lower k) := fun k => by
    by_contra hne
    obtain ⟨-, hN', -⟩ := hfq _ (hpts k).1
    refine hN' (.inl (.inl (mem_iUnion₂.2 ⟨k, hne, ?_⟩)))
    obtain ⟨s, hs⟩ := (hG.bands.range_bandCurve _ k).subset (ht k)
    obtain ⟨s', hs', he⟩ := (hS.periodic k (wave (τ, 0) s)).exists_mem_Ico₀ Real.two_pi_pos s
    have hw := Isotopy.abs_wave_le (τ, 0) s
    simp only [abs_of_pos hτ0', abs_zero, add_zero] at hw
    exact ⟨(s', wave (τ, 0) s), ⟨Ico_subset_Icc_self hs', abs_le.1 (hw.trans hτ2'.le)⟩,
      he.symm.trans hs⟩
  have hupp : ∀ k, f (t' k) ∈ range (D.upper k) := fun k => by
    by_contra hne
    obtain ⟨-, hN', -⟩ := hfq _ (hpts k).2
    exact hN' (.inl (.inr (mem_iUnion₂.2 ⟨k, hne, ht' k⟩)))
  have hmk : SymmetricProductSpace.mk (f ∘ t) = SymmetricProductSpace.mk (f ∘ t') := by
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff t t').1 (htx.trans ht'x.symm)
    exact (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ, by rw [hσ]; rfl⟩
  let z : D.Generator :=
    ⟨SymmetricProductSpace.mk (f ∘ t), ⟨f ∘ t, hlow, rfl⟩, ⟨f ∘ t', hupp, hmk.symm⟩⟩
  obtain ⟨x₀, y₀, hz, -⟩ := exists_isGluedPair z
  have hd : 0 < L.genus + H.genus := by simp only [AnalyticBorderedDiagram.genus]; omega
  refine ⟨x₀, fun p hp => ?_⟩
  refine Iff.trans (Iff.trans ?_ SymmetricProductSpace.mem_points_mk.symm)
    (left_mem_points_iff L H hd z hz hp)
  constructor
  · rintro ⟨q, hq, hqU⟩
    obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1
      (show q ∈ points (SymmetricProductSpace.mk t) by rw [htx]; exact hq)
    refine ⟨k, ?_⟩
    obtain ⟨⟨hcl, hcu⟩, hN', -⟩ := hfq _ (hpts k).1
    refine eq_left_of_mem_closure_window (hU p hp).2.2.1 (hU p hp).2.2.2 (circleSet_lower.le hcl)
      (circleSet_upper.le hcu) (by_contra fun h => hN' (.inr ?_))
    exact mem_iUnion₂.2 ⟨p, ⟨hp, h⟩, subset_closure hqU⟩
  · rintro ⟨k, hk⟩
    exact ⟨t k, (hpts k).1, mem_iInter₂.1 (hfq _ (hpts k).1).2.2 p ⟨hp, hk.symm⟩⟩

variable {s j : Fin (L.genus + H.genus)} {ψ : ℝ × ℝ → GluedSurface L H} {u₀ w₀ δ : ℝ}

/-- The band sum on the fixed side and at the left half of a circle. -/
private theorem slid_spec (hS : IsSlideSetting L H Q G s j ψ u₀ w₀ δ) {ε η : ℝ} (hε : ε < δ)
    (hη : η < δ) {c : Fin (L.genus + H.genus) → Circle → GluedSurface L H}
    (hc : IsBandSum G s j ψ u₀ w₀ ε η c) :
    (∀ k p, p ∈ fixedSide L H → p ∈ range (c k) → p ∈ range fun u => G k (u, 0)) ∧
      (∀ k u, G k (u, 0) ∈ fixedSide L H → G k (u, 0) ∈ range (c k)) ∧
      ∀ k, ∀ t ∈ Icc 0 π, G k (t, 0) ∈ range (c k) := by
  obtain ⟨hε0, hη0⟩ := hc.pos
  obtain ⟨g, -, -, -, hg, -, hr⟩ := hc.range_slid
  have hstart := hS.path.start
  refine ⟨fun k p hp hpk => ?_, fun k u hu => ?_, fun k t ht => ?_⟩
  · rcases eq_or_ne k s with rfl | hks
    · rw [hr] at hpk
      rcases hpk with (⟨u, -, rfl⟩ | ⟨u, -, rfl⟩) | h
      · exact ⟨u, rfl⟩
      · exact absurd hp (hS.band_off _ (by
          rw [abs_of_pos hη0]; linarith [hS.path.lt]))
      · refine absurd (Or.inl hp) (disjoint_left.1 hS.path_off ?_)
        rcases h with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
        all_goals
          refine mem_image_of_mem ψ ⟨abs_le.1 ?_, hy.1, hy.2.trans (by linarith)⟩
          simp only [abs_neg, abs_of_pos (hg y hy).1]
          linarith [(hg y hy).2]
    · exact hc.range_other k hks ▸ hpk
  · rcases eq_or_ne k s with rfl | hks
    · obtain ⟨v, hv, he⟩ := (hS.bands.bands.isBandSystem.periodic k 0).exists_mem_Ico
        Real.two_pi_pos u (u₀ - ε)
      rw [hr]
      rw [he] at hu ⊢
      refine .inl (.inl ⟨v, ⟨?_, by linarith [hv.2]⟩, rfl⟩)
      by_contra h
      refine hS.window_off (v - u₀) ⟨by linarith [hv.1], by linarith [not_le.1 h]⟩ ?_
      rwa [add_sub_cancel]
    · rw [hc.range_other k hks]
      exact ⟨u, rfl⟩
  · rcases eq_or_ne k s with rfl | hks
    · rw [hr]
      exact .inl (.inl ⟨t + 2 * π, ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        hS.bands.bands.isBandSystem.periodic k 0 t⟩)
    · rw [hc.range_other k hks]
      exact ⟨t, rfl⟩

/-- The open half of a circle where it lies has connected parameters. -/
private theorem isPreconnected_preimage_half {g : ℝ × ℝ → GluedSurface L H} (hg : Continuous g)
    {c : Circle → GluedSurface L H} (hc : Topology.IsEmbedding c) {I : Set ℝ}
    (hI : IsPreconnected I) (hsub : (fun u => g (u, 0)) '' I ⊆ range c) :
    IsPreconnected (c ⁻¹' ((fun u => g (u, 0)) '' I)) ∧
      c '' (c ⁻¹' ((fun u => g (u, 0)) '' I)) = (fun u => g (u, 0)) '' I := by
  have he := image_preimage_eq_iff.2 hsub
  refine ⟨hc.isInducing.isPreconnected_image.1 ?_, he⟩
  rw [he]
  exact hI.image _ (hg.comp (continuous_id.prodMk continuous_const)).continuousOn

/-- **The thresholds of the halves.**  Triangles of the halves that end over a shielded generator
start over one and vanish outside the band cores. -/
theorem eventually_lowerThreshold (hS : IsSlideSetting L H Q G s j ψ u₀ w₀ δ) {A : Type}
    {eL : A → L.Generator} (hsh : IsShielded L eL) {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) :
    ∃ U : L.Surface → Set (GluedSurface L H),
    (∀ p ∈ L.alphaSet ∩ L.betaSet, IsOpen (U p) ∧ left L H p ∈ U p ∧
      U p ⊆ left L H '' (L.endChart.symm '' ball 0 (1 / 2))ᶜ ∧
      ∀ p' ∈ L.alphaSet ∩ L.betaSet, left L H p' ∈ closure (U p) → p' = p) ∧
    EventuallyHalved L H Q G s j ψ u₀ w₀ fun A' hx τ =>
      let Hs := Glue.alphaDiagram A' hx
      -- back to the lower circles
      (∀ (z : (gluedBased L H).Generator) (a : A) (y : H.Generator),
        IsGluedPair L H z (eL a) y → ∀ (i : Fin 2), i ∈ H.occupied y →
        ∀ (x : SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)
          (f : GluedSurface L H → ℤ),
        HS.IsTriangleDomain (S := (gluedBased L H).Surface) (gluedBased L H).lower
          (bandCurve G (τ, 0)) (gluedBased L H).upper
          (SymmetricProductSpace.mk fun k => G k (0, 0)) x z.1 f →
        x ∈ torus (range ∘ bandCurve G (τ, 0)) ∩ torus (range ∘ (gluedBased L H).upper) →
        (∀ q ∉ circleSet (gluedBased L H).lower ∪ circleSet (bandCurve G (τ, 0)) ∪
          circleSet (gluedBased L H).upper, 0 ≤ f q) →
        f (gluedBasepoint L H) = 0 →
        (∀ x₀ : L.Generator,
          (∀ p ∈ L.alphaSet ∩ L.betaSet, (∃ q ∈ points x, q ∈ U p) ↔ p ∈ x₀.1) →
            x₀ ∈ range eL) ∧
        ∀ q ∉ leftBandCore L H G i ρ κ ∪ rightBandCore L H G i ρ κ,
          q ∉ circleSet (gluedBased L H).lower ∪ circleSet (bandCurve G (τ, 0)) ∪
            circleSet (gluedBased L H).upper → f q = 0) ∧
      -- to the wave
      ∀ (z : (gluedBased L Hs).Generator) (x₀ : L.Generator) (y : Hs.Generator),
        IsGluedPair L Hs z x₀ y →
        ∀ (v : SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)
          (f : GluedSurface L H → ℤ),
        HS.IsTriangleDomain (S := (gluedBased L H).Surface) (bandCurve G (τ, 0))
          (slidLower A' hx) (gluedBased L H).upper
          (SymmetricProductSpace.mk fun k => G k (π, 0)) z.1 v f →
        v ∈ torus (range ∘ bandCurve G (τ, 0)) ∩ torus (range ∘ (gluedBased L H).upper) →
        (∀ q ∉ circleSet (bandCurve G (τ, 0)) ∪ circleSet (slidLower A' hx) ∪
          circleSet (gluedBased L H).upper, 0 ≤ f q) →
        f (gluedBasepoint L H) = 0 → ∀ a : A,
        (∀ p ∈ L.alphaSet ∩ L.betaSet, (∃ q ∈ points v, q ∈ U p) ↔ p ∈ (eL a).1) →
        x₀ ∈ range eL ∧ ∀ (i : Fin 2), i ∈ Hs.occupied y →
        ∀ q ∉ leftBandCore L H G i ρ κ ∪ rightBandCore L H G i ρ κ,
          q ∉ circleSet (bandCurve G (τ, 0)) ∪ circleSet (slidLower A' hx) ∪
            circleSet (gluedBased L H).upper → f q = 0 := by
  classical
  have : CompactSpace (GluedSurface L H) := (isOfType_gluedSurface L H).compactSpace
  have : T2Space (GluedSurface L H) := RiemannSurface.toT2Space
  have hG := hS.bands
  have hband : ∀ k, Continuous (G k) := fun k => (hG.bands.isBand k).contMDiff.continuous
  have hB := hG.bands.isBandSystem
  obtain ⟨M, hM, hMem, hMz⟩ := exists_neckPoints L H
  obtain ⟨K, U, hKc, -, hKl, hU, hthr⟩ :=
    hsh.exists_lower_back_triangle_threshold (H := H) hM hMem
  refine ⟨U, hU, ?_⟩
  -- zeros of the waves are on no upper circle and differ from the other zeros
  have hzup : ∀ {z : SymmetricProductSpace (GluedSurface L H) (L.genus + H.genus)},
      z ∈ torus (range ∘ (gluedBased L H).upper) → ∀ k,
        G k (0, 0) ∉ points z ∧ G k (π, 0) ∉ points z := fun hz k =>
    ⟨fun h => (hS.zeros k).1 (mem_circleSet_of_mem_torus hz h),
      fun h => (hS.zeros k).2 (mem_circleSet_of_mem_torus hz h)⟩
  have hsame : ∀ k k' a b, a ∈ Icc 0 (2 * π) → b ∈ Icc 0 (2 * π) →
      G k (a, 0) = G k' (b, 0) → k = k' ∧ (a = b ∨ |a - b| = 2 * π) := by
    intro k k' a b ha hb he
    obtain ⟨hk, -, n, hn⟩ := hB.eq_of_apply_eq k k' (a, 0) (b, 0) ⟨mem_univ _, by norm_num⟩
      ⟨mem_univ _, by norm_num⟩ he
    simp only at hn
    refine ⟨hk, ?_⟩
    rcases lt_trichotomy n 0 with h | rfl | h
    · right
      have h' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      have := Real.two_pi_pos
      rw [abs_of_nonpos (by nlinarith)]
      nlinarith [ha.1, hb.2]
    · left
      simpa [sub_eq_zero] using hn
    · right
      have h' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      have := Real.two_pi_pos
      rw [abs_of_nonneg (by nlinarith)]
      nlinarith [ha.2, hb.1]
  filter_upwards [Ioo_mem_nhdsGT hS.path.pos] with ε hε
  filter_upwards [Ioo_mem_nhdsGT hS.path.pos] with η hη A' hx hsum _
  set Hs := Glue.alphaDiagram A' hx with hHs
  obtain ⟨hslid₁, hslid₂, hslid₃⟩ := slid_spec hS hε.2 hη.2 hsum
  obtain ⟨K', V, hK'c, hK'sub, hK'l, hV, hthr'⟩ :=
    hsh.exists_lower_triangle_threshold (H := Hs) hM hMem
  have hK'H : Disjoint K' (circleSet (lowerCircle L H)) := by
    refine disjoint_left.2 fun p hpK hp => ?_
    have hpf : p ∈ fixedSide L H := by
      rcases hK'sub hpK with ⟨x, hx', rfl⟩ | ⟨r, hr, θ, rfl⟩
      · exact Glue.left_mem_fixedSide_of_notMem (H := H) hx'
      · have hn := norm_neckAt (θ := θ) (show (0 : ℝ) ≤ r by linarith [hr.1])
        exact Glue.left_symm_mem_fixedSide (H := H) (by rw [hn]; exact hr.1)
          (by rw [hn]; exact hr.2)
    replace hp : p ∈ circleSet (gluedBased L H).lower := circleSet_lower.ge hp
    obtain ⟨k, hk⟩ := mem_iUnion.1 hp
    obtain ⟨u, rfl⟩ := (hG.core k).superset hk
    exact disjoint_left.1 hK'l hpK (mem_iUnion.2 ⟨k, hslid₂ k u hpf⟩)
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (one_pos : (0 : ℝ) < 1)),
    eventually_all.2 fun i => eventually_eq_zero_neck hG hS.path.positive i hρ.le hκ,
    eventually_exists_windows_generator hG hU,
    eventually_windows_iff hG hU hV,
    eventually_disjoint_wave hG hKc.isClosed (circleSet_lower ▸ hKl),
    eventually_disjoint_wave hG hK'c.isClosed hK'H] with τ hτ0 hτ1 hneck hgen hwin hcK hcK'
  have hτ1' : |τ| < 1 := by rw [abs_of_pos (show (0 : ℝ) < τ from hτ0)]; exact hτ1
  have hwf := hG.bands.isCurveFamily_bandCurve (v := (τ, 0)) (by simpa using hτ1')
  have hwc : IsClosed (circleSet (bandCurve G (τ, 0))) :=
    isClosed_iUnion_of_finite fun k => (isCompact_range (hwf.continuous k)).isClosed
  have hcomp : ∀ a b c : Set (GluedSurface L H), (univ \ (a ∪ b)) \ c = (a ∪ b ∪ c)ᶜ :=
    fun a b c => by rw [Set.sdiff_sdiff, ← compl_eq_univ_sdiff]
  refine ⟨fun z a y hz i hi x f hf hx' hpos hbase => ?_,
    fun z x₀ y hz v f hf hv hpos hbase a hwina => ?_⟩
  · have hxw : ∀ q ∈ points x, q ∈ circleSet (bandCurve G (τ, 0)) := fun q hq =>
      mem_circleSet_of_mem_torus hx'.1 hq
    have hpos' : ∀ q ∉ circleSet (gluedBased L H).lower ∪ circleSet (gluedBased L H).upper ∪
        circleSet (bandCurve G (τ, 0)), 0 ≤ f q := fun q hq =>
      hpos q fun h => hq (h.elim (fun h => h.elim (.inl ∘ .inl) .inr) (.inl ∘ .inr))
    have hback := hthr _ hwc hcK z a y hz _ x f hf hpos' hbase hxw
    refine ⟨fun x₀ h => (hback x₀ h).1, ?_⟩
    obtain ⟨x₁, hx₁⟩ := hgen x hx'
    have hmarks : ∀ m ∈ neckMarks L H, f m = 0 := fun m hm => by
      rcases hMz m hm with rfl | ⟨m', hm', rfl⟩
      exacts [hbase, (hback x₁ hx₁).2 m' hm']
    have e : circleSet (gluedBased L H).lower ∪ circleSet (bandCurve G (τ, 0)) ∪
        circleSet (gluedBased L H).upper = circleSet (gluedBased L H).lower ∪
          circleSet (bandCurve G (τ, 0)) ∪ circleSet (upperCircle L H) :=
      congrArg (_ ∪ ·) circleSet_upper
    rw [e]
    refine hneck i (gluedBased L H).lower (gluedBased L H).isCurveFamily_lower
      (fun p _ hp => circleSet_lower.le hp) f ?_ hmarks (fun q hq => hpos q (e ▸ hq)) π (.inr rfl)
      x (SymmetricProductSpace.mk fun k => G k (0, 0))
      (SymmetricProductSpace.mk fun k => G k (0, 0)) z.1
      (circleSet_upper (L := L) (H := H) ▸ hf.upper) (fun l => ⟨(hzup hx'.2 _).2, fun h => ?_⟩)
      (circleSet_upper (L := L) (H := H) ▸ hf.lower) fun l => ?_
    · exact (congrArg (fun C => ∀ u ∈ C, ∀ v ∈ connectedComponentIn C u, f v = f u)
        ((hcomp _ _ _).trans (congrArg compl e))).mp hf.const
    · obtain ⟨k, hk⟩ := SymmetricProductSpace.mem_points_mk.1 h
      exact hG.band_zero_ne (.inl ⟨rfl, rfl⟩) hk
    -- the half of the arc away from the point of the generator
    set k := arcPlace L H l
    have hrange : range ((gluedBased L H).lower k) = range fun u => G k (u, 0) := (hG.core k).symm
    have hkl : lowerIndex L H k = .inr l := (lowerIndex L H).apply_symm_apply _
    set I : Set ℝ := if l = i then Ioo 0 π else Ioo π (2 * π) with hI
    obtain ⟨hAp, hAe⟩ := isPreconnected_preimage_half (hband k)
      ((gluedBased L H).lower_isSmoothEmbedding k).isEmbedding
      (I := I) (by rw [hI]; split_ifs <;> exact isPreconnected_Ioo)
      ((image_subset_range _ _).trans hrange.ge)
    refine ⟨_, hAp, ?_, fun t ht _ => ?_⟩
    · rw [hAe]
      refine disjoint_left.2 ?_
      rintro _ ⟨t, ht, rfl⟩ (h | h)
      · obtain ⟨k', hk'⟩ := SymmetricProductSpace.mem_points_mk.1 h
        have ht' : t ∈ Ioo 0 (2 * π) := by
          rw [hI] at ht
          split_ifs at ht
          · exact ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩
          · exact ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
        obtain ⟨-, h0 | h0⟩ := hsame k' k 0 t ⟨le_rfl, Real.two_pi_pos.le⟩
          (Ioo_subset_Icc_self ht') hk'
        · linarith [ht'.1]
        · rw [zero_sub, abs_neg, abs_of_pos ht'.1] at h0
          linarith [ht'.2]
      · obtain ⟨hr, hl⟩ := part_of_mem_arc hz hi h (hkl ▸ (hG.core k).subset ⟨t, rfl⟩)
        rw [hI] at ht
        split_ifs at ht with hli
        · exact disjoint_left.1 (disjoint_leftPart_rightPart L H) (hG.mem_leftPart l t ht) (hr hli)
        · exact disjoint_left.1 (disjoint_leftPart_rightPart L H) (hl hli)
            (hG.mem_rightPart l t ht)
    · rw [hAe]
      refine mem_image_of_mem _ ?_
      rw [hI]
      rcases ht with ⟨hl, ht⟩ | ⟨hl, ht⟩
      · rwa [if_pos hl]
      · rwa [if_neg hl]
  · have hvw : ∀ q ∈ points v, q ∈ circleSet (bandCurve G (τ, 0)) := fun q hq =>
      mem_circleSet_of_mem_torus hv.1 hq
    have hwina' : ∀ p ∈ L.alphaSet ∩ L.betaSet, (∃ q ∈ points v, q ∈ V p) ↔ p ∈ (eL a).1 :=
      fun p hp => (exists_congr fun q => and_congr_right fun hq => (hwin q ⟨hvw q hq,
        circleSet_upper.le (mem_circleSet_of_mem_torus hv.2 hq)⟩ p hp).symm).trans (hwina p hp)
    have hpos' : ∀ q ∉ circleSet (gluedBased L Hs).lower ∪ circleSet (gluedBased L Hs).upper ∪
        circleSet (bandCurve G (τ, 0)), 0 ≤ f q := fun q hq =>
      hpos q fun h => hq (h.elim (fun h => h.elim .inr (.inl ∘ .inl)) (.inl ∘ .inr))
    obtain ⟨hx₀, hzero⟩ := hthr' _ hwc hcK' z x₀ y hz _ v f hf hpos' hbase hvw a hwina'
    refine ⟨hx₀, fun i hi => ?_⟩
    have hmarks : ∀ m ∈ neckMarks L H, f m = 0 := fun m hm => by
      rcases hMz m hm with rfl | ⟨m', hm', rfl⟩
      exacts [hbase, hzero m' hm']
    have e : circleSet (bandCurve G (τ, 0)) ∪ circleSet (slidLower A' hx) ∪
        circleSet (gluedBased L H).upper = circleSet (slidLower A' hx) ∪
          circleSet (bandCurve G (τ, 0)) ∪ circleSet (upperCircle L H) :=
      congrArg₂ (· ∪ ·) (union_comm _ _) circleSet_upper
    rw [e]
    have hslid : CurveFamily.IsCurveFamily (slidLower A' hx) :=
      (gluedBased L Hs).isCurveFamily_lower
    refine hneck i (slidLower A' hx) hslid (fun p hp hpc => ?_) f ?_ hmarks
      (fun q hq => hpos q (e ▸ hq)) 0 (.inl rfl)
      (SymmetricProductSpace.mk fun k => G k (π, 0)) v
      z.1 (SymmetricProductSpace.mk fun k => G k (π, 0))
      (circleSet_upper (L := L) (H := H) ▸ hf.lower) (fun l => ⟨fun h => ?_, (hzup hv.2 _).1⟩)
      (circleSet_upper (L := L) (H := H) ▸ hf.upper) fun l => ?_
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hpc
      exact mem_iUnion.2 ⟨_, (hG.core k).subset (hslid₁ k p hp hk)⟩
    · exact (congrArg (fun C => ∀ u ∈ C, ∀ v ∈ connectedComponentIn C u, f v = f u)
        ((hcomp _ _ _).trans (congrArg compl e))).mp hf.const
    · obtain ⟨k, hk⟩ := SymmetricProductSpace.mem_points_mk.1 h
      exact hG.band_zero_ne (.inr ⟨rfl, rfl⟩) hk
    set k := arcPlace L H l with hkdef
    have hemb : Topology.IsEmbedding (slidLower A' hx k) :=
      (hsum.isSmoothEmbedding k).isEmbedding
    have hkl : lowerIndex L H k = .inr l := (lowerIndex L H).apply_symm_apply _
    have hcirc : ∀ {p}, p ∈ range (slidLower A' hx k) →
        p ∈ range (lowerCircle L Hs (.inr l)) := fun {p} hp => by
      have h' : range (slidLower A' hx k) = range (lowerCircle L Hs (lowerIndex L H k)) := rfl
      rw [h', hkl] at hp
      exact hp
    have hπ : ∀ {p}, p ∈ points (SymmetricProductSpace.mk fun k => G k (π, 0) :
          SymmetricProductSpace (GluedSurface L H) (L.genus + H.genus)) →
        p ∈ range (slidLower A' hx k) → p = G k (π, 0) := fun {p} hp hpk => by
      obtain ⟨k', rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hp
      by_contra hne
      exact disjoint_left.1 (hsum.disjointCircles fun h : k' = k => hne (by rw [h]))
        (hslid₃ k' π ⟨Real.pi_pos.le, le_rfl⟩) hpk
    by_cases hli : l = i
    · obtain ⟨hAp, hAe⟩ := isPreconnected_preimage_half (hband k) hemb (I := Ioo 0 π)
        isPreconnected_Ioo (image_subset_iff.2 fun t ht => hslid₃ k t (Ioo_subset_Icc_self ht))
      refine ⟨_, hAp, ?_, fun t ht _ => ?_⟩
      · rw [hAe]
        refine disjoint_left.2 ?_
        rintro _ ⟨t, ht, rfl⟩ (h | h)
        · exact disjoint_left.1 (disjoint_leftPart_rightPart L H) (hG.mem_leftPart l t ht)
            ((part_of_mem_arc hz hi h (hcirc (hslid₃ k t (Ioo_subset_Icc_self ht)))).1 hli)
        · obtain ⟨-, h0 | h0⟩ := hsame k k t π
            ⟨ht.1.le, by linarith [ht.2, Real.pi_pos]⟩ ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
            (hπ h (hslid₃ k t (Ioo_subset_Icc_self ht)))
          · linarith [ht.2]
          · rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.2])] at h0
            linarith [ht.1, Real.pi_pos]
      · rw [hAe]
        rcases ht with ⟨-, ht⟩ | ⟨hl, -⟩
        · exact mem_image_of_mem _ ht
        · exact absurd hli hl
    · have hP : (fun u => G k (u, 0)) '' Icc 0 π ⊆ range (slidLower A' hx k) :=
        image_subset_iff.2 fun t ht => hslid₃ k t ht
      obtain ⟨hAp, hAe⟩ := isPreconnected_preimage_half (hband k) hemb isPreconnected_Icc hP
      have hPc : IsCompact (slidLower A' hx k ⁻¹' ((fun u => G k (u, 0)) '' Icc 0 π)) :=
        ((isCompact_Icc.image ((hband k).comp
          (continuous_id.prodMk continuous_const))).isClosed.preimage hemb.continuous).isCompact
      refine ⟨_, isPreconnected_compl_circle hPc hAp, ?_, fun t ht htf => ?_⟩
      · refine disjoint_left.2 ?_
        rintro p ⟨w, hw, rfl⟩ (h | h)
        · have hpl := (part_of_mem_arc hz hi h (hcirc (mem_range_self w))).2 hli
          obtain ⟨u, hu⟩ := hslid₁ k _ (leftPart_subset_fixedSide hpl) (mem_range_self w)
          obtain ⟨u', hu', he⟩ := (hB.periodic k 0).exists_mem_Ico₀ Real.two_pi_pos u
          rw [show slidLower A' hx k w = G k (u', 0) from hu.symm.trans he] at hpl
          refine hw ?_
          rw [mem_preimage, show slidLower A' hx k w = G k (u', 0) from hu.symm.trans he]
          exact mem_image_of_mem _ ⟨hu'.1, not_lt.1 fun hlt => disjoint_left.1
            (disjoint_leftPart_rightPart L H) hpl (hG.mem_rightPart l u' ⟨hlt, hu'.2⟩)⟩
        · refine hw ?_
          rw [mem_preimage, hπ h (mem_range_self w)]
          exact mem_image_of_mem _ ⟨Real.pi_pos.le, le_rfl⟩
      · rcases ht with ⟨hl, -⟩ | ⟨-, ht⟩
        · exact absurd hl hli
        obtain ⟨w, hw⟩ := hslid₂ k t htf
        refine ⟨w, fun hwP => ?_, hw⟩
        rw [mem_preimage, hw] at hwP
        obtain ⟨u, hu, he⟩ := hwP
        obtain ⟨-, h0 | h0⟩ := hsame k k u t ⟨hu.1, by linarith [hu.2, Real.pi_pos]⟩
          ⟨by linarith [ht.1, Real.pi_pos], ht.2.le⟩ he
        · linarith [hu.2, ht.1]
        · rw [abs_sub_comm, abs_of_nonneg (by linarith [hu.2, ht.1])] at h0
          linarith [hu.1, ht.2]

end FloerTheory.BorderedUniqueness.Lower

end
