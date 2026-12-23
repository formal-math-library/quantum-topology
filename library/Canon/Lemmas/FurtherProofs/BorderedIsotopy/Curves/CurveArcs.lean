/-
The α-arcs met by a twisted curve along the line at one.
-/
import Canon.Lemmas.BorderedFloer.CurveArcs
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Curves.CurveProjection

/-!
# The arcs of a twisted curve along the line at one

A twisted curve meets over each height off the punctures at east infinity exactly
`k` arcs.  They do not change between two such heights with no puncture between them, are the
arcs occupied by the first generator far down, and at a height with `l` punctures there are
`k - l` of them.

## Main results

* `BorderedFloer.Isotopy.CurveArcs.ncard_arcsAt`.
* `BorderedFloer.Isotopy.CurveArcs.arcsAt_eq_of_noPuncture`.
* `BorderedFloer.Isotopy.CurveArcs.eventually_arcsAt_atBot`.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer.Isotopy.CurveArcs

open BorderedFloer.CurveArcs

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [CompactSpace X] [BorderedRiemannSurface X]
  {J : H.StructureFamily} {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {Pm Pp E : Set X} {u : X → H.Surface} {v : X → ℂ}

/-- Over each height the arcs met and the punctures at east infinity are together `k`. -/
theorem ncard_arcsAt (h : H.IsCurve J x y ρs Pm Pp E u v) (t : ℝ) :
    (arcsAt (Z := Z) H Pm Pp E u v t).ncard + {q | q ∈ E ∧ v q = 1 + t * Complex.I}.ncard = k := by
  set A := {q | q ∉ Pm ∪ Pp ∪ E ∧ v q = 1 + t * Complex.I ∧ u q ∈ ⋃ i, range (H.arc i)}
  have hidx : ∀ q : A, ∃ i, u q ∈ range (H.arc i) := fun q => mem_iUnion.1 q.2.2.2
  choose idx hidx' using hidx
  have hne : ∀ q : A, u q ≠ H.puncture := fun q hq => q.2.1 (.inr ((h.eq_puncture_iff q).1 hq))
  have himg : arcsAt (Z := Z) H Pm Pp E u v t = range idx := by
    refine subset_antisymm ?_ ?_
    · rintro i ⟨q, h1, h2, h3⟩
      refine ⟨⟨q, h1, h2, mem_iUnion.2 ⟨i, h3⟩⟩, ?_⟩
      by_contra hne'
      exact hne ⟨q, h1, h2, mem_iUnion.2 ⟨i, h3⟩⟩ ((H.arc_spec.2 _ i hne').subset ⟨hidx' _, h3⟩)
    · rintro _ ⟨q, rfl⟩
      exact ⟨q, q.2.1, q.2.2.1, hidx' q⟩
  have hinj : Function.Injective idx := fun q r hqr =>
    Subtype.ext ((h.monotone t).2.2 (idx q) ⟨q.2.1, q.2.2.1, hidx' q⟩
      ⟨r.2.1, r.2.2.1, hqr ▸ hidx' r⟩)
  rw [himg, ← image_univ, hinj.injOn.ncard_image, ncard_univ, Nat.card_coe_set_eq]
  exact CurveProjection.ncard_arc_add_east h t

/-- Off the heights of the punctures exactly `k` arcs are met. -/
theorem ncard_arcsAt_of_noPuncture (h : H.IsCurve J x y ρs Pm Pp E u v) {t : ℝ}
    (ht : ∀ q ∈ E, v q ≠ 1 + t * Complex.I) : (arcsAt (Z := Z) H Pm Pp E u v t).ncard = k := by
  have h1 := ncard_arcsAt h t
  rwa [show {q | q ∈ E ∧ v q = 1 + t * Complex.I} = ∅ from
    eq_empty_of_forall_notMem fun q hq => ht q hq.1 hq.2, ncard_empty, add_zero] at h1

omit [CompactSpace X] in
/-- A point on an arc over `1 + i t` continues to nearby points on the same arc over the nearby
heights. -/
theorem eventually_exists_near (h : H.IsCurve J x y ρs Pm Pp E u v) {t : ℝ} {i : Fin (2 * k)}
    {q : X} (hq : q ∉ Pm ∪ Pp ∪ E) (hvq : v q = 1 + t * Complex.I)
    (huq : u q ∈ range (H.arc i)) {M : Set X} (hM : M ∈ 𝓝 q) :
    ∀ᶠ t' : ℝ in 𝓝 t, ∃ p ∈ M, p ∉ Pm ∪ Pp ∪ E ∧ v p = 1 + t' * Complex.I ∧
      u p ∈ range (H.arc i) := by
  have hv := CurveProjection.isStripMap h
  have hf := hv.isDiscMap
  have hqPQ : q ∉ Pm ∪ Pp := fun h' => hq (.inl h')
  have hre : (v q).re = 1 := by simp [hvq]
  have hb : q ∈ (𝓡∂ 2).boundary X := by
    by_contra hb
    exact (hv.re_mem_Ioo hb).2.ne hre
  have hne : u q ≠ H.puncture := fun h' => hq (.inr ((h.eq_puncture_iff q).1 h'))
  have hN : u ⁻¹' {b | b ∈ H.alphaSet → b ≠ H.puncture → b ∈ range (H.arc i)} ∩
      ((Pm ∪ Pp ∪ E)ᶜ ∩ M) ∈ 𝓝 q :=
    inter_mem (h.continuous.1.continuousAt.preimage_mem_nhds (eventually_mem_arc huq hne))
      (inter_mem (h.punctures.1.isClosed.isOpen_compl.mem_nhds hq) hM)
  obtain ⟨U, hUN, -, -, -, hev⟩ :=
    hf.exists_injOn_of_mem_boundary hv.isNowhereConstant hb hN
  rw [StripCover.IsStripMap.completion_of_notMem hqPQ, hvq] at hev
  have hline : ∀ s : ℝ, (1 + s * Complex.I).re = 1 := fun s => by simp
  have hc : ContinuousAt (fun s : ℝ => StripCover.toDisc (1 + s * Complex.I)) t := by
    refine ContinuousAt.div ?_ ?_ (StripCover.exp_add_I_ne_zero (by simp [hline])) <;> fun_prop
  filter_upwards [hc.eventually hev] with t' ht'
  obtain ⟨p, hp, hpv⟩ := ht' (StripCover.norm_toDisc_of_line (.inr (hline t'))).le
  obtain ⟨hpu, hpP, hpM⟩ := hUN hp
  obtain ⟨hpPQ, hpw⟩ := (hv.completion_fibre (w := 1 + t' * Complex.I) (by simp [hline])).subset hpv
  refine ⟨p, hpM, hpP, hpw, hpu ?_ fun h' => hpP (.inr ((h.eq_puncture_iff p).1 h'))⟩
  have hpb : p ∈ (𝓡∂ 2).boundary X := by
    by_contra hpb
    exact (hv.re_mem_Ioo hpb).2.ne (by rw [hpw, hline])
  rcases h.boundary p ⟨hpb, hpP⟩ with h1 | h1
  · exact h1.2
  · rw [hpw, hline] at h1
    exact absurd h1.1 one_ne_zero

omit [CompactSpace X] in
/-- An arc met over a height is met over the nearby heights. -/
theorem eventually_mem_arcsAt (h : H.IsCurve J x y ρs Pm Pp E u v) {t : ℝ} {i : Fin (2 * k)}
    (hi : i ∈ arcsAt (Z := Z) H Pm Pp E u v t) :
    ∀ᶠ t' in 𝓝 t, i ∈ arcsAt (Z := Z) H Pm Pp E u v t' := by
  obtain ⟨q, hq, hvq, huq⟩ := hi
  exact (eventually_exists_near h hq hvq huq univ_mem).mono fun _ ⟨p, _, hp⟩ => ⟨p, hp⟩

/-- Between two heights with no puncture between them the arcs met do not change. -/
theorem arcsAt_eq_of_noPuncture (h : H.IsCurve J x y ρs Pm Pp E u v) {S : Set ℝ}
    (hS : IsPreconnected S) (hE : ∀ q ∈ E, ∀ t ∈ S, v q ≠ 1 + t * Complex.I) {a b : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) :
    arcsAt (Z := Z) H Pm Pp E u v a = arcsAt (Z := Z) H Pm Pp E u v b := by
  have : PreconnectedSpace S := Subtype.preconnectedSpace hS
  refine IsLocallyConstant.apply_eq_of_preconnectedSpace
    (f := fun t : S => arcsAt (Z := Z) H Pm Pp E u v t)
    ((IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_) ⟨a, ha⟩ ⟨b, hb⟩
  have hall : ∀ᶠ s in 𝓝 (t : ℝ), ∀ i : arcsAt (Z := Z) H Pm Pp E u v t, (i : Fin (2 * k)) ∈
      arcsAt (Z := Z) H Pm Pp E u v s :=
    eventually_all.2 fun i => eventually_mem_arcsAt h i.2
  filter_upwards [continuous_subtype_val.continuousAt.eventually hall] with s hs
  exact (eq_of_subset_of_ncard_le (fun i hi => hs ⟨i, hi⟩) (by
    rw [ncard_arcsAt_of_noPuncture h fun q hq => hE q hq s s.2,
      ncard_arcsAt_of_noPuncture h fun q hq => hE q hq t t.2]) (toFinite _)).symm

omit [CompactSpace X] in
/-- Far from the ends an arc occupied by the generator at an end is met, if a branch of the curve
there takes all values near the end. -/
theorem exists_mem_arc_near_end (h : H.IsCurve J x y ρs Pm Pp E u v) {q : X} (hq : q ∈ Pm ∪ Pp)
    {i : Fin (2 * k)} (hi : u q ∈ range (H.arc i)) :
    ∃ N ∈ 𝓝 q, ∀ p ∈ N \ {q}, ∀ t : ℝ, p ∉ Pm ∪ Pp → v p = 1 + t * Complex.I →
      i ∈ arcsAt (Z := Z) H Pm Pp E u v t := by
  have hv := CurveProjection.isStripMap h
  have hqE : q ∉ E := fun h' => disjoint_left.1 h.punctures.2.2.2 hq h'
  have hne : u q ≠ H.puncture := fun h' => hqE ((h.eq_puncture_iff q).1 h')
  refine ⟨u ⁻¹' {b | b ∈ H.alphaSet → b ≠ H.puncture → b ∈ range (H.arc i)} ∩ Eᶜ,
    inter_mem (h.continuous.1.continuousAt.preimage_mem_nhds (eventually_mem_arc hi hne))
      ((h.punctures.1.subset subset_union_right).isClosed.isOpen_compl.mem_nhds hqE),
    fun p hp t hpPQ hpv => ?_⟩
  obtain ⟨⟨hpu, hpE⟩, -⟩ := hp
  have hP : p ∉ Pm ∪ Pp ∪ E := fun h' => h'.elim hpPQ hpE
  refine ⟨p, hP, hpv, hpu ?_ fun h' => hpE ((h.eq_puncture_iff p).1 h')⟩
  have hpb : p ∈ (𝓡∂ 2).boundary X := by
    by_contra hpb
    exact (hv.re_mem_Ioo hpb).2.ne (by simp [hpv])
  rcases h.boundary p ⟨hpb, hP⟩ with h1 | h1
  · exact h1.2
  · rw [hpv] at h1
    simp at h1

omit [CompactSpace X] [BorderedRiemannSurface X] in
/-- The punctures at east infinity have bounded heights. -/
theorem exists_height_bound (h : H.IsCurve J x y ρs Pm Pp E u v) :
    ∃ R : ℝ, ∀ q ∈ E, ∀ t : ℝ, v q = 1 + t * Complex.I → |t| < R := by
  obtain ⟨R, hR⟩ := ((h.punctures.1.subset subset_union_right).image
    fun q => |(v q).im|).bddAbove
  refine ⟨R + 1, fun q hq t ht => ?_⟩
  have : |(v q).im| ≤ R := hR ⟨q, hq, rfl⟩
  simp [ht] at this
  linarith

/-- Far down the arcs met are those occupied by the first generator. -/
theorem eventually_arcsAt_atBot (h : H.IsCurve J x y ρs Pm Pp E u v) :
    ∀ᶠ t in atBot, arcsAt (Z := Z) H Pm Pp E u v t = ↑(H.occupied x) := by
  obtain ⟨R, hR⟩ := exists_height_bound h
  have hsub : ∀ i : ↥(↑(H.occupied x) : Set (Fin (2 * k))), ∀ᶠ t in atBot,
      (i : Fin (2 * k)) ∈ arcsAt (Z := Z) H Pm Pp E u v t := fun ⟨i, hi⟩ => by
    obtain ⟨a, hax, hai⟩ : (x.1 ∩ range (H.arc i)).Nonempty := by
      simpa [AnalyticBorderedDiagram.occupied] using hi
    obtain ⟨q, hq, rfl⟩ := h.asymptotic.1.2.symm.subset hax
    obtain ⟨N, hN, hN'⟩ := exists_mem_arc_near_end h (.inl hq) hai
    obtain ⟨U, hU, -, -, -, R', hR'⟩ := (CurveProjection.isStripMap h).exists_injOn_bot hq hN
    filter_upwards [eventually_lt_atBot R'] with t ht
    obtain ⟨p, hp, hpP, hpv⟩ := hR' (1 + t * Complex.I) (by simp) (by simpa using ht)
    exact hN' p ⟨hU hp.1, hp.2⟩ t hpP hpv
  filter_upwards [eventually_all.2 hsub, eventually_le_atBot (-R)] with t ht htR
  refine (eq_of_subset_of_ncard_le (fun i hi => ht ⟨i, hi⟩) ?_ (toFinite _)).symm
  rw [ncard_coe_finset, card_occupied, ncard_arcsAt_of_noPuncture h fun q hq hvq => ?_]
  have := (abs_lt.1 (hR q hq t hvq)).1
  linarith

end BorderedFloer.Isotopy.CurveArcs
