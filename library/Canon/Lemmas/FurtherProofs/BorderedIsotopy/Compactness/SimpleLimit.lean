/-
A limit of tautological maps is the tautological map of a simple curve.
-/
import Canon.Lemmas.BorderedFloer.CurveBootstrap.CurveRemovable
import Canon.Lemmas.BorderedFloer.Strips.Compactness.SimpleLimit
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.LimitChord

/-!
# The limit as a simple curve

The source of a limit of tautological maps, with its two projections, is a simple curve: it is
holomorphic off the exceptional points and so everywhere inside, the boundary behaves as that of
the curves does, double points lie over the exceptional points, and the points over the puncture
carry chords, two at the same height different ones.

## Main results

* `BorderedFloer.Isotopy.IsLimitMap.exists_simpleCurve`: the simple curve with the tautological map.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis DiscBranchedCover EuclideanHalfSpace
open CauchyTransform
open BorderedFloer.Strips.East (eastPoint eastPoint_re)

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {J : H.StructureFamily} {M : ℕ} {V : Set H.Surface}
  {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {W : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus} {B : Set ℂ}

namespace IsLimitMap

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {x y : H.Generator} {Pm Pp : Set X} {f : X → ℂ} {u : X → H.Surface} {v : X → ℂ}

/-- Over the edge at one at most one point that misses the puncture goes to each circle or
arc. -/
theorem eq_of_mem_piece (h : IsLimitMap H J M w W B) (hS : IsLimitSource H.1 W B x y Pm Pp f u v)
    {a : Fin H.alphaCount ⊕ Fin (2 * k)} {q q' : X} (hq : q ∉ Pm ∪ Pp) (hq' : q' ∉ Pm ∪ Pp)
    (h1 : (v q).re = 1) (hv : v q' = v q) (ha : u q ∈ alphaPiece H.1 a ∧ u q ≠ H.puncture)
    (ha' : u q' ∈ alphaPiece H.1 a ∧ u q' ≠ H.puncture) : q = q' := by
  obtain ⟨s, hs, hsW⟩ := hS.fibre (v q) (hS.toDisc_eq hq).1 (.inr (.inr h1))
  rw [h1] at hsW
  obtain ⟨σ, -, hσ, hmk⟩ := exists_mk_comp hsW
  obtain ⟨i, rfl⟩ := (hσ q).1 ((hs q).2 ⟨hq, rfl⟩)
  obtain ⟨i', rfl⟩ := (hσ q').1 ((hs q').2 ⟨hq', hv⟩)
  rw [h.subsingleton_piece hmk a (show i ∈ _ from ha) (show i' ∈ _ from ha')]

/-- Over the edge at zero at most one point goes to each β-circle. -/
theorem eq_of_mem_beta (h : IsLimitMap H J M w W B) (hS : IsLimitSource H.1 W B x y Pm Pp f u v)
    {j : Fin H.genus} {q q' : X} (hq : q ∉ Pm ∪ Pp) (hq' : q' ∉ Pm ∪ Pp)
    (h0 : (v q).re = 0) (hv : v q' = v q) (hj : u q ∈ range (H.beta j))
    (hj' : u q' ∈ range (H.beta j)) : q = q' := by
  obtain ⟨s, hs, hsW⟩ := hS.fibre (v q) (hS.toDisc_eq hq).1 (.inr (.inl h0))
  rw [h0] at hsW
  obtain ⟨σ, -, hσ, hmk⟩ := exists_mk_comp hsW
  obtain ⟨i, rfl⟩ := (hσ q).1 ((hs q).2 ⟨hq, rfl⟩)
  obtain ⟨i', rfl⟩ := (hσ q').1 ((hs q').2 ⟨hq', hv⟩)
  choose a ha hab using h.exists_mem_beta (v (σ i)).im
  choose g hg using fun l => SymmetricProductSpace.mem_points_mk.1 (hmk ▸ ha l)
  have hdisj : ∀ {l l' : Fin H.genus} {p}, p ∈ range (H.beta l) → p ∈ range (H.beta l') → l = l' :=
    fun {l l' p} hl hl' => by_contra fun hne => disjoint_left.1 (H.circle_spec.2.2.1 hne) hl hl'
  have hginj : Function.Injective g := fun l l' e => hdisj (hab l) (by
    rw [← hg l, e, hg l']; exact hab l')
  have key : ∀ l, u (σ l) ∈ range (H.beta j) → l = g j := fun l hl => by
    obtain ⟨l₀, rfl⟩ := Finite.injective_iff_surjective.1 hginj l
    rw [hdisj hl (show u (σ (g l₀)) ∈ range (H.beta l₀) by
      rw [show u (σ (g l₀)) = _ from hg l₀]; exact hab l₀)]
  rw [key i hj, key i' hj']

/-- **Inside, the source of the limit is a curve.** -/
theorem holomorphic (h : IsLimitMap H J M w W B) (hS : IsLimitSource H.1 W B x y Pm Pp f u v)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) :
    let s := {z : ℂ | 0 < z.im ∧ ofComplex z ∈ e.target}
    let U := fun z => H.twist ((v ∘ e.symm ∘ ofComplex) z) ((u ∘ e.symm ∘ ofComplex) z)
    let W' := v ∘ e.symm ∘ ofComplex
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ U s ∧ DifferentiableOn ℂ W' s ∧ ∀ z ∈ s,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z Complex.I =
          J (W' z).re (U z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z (1 : ℂ)) := by
  intro s U W'
  set U₀ := u ∘ e.symm ∘ ofComplex
  have := hS.source.1
  have := hS.source.2
  obtain ⟨hf, hnc⟩ := hS.isDiscMap
  have hso : IsOpen s :=
    (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_preimage_target e)
  have hW' : DifferentiableOn ℂ W' s := hS.isStripMap.holomorphic e he
  have hnb : ∀ z ∈ s, param e z ∉ (𝓡∂ 2).boundary X := fun z hz hb => hz.1.ne' (by
    rw [← coord_param e (⟨hz.1.le, hz.2⟩ : z ∈ half e)]
    exact (coord_im_eq_zero_iff he (param_mem_source e ⟨hz.1.le, hz.2⟩)).2 hb)
  have hre : ∀ z ∈ s, (W' z).re ∈ Ioo (0 : ℝ) 1 := fun z hz =>
    hS.isStripMap.re_mem_Ioo (hnb z hz)
  have hP : ∀ z ∈ s, param e z ∉ Pm ∪ Pp := fun z hz h1 =>
    hnb z hz (hS.isStripMap.subset_boundary h1)
  have hUc₀ : ContinuousOn U₀ s :=
    hS.continuous.comp_continuousOn ((continuousOn_param e).mono fun z hz => hz.2)
  have hUc : ContinuousOn U s := H.twist.contMDiff_toFun.continuous.comp_continuousOn
    (f := fun z => (W' z, U₀ z)) (hW'.continuousOn.prodMk hUc₀)
  set bad : Set ℂ := {z ∈ s | W' z ∈ B}
  have hbad : bad.Finite := by
    refine Finite.of_finite_image ((h.finite.biUnion fun z _ => hS.finite_fibre z).subset
      (image_subset_iff.2 fun z hz => mem_biUnion hz.2 ⟨hP z hz.1, rfl⟩) :
        (param e '' bad).Finite) fun a ha b hb hab => ?_
    have := congrArg (coord e) hab
    rwa [coord_param e ⟨ha.1.1.le, ha.1.2⟩, coord_param e ⟨hb.1.1.le, hb.1.2⟩] at this
  have hgood : IsSurfaceCurveOn J U W' (s \ bad) := by
    refine h.isSurfaceCurveOn_of_mem hJ (hso.sdiff hbad.isClosed) (hW'.mono sdiff_subset)
      (fun z hz => ⟨hre z hz.1, fun hB => hz.2 ⟨hz.1, hB⟩⟩) (hUc₀.mono sdiff_subset)
      fun z hz => hS.apply_mem (hP z hz.1)
  have hgood' : ∀ z ∈ s \ bad, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ U z := fun z hz =>
    (hgood.smooth z hz).contMDiffAt ((hso.sdiff hbad.isClosed).mem_nhds hz)
  have hall : ∀ z ∈ s, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ U z ∧
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z Complex.I =
        J (W' z).re (U z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) U z (1 : ℂ)) := fun z hz => by
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 (inter_mem (hso.mem_nhds hz)
      ((hbad.subset (sdiff_subset (t := {z}))).isClosed.isOpen_compl.mem_nhds fun e => e.2 rfl))
    have hmem : ∀ z' ∈ ball z r, z' ≠ z → z' ∈ s \ bad := fun z' hz' hne =>
      ⟨(hrs hz').1, fun hb => (hrs hz').2 ⟨hb, hne⟩⟩
    exact CurveBootstrap.contMDiffAt_of_continuousAt hJ.1 (fun _ ht => area_nonneg hJ ht) hr
      (hW'.mono fun z' hz' => (hrs hz').1) (fun z' hz' => Ioo_subset_Icc_self (hre _ (hrs hz').1))
      (hUc.continuousAt (hso.mem_nhds hz)) (fun z' hz' hne => hgood' z' (hmem z' hz' hne))
      fun z' hz' hne => hgood.equation z' (hmem z' hz' hne)
  exact ⟨fun z hz => (hall z hz).1.contMDiffWithinAt, hW', fun z hz => (hall z hz).2⟩

/-- Two points over the puncture at one height carry different chords. -/
theorem eq_of_chord (h : IsLimitMap H J M w W B) (hS : IsLimitSource H.1 W B x y Pm Pp f u v)
    {q q' : X} {c : Fin (4 * k) × Fin (4 * k)} (hv : (v q').im = (v q).im)
    (hc : ∀ U ∈ 𝓝 q, ∀ᶠ s : ℝ in 𝓝[<] 0, ∃ r ∈ U, r ∉ Pm ∪ Pp ∧
      v r = eastPoint (v q).im s ∧ u r ≠ H.puncture ∧ u r ∈ range (H.arc (Z.matching c.1)))
    (hc' : ∀ U ∈ 𝓝 q', ∀ᶠ s : ℝ in 𝓝[<] 0, ∃ r ∈ U, r ∉ Pm ∪ Pp ∧
      v r = eastPoint (v q').im s ∧ u r ≠ H.puncture ∧ u r ∈ range (H.arc (Z.matching c.1))) :
    q = q' := by
  have := hS.source.2
  by_contra hne
  obtain ⟨U, U', hU, hU', hqU, hqU', hdisj⟩ := t2_separation hne
  obtain ⟨s, ⟨r, hr, hrP, hrv, hrp, hra⟩, r', hr', hrP', hrv', hrp', hra'⟩ :=
    ((hc U (hU.mem_nhds hqU)).and (hc' U' (hU'.mem_nhds hqU'))).exists
  refine disjoint_left.1 hdisj hr ?_
  rwa [h.eq_of_mem_piece hS (a := .inr (Z.matching c.1)) hrP hrP'
    (by rw [hrv, eastPoint_re]; simp) (by rw [hrv', hrv, hv]) ⟨hra, hrp⟩ ⟨hra', hrp'⟩]

/-- **The source of the limit is a simple curve.** -/
theorem exists_isSimpleCurve (h : IsLimitMap H J M w W B)
    (hS : IsLimitSource H.1 W B x y Pm Pp f u v)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hV : IsOpen V)
    (hpV : H.puncture ∈ V) (hx : ∀ a ∈ x.1, ∀ᶠ b in 𝓝 a, ∀ z, H.twist.bot z b = b)
    (hy : ∀ a ∈ y.1, ∀ᶠ b in 𝓝 a, ∀ z, H.twist.top z b = b) :
    ∃ ρs, IsSimpleCurve H J x y ρs Pm Pp (u ⁻¹' {H.puncture}) u v := by
  classical
  have := hS.source.1
  have := hS.source.2
  obtain ⟨hf, hnc⟩ := hS.isDiscMap
  set E := u ⁻¹' {H.puncture}
  have hE : E.Finite := h.finite_preimage_puncture hS hJ hV hpV
  let := hE.fintype
  have hEprop : ∀ q ∈ E, q ∉ Pm ∪ Pp ∧ (v q).re = 1 ∧ v q ∈ B :=
    fun q hq => h.eq_puncture hS hJ hV hpV hq
  choose c hc hside using fun q : E => h.exists_chord hS hJ hV hpV (q := (q : X)) q.2
  set T : Finset ℝ := hE.toFinset.image fun q => (v q).im
  set t : Fin T.card ↪o ℝ := T.orderEmbOfFin rfl
  set ρs : List (Finset (Fin (4 * k) × Fin (4 * k))) :=
    List.ofFn fun i : Fin T.card => (Finset.univ.filter fun q : E => (v q).im = t i).image c
  have hlen : ρs.length = T.card := List.length_ofFn
  choose idx hidx using fun q : E => (show (v q).im ∈ range t by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_image_of_mem _ (hE.mem_toFinset.2 q.2))
  have hPfin : (Pm ∪ Pp).Finite := by
    refine ((hf.finite_fibre hnc 1).union (hf.finite_fibre hnc (-1))).subset ?_
    rintro q (hq | hq)
    exacts [.inl ((hS.ends q).1.1 hq), .inr ((hS.ends q).2.1 hq)]
  refine ⟨ρs, ⟨⟨hS.source, ⟨hPfin.union hE, ?_, ?_, ?_⟩, ⟨hS.continuous, hS.continuousOn_proj⟩,
    fun e he => h.holomorphic hS hJ he, fun q hq => (hS.toDisc_eq hq).1, fun q hq => ?_,
    fun q => Iff.rfl, ⟨hS.isStripMap.tendsto_bot, hS.isStripMap.tendsto_top⟩, hS.asymptotic,
    ⟨fun q hq => hx _ (hS.asymptotic.1.2 ▸ mem_image_of_mem u hq),
      fun q hq => hy _ (hS.asymptotic.2.2 ▸ mem_image_of_mem u hq)⟩,
    ⟨hS.isStripMap.meets, B, h.finite, fun z hz hzB => ?_⟩,
    fun τ => ⟨fun j => ?_, fun i => ?_, fun i => ?_⟩, fun q => ?_,
    fun i => t (i.cast hlen), fun q => ((idx q).cast hlen.symm, c q), ?_, ?_, fun q => ?_⟩, ?_⟩⟩
  · rintro q ((hq | hq) | hq)
    · exact (hS.boundary_iff q).2 (by simp [(hS.ends q).1.1 hq])
    · exact (hS.boundary_iff q).2 (by simp [(hS.ends q).2.1 hq])
    · exact (hS.mem_boundary_iff (hEprop q hq).1).2 (.inr (hEprop q hq).2.1)
  · exact disjoint_left.2 fun q h1 h2 => by
      have := (hS.ends q).1.1 h1 ▸ (hS.ends q).2.1 h2
      norm_num at this
  · exact disjoint_left.2 fun q h1 h2 => (hEprop q h2).1 h1
  · obtain ⟨hb, hq⟩ := hq
    have hP : q ∉ Pm ∪ Pp := fun h' => hq (.inl h')
    have hmem := hS.apply_mem hP
    rcases (hS.mem_boundary_iff hP).1 hb with h0 | h1
    · exact .inr ⟨h0, h.mem_betaSet _ (h0 ▸ hmem)⟩
    · exact .inl ⟨h1, h.mem_alphaSet _ (h1 ▸ hmem)⟩
  · obtain ⟨s, hs, hsW⟩ := hS.fibre z (Ioo_subset_Icc_self hz) (.inl hzB)
    rw [show {q | q ∉ Pm ∪ Pp ∧ v q = z} = ↑s from ext fun q => (hs q).symm, ncard_coe_finset,
      Finset.card, ← Multiset.card_map u, ← hsW, SymmetricProductSpace.card_points]
  · obtain ⟨a, ha, hab⟩ := h.exists_mem_beta τ j
    obtain ⟨q, hqP, hqv, rfl⟩ := (hS.mem_iff (τ * Complex.I) (by simp) a).1 (by simpa using ha)
    exact ⟨q, ⟨hqP, hqv, hab⟩, fun q' hq' => (h.eq_of_mem_beta hS hqP hq'.1
      (by rw [hqv]; simp) (hq'.2.1.trans hqv.symm) hab hq'.2.2).symm⟩
  · obtain ⟨a, ha, hai⟩ := h.exists_mem_alpha τ i
    obtain ⟨q, hqP, hqv, rfl⟩ := (hS.mem_iff (1 + τ * Complex.I) (by simp) a).1 (by simpa using ha)
    have hne : ∀ p ∈ range (H.alpha i), p ≠ H.puncture := fun p hp e =>
      disjoint_left.1 (H.circle_spec.2.1 i).2 (e ▸ hp) H.endChart_spec.1
    exact ⟨q, ⟨hqP, hqv, hai⟩, fun q' hq' => (h.eq_of_mem_piece hS (a := .inl i) hqP hq'.1
      (by rw [hqv]; simp) (hq'.2.1.trans hqv.symm) ⟨hai, hne _ hai⟩
      ⟨hq'.2.2, hne _ hq'.2.2⟩).symm⟩
  · rintro q ⟨hq, hqv, hqa⟩ q' ⟨hq', hqv', hqa'⟩
    exact h.eq_of_mem_piece hS (a := .inr i) (fun h' => hq (.inl h')) (fun h' => hq' (.inl h'))
      (by rw [hqv]; simp) (hqv'.trans hqv.symm) ⟨hqa, fun e => hq (.inr e)⟩
      ⟨hqa', fun e => hq' (.inr e)⟩
  · by_cases hq : q ∈ Pm ∪ Pp
    · refine fun hb => (DomainFiniteness.baseRay_subset H.1 hb).2 ?_
      rcases hq with hq | hq
      · exact (x.2.1 (hS.asymptotic.1.2 ▸ mem_image_of_mem u hq)).1.1
      · exact (y.2.1 (hS.asymptotic.2.2 ▸ mem_image_of_mem u hq)).1.1
    · exact h.notMem_baseRay hJ ⟨(hS.toDisc_eq hq).1, mem_univ _⟩ (hS.apply_mem hq)
  · exact fun i j hij => t.strictMono (Fin.cast_lt_cast _ |>.2 hij)
  · refine ⟨fun q _ => ?_, fun q _ q' _ e => ?_, fun l hl => ?_⟩
    · show c q ∈ ρs[((idx q : Fin T.card) : ℕ)]'_
      simp only [ρs, List.getElem_ofFn]
      exact Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hidx q).symm⟩, rfl⟩
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      have hcc : c q = c q' := e2
      have him : (v q').im = (v q).im := by
        rw [← hidx q', ← hidx q, Fin.cast_injective hlen.symm e1]
      exact Subtype.ext (h.eq_of_chord hS him (hside q) (hcc ▸ hside q'))
    · obtain ⟨i, c'⟩ := l
      simp only [mem_ofPred_eq, ρs, List.getElem_ofFn, Finset.mem_image, Finset.mem_filter] at hl
      obtain ⟨q, ⟨-, hqi⟩, rfl⟩ := hl
      refine ⟨q, mem_univ _, Prod.ext ?_ rfl⟩
      refine Fin.ext (congrArg Fin.val (t.injective (a₁ := idx _) (a₂ := i.cast hlen) ?_) :)
      exact (hidx _).trans hqi
  · refine ⟨?_, hc q⟩
    show v q = 1 + t (((idx q).cast hlen.symm).cast hlen) * Complex.I
    rw [show ((idx q).cast hlen.symm).cast hlen = idx q from rfl, hidx q]
    exact Complex.ext (by simp [(hEprop q q.2).2.1]) (by simp)
  · refine ((h.finite.biUnion fun z _ => hS.finite_fibre z).prod
      (h.finite.biUnion fun z _ => hS.finite_fibre z)).subset ?_
    rintro ⟨a, b⟩ ⟨hne, ha, hb, hu, hv⟩
    have haP : a ∉ Pm ∪ Pp := fun h' => ha (.inl h')
    have hbP : b ∉ Pm ∪ Pp := fun h' => hb (.inl h')
    have hB : v a ∈ B := by
      by_contra hB
      have hre := (hS.toDisc_eq haP).1
      obtain ⟨s, hs, hsW⟩ := hS.fibre (v a) hre (.inl hB)
      exact hne (Multiset.inj_on_of_nodup_map (hsW ▸ h.nodup_closedStrip hJ hV hpV hre hB) a
        ((hs a).2 ⟨haP, rfl⟩) b ((hs b).2 ⟨hbP, hv.symm⟩) hu)
    exact ⟨mem_biUnion hB ⟨haP, rfl⟩, mem_biUnion (hv ▸ hB) ⟨hbP, rfl⟩⟩

end IsLimitMap

/-- **The limit is the tautological map of a simple curve.**  Its chords at east infinity lie over
exceptional points. -/
theorem IsLimitMap.exists_simpleCurve (h : IsLimitMap H J M w W B)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hV : IsOpen V)
    (hpV : H.puncture ∈ V) :
    ∃ (x y : H.Generator) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (X : Type)
      (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 2) X) (Pm Pp E : Set X)
      (u : X → H.Surface) (v : X → ℂ)
      (wW : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)),
      IsSimpleCurve H J x y ρs Pm Pp E u v ∧ IsTautological H.1 Pm Pp u v wW ∧
        (∀ p ∈ closedStrip, stripForm wW p = W p) ∧ ∀ q ∈ E, v q ∈ B := by
  obtain ⟨x, y, X, _, _, Pm, Pp, f, u, v, hS, hx, hy⟩ := h.exists_source hJ hV hpV
  obtain ⟨ρs, hc⟩ := h.exists_isSimpleCurve hS hJ hV hpV hx hy
  obtain ⟨-, -, wW, hwW, -⟩ := h.exists_disc hJ
  refine ⟨x, y, ρs, X, inferInstance, inferInstance, Pm, Pp, _, u, v, wW, hc,
    ⟨(fun z : ℂ => (z.re, z.im)) '' B, h.finite.image _, fun p hp hp1 => ?_⟩, hwW,
    fun q hq => (h.eq_puncture hS hJ hV hpV hq).2.2⟩
  obtain ⟨s, hs, hsW⟩ := hS.fibre (p.1 + p.2 * Complex.I) (by simpa using Ioo_subset_Icc_self hp1)
    (.inl fun hB => hp ⟨_, hB, by simp⟩)
  refine ⟨s, hs, ?_⟩
  rw [hwW p ⟨Ioo_subset_Icc_self hp1, mem_univ _⟩, ← hsW]
  simp

end BorderedFloer.Isotopy

end
