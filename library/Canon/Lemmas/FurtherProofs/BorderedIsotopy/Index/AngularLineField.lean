/-
The field of the line of a twisted model that an angular field gives.
-/
import Canon.Lemmas.BorderedFloer.Strips.Index.AngularLineField
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Adjunction.EndSum
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.CurveClasses
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.ChordsAtHeight
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Index.AngularChords
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Index.AngularEnds
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Index.AngularField
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.Centre

/-!
# The changes of an angular field round the strip

Turned near east infinity, an angular field is a field of the line at the centre of a model of a
simple twisted curve.  The sum of its orders is the sum of the field over the domain, and its
changes at the ends and along the edges together are half turns times the turns at the two
generators and the sum over the ends of the domain.

## Main results

* `BorderedFloer.Isotopy.CurveModel.exists_lineField`.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter HeegaardFloer SymmetricProductSpace FloerAnalysis StripCover
open Complex (equivRealProdCLM ofPair)

noncomputable section

namespace BorderedFloer.Isotopy.CurveModel

open Strips

open Strips.CurveModel (exists_botPunctures exists_topPunctures mem_boundary_of_edge)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {Jf : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V Jf U₀ p₀ u v Pm Pp E ι κ} {F : H.Surface → ℂ} {g : ℕ}
  {S S' : Linear.GluingSystem (Fin M.cover.size) 1} {B : Index.BranchedSystem X g S S'}
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {N : Set H.Surface} {n : H.Surface → ℤ}

/-- **The field of the line.**  Its orders sum to the sum of the field over the domain, and its
changes round a long rectangle are those of the turns and of the ends. -/
theorem exists_lineField (h : IsSimpleCurve H J x y ρs Pm Pp E u v) (hN : N ∈ 𝓝 H.puncture)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    (hn : H.IsDomain Pm Pp u v n) (hF : IsAngularField H F) (hg : Pm.ncard = g)
    (hproj : B.proj = v) (hbot : B.bot = Pm) (htop : B.top = Pp)
    (hchart : ∀ i, (B.chart i).toPartialEquiv = (M.cover.chart i).toPartialEquiv)
    (hchange : B.change = M.cover.frameChange M.centre)
    (hlead : B.lead = fun i x => M.rawLead i x (M.base, 0))
    (hpsi : B.psi = fun i => ⇑(M.cover.psi i))
    (hcentre : ∀ p, M.centre =ᶠ[𝓝 p] u ∨ F (u p) ≠ 0 ∧ F (M.centre p) ≠ 0) :
    ∃ (w : Index.LineField B) (left right : ℝ),
      ∑ q ∈ w.zeros, w.order q = Adjunction.fieldSum H.1 F n ∧
      (∀ T, w.time ≤ T → ∀ e r : ℝ, (e = 0 ∧ r = left) ∨ (e = 1 ∧ r = right) →
        ∃ L : ℝ → ℂ, ContinuousOn L (Icc (-T) T) ∧
          (∀ t ∈ Icc (-T) T, w.edgeSquare (ofPair (e, t)) = Complex.exp (L t)) ∧
          (L T).im - (L (-T)).im = 2 * r) ∧
      (∑ j, (w.angleTop j - w.angleBot j) + left - right) / π =
        Adjunction.turnSum H.1 F y - Adjunction.turnSum H.1 F x + Adjunction.endSum H.1 n := by
  classical
  have hv : IsStripMap v Pm Pp := h.isStripMap
  have hEfin : E.Finite := h.punctures.1.subset subset_union_right
  have hEc : IsClosed E := hEfin.isClosed
  have hsplit : ∀ s ∈ Icc (0 : ℝ) 1, ∀ a ∈ N, ∀ b : ℂ, (J s a b : ℂ) = Complex.I * b :=
    fun s hs a ha b => (hJ.2 s hs).2 a ha b
  obtain ⟨ϑ, hϑ, hϑ0, ⟨f, hf, hfnear⟩, hturn⟩ := exists_turn (M := M) hEc hF
  have hcont : ∀ i, ContinuousOn (M.fieldValue F ϑ i) (M.cover.chart i).target := fun i =>
    continuousOn_fieldValue hF.continuous hϑ hEc hturn i
  obtain ⟨zeros, order, hzmem, hzne, hzord, hzsum⟩ :=
    exists_fieldZeros h hJ hn hF hϑ hcont hchart hproj hcentre
  have hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
      ((v q).re = 1 ∧ M.centre q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ M.centre q ∈ H.betaSet) :=
    fun q hq => (h.boundary q hq).imp (And.imp_right (M.isCentre.mem_alpha q))
      (And.imp_right (M.isCentre.mem_beta q))
  have hfun : ∀ i, (B.chart i).toFun = (M.cover.chart i).toFun := fun i =>
    congrArg (fun e : PartialEquiv X ℂ => e.toFun) (hchart i)
  have hinv : ∀ i, (B.chart i).invFun = (M.cover.chart i).invFun := fun i =>
    congrArg (fun e : PartialEquiv X ℂ => e.invFun) (hchart i)
  have hsrc : ∀ i, (B.chart i).source = (M.cover.chart i).source := fun i =>
    congrArg (fun e : PartialEquiv X ℂ => e.source) (hchart i)
  have htgt : ∀ i, (B.chart i).target = (M.cover.chart i).target := fun i =>
    congrArg (fun e : PartialEquiv X ℂ => e.target) (hchart i)
  -- the ends
  obtain ⟨σT, hσT, hT⟩ := exists_topPunctures (M := M.toCurveModel) (B := B) hproj hbot htop hpsi hg
  obtain ⟨σB, hσB, hB⟩ := exists_botPunctures (M := M.toCurveModel) (B := B) hproj hbot htop hpsi hg
  obtain ⟨T₀, hT₀⟩ : ∃ T₀, B.height ≤ T₀ ∧ 0 < T₀ ∧ (∀ q ∈ E, |(v q).im| < T₀) ∧
      (∀ j, ∀ w ∈ StripCover.closedStrip, T₀ ≤ w.im →
        M.centre ((M.cover.chart (B.endTop j)).invFun w) = u (σT j)) ∧
      ∀ j, ∀ w ∈ StripCover.closedStrip, w.im ≤ -T₀ →
        M.centre ((M.cover.chart (B.endBot j)).invFun w) = u (σB j) :=
    ((eventually_ge_atTop B.height).and <| (eventually_gt_atTop 0).and <|
      (hEfin.eventually_all.2 fun q _ => eventually_gt_atTop _).and <|
      (eventually_all.2 fun j => (hT j).2).and (eventually_all.2 fun j => (hB j).2)).exists
  obtain ⟨hT₀h, hT₀p, hT₀E, hcT, hcB⟩ := hT₀
  have hcs : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ∀ t : ℝ,
      equivRealProdCLM.symm (s, t) ∈ StripCover.closedStrip ∧
        (equivRealProdCLM.symm (s, t)).im = t :=
    fun {s} hs t => by simpa [StripCover.closedStrip, Complex.equivRealProdCLM_symm_apply] using hs
  have hdisj : ∀ i, ∀ q ∈ Pm ∪ Pp, q ∈ M.cover.nbhd i → Disjoint (M.cover.nbhd i) E :=
    fun i q hq hqi => disjoint_left.2 fun p hpi hpE => by
      have := M.cover.puncture_single i ⟨.inl hq, hqi⟩ ⟨.inr hpE, hpi⟩
      exact disjoint_left.1 h.punctures.2.2.2 hq (this ▸ hpE)
  have hendT : ∀ j, ∃ r : ℝ, (∀ t ∈ Ici T₀, (∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 1) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, M.fieldValue F ϑ (B.endTop j) (equivRealProdCLM.symm (s, t)) =
          Complex.exp (L s)) ∧ (L 1).im - (L 0).im = r) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, M.fieldValue F 0 (B.endTop j) (equivRealProdCLM.symm (s, t)) =
          M.fieldValue F 0 (B.endTop j) (equivRealProdCLM.symm (s, T₀))) ∧
      r + lineAngle 1 (M.fieldValue F 0 (B.endTop j) (equivRealProdCLM.symm (0, T₀))) -
          lineAngle 1 (M.fieldValue F 0 (B.endTop j) (equivRealProdCLM.symm (1, T₀))) =
        π * Adjunction.turnTerm H.1 F (u (σT j)) := fun j => by
    have hmem : σT j ∈ Pm ∪ Pp := .inr (hσT.mapsTo (mem_univ j))
    obtain ⟨hα, hβ⟩ := h.mem_crossing hmem
    refine exists_endAngle hF hϑ0 (hdisj _ _ hmem (hT j).1) hα hβ self_mem_Ici fun t ht s hs => ?_
    obtain ⟨hw, him⟩ := hcs hs t
    refine ⟨htgt _ ▸ (B.end_top j _ hw (him ▸ hT₀h.trans ht)).1, hcT j _ hw (him ▸ ht), ?_⟩
    have h1 := (B.coeff_top j (s, t) ⟨hs, trivial⟩ (hT₀h.trans ht)).1
    have h2 := (B.coeff_top j (s, T₀) ⟨hs, trivial⟩ hT₀h).1
    rw [hlead] at h1 h2
    exact h1.trans h2.symm
  have hendB : ∀ j, ∃ r : ℝ, (∀ t ∈ Iic (-T₀), (∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 1) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, M.fieldValue F ϑ (B.endBot j) (equivRealProdCLM.symm (s, t)) =
          Complex.exp (L s)) ∧ (L 1).im - (L 0).im = r) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, M.fieldValue F 0 (B.endBot j) (equivRealProdCLM.symm (s, t)) =
          M.fieldValue F 0 (B.endBot j) (equivRealProdCLM.symm (s, -T₀))) ∧
      r + lineAngle 1 (M.fieldValue F 0 (B.endBot j) (equivRealProdCLM.symm (0, -T₀))) -
          lineAngle 1 (M.fieldValue F 0 (B.endBot j) (equivRealProdCLM.symm (1, -T₀))) =
        π * Adjunction.turnTerm H.1 F (u (σB j)) := fun j => by
    have hmem : σB j ∈ Pm ∪ Pp := .inl (hσB.mapsTo (mem_univ j))
    obtain ⟨hα, hβ⟩ := h.mem_crossing hmem
    refine exists_endAngle hF hϑ0 (hdisj _ _ hmem (hB j).1) hα hβ self_mem_Iic fun t ht s hs => ?_
    obtain ⟨hw, him⟩ := hcs hs t
    have ht' : t ≤ -T₀ := ht
    refine ⟨htgt _ ▸ (B.end_bot j _ hw (by rw [him]; linarith)).1, hcB j _ hw (him ▸ ht'), ?_⟩
    have h1 := (B.coeff_bot j (s, t) ⟨hs, trivial⟩ (show t ≤ -B.height by linarith)).1
    have h2 := (B.coeff_bot j (s, -T₀) ⟨hs, trivial⟩ (show -T₀ ≤ -B.height by linarith)).1
    rw [hlead] at h1 h2
    exact h1.trans h2.symm
  choose aT haT using hendT
  choose aB haB using hendB
  let w : Index.LineField B :=
    { value := M.fieldValue F ϑ
      continuousOn := fun i => htgt i ▸ hcont i
      value_eq := fun _ _ q hk hi => fieldValue_eq hchart hchange hlead hk hi
      zeros := zeros
      zero_mem := fun q hq => by
        obtain ⟨h1, h2⟩ := hzmem q hq
        exact ⟨fun hP => h1 (hP.imp (hbot.subset ·) (htop.subset ·)), hproj.symm ▸ h2⟩
      ne_zero := hzne
      order := order
      hasOrder := hzord
      angleTop := aT
      angleBot := aB
      time := T₀
      change_top := fun j t ht => ((haT j).1 t ht).1
      change_bot := fun j t ht => ((haB j).1 t ht).1 }
  -- the chords and the jumps
  have hchord : ∀ q ∈ E, ∃ (c : Fin (4 * k) × Fin (4 * k)) (τ : ℝ),
      H.HasChord u q c ∧ v q = 1 + τ * Complex.I := fun q hq => by
    obtain ⟨t, lab, -, -, hl⟩ := h.chords
    exact ⟨_, _, (hl ⟨q, hq⟩).2, (hl ⟨q, hq⟩).1⟩
  choose c τ hc hτ using hchord
  set d : X → ℤ := fun q =>
    if hq : q ∈ E then (endSign Z (c q hq).2 - endSign Z (c q hq).1) / 2 else 0
  have hd2 : ∀ q (hq : q ∈ E), 2 * d q = endSign Z (c q hq).2 - endSign Z (c q hq).1 :=
    fun q hq => by
      simp only [d, dif_pos hq]
      rcases endSign_eq (Z := Z) (c q hq).1 with h1 | h1 <;>
        rcases endSign_eq (Z := Z) (c q hq).2 with h2 | h2 <;> simp [h1, h2]
  set G : X → ℝ := fun q =>
    if hq : q ∈ E then π * (1 - endSign Z (c q hq).1) else M.lineTurn F ϑ q
  have hsum : ∑ q ∈ hEfin.toFinset, (d q : ℝ) = -(Adjunction.endSum H.1 n : ℝ) := by
    obtain ⟨t, lab, -, hlab, hl⟩ := h.chords
    have h2 : ∑ q ∈ hEfin.toFinset, 2 * d q =
        ∑ l : Fin ρs.length, ∑ c ∈ ρs[(l : ℕ)], (endSign Z c.2 - endSign Z c.1) := by
      rw [Finset.sum_sigma' Finset.univ (fun l : Fin ρs.length => ρs[(l : ℕ)])]
      refine Finset.sum_bij (fun q hq => ⟨(lab ⟨q, hEfin.mem_toFinset.1 hq⟩).1,
        (lab ⟨q, hEfin.mem_toFinset.1 hq⟩).2⟩) (fun q hq => ?_) (fun q hq q' hq' e => ?_)
        (fun b hb => ?_) fun q hq => ?_
      · simpa using hlab.mapsTo (mem_univ (⟨q, hEfin.mem_toFinset.1 hq⟩ : E))
      · refine congrArg Subtype.val (hlab.injOn (mem_univ (⟨q, hEfin.mem_toFinset.1 hq⟩ : E))
          (mem_univ ⟨q', hEfin.mem_toFinset.1 hq'⟩) ?_)
        simp only [Sigma.mk.injEq] at e
        exact Prod.ext e.1 (eq_of_heq e.2)
      · obtain ⟨q, -, hq⟩ := hlab.surjOn (show (b.1, b.2) ∈
          {l : Fin ρs.length × _ | l.2 ∈ ρs[(l.1 : ℕ)]} from (Finset.mem_sigma.1 hb).2)
        refine ⟨q, hEfin.mem_toFinset.2 q.2, ?_⟩
        simp [hq]
      · have hq' := hEfin.mem_toFinset.1 hq
        rw [hd2 q hq', h.eq_of_hasChord (hc q hq') (hl ⟨q, hq'⟩).2]
    have h3 : 2 * ∑ q ∈ hEfin.toFinset, d q = -(2 * Adjunction.endSum H.1 n) := by
      rw [(h.isChordDomain hN hJ hn).two_mul_endSum, neg_neg, ← h2, Finset.mul_sum]
    exact_mod_cast (show ∑ q ∈ hEfin.toFinset, d q = -Adjunction.endSum H.1 n by linarith)
  -- the phases
  have hnP : ∀ {q : X}, q ∉ B.bot ∪ B.top → q ∉ Pm ∪ Pp := fun hq hP =>
    hq (hP.imp (hbot.symm.subset ·) (htop.symm.subset ·))
  have hphase : ∀ e : ℝ, e = 0 ∨ e = 1 → ∀ q ∉ B.bot ∪ B.top, (B.proj q).re = e →
      w.phase q = Complex.exp ((G q : ℂ) * Complex.I) := fun e he q hq hre => by
    obtain ⟨i, hi⟩ := B.covers q hq
    rw [w.phase_eq hi (by rcases he with rfl | rfl <;> simp [hre]), hfun]
    simp only [w, G]
    rw [hsrc] at hi
    by_cases hE : q ∈ E
    · have hone : M.fieldValue F ϑ i ((M.cover.chart i).toFun q) = 1 := by
        rw [fieldValue, (M.cover.chart i).left_inv' hi, if_pos hE]
      rw [hone, map_one, div_one, dif_pos hE]
      rcases endSign_eq (Z := Z) (c q hE).1 with h1 | h1 <;> rw [h1] <;> norm_num
      rw [show (π : ℂ) * 2 * Complex.I = 2 * π * Complex.I by ring, Complex.exp_two_pi_mul_I]
    · rw [dif_neg hE]
      exact exp_lineTurn hchart hchange hlead hproj hF hbd hi hE
        (mem_boundary_of_edge hv he (hproj ▸ hre))
  -- continuity with the jumps
  have hG : ∀ e : ℝ, e = 0 ∨ e = 1 → ∀ q ∉ B.bot ∪ B.top, (B.proj q).re = e →
      ContinuousWithinAt (fun p => G p + if (B.proj q).im < (B.proj p).im then 2 * π * d q else 0)
        {p | p ∉ B.bot ∪ B.top ∧ (B.proj p).re = e} q := fun e he q hq hre => by
    set A := {p | p ∉ B.bot ∪ B.top ∧ (B.proj p).re = e}
    have hAb : A ⊆ (𝓡∂ 2).boundary X := fun p hp =>
      mem_boundary_of_edge hv he (hproj ▸ hp.2)
    by_cases hE : q ∈ E
    · refine (continuousWithinAt_const (b := G q)).congr_of_eventuallyEq ?_ (by simp)
      have hfull : ∀ᶠ z in 𝓝[StripCover.closedStrip] v q,
          {p | p ∉ Pm ∪ Pp ∧ v p = z}.ncard = H.genus := by
        have hgen : g = H.genus := by
          rw [← hg, ← h.asymptotic.1.1.ncard_image, h.asymptotic.1.2,
            CurveProjection.ncard_generator]
        have hvals : ∀ᶠ z in 𝓝 (v q), ∀ l ∈ B.branched, z ≠ B.value l :=
          B.branched.eventually_all.2 fun l hl => eventually_ne_nhds fun e' => by
            have h2 := (B.value_mem l hl).2
            rw [← e', hτ q hE] at h2
            simp at h2
        filter_upwards [nhdsWithin_le_nhds hvals, self_mem_nhdsWithin] with z hz hzc
        have := B.ncard_fibre z hzc hz
        rwa [hbot, htop, hproj, hgen] at this
      obtain ⟨i, hi⟩ := mem_iUnion.1 (M.cover.covers.symm.subset (mem_univ q))
      have hqP : q ∉ Pm ∪ Pp := fun hP => disjoint_left.1 h.punctures.2.2.2 hP hE
      have hqi : q ∈ (M.cover.chart i).source := M.cover.source_eq i ▸ ⟨hi, hqP⟩
      have hEq : ∀ᶠ p in 𝓝 q, p ∈ E → p = q := by
        filter_upwards [(hEfin.subset (sdiff_subset (t := {q}))).isClosed.isOpen_compl.mem_nhds
          fun hh : q ∈ E \ {q} => hh.2 rfl] with p hp hpE
        by_contra hne
        exact hp ⟨hpE, hne⟩
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hEq,
        nhdsWithin_le_nhds (h.eventually_endSign hN hsplit hE (hc q hE) (hτ q hE) hf hfull),
        nhdsWithin_le_nhds ((M.cover.isOpen_nbhd i).mem_nhds hi),
        nhdsWithin_le_nhds ((M.cover.chart i).open_source.mem_nhds hqi),
        nhdsWithin_le_nhds (hfnear q hE), nhdsWithin_le_nhds (hturn q hE)]
        with p hpA hpE hsgn hpn hpi hpf hpt
      by_cases hpq : p = q
      · subst hpq
        simp
      have hpE' : p ∉ E := fun hh => hpq (hpE hh)
      obtain ⟨hne, hfp⟩ := hsgn (hAb hpA) hpq
      have hcu : M.centre p = u p := M.isCentre.eqOn_east i ⟨q, hi, hE⟩ hpn
      have hϑp : ϑ p = -(π / 2 * f (H.endChart (u p))) := by rw [hpf hpE', hcu]
      have hval := hpt hpE' i hpi hi
      rw [fieldValue_coord hpi hpE'] at hval
      simp only [G, dif_pos hE, dif_neg hpE', hproj]
      rw [lineTurn_eq hchart hchange hlead hproj hF hbd hpi hpE' (hAb hpA),
        show (v q).im = τ q hE by simp [hτ q hE]]
      set s : Fin (4 * k) := if τ q hE < (v p).im then (c q hE).2 else (c q hE).1
      have hw0 : M.fieldValue F 0 i ((M.cover.chart i).toFun p) = (endSign Z s : ℂ) *
        Complex.I := by
        rw [fieldValue_coord hpi hpE']
        simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
        rw [eq_inv_of_mul_eq_one_right hval, ← Complex.exp_neg, hϑp, hfp]
        rcases endSign_eq (Z := Z) s with h1 | h1 <;>
          simp [h1, neg_mul, Complex.exp_pi_div_two_mul_I, Complex.exp_neg]
      have hangle : lineAngle 1 ((endSign Z s : ℂ) * Complex.I) = π / 2 := by
        rcases endSign_eq (Z := Z) s with h1 | h1 <;> simp [h1, lineAngle, Complex.arg_I]
      rw [hw0, hangle, hϑp, hfp]
      have h2d : (2 * d q : ℝ) = endSign Z (c q hE).2 - endSign Z (c q hE).1 := by
        exact_mod_cast hd2 q hE
      simp only [s]
      split_ifs
      · linear_combination (π : ℝ) * h2d
      · ring
    · simp only [show d q = 0 from dif_neg hE, Int.cast_zero, mul_zero, ite_self, add_zero]
      obtain ⟨i, hi⟩ := B.covers q hq
      refine (continuousWithinAt_lineTurn hchart hchange hlead hproj hF hbd hϑ hEc hcont
        (hsrc i ▸ hi) hE hAb ⟨hq, hre⟩).congr_of_eventuallyEq ?_ (dif_neg hE)
      filter_upwards [nhdsWithin_le_nhds (hEc.isOpen_compl.mem_nhds hE)] with p hp using dif_neg hp
  -- the fibres at the ends
  set A : Fin M.cover.size → ℝ → ℝ → ℝ := fun i e t =>
    lineAngle 1 (M.fieldValue F 0 i (equivRealProdCLM.symm (e, t)))
  have hGend : ∀ e : ℝ, e = 0 ∨ e = 1 → ∀ T, T₀ ≤ T →
      ∑ᶠ q ∈ B.toBranchedCharts.fibre (ofPair (e, T)), G q = ∑ j, 2 * A (B.endTop j) e T₀ ∧
      ∑ᶠ q ∈ B.toBranchedCharts.fibre (ofPair (e, -T)), G q = ∑ j, 2 * A (B.endBot j) e (-T₀) := by
    intro e he T hT'
    have hes : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
    have hof : ∀ t : ℝ, ofPair (e, t) = equivRealProdCLM.symm (e, t) := fun t =>
      (Complex.equivRealProdCLM_symm_apply (e, t)).symm
    have hval : ∀ (i : Fin M.cover.size) (t : ℝ), i ∉ B.branched →
        equivRealProdCLM.symm (e, t) ∈ (B.chart i).target →
        ∀ a : H.Surface, a ∈ H.betaSet →
          M.centre ((M.cover.chart i).invFun (equivRealProdCLM.symm (e, t))) = a →
          G ((B.chart i).invFun (equivRealProdCLM.symm (e, t))) = 2 * A i e t := by
      intro i t hib hmem a ha hca
      have hnot : a ∉ H.endChart.source := by
        obtain ⟨j, hj⟩ := mem_iUnion.1 ha
        exact disjoint_left.1 (H.circle_spec.1 j).2 hj
      set q := (M.cover.chart i).invFun (equivRealProdCLM.symm (e, t))
      have hqs : q ∈ (M.cover.chart i).source := (M.cover.chart i).map_target' (htgt i ▸ hmem)
      have hqE : q ∉ E := fun hh => hnot (by
        rw [← hca, (M.isCentre.eq_puncture_iff q).2 hh]; exact H.endChart_spec.1)
      have hvq : v q = equivRealProdCLM.symm (e, t) := by
        rw [← hproj, ← B.proj_eq i hib (hsrc i ▸ hqs), hfun]
        exact (M.cover.chart i).right_inv' (htgt i ▸ hmem)
      rw [hinv, show G q = M.lineTurn F ϑ q from dif_neg hqE]
      rw [lineTurn_eq hchart hchange hlead hproj hF hbd hqs hqE (mem_boundary_of_edge hv he
        (by rw [hvq]; simp [Complex.equivRealProdCLM_symm_apply])), hϑ0 q (hca ▸ hnot), mul_zero,
        add_zero, (M.cover.chart i).right_inv' (htgt i ▸ hmem)]
    constructor
    · obtain ⟨hw', him⟩ := hcs hes T
      obtain ⟨hinj, hran⟩ := B.toBranchedCharts.range_endTop hw' (him ▸ hT₀h.trans hT')
      rw [hof, ← hran, finsum_mem_range hinj, finsum_eq_sum_of_fintype]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hval _ T (B.end_unbranched j).1 (B.end_top j _ hw' (him ▸ hT₀h.trans hT')).1 (u (σT j))
        (h.mem_crossing (.inr (hσT.mapsTo (mem_univ j)))).2 (hcT j _ hw' (him ▸ hT'))]
      simp only [A, ((haT j).1 T hT').2 e hes]
    · obtain ⟨hw', him⟩ := hcs hes (-T)
      have hh : (equivRealProdCLM.symm (e, -T)).im ≤ -B.height := by rw [him]; linarith
      obtain ⟨hinj, hran⟩ := B.toBranchedCharts.range_endBot hw' hh
      rw [hof, ← hran, finsum_mem_range hinj, finsum_eq_sum_of_fintype]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hval _ (-T) (B.end_unbranched j).2 (B.end_bot j _ hw' hh).1 (u (σB j))
        (h.mem_crossing (.inl (hσB.mapsTo (mem_univ j)))).2
        (hcB j _ hw' (by rw [him]; linarith))]
      simp only [A, ((haB j).1 (-T) (show -T ≤ -T₀ by linarith)).2 e hes]
  refine ⟨w, ∑ j, A (B.endTop j) 0 T₀ - ∑ j, A (B.endBot j) 0 (-T₀),
    ∑ j, A (B.endTop j) 1 T₀ - ∑ j, A (B.endBot j) 1 (-T₀) + π * ∑ q ∈ hEfin.toFinset, (d q : ℝ),
    hzsum, fun T hT' e r her => ?_, ?_⟩
  · have hT1 : T₀ ≤ T := hT'
    have hTE : ∀ q ∈ E, |(B.proj q).im| < T := fun q hq => by
      rw [hproj]; exact (hT₀E q hq).trans_le hT1
    rcases her with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨L, hL, hLe, hLr⟩ := w.exists_edgeLift (.inl rfl) G (fun _ => 0) ∅ (fun _ _ => rfl)
        (by simp) (hphase 0 (.inl rfl)) (fun q hq hre => by
          have hE : q ∉ E := fun hh => by
            rw [hproj, hτ q hh] at hre
            simp at hre
          have h' := hG 0 (.inl rfl) q hq hre
          simp only [show d q = 0 from dif_neg hE] at h'
          exact h') (T := T) (by simp)
      refine ⟨L, hL, hLe, ?_⟩
      rw [hLr, (hGend 0 (.inl rfl) T hT1).1, (hGend 0 (.inl rfl) T hT1).2, Finset.sum_empty,
        ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    · obtain ⟨L, hL, hLe, hLr⟩ := w.exists_edgeLift (.inr rfl) G d hEfin.toFinset
        (fun q hq => dif_neg fun hh => hq (hEfin.mem_toFinset.2 hh))
        (fun q hq => by
          have hqE := hEfin.mem_toFinset.1 hq
          exact ⟨fun hP => disjoint_left.1 h.punctures.2.2.2
            (hP.imp (hbot.subset ·) (htop.subset ·)) hqE,
            by rw [hproj, hτ q hqE]; simp⟩)
        (hphase 1 (.inr rfl)) (hG 1 (.inr rfl)) (T := T) fun q hq => hTE q (hEfin.mem_toFinset.1 hq)
      refine ⟨L, hL, hLe, ?_⟩
      rw [hLr, (hGend 1 (.inr rfl) T hT1).1, (hGend 1 (.inr rfl) T hT1).2, ← Finset.mul_sum,
        ← Finset.mul_sum]
      ring
  -- the total
  have hsumT : ∀ (σ : Fin g → X) (s : Set X) (z : H.Generator), BijOn σ univ s → InjOn u s →
      u '' s = z.1 → ∑ j, (Adjunction.turnTerm H.1 F (u (σ j)) : ℝ) = Adjunction.turnSum H.1 F z :=
        by
    intro σ s z hσ hi hz
    have hinj : Function.Injective (u ∘ σ) := fun a b hab =>
      hσ.injOn (mem_univ a) (mem_univ b) (hi (hσ.mapsTo (mem_univ a)) (hσ.mapsTo (mem_univ b)) hab)
    rw [Adjunction.turnSum, ← hz, ← hσ.image_eq, ← image_comp, image_univ, finsum_mem_range hinj,
      finsum_eq_sum_of_fintype]
    push_cast
    rfl
  have hy := hsumT σT Pp y hσT h.asymptotic.2.1 h.asymptotic.2.2
  have hx := hsumT σB Pm x hσB h.asymptotic.1.1 h.asymptotic.1.2
  rw [div_eq_iff Real.pi_ne_zero]
  simp only [w, Finset.sum_sub_distrib]
  rw [hsum]
  have hT1 : ∑ j, (aT j + A (B.endTop j) 0 T₀ - A (B.endTop j) 1 T₀) =
      π * (Adjunction.turnSum H.1 F y : ℝ) := by
    rw [← hy, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (haT j).2
  have hB1 : ∑ j, (aB j + A (B.endBot j) 0 (-T₀) - A (B.endBot j) 1 (-T₀)) =
      π * (Adjunction.turnSum H.1 F x : ℝ) := by
    rw [← hx, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => (haB j).2
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hT1 hB1
  linarith

end BorderedFloer.Isotopy.CurveModel
