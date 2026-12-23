/-
The half turns over the segment from a point to its foot on a knot are regular.
-/
import Canon.Lemmas.KnotContact.DiameterStrip
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.ConeTangents
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Unique
import Canon.Lemmas.FurtherProofs.KnotContact.Point.FlatSolutions
import Canon.Lemmas.FurtherProofs.KnotContact.Point.HalfTurnUnique

/-!
# The half turns are regular

Along a half turn the parts of a solution of the linear equation in the directions across the chord
are conjugate functions, of which one vanishes on each edge.  So a solution that fulfils three
linear conditions is zero, and the index is three.

## Main results

* `KnotContact.LinkDisc.isRegular_of_halfTurn`
-/

open Bornology Filter Set Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact

open Compactness (stripEnd tendsto_log_infinity tendsto_log_sub)
open StructureModels (standard standard_apply)

variable {K : SpaceKnot} {p : Space}

/-- The derivative of a half turn. -/
theorem fderivWithin_halfTurn_apply {c : LinkChord K p} {b : Space} (hbc : ⟪b, c.start.2⟫ = 0)
    {z : ℂ} (h : 0 ≤ z.im) (h0 : z ≠ 0) (a : ℂ) : fderivWithin ℝ (c.halfTurn b) upperHalf z a =
      ((c.length / Real.pi * (z⁻¹ * a).im) • c.start.2,
        (‖(c.halfTurn b z).2‖ * (c.length / Real.pi * (z⁻¹ * a).re)) • c.start.2) := by
  have hd : HasFDerivAt (fun v => halfTurnLine c b (halfLog v))
      ((halfTurnLineDeriv c b (halfLog z)).comp
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) z⁻¹).restrictScalars ℝ)) z :=
    (hasFDerivAt_halfTurnLine c b _).comp z
      ((hasDerivAt_halfLog h h0).hasFDerivAt.restrictScalars ℝ)
  have he : c.halfTurn b =ᶠ[𝓝[upperHalf] z] fun v => halfTurnLine c b (halfLog v) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h0)]
      with v hv hv0 using halfTurn_eq c b hv hv0
  rw [he.fderivWithin_eq (halfTurn_eq c b h h0), show upperHalf = {w : ℂ | 0 ≤ w.im} from rfl,
    fderivWithin_eq_fderiv (uniqueDiffWithinAt_upper h) hd.differentiableAt, hd.fderiv,
    halfTurn_eq c b h h0, norm_halfTurnLine hbc]
  refine Prod.ext ?_ ?_
  · simp [halfTurnLineDeriv, mul_comm a]
  · simp [halfTurnLineDeriv, mul_comm a]
    ring_nf

/-- A vector orthogonal to two of three orthogonal vectors is a multiple of the third one. -/
theorem eq_smul_of_inner_eq_zero {e τ b x : Space} (he : ‖e‖ = 1) (hτ : τ ≠ 0) (hb : b ≠ 0)
    (heτ : ⟪e, τ⟫ = 0) (heb : ⟪e, b⟫ = 0) (hτb : ⟪τ, b⟫ = 0) (h1 : ⟪x, τ⟫ = 0) (h2 : ⟪x, b⟫ = 0) :
    x = ⟪x, e⟫ • e := by
  have hli : LinearIndependent ℝ ![e, τ, b] := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun i => ?_) fun i j hij => ?_
    · fin_cases i
      exacts [norm_ne_zero_iff.1 (by simp [he]), hτ, hb]
    · fin_cases i <;> fin_cases j <;> simp_all [real_inner_comm]
  have h3 := hli.span_eq_top_of_card_eq_finrank' (by simp)
  have h4 (y : Space) : ⟪x - ⟪x, e⟫ • e, y⟫ = 0 := by
    refine Submodule.span_induction (p := fun y _ => ⟪x - ⟪x, e⟫ • e, y⟫ = 0) ?_
      (inner_zero_right _) (fun y z _ _ hy hz => by rw [inner_add_right, hy, hz, add_zero])
      (fun a y _ hy => by rw [real_inner_smul_right, hy, mul_zero])
      (h3 ▸ Submodule.mem_top : y ∈ Submodule.span ℝ (range ![e, τ, b]))
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · simp [inner_sub_left, real_inner_smul_left, he]
    · simp [inner_sub_left, real_inner_smul_left, heτ, h1]
    · simp [inner_sub_left, real_inner_smul_left, heb, h2]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 (h4 _))

namespace LinkDisc

/-- The linearised equation for the standard structure. -/
theorem fderiv_velocity_of_standard (D : LinkDisc K p standard) {η : ℂ → Vec}
    (hη : ContDiffOn ℝ ∞ η (puncturedHalf D.puncture))
    (h : dbarOperator D.puncture ((linkTarget K p standard).potential D.toFun) η = 0) {z : ℂ}
    (hz : 0 < z.im) : let V := fun w => complexFrame standard (D.toFun w) (η w)
    (fderiv ℝ V z 1).2 = ‖(D.toFun z).2‖ • (fderiv ℝ V z Complex.I).1 +
        (‖(D.toFun z).2‖⁻¹ * ⟪(D.toFun z).2, (V z).2⟫) • (fderiv ℝ D.toFun z Complex.I).1 ∧
      (fderiv ℝ V z Complex.I).2 = -(‖(D.toFun z).2‖ • (fderiv ℝ V z 1).1) -
        (‖(D.toFun z).2‖⁻¹ * ⟪(D.toFun z).2, (V z).2⟫) • (fderiv ℝ D.toFun z 1).1 := by
  intro V
  have hT := isComplex_linkTarget (K := K) (p := p) D.cylindrical
  have hm := mem_puncturedHalf_of_pos D.puncture hz
  have hn := norm_ne_zero_iff.2 (D.fibre_ne_zero z hm)
  have h1 := hT.fderiv_eq_zero D.contDiffOn D.fibre_ne_zero hη hz (congrFun h z)
  change fderiv ℝ V z 1 + standard (D.toFun z) (fderiv ℝ V z Complex.I) +
    fderiv ℝ standard (D.toFun z) (V z) (fderiv ℝ D.toFun z Complex.I) = 0 at h1
  rw [← Prod.mk.eta (p := fderiv ℝ D.toFun z Complex.I), fderiv_standard_apply
    (D.fibre_ne_zero z hm), standard_apply, (D.fderiv_of_standard hz).2] at h1
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h1
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at h2 h3
  refine ⟨?_, ?_⟩
  · rw [← sub_eq_zero, ← h3]
    module
  · have h4 := congrArg (‖(D.toFun z).2‖ • ·) h2
    simp only [smul_add, smul_zero, smul_inv_smul₀ hn] at h4
    rw [← sub_eq_zero, ← h4]
    match_scalars <;> field_simp

/-- The velocities across a line are conjugate if the disc does not move there. -/
theorem isConjugate_velocity (D : LinkDisc K p standard) {η : ℂ → Vec}
    (hη : ContDiffOn ℝ ∞ η (puncturedHalf D.puncture))
    (h : dbarOperator D.puncture ((linkTarget K p standard).potential D.toFun) η = 0) {v : Space}
    (hv : ∀ z : ℂ, 0 < z.im → ∀ a, ⟪(fderiv ℝ D.toFun z a).1, v⟫ = 0) :
    IsConjugate D.puncture (fun z => ‖(D.toFun z).2‖)
      (fun z => ⟪(complexFrame standard (D.toFun z) (η z)).1, v⟫)
      fun z => ⟪(complexFrame standard (D.toFun z) (η z)).2, v⟫ := by
  have hT := isComplex_linkTarget (K := K) (p := p) D.cylindrical
  have hV : ContDiffOn ℝ ∞ (fun z => complexFrame standard (D.toFun z) (η z))
      (puncturedHalf D.puncture) :=
    (hT.contDiffOn_frame.comp D.contDiffOn D.fibre_ne_zero).clm_apply hη
  have key (z : ℂ) (hz : 0 < z.im) (a : ℂ) :
      fderiv ℝ (fun z => ⟪(complexFrame standard (D.toFun z) (η z)).1, v⟫) z a =
          ⟪(fderiv ℝ (fun z => complexFrame standard (D.toFun z) (η z)) z a).1, v⟫ ∧
        fderiv ℝ (fun z => ⟪(complexFrame standard (D.toFun z) (η z)).2, v⟫) z a =
          ⟪(fderiv ℝ (fun z => complexFrame standard (D.toFun z) (η z)) z a).2, v⟫ := by
    have h := ((hV.contDiffAt (mem_of_superset ((isOpen_lt continuous_const
      Complex.continuous_im).mem_nhds hz) fun w => mem_puncturedHalf_of_pos
        D.puncture)).differentiableAt (by simp)).hasFDerivAt
    rw [(h.fst.inner ℝ (hasFDerivAt_const v z)).fderiv,
      (h.snd.inner ℝ (hasFDerivAt_const v z)).fderiv]
    simp
  refine ⟨D.contDiffOn.snd.norm ℝ D.fibre_ne_zero,
    fun z hz => norm_pos_iff.2 (D.fibre_ne_zero z hz), hV.fst.inner ℝ contDiffOn_const,
    hV.snd.inner ℝ contDiffOn_const, fun z hz => ?_, fun z hz => ?_⟩
  · rw [(key z hz _).1, (key z hz _).2, (D.fderiv_velocity_of_standard hη h hz).1, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, hv z hz, mul_zero, add_zero]
  · rw [(key z hz _).1, (key z hz _).2, (D.fderiv_velocity_of_standard hη h hz).2, inner_sub_left,
      inner_neg_left, real_inner_smul_left, real_inner_smul_left, hv z hz, mul_zero, sub_zero]

/-- On the edges the velocities of solutions are tangent to the cone over the link. -/
theorem frame_mem_range_of_isSolution {J : Phase → Phase →L[ℝ] Phase} {D : LinkDisc K p J}
    {η : ℂ → Vec} (hη : (linkTarget K p J).IsSolution D.puncture D.toFun (D.top.radial J) η)
    (V : LinkField K p) {t : ℝ} (ht : ∀ i, t ≠ D.puncture i) :
    complexFrame J (D.toFun t) (η t) ∈ range (V.frame (D.toFun t)) := by
  obtain ⟨-, c, hc⟩ := hη
  have hm : (t : ℂ) ∈ puncturedHalf D.puncture :=
    ⟨by simp, fun i hi => ht i (Complex.ofReal_injective hi)⟩
  have h1 : η t = (η - ∑ j, c j • (linkTarget K p J).endVariation D.puncture D.toFun j) t +
      ∑ j, c j • (linkTarget K p J).endVariation D.puncture D.toFun j t := by simp
  rw [h1, map_add, map_sum]
  refine (V.frame (D.toFun t)).range.add_mem ?_ (Submodule.sum_mem _ fun j _ => ?_)
  · obtain ⟨e, he⟩ := exists_frame_eq V ht (hc.2.2.1 t ht)
    exact ⟨e, he.symm⟩
  · have h2 := V.range_linkFrame (D.boundary t ht)
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    obtain ⟨χ, -, h | h⟩ := exists_frame_endVariation hm j <;> rw [h] <;>
      refine Submodule.smul_mem _ _ (h2.subset ?_)
    exacts [D.isDisc.radial_mem_range V.knot_ne ht, D.isDisc.fderivWithin_mem_range V.knot_ne ht]

section

variable {D : LinkDisc K p standard} {c c' : LinkChord K p} {b : Space} {s : ℝ} {η : ℂ → Vec}
  (hc : c.IsToKnot) (hs : c.finish.1 = K 0 s)
  (hs' : ∃ m : ℝ, deriv (deriv (K 0)) s = m • deriv (K 0) s) (hb : b ≠ 0)
  (hbc : ⟪b, c.start.2⟫ = 0) (hbK : ⟪b, deriv (K 0) s⟫ = 0) (hp : ∀ s, K 0 s ≠ p)
  (hD : D.HasTwoTops c c') (hD0 : ∀ i, D.puncture i = 0) (hDb : D.toFun = c.halfTurn b)
  (hη : (linkTarget K p standard).IsSolution D.puncture D.toFun (D.top.radial standard) η)

/-- A chord to the knot is normal to it. -/
theorem _root_.KnotContact.LinkChord.inner_deriv_eq_zero (hc : c.IsToKnot)
    (hs : c.finish.1 = K 0 s) : ⟪c.start.2, deriv (K 0) s⟫ = 0 := by
  obtain ⟨t, ht, -, h⟩ := hc.2
  rw [hs] at ht
  rwa [← (deriv_parameter K t).1, ht, (deriv_parameter K s).1] at h

include hc hs hs' hbK hp hD0 hDb hη

/-- The velocities of solutions on the edges. -/
theorem velocity_edge (t : ℝ) :
    (0 < t → (complexFrame standard (D.toFun t) (η t)).1 = 0) ∧
      (t < 0 → (∃ a : ℝ, (complexFrame standard (D.toFun t) (η t)).1 = a • deriv (K 0) s) ∧
        ⟪(complexFrame standard (D.toFun t) (η t)).2, deriv (K 0) s⟫ = 0) := by
  let V := (nonempty_linkField hp).some
  have hm {t : ℝ} (ht : t ≠ 0) : (t : ℂ) ∈ puncturedHalf D.puncture :=
    ⟨by simp, fun i => by simpa [hD0] using ht⟩
  have hfr (ht : t ≠ 0) := frame_mem_range_of_isSolution hη V (t := t) fun i => by rwa [hD0]
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · refine (V.mem_range_frame_iff_of_fibreCone ⟨?_, D.fibre_ne_zero t (hm ht.ne')⟩).1 (hfr ht.ne')
    rw [hDb, LinkChord.halfTurn, Complex.arg_ofReal_of_nonneg ht.le, mul_zero, zero_smul, add_zero,
      hc.1.1]
  · have h1 : ⟪(D.toFun t).2, deriv (K 0) s⟫ = 0 := by
      rw [hDb, LinkChord.halfTurn, inner_add_left, real_inner_smul_left,
        LinkChord.inner_deriv_eq_zero hc hs, mul_zero, hbK, add_zero]
    obtain ⟨a, h2, h3⟩ := (V.mem_range_frame_iff (D.fibre_ne_zero t (hm ht.ne)) (s := s) (by
      rw [hDb, LinkChord.halfTurn, Complex.arg_ofReal_of_neg ht, div_mul_cancel₀ _ Real.pi_ne_zero,
        ← hs]
      rfl) h1).1 (hfr ht.ne)
    obtain ⟨m, hm⟩ := hs'
    rw [hm, real_inner_smul_right, h1, mul_zero, mul_zero, add_zero] at h3
    exact ⟨⟨a, h2⟩, h3⟩

include hbc hD

/-- Solutions do not move the disc across the chord. -/
theorem velocity_fst_eq_zero {v : Space} (hv : ⟪c.start.2, v⟫ = 0)
    (hv' : ⟪deriv (K 0) s, v⟫ = 0 ∨ v = deriv (K 0) s) {z : ℂ}
    (hz : z ∈ puncturedHalf D.puncture) :
    ⟪(complexFrame standard (D.toFun z) (η z)).1, v⟫ = 0 := by
  have hT := isComplex_linkTarget (K := K) (p := p) D.cylindrical
  have hηs := hη.contDiffOn fun j => D.isDisc.contDiffOn_endVariation hT j
  have hedge := velocity_edge hc hs hs' hbK hp hD0 hDb hη
  have hfd {z : ℂ} (hz : z ∈ puncturedHalf D.puncture) (a : ℂ) :
      ⟪(fderivWithin ℝ D.toFun upperHalf z a).1, v⟫ = 0 := by
    have hz0 : z ≠ 0 := by simpa [hD0] using hz.2 ⟨0, hD.2.1 ▸ one_pos⟩
    rw [hDb, fderivWithin_halfTurn_apply hbc hz.1 hz0, real_inner_smul_left, hv, mul_zero]
  have hconj := D.isConjugate_velocity hηs hη.1 (v := v) fun z hz a => by
    rw [← Compactness.fderivWithin_upperHalf hz, hfd (mem_puncturedHalf_of_pos _ hz)]
  obtain ⟨-, q, hq⟩ := id hη
  set ξ := η - ∑ j, q j • (linkTarget K p standard).endVariation D.puncture D.toFun j with hξ
  -- the variations at the puncture do not count
  let L : Vec →L[ℝ] ℝ :=
    (innerSL ℝ v).comp ((ContinuousLinearMap.fst ℝ Space Space).comp horizontalRe)
  have hL (x : Phase) (ζ : Vec) : ⟪(complexFrame standard x ζ).1, v⟫ = L ζ := by
    rw [complexFrame_standard_apply, real_inner_comm]
    rfl
  have key {z : ℂ} (hz : z ∈ puncturedHalf D.puncture) :
      ⟪(complexFrame standard (D.toFun z) (η z)).1, v⟫ = L (ξ z) := by
    have h1 : η z = ξ z +
      ∑ j, q j • (linkTarget K p standard).endVariation D.puncture D.toFun j z := by simp [hξ]
    rw [hL, h1, map_add, map_sum]
    refine add_eq_left.2 (Finset.sum_eq_zero fun j _ => ?_)
    rw [map_smul, ← hL (D.toFun z)]
    obtain ⟨χ, -, h | h⟩ := exists_frame_endVariation hz j <;> rw [h]
    · simp
    · simp [real_inner_smul_left, hfd hz]
  have hexp {w : ℂ} (hw : w ∈ endStrip) : Complex.exp w ∈ puncturedHalf D.puncture :=
    ⟨exp_im_nonneg hw, fun i => by simp [hD0]⟩
  refine hconj.eq_zero (fun t ht => ?_) ?_ (fun i => ?_) hz
  · have ht0 : t ≠ 0 := by simpa [hD0] using ht ⟨0, hD.2.1 ▸ one_pos⟩
    rcases ht0.lt_or_gt with h | h
    · rcases hv' with hv' | rfl
      · obtain ⟨⟨a, h1⟩, -⟩ := (hedge t).2 h
        left
        rw [h1, real_inner_smul_left, hv', mul_zero]
      · exact .inr ((gt_mem_nhds h).mono fun s hs => ((hedge s).2 hs).2)
    · left
      rw [(hedge t).1 h, inner_zero_left]
  · obtain ⟨a, ha⟩ : ∃ a : ℝ, IsExpDecaying 1 fun w =>
      ξ (Complex.exp w) - a • D.top.radial standard := hq.2.2.2.2
    have h1 : L (D.top.radial standard) = 0 := by
      have h1 : D.top.start.2 ≠ 0 := norm_ne_zero_iff.1 (by simp [D.top.norm_start])
      have h2 : complexFrame standard D.top.start (D.top.radial standard) = (0, D.top.start.2) :=
        (hT.isInvertible h1).self_apply_inverse _
      rw [← hL D.top.start, h2, inner_zero_left]
    have h2 := (L.continuous.tendsto 0).comp ha.tendsto.1
    rw [map_zero] at h2
    refine h2.congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
    rw [key (hexp hw), Function.comp_apply, map_sub, map_smul, h1, smul_zero, sub_zero]
  · have h1 : IsExpDecaying (-1) fun w => ξ (D.puncture i + Complex.exp w) := hq.2.2.2.1 i
    have h2 := (L.continuous.tendsto 0).comp h1.tendsto.1
    rw [map_zero] at h2
    refine h2.congr' ?_
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
    simp only [hD0, Complex.ofReal_zero, zero_add, Function.comp_apply, key (hexp hw)]

include hb

/-- **Solutions along a half turn** are determined by three values on the edges. -/
theorem eq_zero_of_isSolution_halfTurn {t : Fin (D.arity + 1) → ℝ} (ht : Function.Injective t)
    (ht0 : ∀ j, t j ≠ 0)
    (h0 : ⟪(complexFrame standard (D.toFun (t 0)) (η (t 0))).2, b⟫ = 0)
    (h1 : ∀ j, ⟪(complexFrame standard (D.toFun (t j)) (η (t j))).2, c.start.2⟫ = 0) {z : ℂ}
    (hz : z ∈ puncturedHalf D.puncture) : η z = 0 := by
  have hT := isComplex_linkTarget (K := K) (p := p) D.cylindrical
  have hηs := hη.contDiffOn fun j => D.isDisc.contDiffOn_endVariation hT j
  have hedge := velocity_edge hc hs hs' hbK hp hD0 hDb hη
  have hacross {v : Space} (hv : ⟪c.start.2, v⟫ = 0)
      (hv' : ⟪deriv (K 0) s, v⟫ = 0 ∨ v = deriv (K 0) s) {z : ℂ}
      (hz : z ∈ puncturedHalf D.puncture) :
      ⟪(complexFrame standard (D.toFun z) (η z)).1, v⟫ = 0 :=
    velocity_fst_eq_zero hc hs hs' hbc hbK hp hD hD0 hDb hη hv hv' hz
  have heτ := LinkChord.inner_deriv_eq_zero hc hs
  set V : ℂ → Phase := fun z => complexFrame standard (D.toFun z) (η z) with hV
  set e := c.start.2
  set τ := deriv (K 0) s
  have he : ‖e‖ = 1 := c.norm_start
  have hτ : τ ≠ 0 := K.deriv_ne_zero 0 s
  have hne := D.fibre_ne_zero
  have hz0 {z : ℂ} (hz : z ∈ puncturedHalf D.puncture) : z ≠ 0 := by
    simpa [hD0] using hz.2 ⟨0, hD.2.1 ▸ one_pos⟩
  have hreal {t : ℝ} (ht : t ≠ 0) : (t : ℂ) ∈ puncturedHalf D.puncture :=
    ⟨by simp, fun i => by simpa [hD0] using ht⟩
  have hfd {z : ℂ} (hz : z ∈ puncturedHalf D.puncture) (a : ℂ) :
      fderivWithin ℝ D.toFun upperHalf z a = ((c.length / Real.pi * (z⁻¹ * a).im) • e,
        (‖(D.toFun z).2‖ * (c.length / Real.pi * (z⁻¹ * a).re)) • e) := by
    rw [hDb, fderivWithin_halfTurn_apply hbc hz.1 (hz0 hz)]
  -- the velocities are in the plane
  have hconst {v : Space} (hv : ⟪e, v⟫ = 0) (hv' : ⟪τ, v⟫ = 0 ∨ v = τ) {z z' : ℂ}
      (hz : z ∈ puncturedHalf D.puncture) (hz' : z' ∈ puncturedHalf D.puncture) :
      ⟪(V z).2, v⟫ = ⟪(V z').2, v⟫ := by
    obtain ⟨a, ha⟩ := (D.isConjugate_velocity hηs hη.1 (v := v) fun z hz a => by
      rw [← Compactness.fderivWithin_upperHalf hz, hfd (mem_puncturedHalf_of_pos _ hz),
        real_inner_smul_left, hv, mul_zero]).exists_eq fun z hz => hacross hv hv' hz
    rw [ha z hz, ha z' hz']
  have hV1 {z : ℂ} (hz : z ∈ puncturedHalf D.puncture) : (V z).1 = ⟪(V z).1, e⟫ • e :=
    eq_smul_of_inner_eq_zero he hτ hb heτ (by rwa [real_inner_comm]) (by rwa [real_inner_comm])
      (hacross heτ (.inr rfl) hz) (hacross (by rwa [real_inner_comm]) (.inl (by
        rwa [real_inner_comm])) hz)
  have hV2 {z : ℂ} (hz : z ∈ puncturedHalf D.puncture) : (V z).2 = ⟪(V z).2, e⟫ • e := by
    refine eq_smul_of_inner_eq_zero he hτ hb heτ (by rwa [real_inner_comm])
      (by rwa [real_inner_comm]) ?_ ?_
    · rw [hconst heτ (.inr rfl) hz (hreal (t := -1) (by norm_num)),
        ((hedge (-1)).2 (by norm_num)).2]
    · rw [hconst (by rwa [real_inner_comm]) (.inl (by rwa [real_inner_comm])) hz (hreal (ht0 0)),
        h0]
  -- there they are a holomorphic function
  let N (z : ℂ) (v : Phase) : ℂ :=
    (⟪v.2, e⟫ * ‖(D.toFun z).2‖⁻¹ : ℝ) + (⟪v.1, e⟫ : ℝ) * Complex.I
  suffices h : ∀ z ∈ puncturedHalf D.puncture, N z (V z) = 0 by
    have h2 := h z hz
    have h3 : ⟪(V z).2, e⟫ = 0 := by
      simpa [N, norm_ne_zero_iff.1 (norm_ne_zero_iff.2 (hne z hz))] using congrArg Complex.re h2
    have h4 : ⟪(V z).1, e⟫ = 0 := by simpa [N] using congrArg Complex.im h2
    refine (hT.bijective _ (hne z hz)).injective
      ((Prod.ext ?_ ?_ : V z = 0).trans (map_zero _).symm)
    · rw [hV1 hz, h4, zero_smul, Prod.fst_zero]
    · rw [hV2 hz, h3, zero_smul, Prod.snd_zero]
  have hVs : ContDiffOn ℝ ∞ V (puncturedHalf D.puncture) :=
    (hT.contDiffOn_frame.comp D.contDiffOn hne).clm_apply hηs
  have him {t : ℝ} (ht : t ≠ 0) : ⟪(V t).1, e⟫ = 0 := by
    rcases ht.lt_or_gt with h | h
    · obtain ⟨⟨a, h1 : (V t).1 = a • τ⟩, -⟩ := (hedge t).2 h
      rw [h1, real_inner_smul_left, real_inner_comm, heτ, mul_zero]
    · rw [show (V t).1 = 0 from (hedge t).1 h, inner_zero_left]
  -- the growth at the ends
  obtain ⟨-, q, hq⟩ := id hη
  set ξ := η - ∑ j, q j • (linkTarget K p standard).endVariation D.puncture D.toFun j with hξ
  let M : Vec →L[ℝ] ℂ :=
    (-((innerSL ℝ e).comp
      ((ContinuousLinearMap.fst ℝ Space Space).comp horizontalIm))).smulRight 1 +
      ((innerSL ℝ e).comp ((ContinuousLinearMap.fst ℝ Space Space).comp horizontalRe)).smulRight
        Complex.I
  have hM {z : ℂ} (hz : z ∈ puncturedHalf D.puncture) (ζ : Vec) :
      N z (complexFrame standard (D.toFun z) ζ) = M ζ := by
    have h2 := norm_ne_zero_iff.2 (hne z hz)
    have h3 : M ζ = ((-⟪e, WithLp.toLp 2 fun i => (ζ i).im⟫ : ℝ) : ℂ) * 1 +
      (⟪e, WithLp.toLp 2 fun i => (ζ i).re⟫ : ℝ) * Complex.I := rfl
    rw [h3, complexFrame_standard_apply]
    simp only [N, real_inner_comm e, inner_neg_right, real_inner_smul_right]
    rw [mul_one, neg_mul, mul_right_comm, mul_inv_cancel₀ h2, one_mul]
  have hN {z : ℂ} (hz : z ∈ puncturedHalf D.puncture) : ‖N z (V z)‖ ≤
      ‖M‖ * ‖ξ z‖ + (∑ j, |q j|) * (1 + c.length / Real.pi * ‖z‖⁻¹) := by
    have h1 : η z = ξ z +
      ∑ j, q j • (linkTarget K p standard).endVariation D.puncture D.toFun j z := by simp [hξ]
    rw [hM hz, h1, map_add, map_sum, Finset.sum_mul]
    refine norm_add_le_of_le (M.le_opNorm _) (norm_sum_le_of_le _ fun j _ => ?_)
    rw [map_smul, norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h2 : 0 ≤ c.length / Real.pi * ‖z‖⁻¹ := by have := c.length_pos; positivity
    rw [← hM hz]
    obtain ⟨χ, hχ, h | h⟩ := exists_frame_endVariation hz j <;> rw [h]
    · have h3 : N z (χ • (0, (D.toFun z).2)) =
          (χ * (⟪(D.toFun z).2, e⟫ * ‖(D.toFun z).2‖⁻¹) : ℝ) := by
        simp [N, real_inner_smul_left, mul_assoc]
      have h4 : |⟪(D.toFun z).2, e⟫ * ‖(D.toFun z).2‖⁻¹| ≤ 1 := by
        rw [abs_mul, abs_inv, abs_norm, ← div_eq_mul_inv]
        refine div_le_one_of_le₀ ((abs_real_inner_le_norm _ _).trans ?_) (norm_nonneg _)
        rw [he, mul_one]
      rw [h3, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hχ.1]
      exact (mul_le_one₀ hχ.2 (abs_nonneg _) h4).trans (le_add_of_nonneg_right h2)
    · have h3 : N z (χ • fderivWithin ℝ D.toFun upperHalf z 1) =
          (χ * (c.length / Real.pi) : ℝ) * z⁻¹ := by
        have h4 := norm_ne_zero_iff.2 (hne z hz)
        rw [hfd hz, mul_one]
        apply Complex.ext <;> simp [N, real_inner_smul_left, he] <;> field_simp
      rw [h3, norm_mul, Complex.norm_real, norm_inv, Real.norm_eq_abs, abs_mul, abs_of_nonneg hχ.1,
        abs_of_pos (div_pos c.length_pos Real.pi_pos), mul_assoc]
      exact (mul_le_of_le_one_left h2 hχ.2).trans (le_add_of_nonneg_left zero_le_one)
  refine eq_zero_of_simple_poles D.puncture_strictMono.injective (H := fun z => N z (V z)) ?_
    (fun z hz => ?_) (fun t ht => ?_) (fun i => ?_) ?_ ht (fun j i => by rw [hD0]; exact ht0 j)
    fun j => ?_
  · exact (Complex.continuous_ofReal.comp_continuousOn ((hVs.continuousOn.snd.inner
      continuousOn_const).mul (D.contDiffOn.continuousOn.snd.norm.inv₀ fun z hz =>
        norm_ne_zero_iff.2 (hne z hz)))).add ((Complex.continuous_ofReal.comp_continuousOn
          (hVs.continuousOn.fst.inner continuousOn_const)).mul continuousOn_const)
  · have hm := mem_puncturedHalf_of_pos D.puncture hz
    have hn : puncturedHalf D.puncture ∈ 𝓝 z := mem_of_superset ((isOpen_lt continuous_const
      Complex.continuous_im).mem_nhds hz) fun w => mem_puncturedHalf_of_pos D.puncture
    have hn0 := norm_ne_zero_iff.2 (hne z hm)
    have h2 := ((hVs.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
    have h3 := ((D.contDiffOn.contDiffAt hn).differentiableAt (by simp)).hasFDerivAt
    have h4 := h3.snd.norm_sq.sqrt (pow_ne_zero 2 hn0)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h4
    have h5 := (h2.snd.inner ℝ (hasFDerivAt_const e z)).mul
      ((hasDerivAt_inv hn0).comp_hasFDerivAt z h4)
    have h6 := h2.fst.inner ℝ (hasFDerivAt_const e z)
    have h7 (a : ℂ) : fderiv ℝ D.toFun z a = ((c.length / Real.pi * (z⁻¹ * a).im) • e,
        (‖(D.toFun z).2‖ * (c.length / Real.pi * (z⁻¹ * a).re)) • e) := by
      rw [← Compactness.fderivWithin_upperHalf hz, hfd hm]
    have h8 := D.fderiv_velocity_of_standard hηs hη.1 hz
    have h9 : ⟪(D.toFun z).2, (V z).2⟫ = ⟪(V z).2, e⟫ * ⟪(D.toFun z).2, e⟫ := by
      conv_lhs => rw [hV2 hm, real_inner_smul_right]
    change (fderiv ℝ V z 1).2 = _ • (fderiv ℝ V z Complex.I).1 + (_ * ⟪_, (V z).2⟫) • _ ∧
      (fderiv ℝ V z Complex.I).2 = -(_ • (fderiv ℝ V z 1).1) - (_ * ⟪_, (V z).2⟫) • _ at h8
    rw [h9, h7, h7] at h8
    refine differentiableAt_of_hasFDerivAt h5 h6 ?_ ?_
    · simp [h7, h8.1, inner_add_left, real_inner_smul_left, he]
      field_simp
      ring
    · simp [h7, h8.2, inner_sub_left, real_inner_smul_left, real_inner_smul_right, he]
      field_simp
      ring
  · simpa [N] using him (by simpa [hD0] using ht ⟨0, hD.2.1 ▸ one_pos⟩)
  · have h1 : IsExpDecaying (-1) fun w => ξ (D.puncture i + Complex.exp w) := hq.2.2.2.1 i
    have h2 := (h1.tendsto.1.comp (tendsto_log_sub (D.puncture i))).norm.eventually_lt_const
      (norm_zero.trans_lt one_pos)
    obtain ⟨r, hr, h3⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h2)
    refine ⟨‖M‖ + (∑ j, |q j|) * (1 + c.length / Real.pi), min r 1, lt_min hr one_pos,
      fun z hz h => ?_⟩
    rw [lt_min_iff] at h
    have h4 := h3 (by rw [dist_eq_norm]; exact h.1) ⟨hz.1, hz.2 i⟩
    rw [Function.comp_apply, Complex.exp_log (sub_ne_zero.2 (hz.2 i)), add_sub_cancel] at h4
    rw [hD0, Complex.ofReal_zero, sub_zero] at h ⊢
    have h5 := norm_pos_iff.2 (hz0 hz)
    refine (mul_le_mul_of_nonneg_right (hN hz) h5.le).trans ?_
    rw [add_mul, mul_assoc, mul_assoc, add_mul, one_mul, inv_mul_cancel_right₀ h5.ne']
    gcongr
    · exact mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀ h4.le h5.le h.2.le)
    · exact h.2.le
  · obtain ⟨a, ha⟩ : ∃ a : ℝ, IsExpDecaying 1 fun w =>
      ξ (Complex.exp w) - a • D.top.radial standard := hq.2.2.2.2
    have h2 := (ha.tendsto.1.comp tendsto_log_infinity).norm.eventually_lt_const
      (norm_zero.trans_lt one_pos)
    obtain ⟨R, -, h3⟩ := (hasBasis_cobounded_norm (E := ℂ)).eventually_iff.1
      (eventually_inf_principal.1 h2)
    refine ⟨‖M‖ * (1 + ‖a • D.top.radial standard‖) + (∑ j, |q j|) * (1 + c.length / Real.pi),
      max R 1, fun z hz h => (hN hz).trans ?_⟩
    rw [max_le_iff] at h
    have h4 := h3 h.1 hz.1
    rw [Function.comp_apply, Complex.exp_log (hz0 hz)] at h4
    have h5 := div_pos c.length_pos Real.pi_pos
    gcongr
    · exact (norm_le_norm_sub_add _ _).trans (add_le_add_left h4.le _)
    · exact mul_le_of_le_one_right h5.le (inv_le_one_of_one_le₀ h.2)
  · have h2 : ⟪(V (t j)).2, e⟫ = 0 := h1 j
    simp [N, him (ht0 j), h2]

omit hp hη in
/-- **The half turns are regular** if the knot is straight at the foot of the point. -/
theorem isRegular_of_halfTurn (hnd : HasMorseLinkChords K p) (hdim : D.dimension = 1) :
    D.IsRegular := by
  have hp := hnd.notMem
  set T := linkTarget K p standard
  set P := T.problem D.puncture D.toFun (D.top.radial standard)
  have h : P.HasIndex (3 : ℕ) := by
    have h := D.hasIndex hnd
    rwa [hdim] at h
  have hr := FramedTarget.cutoffRadius_pos D.puncture_strictMono.injective
  set r := FramedTarget.cutoffRadius D.puncture
  let t (j : Fin (D.arity + 1)) : ℝ := 2 * r + 1 + (j : ℕ)
  have ht (j) : 2 * r < t j := by
    have : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    simp only [t]
    linarith
  have hm (j) : (t j : ℂ) ∈ puncturedHalf D.puncture :=
    ⟨by simp, fun i => by simpa [hD0] using ((mul_pos two_pos hr).trans (ht j)).ne'⟩
  let ℓ (j : Fin (D.arity + 1)) (v : Space) : Vec →L[ℝ] ℝ := (innerSL ℝ v).comp
    ((ContinuousLinearMap.snd ℝ Space Space).comp (complexFrame standard (D.toFun (t j))))
  let f : Fin 3 → ℂ →₀ (Vec →L[ℝ] ℝ) := ![.single (t 0) (ℓ 0 b), .single (t 0) (ℓ 0 c.start.2),
    .single (t 1) (ℓ 1 c.start.2)]
  have hf : ∀ i, ∀ z ∈ (f i).support, z ∈ puncturedHalf P.puncture := by
    intro i z hz
    fin_cases i <;> rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hz)] <;> exact hm _
  have hQ := h.isFramedBy hf fun v hv (q : Fin (D.arity * 2) → ℝ) hvq h0 => by
    have hT : T.IsComplex := isComplex_linkTarget D.cylindrical
    obtain ⟨hS, hS'⟩ := dbarOperator_sum (B := T.potential D.toFun) (s := Finset.univ)
      (fun j => D.isDisc.contDiffOn_endVariation hT j) q
    have hη : T.IsSolution D.puncture D.toFun (D.top.radial standard)
        (v + ∑ j, q j • T.endVariation D.puncture D.toFun j) :=
      ⟨(dbarOperator_add hv.2.1 hS).trans ((congrArg _ hS').trans hvq), q, by
        rwa [add_sub_cancel_right]⟩
    have hfar {z : ℂ} (hz : 2 * r < ‖z‖) :
        (v + ∑ j, q j • T.endVariation D.puncture D.toFun j) z = v z := by
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
      refine add_eq_left.2 (Finset.sum_eq_zero fun j _ => ?_)
      rw [FramedTarget.endVariation_eq_zero D.puncture_strictMono.injective (by
        rw [hD0, Complex.ofReal_zero, sub_zero]
        exact hz.le), smul_zero]
    have ht' (j) : 2 * r < ‖(t j : ℂ)‖ := by
      rw [Complex.norm_real]
      exact (ht j).trans_le (le_abs_self _)
    have hval {z : ℂ} {ℓ : Vec →L[ℝ] ℝ}
        (h : ((Finsupp.single z ℓ).sum fun z ℓ => ℓ (v z)) = 0) : ℓ (v z) = 0 := by
      rwa [Finsupp.sum_single_index rfl] at h
    have h1 : ∀ z ∈ puncturedHalf D.puncture,
        (v + ∑ j, q j • T.endVariation D.puncture D.toFun j) z = 0 := fun z hz =>
      eq_zero_of_isSolution_halfTurn hc hs hs' hb hbc hbK hp hD hD0 hDb hη (t := t)
        (fun i j hij => Fin.ext (by simpa [t] using hij))
        (fun j => ((mul_pos two_pos hr).trans (ht j)).ne') (by
          rw [hfar (ht' 0), real_inner_comm]
          exact hval (h0 0)) (fun j => by
          rw [hfar (ht' j), real_inner_comm]
          have h1 : j = 0 ∨ j = 1 := by
            have h1 := hD.2.1
            have h2 : ((1 : Fin (D.arity + 1)) : ℕ) = 1 := by simp [h1]
            simp only [Fin.ext_iff, h2, Fin.val_zero]
            omega
          rcases h1 with rfl | rfl
          exacts [hval (h0 1), hval (h0 2)]) hz
    have hO : IsOpen {z : ℂ | 2 * r < ‖z‖} := isOpen_lt continuous_const continuous_norm
    refine D.isDisc.eq_zero_of_eqOn (T := T) rfl D.cylindrical hO ⟨t 0, ht' 0, (hm 0).1⟩
      (fun z hz i => ?_) hv hvq fun z hz => ?_
    · rw [hD0, Complex.ofReal_zero, sub_zero]
      exact hz
    · rw [← hfar hz.1]
      refine h1 z ⟨hz.2, fun i => ?_⟩
      rw [hD0, Complex.ofReal_zero]
      exact norm_pos_iff.1 ((mul_pos two_pos hr).trans hz.1)
  intro g hg
  obtain ⟨v, hv, q, hq, -⟩ := ((DiscProblem.isFramedBy_iff_forall h.2.1 hf).1 hQ).1 g hg 0
  exact ⟨v, hv, q, hq⟩

end

end LinkDisc

end KnotContact

end
