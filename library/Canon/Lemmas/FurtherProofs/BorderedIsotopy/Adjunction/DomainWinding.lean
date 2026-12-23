/-
The windings of the tautological map of a twisted curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.DomainWinding
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Adjunction.BoundaryFibres
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Inside.Moving
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Inside.Sheets
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Ramification.Basic

/-!
# The multiplicities of a twisted curve

The multiplicities of the domain of a twisted curve are the windings of its tautological map.  They
are constant on the regions of the diagram.  Off the support of the twist the surface projection is
a curve, so that there the multiplicity is the number of preimages, outside a countable set.

## Main results

* `BorderedFloer.Isotopy.Adjunction.hasWindingAt_domain`: the multiplicities are the windings.
* `BorderedFloer.Isotopy.Adjunction.domain_eq_of_mem`: they are constant on the regions.
* `BorderedFloer.Isotopy.Adjunction.exists_countable_ncard`: they count preimages off the support.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer HeegaardFloer.ModelDisk SymmetricProductSpace FloerAnalysis
  FloerAnalysis.IND BorderedFloer.DomainFiniteness BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Isotopy

open Strips Strips.Adjunction

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {N : Set H.Surface}

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- The moving map takes the same values off the support as the surface projection. -/
theorem moving_eq_iff {q : X} {a : H.Surface} (ha : a ∉ H.twist.support) :
    H.moving Pm Pp u v q = a ↔ u q = a := by
  by_cases hq : q ∈ Pm ∪ Pp
  · rw [TwistedDiagram.moving_of_mem hq]
  rw [TwistedDiagram.moving_of_notMem hq]
  refine ⟨fun h => ?_, fun h => by rw [h, H.twist.toFun_of_notMem _ _ ha]⟩
  have hu : u q ∉ H.twist.support := fun hs => ha (h ▸ H.twist.apply_mem_support _ hs)
  rwa [H.twist.toFun_of_notMem _ _ hu] at h

/-- Off the curves and the support the fibres of the surface projection are finite. -/
theorem IsCurveData.finite_fibre (h : IsCurveData H J x y ρs Pm Pp E u v)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N) {a : H.Surface}
    (ha : a ∉ H.alphaSet ∪ H.betaSet ∪ H.twist.support) : (u ⁻¹' {a}).Finite := by
  have := h.source.1
  have := h.source.2
  refine ((h.isInsideCurve hJ).finite_fibre ha).subset fun q hq => ?_
  exact (moving_eq_iff fun hs => ha (.inr hs)).2 hq

/-- A point with a value off the curves is interior. -/
theorem IsCurveData.notMem_boundary (h : IsCurveData H J x y ρs Pm Pp E u v) {q : X}
    (hq : u q ∉ H.alphaSet ∪ H.betaSet) : q ∉ (𝓡∂ 2).boundary X := fun hb => hq <| by
  by_cases hP : q ∈ Pm ∪ Pp
  · refine .inr ?_
    rcases hP with hP | hP
    · exact (x.2.1 (h.asymptotic.1.2 ▸ mem_image_of_mem u hP)).2
    · exact (y.2.1 (h.asymptotic.2.2 ▸ mem_image_of_mem u hP)).2
  by_cases hE : q ∈ E
  · exact .inl (.inl (.inl ((h.eq_puncture_iff q).2 hE)))
  · exact (h.boundary q ⟨hb, fun h' => h'.elim hP hE⟩).imp And.right And.right

namespace Adjunction

/-- The points of the tautological map inside are the values of the curve over them. -/
theorem mem_points_iff (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hw : IsTautological H.1 Pm Pp u v w) {z : ℂ} (hz : ‖z‖ < 1) (a : H.Surface) :
    a ∈ points (diskExtension w z) ↔ ∃ q, q ∉ Pm ∪ Pp ∧ v q = stripInv z ∧ u q = a := by
  obtain ⟨w', hw', hpts, -⟩ := h.exists_isTautological
  have hp := hpts ((stripInv z).re, (stripInv z).im)
    ⟨(re_stripInv_pos hz).le, (re_stripInv_lt_one hz).le⟩ a
  rw [← hw.unique hw', stripForm] at hp
  simp only [Complex.re_add_im, stripMap_stripInv hz] at hp
  exact hp

/-- Over the circle the tautological map avoids the points off the curves. -/
theorem notMem_points_sphere (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hw : IsTautological H.1 Pm Pp u v w) {a : H.Surface} (ha : a ∉ H.alphaSet ∪ H.betaSet) {z : ℂ}
    (hz : ‖z‖ = 1) : a ∉ points (diskExtension w z) := fun hp => ha <| by
  rcases le_total 0 z.re with hr | hr
  · exact Or.inl ((h.points_mem hw hz).1 hr a hp)
  · exact Or.inr ((h.points_mem hw hz).2 hr a hp)

/-- **The windings are locally constant.** -/
theorem eventually_hasWindingAt (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hw : IsTautological H.1 Pm Pp u v w) {a : H.Surface} (ha : a ∉ H.alphaSet ∪ H.betaSet) {n : ℤ}
    (hn : HasWindingAt a w n) : ∀ᶠ b in 𝓝 a, HasWindingAt b w n := by
  set C := H.alphaSet ∪ H.betaSet
  have hC : IsClosed C := (isClosed_alphaSet H.1).union (isClosed_betaSet H.1)
  set φ₀ := chartAt ℂ a
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (φ₀.open_target.mem_nhds (mem_chart_target ℂ a))
    ((φ₀.continuousAt_symm (mem_chart_target ℂ a)).preimage_mem_nhds
      (hC.isOpen_compl.mem_nhds (by rwa [φ₀.left_inv (mem_chart_source ℂ a)]))))
  filter_upwards [φ₀.open_source.mem_nhds (mem_chart_source ℂ a),
    (φ₀.continuousAt (mem_chart_source ℂ a)).preimage_mem_nhds (ball_mem_nhds _ hε)] with b hb hbb
  set γ : ℝ → ℂ := fun r => (1 - r : ℂ) * φ₀ a + r * φ₀ b
  have hγ : ∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ ball (φ₀ a) ε := fun r hr => by
    rw [mem_ball, dist_eq_norm, show γ r - φ₀ a = (r : ℂ) * (φ₀ b - φ₀ a) by simp [γ]; ring,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans_lt (by
      rw [← dist_eq_norm]
      exact hbb)
  set c : ℝ → H.Surface := fun r => φ₀.symm (γ r)
  have hf : ContinuousOn (diskExtension w) (closedBall 0 1) :=
    MultiplicityUnique.continuousOn_diskExtension w
  set K := closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) 1
  have hc : ContinuousOn (fun p : ℂ × ℝ => mk fun _ : Fin 1 => c p.2) K :=
    mk.continuous.comp_continuousOn (continuousOn_pi.2 fun _ => φ₀.continuousOn_symm.comp
      (by fun_prop : Continuous fun p : ℂ × ℝ => γ p.2).continuousOn
      fun p hp => (hεO (hγ _ hp.2)).1)
  obtain ⟨F, hFc, hF⟩ := exists_isGlued_resultant
    ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc)
    (fun z hz t ht => ((convex_closedBall (0 : ℂ) 1).prod (convex_Icc (0 : ℝ) 1)
      ).smul_mem_of_zero_mem (mk_mem_prod (mem_closedBall_self zero_le_one) (by simp)) hz ht)
    (hf.comp continuous_fst.continuousOn fun p hp => hp.1) hc
  have hat : ∀ r ∈ Icc (0 : ℝ) 1, (HasWindingAt (c r) w n ↔ HasWinding (fun z => F (z, r)) n) :=
    fun r hr => hasWindingAt_iff_of_isGlued (u := w) (w := c r) (F := fun z => F (z, r))
      (hF.comp (h := fun z : ℂ => (z, r)) (continuous_id.prodMk continuous_const).continuousOn
        fun z hz => mk_mem_prod hz hr)
  have hc0 : c 0 = a := by simp [c, γ, φ₀.left_inv (mem_chart_source ℂ a)]
  have hc1 : c 1 = b := by simp [c, γ, φ₀.left_inv hb]
  rw [← hc1]
  refine (hat 1 (right_mem_Icc.2 zero_le_one)).2 (MultiplicityUnique.hasWinding_of_homotopy
    (F := fun r z => F (z, r)) (hFc.comp (continuous_snd.prodMk continuous_fst).continuousOn
      fun p hp => mk_mem_prod (sphere_subset_closedBall hp.2) hp.1) (fun r hr z hz h0 => ?_)
    ((hat 0 (left_mem_Icc.2 zero_le_one)).1 (hc0.symm ▸ hn)))
  obtain ⟨φ, hφ, h₁, h₂⟩ := exists_chart_two (diskExtension w z) (mk fun _ : Fin 1 => c r)
  obtain ⟨p, hp, hp'⟩ := (resultant_eq_zero_iff (φ := φ) h₁ h₂).1 ((hF.eq_zero_iff
    (φ := ⟨φ, hφ⟩) (a := (z, r)) (mk_mem_prod (mem_closedBall_zero_iff.2 hz.le) hr)
      ⟨h₁, h₂⟩).1 h0)
  obtain ⟨i, rfl⟩ := mem_points_mk.1 hp'
  exact notMem_points_sphere h hw (hεO (hγ r hr)).2 hz hp

/-- **At most points off the support the winding counts the preimages.** -/
theorem exists_countable_winding (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hw : IsTautological H.1 Pm Pp u v w)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N) :
    ∃ B : Set H.Surface, B.Countable ∧
      ∀ a ∉ H.alphaSet ∪ H.betaSet ∪ H.twist.support ∪ B,
        HasWindingAt a w ((u ⁻¹' {a}).ncard) := by
  classical
  have := h.source.1
  have := h.source.2
  obtain ⟨Bt, hBt, hBw⟩ := id hw
  obtain ⟨Bs, hBs, hsheet⟩ := h.isStripMap.exists_sheets
  have hPm : Pm.ncard = H.genus := by
    rw [← h.asymptotic.1.1.ncard_image, h.asymptotic.1.2, CurveProjection.ncard_generator]
  rw [hPm] at hsheet
  set S₀ : Set ℂ := {z | z.re ∈ Ioo (0 : ℝ) 1}
  set Bad : Set ℂ := Bs ∪ (fun p : ℝ × ℝ => (p.1 + p.2 * Complex.I : ℂ)) '' Bt
  have hBad : Bad.Finite := hBs.union (hBt.image _)
  set O := S₀ \ Bad
  choose r hr ch φ hsys using fun c : O => hsheet c c.2.1 fun hh => c.2.2 (Or.inl hh)
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun c : O => ball (c : ℂ) (r c)) fun _ => isOpen_ball
  have hcover : ∀ z ∈ O, ∃ c ∈ T, z ∈ ball (c : ℂ) (r c) := fun z hz => by
    have hz' : z ∈ ⋃ c : O, ball (c : ℂ) (r c) := mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (hr _)⟩
    rw [← hT] at hz'
    simpa using hz'
  set σ : ∀ c : O, Fin H.genus → ℂ → X := fun c j z => insideParam (ch c j) (φ c j z)
  have hσP : ∀ (c : O) j, ∀ z ∈ ball (c : ℂ) (r c), σ c j z ∉ Pm ∪ Pp ∪ E := fun c j z hz hh =>
    (𝓡∂ 2).disjoint_interior_boundary.le_bot ⟨insideParam_mem_interior ((hsys c).chart j)
      ((hsys c).mem_insideTarget j z hz), h.punctures.2.1 hh⟩
  have hσ : ∀ (c : O) j, ∀ z ∈ ball (c : ℂ) (r c), σ c j z ∉ Pm ∪ Pp ∧ v (σ c j z) = z :=
    fun c j z hz => ⟨fun hh => hσP c j z hz (Or.inl hh), (hsys c).section_eq j z hz⟩
  have hI := h.isInsideCurve hJ
  set U := H.moving Pm Pp u v
  have hg := fun c j => hI.isSurfaceCurveOn_sheet (hsys c) j
  set crit : O → Fin H.genus → Set ℂ := fun c j => {z | z ∈ ball (c : ℂ) (r c) ∧
    U (σ c j z) ∉ H.alphaSet ∪ H.betaSet ∪ H.twist.support ∧
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => U (σ c j z)) z (1 : ℂ) : ℂ) = 0}
  have hcrit : ∀ c j, (crit c j).Countable := fun c j => by
    refine DomainCount.countable_of_isolated fun z hz => ?_
    refine (DomainCount.eventually_velocity_ne_zero (hg c j) hz.1 fun hcon => ?_).mono
      fun z' hz' hmem => hz' hmem.2.2
    obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.1
      ((eventually_mem_set.2 (isOpen_ball.mem_nhds hz.1)).and hcon)
    refine ((infinite_of_mem_nhds z (ball_mem_nhds z hε)).image (f := σ c j)
      fun z₁ h₁ z₂ h₂ e => ?_) ((hI.finite_fibre hz.2.1).subset ?_)
    · rw [← (hσ c j z₁ (hεS h₁).1).2, ← (hσ c j z₂ (hεS h₂).1).2, e]
    · rintro _ ⟨z', hz', rfl⟩
      exact (hεS hz').2
  set dbl : Set (X × X) := {q : X × X | q.1 ≠ q.2 ∧ q.1 ∉ Pm ∪ Pp ∪ E ∧ q.2 ∉ Pm ∪ Pp ∪ E ∧
    u q.1 = u q.2 ∧ v q.1 = v q.2}
  have hover : {q | q ∉ Pm ∪ Pp ∧ v q ∈ Bad ∩ S₀}.Finite := by
    refine ((hBad.inter_of_left S₀).biUnion fun c hc => (h.fibre_bounds.1 c
      (Ioo_subset_Icc_self hc.2)).1).subset fun q hq => mem_biUnion hq.2 ⟨hq.1, rfl⟩
  refine ⟨u '' {q | q ∉ Pm ∪ Pp ∧ v q ∈ Bad ∩ S₀} ∪ (fun q : X × X => u q.1) '' dbl ∪
      ⋃ c ∈ T, ⋃ j, (fun z => U (σ c j z)) '' crit c j,
    ((hover.image u).countable.union (h.simple.image _).countable).union
      (hTc.biUnion fun c _ => countable_iUnion fun j => (hcrit c j).image _), fun a ha => ?_⟩
  have haS : a ∉ H.alphaSet ∪ H.betaSet ∪ H.twist.support := fun hh => ha (Or.inl hh)
  have haC : a ∉ H.alphaSet ∪ H.betaSet := fun hh => haS (Or.inl hh)
  have hUa : ∀ {q}, U q = a ↔ u q = a := moving_eq_iff fun hh => haS (Or.inr hh)
  have haB : a ∉ u '' {q | q ∉ Pm ∪ Pp ∧ v q ∈ Bad ∩ S₀} :=
    fun hh => ha (Or.inr (Or.inl (Or.inl hh)))
  have had : a ∉ (fun q : X × X => u q.1) '' dbl := fun hh => ha (Or.inr (Or.inl (Or.inr hh)))
  have hac : a ∉ ⋃ c ∈ T, ⋃ j, (fun z => U (σ c j z)) '' crit c j :=
    fun hh => ha (Or.inr (Or.inr hh))
  have hF0 := h.finite_fibre hJ haS
  have hin : ∀ q ∈ hF0.toFinset, q ∉ Pm ∪ Pp ∪ E ∧ v q ∈ O ∧ u q = a := fun q hq => by
    rw [Finite.mem_toFinset, mem_preimage, mem_singleton_iff] at hq
    have hqb := h.notMem_boundary (hq.symm ▸ haC)
    have hqP : q ∉ Pm ∪ Pp ∪ E := fun hh => hqb (h.punctures.2.1 hh)
    refine ⟨hqP, ⟨h.isStripMap.re_mem_Ioo hqb, fun hb => haB ⟨q, ⟨fun hh => hqP (Or.inl hh),
      hb, h.isStripMap.re_mem_Ioo hqb⟩, hq⟩⟩, hq⟩
  have hinj : InjOn (fun q => stripMap (v q)) hF0.toFinset := fun q hq q' hq' e => by
    obtain ⟨hqP, hqO, hqa⟩ := hin q hq
    obtain ⟨hqP', hqO', hqa'⟩ := hin q' hq'
    have e' := congrArg stripInv e
    rw [stripInv_stripMap (Ioo_subset_Icc_self hqO.1),
      stripInv_stripMap (Ioo_subset_Icc_self hqO'.1)] at e'
    by_contra hne
    exact had ⟨(q, q'), ⟨hne, hqP, hqP', hqa.trans hqa'.symm, e'⟩, hqa⟩
  have hf : ContinuousOn (diskExtension w) (closedBall 0 1) :=
    MultiplicityUnique.continuousOn_diskExtension w
  obtain ⟨F, hFc, hF⟩ := exists_isGlued_resultant (isCompact_closedBall (0 : ℂ) 1)
    (fun z hz t ht => (convex_closedBall (0 : ℂ) 1).smul_mem_of_zero_mem
      (mem_closedBall_self zero_le_one) hz ht) hf
    (continuousOn_const (c := mk fun _ : Fin 1 => a))
  have hzero : ∀ z ∈ closedBall (0 : ℂ) 1, F z = 0 ↔ a ∈ points (diskExtension w z) := by
    intro z hz
    obtain ⟨ψ, hψ, h₁, h₂⟩ := exists_chart_two (diskExtension w z) (mk fun _ : Fin 1 => a)
    rw [hF.eq_zero_iff (φ := ⟨ψ, hψ⟩) hz ⟨h₁, h₂⟩, resultant_eq_zero_iff h₁ h₂]
    exact ⟨fun ⟨p, hp, hp'⟩ => by obtain ⟨i, rfl⟩ := mem_points_mk.1 hp'; exact hp,
      fun hp => ⟨a, hp, mem_points_mk.2 ⟨0, rfl⟩⟩⟩
  rw [hasWindingAt_iff_of_isGlued hF]
  have hsum := hasWinding_sum_of_transverse hFc
    (Z := hF0.toFinset.image fun q => stripMap (v q)) (ε := fun _ => 1) (fun z hz => ?_)
    fun z₀ hz₀ => ?_
  · simpa [Finset.card_image_of_injOn hinj, ← ncard_eq_toFinset_card _ hF0] using hsum
  · rw [hzero z hz]
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hlt | heq
    · rw [mem_points_iff h hw hlt, Finset.mem_image]
      exact ⟨fun ⟨q, _, hv, hu⟩ => ⟨q, (Finite.mem_toFinset hF0).2 hu,
          by rw [hv, stripMap_stripInv hlt]⟩,
        fun ⟨q, hq, hv⟩ => ⟨q, fun hh => (hin q hq).1 (Or.inl hh),
          by rw [← hv, stripInv_stripMap (Ioo_subset_Icc_self (hin q hq).2.1.1)], (hin q hq).2.2⟩⟩
    · refine iff_of_false (notMem_points_sphere h hw haC heq) fun hmem => ?_
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hmem
      exact (norm_stripMap_lt (hin q hq).2.1.1.1 (hin q hq).2.1.1.2).ne heq
  · obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.1 hz₀
    obtain ⟨hq₀P, hq₀O, hq₀a⟩ := hin q₀ hq₀
    set z₀ := stripMap (v q₀)
    have hz₀1 : ‖z₀‖ < 1 := norm_stripMap_lt hq₀O.1.1 hq₀O.1.2
    have hinv : stripInv z₀ = v q₀ := stripInv_stripMap (Ioo_subset_Icc_self hq₀O.1)
    obtain ⟨c, hc, hcb⟩ := hcover _ hq₀O
    obtain ⟨j₀, hj₀⟩ := (hsys c).fibre _ hcb q₀ (fun hh => hq₀P (Or.inl hh)) rfl
    replace hj₀ : σ c j₀ (v q₀) = q₀ := hj₀.symm
    obtain ⟨W, -, hWd, hWm⟩ := (hsys c).separated
    have hσinj : ∀ z ∈ ball (c : ℂ) (r c), Function.Injective fun j => σ c j z := fun z hz i j e =>
      by_contra fun hne => disjoint_left.1 (hWd hne) (hWm i z hz)
        ((show insideParam (ch c i) (φ c i z) = insideParam (ch c j) (φ c j z) from e) ▸ hWm j z hz)
    set G : Fin H.genus → ℂ → H.Surface := fun j z => u (σ c j (stripInv z))
    obtain ⟨ψ, hψ, hψs⟩ := IsManifold.exists_mem_maximalAtlas_subset_source (𝕜 := ℂ) (E := ℂ)
      (n := ω) (M := H.Surface) (F := insert a (range fun j => G j z₀))
      ((finite_range _).insert a)
    have hball : closedBall (0 : ℂ) 1 ∈ 𝓝 z₀ := Metric.closedBall_mem_nhds_of_mem
      (mem_ball_zero_iff.2 hz₀1)
    have hsc : ContinuousAt stripInv z₀ :=
      (differentiableOn_stripInv.differentiableAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz₀1))).continuousAt
    have hσc : ∀ j, ContinuousAt (σ c j) (v q₀) := fun j =>
      (continuousAt_insideParam ((hsys c).mem_insideTarget j _ hcb).2).comp
        (((hsys c).differentiableOn j).differentiableAt (isOpen_ball.mem_nhds hcb)).continuousAt
    have hGc : ∀ j, ContinuousAt (G j) z₀ := fun j =>
      h.continuous.1.continuousAt.comp ((hσc j).comp_of_eq hsc hinv)
    have hev : ∀ᶠ z in 𝓝 z₀, ‖z‖ < 1 ∧ stripInv z ∈ ball (c : ℂ) (r c) ∧
        stripInv z ∉ Bad ∧ ∀ j, G j z ∈ ψ.source :=
      ((continuous_norm.continuousAt (x := z₀)).eventually (eventually_lt_nhds hz₀1)).and
        ((hsc.eventually (eventually_mem_set.2 (isOpen_ball.mem_nhds (hinv ▸ hcb)))).and
          ((hsc.eventually (eventually_mem_set.2 (hBad.isClosed.isOpen_compl.mem_nhds
            (hinv ▸ hq₀O.2)))).and (eventually_all.2 fun j => (hGc j).eventually
              (eventually_mem_set.2 (ψ.open_source.mem_nhds (hψs (Or.inr ⟨j, rfl⟩)))))))
    have hmk : ∀ᶠ z in 𝓝 z₀, diskExtension w z = SymmetricProductSpace.mk (G · z) ∧
        z ∈ closedBall (0 : ℂ) 1 ∧
        z ∈ chartDomain (diskExtension w) (fun _ => mk fun _ : Fin 1 => a) ⟨ψ, hψ⟩ := by
      filter_upwards [hev] with z ⟨hz1, hzb, hzB, hzψ⟩
      obtain ⟨s, hs, hsw⟩ := hBw ((stripInv z).re, (stripInv z).im)
        (fun hp => hzB (Or.inr ⟨_, hp, Complex.re_add_im _⟩))
        ((hsys c).ball_subset hzb)
      simp only [Complex.re_add_im] at hs
      simp only [stripForm, Complex.re_add_im, stripMap_stripInv hz1] at hsw
      have hs' : s = Finset.univ.image fun j => σ c j (stripInv z) := Finset.ext fun q => by
        simp only [hs, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ => ((hsys c).fibre _ hzb q h1 h2).imp fun j hj => hj.symm,
          fun ⟨j, hj⟩ => hj ▸ hσ c j _ hzb⟩
      have e : diskExtension w z = SymmetricProductSpace.mk (G · z) := by
        refine SymmetricProductSpace.ext ?_
        rw [hsw, hs', Finset.image_val_of_injOn ((hσinj _ hzb).injOn), Multiset.map_map,
          SymmetricProductSpace.points_mk, ← Fin.univ_val_map]
        rfl
      refine ⟨e, mem_closedBall_zero_iff.2 hz1.le, fun p hp => ?_, fun p hp => ?_⟩
      · rw [e] at hp
        obtain ⟨j, rfl⟩ := mem_points_mk.1 hp
        exact hzψ j
      · obtain ⟨i, rfl⟩ := mem_points_mk.1 hp
        exact hψs (Or.inl rfl)
    obtain ⟨s, hs, -, hFs⟩ := hF
    set Kf : ℂ → ℂ := fun z => s ⟨ψ, hψ⟩ z * ∏ j ∈ Finset.univ.erase j₀, (ψ a - ψ (G j z))
    have hG0 : G j₀ z₀ = a := by simp only [G, hinv, hj₀, hq₀a]
    have heq : F =ᶠ[𝓝 z₀] fun z => Kf z * (ψ a - ψ (G j₀ z)) := by
      filter_upwards [hmk] with z ⟨hzm, hzd, hzc⟩
      rw [hFs _ z hzd hzc]
      simp only
      rw [hzm, resultant, pairProd_mk]
      simp only [Kf, Fin.prod_univ_one, mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ j₀)]
    obtain ⟨-, hz₀d, hz₀c⟩ := hmk.self_of_nhds
    have hKc : ContinuousAt Kf z₀ := ((hs _ z₀ hz₀d hz₀c).1.continuousAt hball).mul
      (tendsto_finsetProd _ fun j _ => tendsto_const_nhds.sub
        ((ψ.continuousAt (hψs (Or.inr ⟨j, rfl⟩))).comp (hGc j)).tendsto)
    have hK0 : Kf z₀ ≠ 0 := mul_ne_zero (hs _ z₀ hz₀d hz₀c).2 (Finset.prod_ne_zero_iff.2
      fun j hj e => (Finset.mem_erase.1 hj).1 (hσinj _ hcb (by
        have h1 := ψ.injOn (hψs (Or.inl rfl)) (hψs (Or.inr ⟨j, rfl⟩)) (sub_eq_zero.1 e)
        simp only [G, hinv] at h1
        show σ c j (v q₀) = σ c j₀ (v q₀)
        rw [hj₀]
        by_contra hne
        exact had ⟨(σ c j (v q₀), q₀), ⟨hne, hσP c j _ hcb, hq₀P, h1.symm.trans hq₀a.symm,
          (hσ c j _ hcb).2⟩, h1.symm⟩)))
    have hUq : U (σ c j₀ (v q₀)) = a := by rw [hj₀, hUa, hq₀a]
    have hvel : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => U (σ c j₀ z)) (v q₀) (1 : ℂ) : ℂ) ≠ 0 :=
      fun e => hac (mem_biUnion hc (mem_iUnion.2 ⟨j₀, v q₀, ⟨hcb, by rwa [hUq], e⟩, hUq⟩))
    obtain ⟨L, hL, hpos⟩ := DomainCount.orientation_pos (hg c j₀) hcb hvel (p := a)
      (by show U (σ c j₀ (v q₀)) ∈ _; rw [hUq]; exact mem_chart_source ℂ a)
    replace hL : HasFDerivAt (chartAt ℂ a ∘ fun z => u (σ c j₀ z)) L (v q₀) := by
      refine hL.congr_of_eventuallyEq ?_
      filter_upwards [(h.continuous.1.continuousAt.comp (hσc j₀)).eventually_mem
        (H.twist.isClosed_support.isOpen_compl.mem_nhds (by
          rw [Function.comp_apply, hj₀, hq₀a]; exact fun hh => haS (Or.inr hh)))] with z hz
      exact congrArg (chartAt ℂ a) ((moving_eq_iff (Pm := Pm) (Pp := Pp) (v := v)
        (q := σ c j₀ z) hz).2 rfl).symm
    rw [← DomainCount.det_eq_im] at hpos
    obtain ⟨hd1, hc1⟩ := differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas a) hψ (mem_chart_source ℂ a) (hψs (Or.inl rfl))
    have hd2 := differentiableOn_stripInv.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz₀1))
    have hE := exp_pi_I_mul_add_I_ne_zero (w := v q₀) hq₀O.1.1.le hq₀O.1.2.le
    have hc2 : deriv stripInv z₀ ≠ 0 := fun e => by
      have hcomp := ((hasDerivAt_stripMap hE).comp_of_eq z₀ hd2.hasDerivAt hinv.symm)
      have hid : HasDerivAt (fun z => stripMap (stripInv z)) 1 z₀ :=
        (hasDerivAt_id z₀).congr_of_eventuallyEq (by
          filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz₀1)] with z hz
          exact stripMap_stripInv (mem_ball_zero_iff.1 hz))
      have h1 := hcomp.unique hid
      rw [e, mul_zero] at h1
      exact zero_ne_one h1
    set c₁ := deriv (ψ ∘ (chartAt ℂ a).symm) (chartAt ℂ a a)
    set c₂ := deriv stripInv z₀
    have hh : HasFDerivAt (fun z => ψ a - ψ (G j₀ z))
        ((-c₁) • L.comp (c₂ • (1 : ℂ →L[ℝ] ℂ))) z₀ := by
      have e2 : HasFDerivAt (fun z => chartAt ℂ a (G j₀ z)) (L.comp (c₂ • (1 : ℂ →L[ℝ] ℂ))) z₀ :=
        (hinv ▸ hL).comp z₀ hd2.hasDerivAt.complexToReal_fderiv
      have e1 := hd1.hasDerivAt.complexToReal_fderiv
      rw [show chartAt ℂ a a = chartAt ℂ a (G j₀ z₀) by rw [hG0]] at e1
      have e3 := (e1.comp z₀ e2).const_sub (ψ a)
      have e4 := e3.congr_of_eventuallyEq (f₁ := fun z => ψ a - ψ (G j₀ z)) (by
        filter_upwards [(hGc j₀).eventually (eventually_mem_set.2
          ((chartAt ℂ a).open_source.mem_nhds (hG0.symm ▸ mem_chart_source ℂ a)))] with z hz
        simp only [Function.comp_apply, (chartAt ℂ a).left_inv hz])
      refine e4.congr_fderiv (ContinuousLinearMap.ext fun t => ?_)
      simp [c₁, hG0]
    refine ⟨hz₀1, _, ((hasFDerivAt_mul_of_zero hKc hh (by rw [hG0, sub_self])
      ).congr_of_eventuallyEq heq), Or.inl rfl, ?_⟩
    rw [Int.cast_one, one_mul, HeegaardFloer.ModelDisk.clm_det_smul,
      HeegaardFloer.ModelDisk.clm_det_smul]
    refine mul_pos (Complex.normSq_pos.2 hK0)
      (mul_pos (Complex.normSq_pos.2 (neg_ne_zero.2 hc1)) ?_)
    show 0 < LinearMap.det ((L : ℂ →ₗ[ℝ] ℂ).comp ((c₂ • (1 : ℂ →L[ℝ] ℂ)) : ℂ →ₗ[ℝ] ℂ))
    rw [LinearMap.det_comp]
    refine mul_pos hpos ?_
    show 0 < (c₂ • (1 : ℂ →L[ℝ] ℂ)).det
    rw [HeegaardFloer.ModelDisk.clm_det_smul]
    exact mul_pos (Complex.normSq_pos.2 hc2) (by simp [ContinuousLinearMap.det])

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] in
/-- **The multiplicities are the windings.** -/
theorem hasWindingAt_domain (hw : IsTautological H.1 Pm Pp u v w) {n : H.Surface → ℤ}
    (hn : H.IsDomain Pm Pp u v n) {a : H.Surface} (ha : a ∉ H.alphaSet ∪ H.betaSet) :
    HasWindingAt a w (n a) := by
  obtain ⟨w', hw', hn'⟩ := hn
  rw [hw.unique hw']
  exact hn' a ha

/-- **The multiplicities are constant on the regions.** -/
theorem domain_eq_of_mem (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {n : H.Surface → ℤ}
    (hn : H.IsDomain Pm Pp u v n) {a : H.Surface} (ha : a ∉ H.alphaSet ∪ H.betaSet) {b : H.Surface}
    (hb : b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a) : n b = n a := by
  obtain ⟨w, hw, hn'⟩ := id hn
  refine isPreconnected_connectedComponentIn.constant (f := n) (fun c hc => ?_) hb
    (mem_connectedComponentIn ha)
  have hcC := connectedComponentIn_subset _ _ hc
  refine (continuousWithinAt_const (b := n c)).congr_of_eventuallyEq ?_ rfl
  filter_upwards [nhdsWithin_le_nhds (eventually_hasWindingAt h hw hcC (hn' c hcC)),
    eventually_mem_nhdsWithin] with d hd hdR
  exact (hn' d (connectedComponentIn_subset _ _ hdR)).unique hd

/-- **Off the support the multiplicities count preimages**, outside a countable set. -/
theorem exists_countable_ncard (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    {n : H.Surface → ℤ} (hn : H.IsDomain Pm Pp u v n) :
    ∃ B : Set H.Surface, B.Countable ∧
      ∀ a ∉ H.alphaSet ∪ H.betaSet ∪ H.twist.support ∪ B, n a = (u ⁻¹' {a}).ncard := by
  obtain ⟨w, hw, hn'⟩ := id hn
  obtain ⟨B, hB, hBw⟩ := exists_countable_winding h hw hJ
  exact ⟨B, hB, fun a ha => (hn' a fun hh => ha (Or.inl (Or.inl hh))).unique (hBw a ha)⟩

end Adjunction

end BorderedFloer.Isotopy
