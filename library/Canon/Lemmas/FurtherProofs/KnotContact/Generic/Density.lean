/-
Regular structures are dense.
-/
import Canon.KnotContact.Enhanced
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.TorusDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.ConvergentStructures
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Lines
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.VariationFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.GenericStructures

/-!
# Regular structures are dense

Near every admissible structure there are structures that are regular for finitely many given links,
and they agree with the given one to first order along the cylinders over the chords.

## Main results

* `KnotContact.IsRegularLinkStructure.isRegularStructure`: a structure that is regular for a link is
  regular for the conormal torus.
* `KnotContact.IsAdmissible.exists_isRegularStructure`: regular structures are dense.
-/

open Set Topology Filter

noncomputable section

namespace KnotContact

/-- A structure that is regular for a link is regular for the conormal torus: the discs of the torus
are discs of the link. -/
theorem IsRegularLinkStructure.isRegularStructure {K : SpaceKnot} {p : Space}
    {J : Phase → Phase →L[ℝ] Phase} (h : IsRegularLinkStructure K p J) :
    IsStandardRegular K J where
  transverse := ⟨h.nondegenerate.hasNondegenerateChords, fun D =>
    (isRegular_torusDisc (W := fun _ _ _ => True) (cap := fun _ => (0, 0, ⟨0, fun _ _ => 0⟩))
      h.notMem (linkDisc D)).2 (h.regular _ (.inl fun _ => rfl))⟩
  admissible := ⟨h.cylindrical, h.standard_at_infinity⟩

/-- Finite parts of a family of coefficients converge to it. -/
theorem exists_tendsto_truncated (t : Parameters) : ∃ s : ℕ → Parameters,
    Tendsto s atTop (𝓝 t) ∧ ∀ n, ‖s n‖ ≤ ‖t‖ ∧ ∀ i, n ≤ i → s n i = 0 := by
  refine ⟨fun n => ∑ i ∈ Finset.range n, lp.single (E := fun _ : ℕ => ℝ) 1 i (t i),
    (lp.hasSum_single ENNReal.one_ne_top t).tendsto_sum_nat, fun n => ⟨?_, fun i hi => ?_⟩⟩
  · have h1 (i : ℕ) : ‖lp.single (E := fun _ : ℕ => ℝ) 1 i (t i)‖ = ‖t i‖ :=
      lp.norm_single one_pos i _
    refine (norm_sum_le _ _).trans ?_
    simp only [h1]
    rw [← tsum_norm_lp]
    exact (summable_norm_lp t).sum_le_tsum _ fun i _ => norm_nonneg _
  · rw [lp.coeFn_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [lp.single_apply]
    exact Pi.single_eq_of_ne (by have := Finset.mem_range.1 hj; omega) _

/-- Varied structures agree with the given one to all orders off the cone of the variations. -/
theorem IsVariationFamily.iteratedFDerivWithin_vary {J : Phase → Phase →L[ℝ] Phase}
    (hJ : IsCylindrical J) {O : Set Phase} {μ : ℕ → Phase → Phase →L[ℝ] Phase}
    (hμ : IsVariationFamily J O μ) {R : ℝ} (hO : ∀ x ∈ O, ‖x.1‖ < R) {t : Parameters}
    (ht : ‖t‖ ≤ 1) {x : Phase} (hx : x.2 ≠ 0) (hxO : x ∉ O) (m : ℕ) :
    iteratedFDerivWithin ℝ m (vary J (combine μ t)) {x | x.2 ≠ 0} x =
      iteratedFDerivWithin ℝ m J {x | x.2 ≠ 0} x := by
  obtain ⟨s, hs, hsn⟩ := exists_tendsto_truncated t
  -- finite sums are zero near the point
  have h1 (n : ℕ) : vary J (combine μ (s n)) =ᶠ[𝓝 x] J := by
    filter_upwards [(Finset.range n).eventually_all.2 fun i _ => hμ.eventually_eq_zero i x hxO hx]
      with y hy
    refine vary_eq ((tsum_congr fun i => ?_).trans tsum_zero)
    rcases lt_or_ge i n with hi | hi
    · rw [hy i (Finset.mem_range.2 hi)]
      exact smul_zero (A := Phase →L[ℝ] Phase) (s n i : ℝ)
    · rw [(hsn n).2 i hi]
      exact zero_smul ℝ (μ i y)
  have h2 := ((hμ.structureTendsto hJ hO (fun n => (hsn n).1.trans ht) hs).tendsto m {x}
    isCompact_singleton (singleton_subset_iff.2 hx)).tendsto_at (mem_singleton x)
  exact tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun n =>
    (((h1 n).filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq (h1 n).self_of_nhds m).symm)

/-- **Regular structures are dense**, for finitely many links at once.  They agree with the given
structure to first order along the cylinders over the chords. -/
theorem IsAdmissible.exists_isRegularStructure {ι : Type*} [Finite ι] {K : ι → SpaceKnot}
    {p : ι → Space} {J : Phase → Phase →L[ℝ] Phase} (hJ : IsAdmissible J)
    (h : ∀ i, HasMorseLinkChords (K i) (p i))
    (hl : ∀ i, HasSimpleLines (unitConormal (K i) ∪ unitFibre (p i))) {R : ℝ}
    (hR : ∀ i, (∀ s, ‖K i 0 s‖ < R) ∧ ‖p i‖ < R) :
    ∃ J' : ℕ → Phase → Phase →L[ℝ] Phase, StructureTendsto R J' J ∧
      ∀ n i, IsStandardRegular (K i) (J' n) ∧ IsRegularLinkStructure (K i) (p i) (J' n) ∧
        ∀ (c : LinkChord (K i) (p i)), ∀ w ∈ endStrip, let x := c.cylinder false w
          J' n x = J x ∧ fderiv ℝ (J' n) x = fderiv ℝ J x := by
  have hfin (i : ι) : Finite (LinkChord (K i) (p i)) := (h i).finite_linkChord
  -- the points of the chords
  set A : Set Phase := ⋃ i, ⋃ c : LinkChord (K i) (p i), c.segment with hAdef
  have hA : IsClosed A := isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun c =>
    c.isCompact_segment.isClosed
  set Y : Set Phase := ⋃ i, range fun c : LinkChord (K i) (p i) => c.start with hYdef
  have hY : Y.Finite := finite_iUnion fun i => finite_range _
  have hAY : ∀ x ∈ A, ∃ y ∈ Y, ‖y.2‖ = 1 ∧ ∃ t, x = reebFlow t y := fun x hx => by
    obtain ⟨i, c, t, -, rfl⟩ := by simpa only [hAdef, mem_iUnion] using hx
    exact ⟨c.start, mem_iUnion.2 ⟨i, c, rfl⟩, c.norm_start, t, rfl⟩
  have hc (i : ι) (c : LinkChord (K i) (p i)) : c.segment ⊆ A := fun x hx =>
    mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨c, hx⟩⟩
  -- variations off the chords
  set O : Set Phase := {x | x.2 ≠ 0 ∧ ‖x.1‖ < R ∧ unitCovector x ∉ A} with hOdef
  have hU : IsOpen {x : Phase | x.2 ≠ 0} := isOpen_ne.preimage continuous_snd
  have hO : IsOpen O := by
    have h1 : ContinuousOn unitCovector {x : Phase | x.2 ≠ 0} := fun x hx =>
      (continuousAt_unitCovector hx).continuousWithinAt
    convert (isOpen_lt continuous_fst.norm continuous_const).inter
      (h1.isOpen_inter_preimage hU hA.isOpen_compl) using 1
    exact Set.ext fun x => and_left_comm
  obtain ⟨μ, hμ⟩ := exists_isVariationFamily hJ.1 hO (fun x hx => hx.1) (fun x hx c hc =>
    ⟨smul_ne_zero hc.ne' hx.1, hx.2.1, by rw [unitCovector_scaleFibre hc]; exact hx.2.2⟩)
    ⟨R, fun x hx => hx.2.1.le⟩
  choose G hG hGd hGr using fun i => IsVariationFamily.exists_isGδ_isRegular hJ (h i) (hl i)
    (hR i).1 (hR i).2 hY hAY hμ
  have hD : Dense (⋂ i, G i) := by
    have := Finite.to_countable (α := ι)
    exact dense_iInter_of_Gδ hG hGd
  obtain ⟨t, ht, ht0⟩ := mem_closure_iff_seq_limit.1
    (hD.open_subset_closure_inter Metric.isOpen_ball (Metric.mem_ball_self one_pos) :
      (0 : Parameters) ∈ closure (Metric.ball 0 1 ∩ ⋂ i, G i))
  have ht1 (n : ℕ) : ‖t n‖ < 1 := mem_ball_zero_iff.1 (ht n).1
  have hOR : ∀ x ∈ O, ‖x.1‖ < R := fun x hx => hx.2.1
  have hlim := hμ.structureTendsto hJ.1 hOR (fun n => (ht1 n).le) ht0
  have h0 : vary J (combine μ 0) = J := funext fun x =>
    vary_eq ((tsum_congr fun i => zero_smul ℝ (μ i x)).trans tsum_zero)
  rw [h0] at hlim
  refine ⟨_, hlim, fun n i => ?_⟩
  have hreg : IsRegularLinkStructure (K i) (p i) (vary J (combine μ (t n))) := by
    refine ⟨(h i).notMem, (h i).nondegenerate (hl i).encard_le_two,
      (hμ.isContactVariation_combine hJ.1 (ht1 n).le).isCylindrical_vary hJ.1, ?_,
      hGr i (t n) (mem_iInter.1 (ht n).2 i) (ht1 n)⟩
    obtain ⟨R', hR'⟩ := hJ.2
    exact ⟨max R R', fun x hx hxR v => by
      rw [hlim.far n x hx ((le_max_left _ _).trans hxR)]
      exact hR' x hx ((le_max_right _ _).trans hxR) v⟩
  refine ⟨hreg.isRegularStructure, hreg, fun c w hw => ?_⟩
  have h1 : c.cylinder false w = scaleFibre (Real.exp (c.length / Real.pi * w.re))
      (reebFlow (w.im / Real.pi * c.length) c.start) := rfl
  have h2 : ‖(reebFlow (w.im / Real.pi * c.length) c.start).2‖ = 1 := c.norm_start
  have hx : (c.cylinder false w).2 ≠ 0 :=
    smul_ne_zero (Real.exp_pos _).ne' (norm_ne_zero_iff.1 (h2.trans_ne one_ne_zero))
  have hxO : c.cylinder false w ∉ O := fun hx => hx.2.2 (hc i c (by
    rw [h1, unitCovector_scaleFibre (Real.exp_pos _), unitCovector, h2, inv_one, one_smul]
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · exact mul_nonneg (div_nonneg hw.1 Real.pi_pos.le) c.length_pos.le
    · exact mul_le_of_le_one_left c.length_pos.le ((div_le_one Real.pi_pos).2 hw.2)))
  refine ⟨vary_eq (hμ.combine_eq_zero _ hx hxO), ContinuousLinearMap.ext fun v => ?_⟩
  have h3 := congrArg (fun L => L fun _ => v)
    (hμ.iteratedFDerivWithin_vary hJ.1 hOR (ht1 n).le hx hxO 1)
  rwa [iteratedFDerivWithin_of_isOpen 1 hU hx, iteratedFDerivWithin_of_isOpen 1 hU hx,
    iteratedFDeriv_one_apply, iteratedFDeriv_one_apply] at h3

end KnotContact

end
