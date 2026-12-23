/-
The Kontsevich integral of some of the strands of a string link.
-/
import Canon.Lemmas.FurtherTheory.HumpCorrection
import Canon.Lemmas.FurtherTheory.StringLinkIntegral.KeepSites
import Canon.Lemmas.FurtherTheory.StringLinkIntegral.ProductTerm
import Canon.Lemmas.Kontsevich.Milnor.SelfChords
import Canon.Lemmas.Tangle.Morse

/-!
# The integral of some of the strands

Let some of the strands of a string link in Morse position be deleted. A horizontal chord of the
tangle that is left is a horizontal chord of the tangle whose feet are not on the deleted strands,
and almost every level is regular for both tangles. So the Kontsevich integral of the tangle that is
left is what the deletion of the strands makes of the integral.

## Main definitions and results

* `FurtherTheory.StringLinkIntegral.keepStrands`: the tangle of some of the strands.
* `FurtherTheory.StringLinkIntegral.stringLinkIntegral_keepStrands`: its Kontsevich integral.
-/

noncomputable section

namespace FurtherTheory.StringLinkIntegral

open Jacobi Kontsevich Kontsevich.stringLinkIntegral MeasureTheory Set

variable {m n d : ℕ}

/-- The tangle made of the strands `e i` of a tangle without closed components, in the same box. -/
def keepStrands (e : Fin n ↪o Fin m) (T : TangleB m 0) : TangleB n 0 where
  width := T.width
  height := T.height
  width_pos := T.width_pos
  height_pos := T.height_pos
  arc i := T.arc (e i)
  circle := T.circle
  arc_contDiff i := T.arc_contDiff (e i)
  circle_contDiff := T.circle_contDiff
  circle_periodic := T.circle_periodic
  arc_deriv_ne_zero i := T.arc_deriv_ne_zero (e i)
  circle_deriv_ne_zero := T.circle_deriv_ne_zero
  arc_injective i i' t ht t' ht' h :=
    (T.arc_injective (e i) (e i') t ht t' ht' h).imp_left fun h => e.injective h
  circle_injective := T.circle_injective
  arc_ne_circle i := T.arc_ne_circle (e i)
  arc_mem_openBox i := T.arc_mem_openBox (e i)
  circle_mem_openBox := T.circle_mem_openBox
  arc_zero_mem i := T.arc_zero_mem (e i)
  arc_one_mem i := T.arc_one_mem (e i)

variable {e : Fin n ↪o Fin m} {T : TangleB m 0}

theorem isMorse_keepStrands (hM : T.IsMorse) : (keepStrands e T).IsMorse :=
  ⟨fun i => hM.1 (e i), hM.2⟩

theorem isStringLink_keepStrands {p : Fin m → ℝ} (hT : T.IsStringLink p) :
    (keepStrands e T).IsStringLink fun i => p (e i) :=
  ⟨hT.1, fun i => hT.2 (e i)⟩

/-- A chord of the strands that are kept, as a chord of all strands. -/
def strandChord (e : Fin n ↪o Fin m) (q : (Fin n × ℝ) × (Fin n × ℝ)) :
    (Fin m × ℝ) × (Fin m × ℝ) :=
  ((e q.1.1, q.1.2), (e q.2.1, q.2.2))

/-- The chords of the strands that are kept are the chords with both feet on these strands. -/
theorem isChord_keepStrands_iff {t : ℝ} {q : (Fin n × ℝ) × (Fin n × ℝ)} :
    IsChord (keepStrands e T) t q ↔ IsChord T t (strandChord e q) := by
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
  rw [Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]
  simp [strandChord]

theorem strandChord_injective : Function.Injective (strandChord e) := by
  rintro ⟨⟨i, s⟩, i', s'⟩ ⟨⟨j, t⟩, j', t'⟩ h
  simpa [strandChord] using h

theorem foot_strandChord (P : Fin d → (Fin n × ℝ) × (Fin n × ℝ)) (f : Fin d × Bool) :
    foot (fun j => strandChord e (P j)) f = (e (foot P f).1, (foot P f).2) := by
  obtain ⟨j, b⟩ := f
  cases b <;> rfl

/-- The chord diagram of a pairing of the strands that are kept. -/
theorem isFeetOf_strandChord_iff {W : Fin m → List (Fin d × Bool)} (hW : ∀ i ∉ range e, W i = [])
    {P : Fin d → (Fin n × ℝ) × (Fin n × ℝ)} :
    IsFeetOf (fun j => strandChord e (P j)) W ↔ IsFeetOf P fun i => W (e i) := by
  constructor
  · intro h i
    obtain ⟨h1, h2⟩ := h (e i)
    simp only [foot_strandChord, e.injective.eq_iff] at h1 h2
    exact ⟨h1, h2⟩
  · intro h i
    by_cases hi : i ∈ range e
    · obtain ⟨i, rfl⟩ := hi
      simp only [foot_strandChord, e.injective.eq_iff]
      exact h i
    · rw [hW i hi]
      refine ⟨List.Pairwise.nil, fun f => iff_of_false List.not_mem_nil fun hf => hi ?_⟩
      rw [foot_strandChord] at hf
      exact ⟨_, hf⟩

/-- The pairings whose chord diagram has no foot on the deleted strands are the pairings of the
strands that are kept, and have the same sum. -/
theorem pairingSum_keepStrands {W : Fin m → List (Fin d × Bool)} (hW : ∀ i ∉ range e, W i = [])
    (τ : Fin d → ℝ) :
    pairingSum (keepStrands e T) (fun i => W (e i)) τ = pairingSum T W τ := by
  refine finsum_mem_eq_of_bijOn (fun P j => strandChord e (P j)) ⟨?_, ?_, ?_⟩ fun P _ => rfl
  · exact fun P hP => ⟨fun j => isChord_keepStrands_iff.mp (hP.1 j),
      (isFeetOf_strandChord_iff hW).mpr hP.2⟩
  · exact fun P _ Q _ h => funext fun j => strandChord_injective (congrFun h j)
  · rintro P ⟨hP, hPW⟩
    have hr : ∀ f, (foot P f).1 ∈ range e := fun f => by
      by_contra h
      have h1 := ((hPW _).2 f).mpr rfl
      rw [hW _ h] at h1
      exact List.not_mem_nil h1
    choose i hi using hr
    have hPe : (fun j => strandChord e ((i (j, false), (P j).1.2), (i (j, true), (P j).2.2))) =
        P := funext fun j =>
      Prod.ext (Prod.ext (hi (j, false)) rfl) (Prod.ext (hi (j, true)) rfl)
    refine ⟨fun j => ((i (j, false), (P j).1.2), (i (j, true), (P j).2.2)), ⟨fun j => ?_, ?_⟩, hPe⟩
    · exact isChord_keepStrands_iff.mpr ((congrFun hPe j).symm ▸ hP j)
    · exact (isFeetOf_strandChord_iff hW).mp (hPe.symm ▸ hPW)

/-- Almost every sequence of levels is regular for a tangle in Morse position exactly if it is for
the strands that are kept. -/
theorem levels_keepStrands_ae_eq (hM : T.IsMorse) (d : ℕ) :
    levels (keepStrands e T) d =ᵐ[volume] levels T d := by
  let S : Set ℝ := ⋃ i, T.arcHeight i '' {s | s ∈ Icc (0 : ℝ) 1 ∧ deriv (T.arcHeight i) s = 0}
  have hS : S.Finite := finite_iUnion fun i => (hM.finite_critical_arc i).image _
  have h1 : ∀ᵐ t : ℝ, t ∉ S := measure_eq_zero_iff_ae_notMem.mp (hS.measure_zero volume)
  have h2 : ∀ᵐ τ : Fin d → ℝ, ∀ j, τ j ∉ S :=
    ae_all_iff.mpr fun j => (Measure.tendsto_eval_ae_ae
      (μ := fun _ : Fin d => (volume : Measure ℝ)) (i := j)).eventually h1
  filter_upwards [h2] with τ hτ
  refine propext (and_congr_right fun _ => forall_congr' fun j => ?_)
  refine ⟨fun h => ⟨h.1, h.2.1, fun i s hs hh h0 => hτ j (mem_iUnion.mpr ⟨i, s, ⟨hs, h0⟩, hh⟩)⟩,
    fun h => ⟨h.1, h.2.1, fun i => h.2.2 (e i)⟩⟩

/-- The coefficient of a chord diagram without feet on the deleted strands. -/
theorem coefficient_keepStrands (hM : T.IsMorse) {W : Fin m → List (Fin d × Bool)}
    (hW : ∀ i ∉ range e, W i = []) :
    coefficient (keepStrands e T) d (fun i => W (e i)) = coefficient T d W := by
  refine congrArg (_ * ·) ?_
  change ∫ τ in levels (keepStrands e T) d, pairingSum (keepStrands e T) (fun i => W (e i)) τ =
    ∫ τ in levels T d, pairingSum T W τ
  rw [setIntegral_congr_set (levels_keepStrands_ae_eq hM d)]
  simp only [pairingSum_keepStrands hW]

/-- The lists of the feet of a chord diagram without feet on the deleted strands. -/
theorem isFeetCode_comp_iff {W : Fin m → List (Fin d × Bool)} (h : ∀ i ∉ range e, W i = []) :
    IsFeetCode (fun i => W (e i)) ↔ IsFeetCode W := by
  have hmem : ∀ {i f}, f ∈ W i → i ∈ range e := fun {i f} hf => by
    by_contra hi
    rw [h i hi] at hf
    exact List.not_mem_nil hf
  refine ⟨fun hW => ⟨fun i => ?_, fun i i' hii' f hf hf' => ?_, fun f => ?_⟩, fun hW =>
    ⟨fun i => hW.1 (e i), fun i i' hii' => hW.2.1 (e i) (e i') fun he => hii' (e.injective he),
      fun f => ?_⟩⟩
  · by_cases hi : i ∈ range e
    · obtain ⟨i, rfl⟩ := hi
      exact hW.1 i
    · rw [h i hi]
      exact List.nodup_nil
  · obtain ⟨i, rfl⟩ := hmem hf
    obtain ⟨i', rfl⟩ := hmem hf'
    exact hW.2.1 i i' (fun he => hii' (congrArg e he)) hf hf'
  · obtain ⟨i, hi⟩ := hW.2.2 f
    exact ⟨e i, hi⟩
  · obtain ⟨i, hi⟩ := hW.2.2 f
    obtain ⟨i, rfl⟩ := hmem hi
    exact ⟨i, hi⟩

/-- The deletion of strands keeps a chord diagram without feet on them. -/
theorem keepSites_ofFeet {W : Fin m → List (Fin d × Bool)} (hW : IsFeetCode W)
    (h : ∀ i ∉ range e, W i = []) :
    keepSites SiteKind.interval e (ofFeet W) = ofFeet fun i => W (e i) := by
  have hW' := (isFeetCode_comp_iff h).mpr hW
  rw [ofFeet, ofFeet, dif_pos hW, dif_pos hW',
    keepSites_of (D := feetDiagram W hW) fun l => hW'.2.2 l]
  rfl

/-- The deletion of strands sends a chord diagram with a foot on them to zero. -/
theorem keepSites_ofFeet_eq_zero {W : Fin m → List (Fin d × Bool)}
    (h : ¬ ∀ i ∉ range e, W i = []) : keepSites SiteKind.interval e (ofFeet W) = 0 := by
  unfold ofFeet
  split_ifs with hW
  · refine keepSites_of_eq_zero fun h' => h fun i hi => ?_
    exact List.length_eq_zero_iff.mp (forall_exists_mem_legs_iff.mp h' i hi)
  · exact map_zero _

/-- The deletion of strands keeps the deframing of a chord diagram without feet on them. -/
theorem keepSites_deframed {W : Fin m → List (Fin d × Bool)} (hW : IsFeetCode W)
    (h : ∀ i ∉ range e, W i = []) :
    keepSites SiteKind.interval e (deframed W) = deframed fun i => W (e i) := by
  have hs : selfChords (fun i => W (e i)) = selfChords W := by
    ext j
    simp only [selfChords, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi⟩ => ⟨e i, hi⟩, fun ⟨i, hi⟩ => ?_⟩
    by_cases hr : i ∈ range e
    · obtain ⟨i, rfl⟩ := hr
      exact ⟨i, hi⟩
    · rw [h i hr] at hi
      exact absurd hi.1 List.not_mem_nil
  unfold deframed
  rw [hs, map_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hS' := Finset.mem_powerset.mp hS
  rw [map_smul, keepSites_ofFeet (isFeetCode_isolated hW hS') fun i hi =>
    List.eq_nil_iff_forall_not_mem.mpr fun f hf => ?_]
  · rfl
  · rw [mem_isolated_iff hW hS', h i hi] at hf
    exact List.not_mem_nil hf

/-- The deletion of strands sends the deframing of a chord diagram with a foot on them to zero. -/
theorem keepSites_deframed_eq_zero {W : Fin m → List (Fin d × Bool)} (hW : IsFeetCode W)
    (h : ¬ ∀ i ∉ range e, W i = []) : keepSites SiteKind.interval e (deframed W) = 0 := by
  unfold deframed
  rw [map_sum]
  refine Finset.sum_eq_zero fun S hS => ?_
  rw [map_smul, keepSites_ofFeet_eq_zero fun h' => h fun i hi => ?_, smul_zero]
  refine List.eq_nil_iff_forall_not_mem.mpr fun f hf => ?_
  rw [← mem_isolated_iff hW (Finset.mem_powerset.mp hS), h' i hi] at hf
  exact List.not_mem_nil hf

/-- **The preliminary integral of some of the strands.** -/
theorem unframedTerm_keepStrands (hM : T.IsMorse) (d : ℕ) :
    unframedTerm (keepStrands e T) d = keepSites SiteKind.interval e (unframedTerm T d) := by
  classical
  rw [unframedTerm_eq_sum, unframedTerm_eq_sum, map_sum]
  let E : (Fin n → List (Fin d × Bool)) → Fin m → List (Fin d × Bool) := fun W i =>
    (Function.partialInv e i).elim [] W
  have hinv := e.injective.isPartialInv
  have hE : ∀ W, (fun i => E W (e i)) = W := fun W => funext fun i => by
    simp only [E, (hinv i (e i)).mpr rfl, Option.elim_some]
  have hE' : ∀ W, ∀ i ∉ range e, E W i = [] := fun W i hi => by
    have h0 : Function.partialInv e i = none := by
      rw [Option.eq_none_iff_forall_ne_some]
      exact fun t ht => hi ⟨t, (hinv t i).mp ht⟩
    simp only [E, h0, Option.elim_none]
  refine Finset.sum_of_injOn E (fun W _ W' _ h => ?_) (fun W hW => ?_) (fun W hW hne => ?_)
    fun W hW => ?_
  · rw [← hE W, ← hE W', h]
  · rw [Set.Finite.coe_toFinset] at hW ⊢
    exact (isFeetCode_comp_iff (hE' W)).mp ((hE W).symm ▸ hW)
  · rw [Set.Finite.mem_toFinset] at hW
    rw [map_smul, keepSites_deframed_eq_zero hW fun h => hne ⟨fun i => W (e i), ?_, ?_⟩, smul_zero]
    · rw [Set.Finite.coe_toFinset]
      exact (isFeetCode_comp_iff h).mpr hW
    · funext i
      by_cases hi : i ∈ range e
      · obtain ⟨i, rfl⟩ := hi
        exact congrFun (hE fun i => W (e i)) i
      · rw [hE' _ i hi, h i hi]
  · rw [Set.Finite.mem_toFinset] at hW
    have hW' : IsFeetCode (E W) := (isFeetCode_comp_iff (hE' W)).mp ((hE W).symm ▸ hW)
    rw [map_smul, keepSites_deframed hW' (hE' W), ← coefficient_keepStrands hM (hE' W), hE]

variable (e) in
/-- The deletion of strands as a map of algebras. -/
def keepHom : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) →ₐ[ℂ]
    TangleSpace ℂ (fun _ : Fin n => SiteKind.interval) :=
  AlgHom.ofLinearMap (keepSites SiteKind.interval e) keepSites_one keepSites_mul

/-- The deletion of strands keeps the degree. -/
theorem keepHom_mem_degreePart (d : ℕ) (x : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval))
    (hx : x ∈ TangleSpace.degreePart ℂ (fun _ : Fin m => SiteKind.interval) d) :
    keepHom e x ∈ TangleSpace.degreePart ℂ (fun _ : Fin n => SiteKind.interval) d :=
  keepSites_mem_degreePart d x hx

/-- A series of chord diagrams on a strand that is kept is kept. -/
theorem map_keepHom_seriesOnStrand (i : Fin n) (x : ChordDiagram.Space.Completed ℂ 1) :
    PowerSeries.mapAlgHom (keepHom e) (seriesOnStrand (e i) x) = seriesOnStrand i x := by
  ext d
  rw [PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map, seriesOnStrand, seriesOnStrand,
    PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  exact keepSites_onStrand i _

/-- A series of chord diagrams that begins with `1`, on a strand that is deleted, goes to `1`. -/
theorem map_keepHom_seriesOnStrand_eq_one {i : Fin m} (hi : i ∉ range e)
    {x : ChordDiagram.Space.Completed ℂ 1} (hx : (x 0 : ChordDiagram.Space ℂ 1) = 1) :
    PowerSeries.mapAlgHom (keepHom e) (seriesOnStrand i x) = 1 := by
  ext d
  rw [PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map, seriesOnStrand, PowerSeries.coeff_mk,
    PowerSeries.coeff_one]
  split_ifs with hd
  · subst hd
    rw [hx, ofChordSpace_one, show onStrand i (1 : ClosedSpace ℂ) = 1 from
      TangleSpace.connSum_empty_left ..]
    exact keepSites_one
  · exact keepSites_onStrand_eq_zero hi hd (ofChordSpace_mem_degreePart ℂ d _ (x d).2)

/-- The deletion of strands from a series on which series of chord diagrams act. -/
theorem map_keepHom_foldr_joinAt {r : Fin m → Option (Fin n)} (hr : Function.IsPartialInv e r)
    {x : Fin m → ChordDiagram.Space.Completed ℂ 1}
    (hx : ∀ i, (x i 0 : ChordDiagram.Space ℂ 1) = 1)
    (y : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) (l : List (Fin m)) :
    PowerSeries.mapAlgHom (keepHom e)
        (PowerSeries.mk (l.foldr (fun i y => joinAt i (x i) y) y)) =
      PowerSeries.mk ((l.filterMap r).foldr (fun i y => joinAt i (x (e i)) y)
        fun d => keepSites SiteKind.interval e (y d)) := by
  induction l with
  | nil =>
    ext d
    simp [PowerSeries.mapAlgHom_apply, keepHom]
  | cons i l ih =>
    rw [List.foldr_cons, mk_joinAt, map_mul, ih]
    cases hi : r i with
    | none =>
      have hi' : i ∉ range e := by
        rintro ⟨t, ht⟩
        exact Option.some_ne_none t (((hr t i).mpr ht).symm.trans hi)
      rw [List.filterMap_cons_none hi, map_keepHom_seriesOnStrand_eq_one hi' (hx i), one_mul]
    | some t =>
      obtain rfl := (hr t i).mp hi
      rw [List.filterMap_cons_some hi, List.foldr_cons, mk_joinAt, map_keepHom_seriesOnStrand]

/-- **Deletion of strands.** The Kontsevich integral of some of the strands of a string link in
Morse position is what the deletion of the other strands makes of its integral. -/
theorem stringLinkIntegral_keepStrands (hM : T.IsMorse) :
    stringLinkIntegral (keepStrands e T) 0 =
      GradedCompletion.map (keepHom e) keepHom_mem_degreePart (stringLinkIntegral T 0) := by
  have h0 : ∀ {k : ℕ} (T : TangleB k 0), (stringLinkIntegral T 0).1 =
      PowerSeries.mk ((List.finRange k).foldr (fun i y => joinAt i
        (Ring.inverse (framedIntegral.toFramed (integral hump)) ^ numMaxima T i) y)
          (unframedTerm T)) := fun T => by
    rw [← framedTerm_zero_framing]
    rfl
  have hr := e.injective.isPartialInv
  have h := map_keepHom_foldr_joinAt hr
    (fun i => HumpCorrection.inverse_pow_apply_zero (numMaxima T i)) (unframedTerm T)
    (List.finRange m)
  rw [filterMap_finRange_of_strictMono hr e.strictMono, ← h0] at h
  refine Subtype.ext ?_
  change _ = PowerSeries.mapAlgHom (keepHom e) (stringLinkIntegral T 0).1
  rw [h, h0, funext (unframedTerm_keepStrands hM)]
  rfl

/-- The logarithm of the integral of some of the strands. -/
theorem component_log_keepStrands (hM : T.IsMorse) (d : ℕ) :
    GradedCompletion.component _ d (GradedCompletion.log (stringLinkIntegral (keepStrands e T) 0)) =
      keepSites SiteKind.interval e
        (GradedCompletion.component _ d (GradedCompletion.log (stringLinkIntegral T 0))) := by
  rw [stringLinkIntegral_keepStrands hM, ← GradedCompletion.map_log,
    GradedCompletion.component_map]
  rfl

end FurtherTheory.StringLinkIntegral

end
