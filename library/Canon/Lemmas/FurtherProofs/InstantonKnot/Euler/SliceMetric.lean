/-
The index of real one-forms for other metrics on the slice.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Bend
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Model
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.DetectForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.JoinedIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Wedge

/-!
# Other metrics on the slice

The index of `(d*, d⁺)` on a four-manifold with one cylindrical end does not depend on the metric of
the slice.  To change this metric, the end is joined to the line, on whose slices the metric is the
old one at negative times and the new one at positive times.  The index on the line is zero.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.datum`: a closed three-manifold as a slice.

## Main result

* `FurtherProofs.InstantonKnot.HasFormIndex.of_slice`: another metric on the slice.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [CompactSpace N] [T2Space N]

/-- A closed three-manifold with a metric and the trivial bundle. -/
def MetricFrame.datum (S : MetricFrame J N 3) : SliceDatum J where
  Slice := N
  frame := S
  bundle := .trivial S
  term := letI := borel N; haveI : BorelSpace N := ⟨rfl⟩; 0

variable {S S' : MetricFrame J N 3}

/-- The slices of the two ends of the line. -/
private abbrev lineSlice (S S' : MetricFrame J N 3) : Unit ⊕ Unit → SliceDatum J :=
  Sum.elim (fun _ => S.datum) fun _ => S'.datum

/-- The signs of the two ends of the line. -/
private abbrev lineSign : Unit ⊕ Unit → ℝ := Sum.elim (fun _ => -1) fun _ => 1

/-- The two ends of the line. -/
private def lineEnd (S S' : MetricFrame J N 3) :
    ∀ k, OpenPartialHomeomorph (ℝ × (lineSlice S S' k).Slice) (ℝ × N) :=
  Sum.rec (fun _ => (EndTime.half.incoming false).prod (.refl N))
    fun _ => (EndTime.half.outgoing true).prod (.refl N)

private theorem lineEnd_inl (t : ℝ) (y : N) :
    lineEnd S S' (.inl ()) (t, y) = (-EndTime.half.time (-t), y) :=
  Prod.ext ((EndTime.half.incoming_apply false t).trans (neg_one_mul _)) rfl

private theorem lineEnd_inr (t : ℝ) (y : N) :
    lineEnd S S' (.inr ()) (t, y) = (EndTime.half.time t, y) :=
  Prod.ext ((EndTime.half.outgoing_apply true t).trans (one_mul _)) rfl

private theorem mem_source_lineEnd (k p) : p ∈ (lineEnd S S' k).source ↔ 0 < lineSign k * p.1 := by
  rcases k with k | k
  · refine (and_iff_left (mem_univ p.2)).trans ?_
    rw [EndTime.half.source_incoming]
    exact (show p.1 < 0 ↔ 0 < -1 * p.1 by simp)
  · refine (and_iff_left (mem_univ p.2)).trans ?_
    rw [EndTime.half.source_outgoing]
    exact (show 0 < p.1 ↔ 0 < 1 * p.1 by simp)

private theorem mem_image_lineEnd {k} {r : ℝ} (hr : 0 < r) {q : ℝ × N} :
    q ∈ lineEnd S S' k '' {p | r ≤ lineSign k * p.1} ↔ EndTime.half.time r ≤ lineSign k * q.1 := by
  rcases k with k | k
  · refine Iff.trans ?_ (EndTime.half.mem_image_incoming false hr)
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp : r ≤ -1 * p.1 := hp
      exact ⟨p.1, show p.1 ≤ -r by linarith, rfl⟩
    · rintro ⟨t, ht, h⟩
      have ht : t ≤ -r := ht
      exact ⟨(t, q.2), show r ≤ -1 * t by linarith, Prod.ext h rfl⟩
  · refine Iff.trans ?_ (EndTime.half.mem_image_outgoing true hr)
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1, (one_mul p.1).le.trans' hp, rfl⟩
    · rintro ⟨t, ht, h⟩
      exact ⟨(t, q.2), (one_mul t).ge.trans' ht, Prod.ext h rfl⟩

/-- **The line with two metrics on its slices**: one far out at negative times, the other one at
positive times. -/
private theorem exists_lineMetric (hS : S'.IsPositive S (.refl N)) :
    ∃ (T : MetricFrame (𝓘(ℝ, ℝ).prod J) (ℝ × N) 4) (F : QuaternionBundle T)
      (W : F.Ends (lineSlice S S') lineSign), S.datum.bundle.cylinder.AgreesAlong F.toMetricBundle
        (OpenPartialHomeomorph.refl (ℝ × N)) ∧ ∀ k p, 4 ≤ lineSign k * p.1 →
          (W.endAt k).map p = lineEnd S S' k p := by
  refine QuaternionBundle.exists_ends_of_agreesAlong (by rintro (k | k) <;> simp)
    mem_source_lineEnd ?_ (fun k => ?_) ?_ fun r hr => ?_
  · rintro (k | k)
    · refine (MetricBundle.AgreesAlong.refl S.datum.bundle.toMetricBundle).prod
        (EndTime.half.contDiffOn_incoming _) (EndTime.half.contDiffOn_symm_incoming _)
          fun t ht => ?_
      rw [EndTime.half.source_incoming] at ht
      exact neg_neg_iff_pos.1 ((neg_one_mul _).ge.trans_lt
        (EndTime.half.deriv_incoming_neg false ht))
    · refine MetricBundle.AgreesAlong.prod ⟨hS, fun _ _ _ _ _ _ =>
        contMDiffAt_const (c := ContinuousLinearMap.id ℝ ℍ[ℝ])⟩
        (EndTime.half.contDiffOn_outgoing _) (EndTime.half.contDiffOn_symm_outgoing _)
          fun t ht => ?_
      rw [EndTime.half.source_outgoing] at ht
      exact (EndTime.half.deriv_outgoing_pos true ht).trans_eq (one_mul _)
  · have h : lineEnd S S' k '' {p | 1 ≤ lineSign k * p.1} =
        {q | EndTime.half.time 1 ≤ lineSign k * q.1} := Set.ext fun q => mem_image_lineEnd one_pos
    rw [h]
    exact isClosed_le continuous_const (continuous_const.mul continuous_fst)
  · have h (k) : (lineEnd S S' k).target ⊆ {q | 0 < lineSign k * q.1} := fun q hq => by
      rcases k with k | k
      · exact (EndTime.half.target_incoming false).le hq.1
      · exact (EndTime.half.target_outgoing true).le hq.1
    intro k l hkl
    refine disjoint_left.2 fun q hq hq' => ?_
    have h1 : 0 < lineSign k * q.1 := h k hq
    have h2 : 0 < lineSign l * q.1 := h l hq'
    rcases k with k | k <;> rcases l with l | l
    exacts [hkl rfl, by linarith [show 0 < -1 * q.1 from h1, show 0 < 1 * q.1 from h2],
      by linarith [show 0 < 1 * q.1 from h1, show 0 < -1 * q.1 from h2], hkl rfl]
  · refine IsCompact.of_isClosed_subset ((isCompact_Icc (a := -EndTime.half.time (r + 1))
      (b := EndTime.half.time (r + 1))).prod isCompact_univ) (isClosed_compl_iff.2
        (isOpen_iUnion fun k => ?_)) fun q hq => ?_
    · refine (lineEnd S S' k).isOpen_image_of_subset_source
        (isOpen_lt continuous_const (continuous_const.mul continuous_fst)) fun p hp => ?_
      exact (mem_source_lineEnd k p).2 (hr.trans_lt hp)
    · refine ⟨abs_le.1 (not_lt.1 fun h => hq ?_), mem_univ _⟩
      obtain ⟨k, hk⟩ : ∃ k, lineSign k * q.1 = |q.1| := by
        rcases le_total 0 q.1 with h0 | h0
        · exact ⟨.inr (), by simp [abs_of_nonneg h0]⟩
        · exact ⟨.inl (), by simp [abs_of_nonpos h0]⟩
      obtain ⟨p, hp, rfl⟩ := (mem_image_lineEnd (S := S) (S' := S') (k := k)
        (by positivity : 0 < r + 1)).2 (hk.symm ▸ h.le)
      exact mem_iUnion.2 ⟨k, p, (lt_add_one r).trans_le hp, rfl⟩

/-- The index on the line is zero. -/
private theorem hasFormIndex_zero_of_line [ConnectedSpace N] [J.Boundaryless]
    {T : MetricFrame (𝓘(ℝ, ℝ).prod J) (ℝ × N) 4} [MeasurableSpace (ℝ × N)] [BorelSpace (ℝ × N)]
    {F : QuaternionBundle T} {W : F.Ends (lineSlice S S') lineSign}
    (hW : ∀ k p, 4 ≤ lineSign k * p.1 → (W.endAt k).map p = lineEnd S S' k p) :
    HasFormIndex (fun k => (W.toEnd k).toEnd) 0 := by
  obtain ⟨i, hi⟩ := W.isEndSystem.exists_hasFormIndex
  have h1 (y : N) : (W.endAt (.inr ())).map (4, y) = (EndTime.half.time 4, y) :=
    (hW (.inr ()) (4, y) (by simp)).trans (lineEnd_inr 4 y)
  have h2 (y : N) : (W.endAt (.inl ())).map (-4, y) = (-EndTime.half.time (- -4), y) :=
    (hW (.inl ()) (-4, y) (by simp)).trans (lineEnd_inl (-4) y)
  have h0 := hi.eq_zero W.isEndSystem (p := .inr ()) (q := .inl ()) (by simp)
    (by rintro (k | k) <;> simp) (by rintro (k | k) <;> exact inferInstanceAs (ConnectedSpace N))
    rfl rfl (MetricFrame.End.detectsOneForms _ (t := 4) ?_ ?_)
    (MetricFrame.End.detectsTwoForms _ (t := -4) ?_ ?_)
  · rwa [h0] at hi
  · show (0 : ℝ) < 1 * 4
    norm_num
  · exact (funext h1 : (fun y => (W.endAt (.inr ())).map (4, y)) = _) ▸
      detectsForms_level (Diffeomorph.refl J N ∞) _ 1
  · show (0 : ℝ) < -1 * -4
    norm_num
  · exact (funext h2 : (fun y => (W.endAt (.inl ())).map (-4, y)) = _) ▸
      detectsForms_level (Diffeomorph.refl J N ∞) _ 2

/-- The line as the half line from one on. -/
private def lateLine : OpenPartialHomeomorph ℝ ℝ :=
  positiveLine.transHomeomorph (Homeomorph.addLeft 1)

private theorem target_lateLine : lateLine.target = Ioi 1 := by
  ext t
  show 0 < -1 + t ↔ 1 < t
  constructor <;> intro h <;> linarith

private theorem isPositive_lateLine (S : MetricFrame J N 3) :
    S.cylinder.IsPositive S.cylinder (lateLine.prod (.refl N)) := by
  have h1 : ContDiffOn ℝ ∞ lateLine lateLine.source :=
    (contDiff_const.add contDiff_positiveLine).contDiffOn
  have h2 : ContDiffOn ℝ ∞ lateLine.symm lateLine.target :=
    contDiffOn_positiveLine_symm.comp (contDiff_const.add contDiff_id).contDiffOn fun t ht => ht
  have h3 : StrictMonoOn lateLine lateLine.source := fun _ _ _ _ h =>
    add_lt_add_right (strictMono_positiveLine h) 1
  exact (MetricBundle.AgreesAlong.refl S.datum.bundle.toMetricBundle).isPositive.prod h1 h2
    fun t ht => deriv_pos_of_strictMonoOn h3 h1 h2 ht

variable [ConnectedSpace N] [J.Boundaryless]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M] [T2Space M] {T : MetricFrame I M 4}
  {E₁ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type} [TopologicalSpace L]
  [ChartedSpace H₁ L] [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L]
  [T2Space L] [Nonempty L] {T₁ : MetricFrame I₁ L 4}

/-- **The index does not depend on the metric of the slice.** -/
theorem HasFormIndex.of_slice {e : OpenPartialHomeomorph (ℝ × N) M}
    (he : e.source = {p | 0 < p.1}) (heT : S'.cylinder.IsPositive T e)
    {κ : Type*} [Finite κ] {τ : M → ℝ} {Φ : κ → T.End J} (h : IsEndSystem τ Φ)
    (hj : ∃ (r : ℝ) (j : OpenPartialHomeomorph (ℝ × N) M), S'.cylinder.IsIdentification T j ∧
      ∀ p, r < p.1 → p ∈ j.source ∧ j p = e p)
    {W₁ : (QuaternionBundle.trivial T₁).Ends (Sum.elim (fun _ : Unit => S.datum) Empty.elim)
      (Sum.elim (fun _ => 1) Empty.elim)} {a : OpenPartialHomeomorph L M} (ha : a.source = univ)
    (haT : T₁.IsPositive T a) (hS : S'.IsPositive S (.refl N))
    (ha' : a.target = (e '' {p | 1 ≤ p.1})ᶜ)
    (hae : ∃ r, ∀ t > r, ∀ y, a ((W₁.endAt (.inl ())).map (t, y)) = e (1 - (1 + t)⁻¹, y))
    {i : ℤ} (hi : HasFormIndex (fun k => (W₁.toEnd k).toEnd) i) : HasFormIndex Φ i := by
  let _ := borel (ℝ × N)
  have : BorelSpace (ℝ × N) := ⟨rfl⟩
  obtain ⟨T₂, F₂, W₂, h1, h2⟩ := exists_lineMetric hS
  have hl : (lateLine.prod (.refl N)).source = univ := univ_prod_univ
  have hlate (x : ℝ) (y : N) : (lateLine.prod (.refl N)).trans e (x, y) =
    e (1 + positiveLine x, y) := rfl
  have hmem {t : ℝ} (ht : 0 < t) (y : N) : (t, y) ∈ e.source := he.ge ht
  have htar : ((lateLine.prod (.refl N)).trans e).target = e '' {p | 1 < p.1} := by
    ext x
    constructor
    · intro hx
      exact ⟨_, target_lateLine.le hx.2.1, e.right_inv hx.1⟩
    · rintro ⟨p, hp, rfl⟩
      have h3 := hmem (one_pos.trans hp) p.2
      refine ⟨e.map_source h3, ?_⟩
      rw [mem_preimage, e.left_inv h3]
      exact ⟨target_lateLine.ge hp, trivial⟩
  have hneck (y : N) : (translate N 1).trans e (0, y) = e (1, y) :=
    congrArg (fun t => e (t, y)) (zero_add (1 : ℝ))
  have hinl (t : ℝ) (ht : 4 ≤ t) (y : N) : (lateLine.prod (.refl N)).trans e
      ((W₂.endAt (.inl ())).map (-t, y)) = e (1 + (1 + t)⁻¹, y) := by
    have h3 := (h2 (.inl ()) (-t, y) (by simpa using ht)).trans (lineEnd_inl (-t) y)
    refine (congrArg _ h3).trans ((hlate _ y).trans (congrArg (fun t => e (1 + t, y)) ?_))
    rw [neg_neg, positiveLine_neg, EndTime.positiveLine_half (by linarith)]
  have hinr (t : ℝ) (ht : 4 ≤ t) (y : N) : (lateLine.prod (.refl N)).trans e
      ((W₂.endAt (.inr ())).map (t, y)) = e (1 + (1 + t), y) := by
    have h3 := (h2 (.inr ()) (t, y) (by simpa using ht)).trans (lineEnd_inr t y)
    refine (congrArg _ h3).trans ((hlate _ y).trans (congrArg (fun t => e (1 + t, y)) ?_))
    rw [EndTime.positiveLine_half (by linarith)]
  have hSe : S.cylinder.IsPositive T e := by
    have h5 := (hS.symm.prod (φ := .refl ℝ) contDiff_id.contDiffOn contDiff_id.contDiffOn
      fun t _ => (deriv_id t).symm ▸ one_pos).trans heT
    simpa using h5
  have h3 : IsJoin (QuaternionBundle.trivial T) W₁ W₂ a ((lateLine.prod (.refl N)).trans e)
      fun _ => (translate N 1).trans e := by
    refine ⟨ha, ?_, ⟨haT, fun _ _ _ _ _ _ =>
      contMDiffAt_const (c := ContinuousLinearMap.id ℝ ℍ[ℝ])⟩, ?_, ?_, fun _ y => ?_,
      fun _ => ⟨?_, fun _ _ _ _ _ _ => contMDiffAt_const (c := ContinuousLinearMap.id ℝ ℍ[ℝ])⟩,
      fun _ => ?_, fun _ => ?_, ?_, ?_⟩
    · exact eq_univ_of_forall fun x => ⟨hl.ge trivial,
        hmem (add_pos one_pos (positiveLine_pos x.1)) x.2⟩
    · have h6 := h1.symm.trans (F := (QuaternionBundle.trivial T).toMetricBundle)
        ⟨(isPositive_lateLine S).trans hSe, fun _ _ _ _ _ _ =>
          contMDiffAt_const (c := ContinuousLinearMap.id ℝ ℍ[ℝ])⟩
      exact (congrArg (F₂.AgreesAlong (QuaternionBundle.trivial T).toMetricBundle)
        (OpenPartialHomeomorph.refl_trans _)).mp h6
    · rw [ha', disjoint_compl_left_iff_subset, htar]
      exact image_mono fun p (hp : 1 < p.1) => hp.le
    · exact ⟨trivial, by
        rw [he]
        show (0 : ℝ) < 0 + 1
        norm_num⟩
    · exact (S.isIdentification_translate 1).isPositive.trans hSe
    · obtain ⟨r, hr⟩ := hae
      refine ⟨r, fun t ht y => ((hr t ht y).trans ?_).symm⟩
      exact congrArg (fun t => e (t, y)) (sub_eq_neg_add 1 (1 + t)⁻¹)
    · exact ⟨4, fun t ht y => (congrArg (fun t => e (t, y)) (add_comm _ 1)).trans
        (hinl t ht.le y).symm⟩
    · rintro ⟨_, y⟩ ⟨_, z⟩ hyz
      obtain rfl : y = z := congrArg Prod.snd (e.injOn (hmem one_pos y) (hmem one_pos z)
        ((hneck y).symm.trans (hyz.trans (hneck z))))
      rfl
    · rw [ha', htar, iUnion_const]
      ext x
      rw [mem_compl_iff, mem_union, not_or, mem_compl_iff, not_not]
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, h5⟩
        have hp1 : p.1 = 1 := (not_lt.1 fun h => h5 ⟨p, h, rfl⟩).antisymm hp
        exact ⟨p.2, (hneck p.2).trans (congrArg (fun t => e (t, p.2)) hp1.symm)⟩
      · rintro ⟨y, rfl⟩
        refine ⟨⟨(1, y), le_refl (1 : ℝ), (hneck y).symm⟩, fun ⟨p, hp, h5⟩ => ?_⟩
        have hp : 1 < p.1 := hp
        exact hp.ne' (congrArg Prod.fst (e.injOn (hmem (one_pos.trans hp) p.2) (hmem one_pos y)
          (h5.trans (hneck y))))
  have h4 := h3.hasFormIndex_add hi (hasFormIndex_zero_of_line h2)
    (MetricBundle.trivial T ℝ).isIdentification_refl.toIsIdentification.isPositive h
      (fun k => k.elim) fun _ => ?_
  · rwa [add_zero] at h4
  obtain ⟨r, j, hj, hr⟩ := hj
  refine ⟨max r 4, (translate N 2).trans j, (((S'.isIdentification_translate 2).trivial
    (V := ℝ)).trans hj.trivial).toIsIdentification, fun p (hp : _ < 1 * p.1) => ?_⟩
  rw [one_mul, max_lt_iff] at hp
  have h5 := hr (p.1 + 2, p.2) (show r < p.1 + 2 by linarith)
  refine ⟨⟨trivial, h5.1⟩, h5.2.trans (.trans ?_ (hinr p.1 hp.2.le p.2).symm)⟩
  exact congrArg (fun t => e (t, p.2)) (by ring)

end FurtherProofs.InstantonKnot
