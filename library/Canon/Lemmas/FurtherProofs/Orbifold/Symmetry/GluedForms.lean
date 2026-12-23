/-
The self-dual parts of orienting two-forms on composites with long necks.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.LongNeck
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.FormSigns
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LaterNeck
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.MatchedGlue
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.OrientingParts
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.TimedForms

/-!
# Two-forms on composites with long necks

An orienting two-form on a composite of bordisms is given, which is that of the slices on the neck.
If the neck is long then the self-dual parts of this form for the metrics on the composite and on
its parts agree: two-forms which do not contain the time do not see changes of the time.

## Main results

* `FurtherProofs.Orbifold.LongNeck.LiesAlong.areGluedForms`: long necks.
* `FurtherProofs.Orbifold.Bordism.IsComposite.eventually_areGluedForms`: **composites.**
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold
open FurtherProofs.InstantonKnot (fieldForm)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open MetricBundle (trivial)

section Time

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {a : M → Matrix (Fin 4) (Fin 4) ℝ} {N : FloerSlice}
  {S : N.Symmetry} {p : ℝ × N.Space}

/-- Increasing functions of the time keep the two-forms of slices. -/
private theorem isFormNear_comp {f : ℝ × N.Space → M} {τ : ℝ → ℝ} {U : Set ℝ}
    (h : S.IsFormNear T f a (τ p.1, p.2)) (ha : T.IsOrientingForm a) (hU : IsOpen U)
    (hc : Convex ℝ U) (hp : p.1 ∈ U) (hτ : ContDiffOn ℝ ∞ τ U) (hd : ∀ t ∈ U, 0 < deriv τ t) :
    S.IsFormNear T (fun q => f (τ q.1, q.2)) a p := by
  obtain ⟨b, rfl, -, rfl, hb⟩ := PropertyP.exists_smooth_inverse hU hc hτ hd
  exact h.comp_time ha hτ hb hd hp

end Time

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T T₀ : MetricFrame I M 4} {F : QuaternionBundle T} {w : F.TwoForm}
  {α : M → Matrix (Fin 4) (Fin 4) ℝ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I' L] [MeasurableSpace L] [BorelSpace L] {T' : MetricFrame I' L 4}
  {F' : QuaternionBundle T'} {w' : F'.TwoForm} {i j : OpenPartialHomeomorph L M} {x : L}

namespace QuaternionBundle.TwoForm

/-- Smooth two-forms agree at the limits of points where they do. -/
private theorem apply_eq_of_frequently
    (hw : (trivial T ℝ).values.IsSmooth fun x => fieldForm (w.toFun x))
    (hw' : (trivial T' ℝ).values.IsSmooth fun x => fieldForm (w'.toFun x))
    (hi : T'.IsIdentification T i) (hx : x ∈ i.source)
    (h : ∃ᶠ z in 𝓝 x, w.toFun (i z) = w'.toFun z) : w.toFun (i x) = w'.toFun x := by
  have h1 := (((hi.trivial.values.isSmoothAt_comp_iff hx).2 (hw.isSmoothAt (i x))).add
    ((hw'.const_smul (-1)).isSmoothAt x)).continuousAt_norm
  have h2 : ‖fieldForm (w.toFun (i x)) + (-1 : ℝ) • fieldForm (w'.toFun x)‖ = 0 := by
    by_contra h2
    refine h ((h1.eventually_ne h2).mono fun z hz hz' => hz ?_)
    simp [hz']
  refine PiLp.ext fun k => ?_
  have h3 := congrArg (fun v : PiLp 2 fun _ : Fin 4 => ℝ => v k.succ) (norm_eq_zero.1 h2)
  simpa [fieldForm, add_neg_eq_zero] using h3

omit [I.Boundaryless] in
/-- The self-dual parts of a two-form are the same where the maps are the same. -/
private theorem apply_eq_of_eventuallyEq (hw : w.IsPartOf T₀ (.refl M) α)
    (hw' : w'.IsPartOf T₀ j α) (hα : T₀.IsOrientingForm α) (hj : T'.IsPositive T₀ j)
    (hi : T'.IsIdentification T i) (hx : x ∈ i.source) (hxj : x ∈ j.source) (h : i =ᶠ[𝓝 x] j) :
    w.toFun (i x) = w'.toFun x := by
  obtain ⟨b, hb, h1⟩ := hw (i x) (mem_univ _)
  obtain ⟨b', hb', h2⟩ := hw' x hxj
  exact (((hi.isPulledBackAt hx (a := fun _ => b)).trans hb).congr hxj h.symm).eq_of_norm_eq_one
    hb' hj hα (w.norm_eq_one _) (w'.norm_eq_one _) h1 h2

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [I'.Boundaryless] in
/-- **The self-dual part** of a two-form on a part of a cylinder where the two-form is that of the
slices. -/
theorem IsPartOf.apply_eq (hw : w'.IsPartOf T₀ j α) (hα : T₀.IsOrientingForm α)
    (hj : T'.IsPositive T₀ j) {N : FloerSlice} {S : N.Symmetry} {p : ℝ × N.Space}
    {e : OpenPartialHomeomorph (ℝ × N.Space) L} (he : N.frame.cylinder.IsIdentification T' e)
    (hp : p ∈ e.source) (hpj : e p ∈ j.source) (h : S.IsFormNear T₀ (j ∘ e) α p) :
    w'.toFun (e p) = S.signs.unitForm.toFun p.2 := by
  have h0 := he.isPositive.trans hj
  obtain ⟨b, hb, h1⟩ := hw (e p) hpj
  obtain ⟨c, hc, -, h2⟩ := h (e.trans j) ⟨hp, hpj⟩ .rfl h0
  exact ((he.isPulledBackAt hp (a := fun _ => b)).trans hb).eq_of_norm_eq_one hc h0 hα
    (w'.norm_eq_one _) (S.signs.unitForm.norm_eq_one _) h1 h2

end QuaternionBundle.TwoForm

namespace LongNeck

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} [I''.Boundaryless] {R : Type*} [TopologicalSpace R]
  [OrbifoldSpace I'' R] [MeasurableSpace R] [BorelSpace R] {T'' : MetricFrame I'' R 4}
  {F'' : QuaternionBundle T''} {w'' : F''.TwoForm} {s : L → ℝ} {s' : R → ℝ} {r ρ q : ℝ}
  {X : LongNeck T' s T'' s' T r} {η κ κ' : Type*} {K : η → FloerSlice} {S : ∀ k, (K k).Symmetry}
  {N : κ → SliceDatum (𝓡 3)} {N' : κ' → SliceDatum (𝓡 3)} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim (fun k => (K k).datum) N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim (fun k => (K k).datum) N') (Sum.elim (fun _ => -1) ε')}
  {left : OpenPartialHomeomorph L M} {right : OpenPartialHomeomorph R M}
  {c : ∀ k, ℝ × (K k).Space → M}

omit [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L] [BorelSpace L] in
/-- Where the time of later ends is small, that of the ends is not large. -/
private theorem time_le {W : F'.Ends N ε} {hρ : 0 ≤ ρ} {f : η → κ}
    (hs : IsEndTime (fun k => ((W.late hρ).toEnd (f k)).toEnd) s) (hr : 0 < r) (hx : s x < r)
    {k : η} (hk : x ∈ (W.endAt (f k)).map.target) : W.time x ≤ r + ρ + 3 := by
  by_contra! h
  rw [hs.eq_of_mem ((W.mem_target_late hρ (f k)).2 ⟨hk, by linarith⟩), W.time_late,
    PropertyP.lateTime_lt_iff hr] at hx
  linarith

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [MeasurableSpace E'] [BorelSpace E'] [I'.Boundaryless] [MeasurableSpace L] [BorelSpace L]
  [MeasurableSpace E''] [BorelSpace E''] [I''.Boundaryless] [MeasurableSpace R] [BorelSpace R] in
/-- In the middle of a long neck a two-form is that of the slices, but perhaps at one time. -/
private theorem LiesAlong.isFormNear (hX : X.LiesAlong W' W'' left right c) (hq : 0 ≤ q)
    (hα : T₀.IsOrientingForm α)
    (hl : ∀ k p, q < p.1 → (S k).IsFormNear T₀ (left ∘ (W'.endAt (.inl k)).map) α p)
    (hr : ∀ k p, p.1 < -q → (S k).IsFormNear T₀ (right ∘ (W''.endAt (.inl k)).map) α p) :
    ∃ b : ℝ → ℝ, ∀ t ∈ Ioo q (2 * r - q), (0 < deriv b t ∧ DifferentiableAt ℝ b t) ∧
      (b t ≠ 0 → ∀ k y, (S k).IsFormNear T₀ (X.left ∘ (W'.endAt (.inl k)).map) α (t, y)) := by
  obtain ⟨b, hb, h1⟩ := hX.exists_place
  refine ⟨b, fun t ht => ?_⟩
  obtain ⟨hbt, hbd, hb'⟩ := hb q hq t ht
  refine ⟨⟨hb', hbd.differentiableAt (by simp)⟩, fun h0 k y => ?_⟩
  obtain ⟨δ, hδ, hU⟩ := Metric.eventually_nhds_iff_ball.1
    ((isOpen_Ioo.eventually_mem ht).and (hbd.continuousAt.eventually_ne h0))
  have h2 (c : ℝ) : ContDiffOn ℝ ∞ (fun t => c - (b t)⁻¹) (Metric.ball t δ) :=
    contDiffOn_const.sub (ContDiffOn.inv
      (fun u hu => (hb q hq u (hU u hu).1).2.1.contDiffWithinAt) fun u hu => (hU u hu).2)
  have h3 (c : ℝ) : ∀ u ∈ Metric.ball t δ, 0 < deriv (fun t => c - (b t)⁻¹) u := fun u hu => by
    obtain ⟨-, h3, h4⟩ := hb q hq u (hU u hu).1
    refine lt_of_lt_of_eq ?_
      (((h3.differentiableAt (by simp)).hasDerivAt.inv (hU u hu).2).const_sub c).deriv.symm
    rw [neg_div, neg_neg]
    exact div_pos h4 (sq_pos_iff.2 (hU u hu).2)
  have h4 : ∀ᶠ x : ℝ × (K k).Space in 𝓝 (t, y), x.1 ∈ Metric.ball t δ :=
    continuousAt_fst.eventually_mem (Metric.ball_mem_nhds _ hδ)
  have h5 := abs_lt.1 hbt
  have h6 : 0 < 1 + q := by linarith
  rcases h0.lt_or_gt with h0 | h0
  · have h7 := (lt_inv_comm₀ (neg_pos.2 h0) h6).1 (neg_lt.1 h5.1)
    rw [inv_neg] at h7
    refine (isFormNear_comp (hl k (-1 - (b t)⁻¹, y) (by linarith)) (p := (t, y))
      (τ := fun t => -1 - (b t)⁻¹) hα Metric.isOpen_ball (convex_ball _ _) (Metric.mem_ball_self hδ)
        (h2 _) (h3 _)).congr ?_
    filter_upwards [h4, continuousAt_fst.eventually (hbd.continuousAt.eventually_lt_const h0)]
      with x hx hx'
    have h8 := (hU _ hx).1
    refine .trans ?_ ((h1 x.1 ⟨hq.trans_lt h8.1, by linarith [h8.2]⟩ k x.2).trans
      (neckMap_of_neg hx')).symm
    rw [neg_sub_comm]
    rfl
  · have h7 := (lt_inv_comm₀ h0 h6).1 h5.2
    refine (isFormNear_comp (hr k (1 - (b t)⁻¹, y) (by linarith)) (p := (t, y))
      (τ := fun t => 1 - (b t)⁻¹) hα Metric.isOpen_ball (convex_ball _ _) (Metric.mem_ball_self hδ)
        (h2 _) (h3 _)).congr ?_
    filter_upwards [h4, continuousAt_fst.eventually (hbd.continuousAt.eventually_const_lt h0)]
      with x hx hx'
    have h8 := (hU _ hx).1
    exact ((h1 x.1 ⟨hq.trans_lt h8.1, by linarith [h8.2]⟩ k x.2).trans (neckMap_of_pos hx')).symm

/-- **On long necks** the self-dual parts of a two-form are those on the parts. -/
theorem LiesAlong.areGluedForms (hX : X.LiesAlong W' W'' left right c) {hρ : 0 ≤ ρ}
    (hJ : X.JoinsEnds F (W'.late hρ) (W''.late hρ)) (hα : T₀.IsOrientingForm α)
    (hT : T.IsPositive T₀ (.refl M)) (hT' : T'.IsPositive T₀ left) (hT'' : T''.IsPositive T₀ right)
    (hls : left.source = univ) (hrs : right.source = univ) (hw : w.IsPartOf T₀ (.refl M) α)
    (hw' : w'.IsPartOf T₀ left α) (hw'' : w''.IsPartOf T₀ right α) (hq : 0 ≤ q)
    (hl : ∀ k p, q < p.1 → (S k).IsFormNear T₀ (left ∘ (W'.endAt (.inl k)).map) α p)
    (hr : ∀ k p, p.1 < -q → (S k).IsFormNear T₀ (right ∘ (W''.endAt (.inl k)).map) α p)
    (hqr : 2 * (q + ρ + 6) < r) : AreGluedForms X w' w'' w := by
  have hi := hJ.isIdentification_left.toIsIdentification
  have hi' := hJ.isIdentification_right.toIsIdentification
  obtain ⟨b, hb⟩ := hX.isFormNear hq hα hl hr
  -- the two-forms on the neck
  have hs (k : η) {t : ℝ} (ht : q < t) (y : (K k).Space) :
      (t, y) ∈ (W'.endAt (.inl k)).map.source :=
    ((W'.endAt (.inl k)).mem_source_map (t, y)).2 ((hq.trans_lt ht).trans_eq (one_mul t).symm)
  have h1 (k : η) {t : ℝ} (ht : q < t) (y : (K k).Space) :
      w'.toFun ((W'.endAt (.inl k)).map (t, y)) = (S k).signs.unitForm.toFun y :=
    hw'.apply_eq hα hT' (W'.endAt (.inl k)).isIdentification.toIsIdentification (hs k ht y)
      (hls ▸ mem_univ _) (hl k (t, y) ht)
  have h2 (k : η) {t : ℝ} (ht : q < t) (y : (K k).Space) :
      w''.toFun ((W''.endAt (.inl k)).map (-t, y)) = (S k).signs.unitForm.toFun y :=
    hw''.apply_eq hα hT'' (W''.endAt (.inl k)).isIdentification.toIsIdentification
      (((W''.endAt (.inl k)).mem_source_map (-t, y)).2 ((hq.trans_lt ht).trans_eq (by simp)))
        (hrs ▸ mem_univ _) (hr k (-t, y) (neg_lt_neg ht))
  have h3 (k : η) {t : ℝ} (ht : t ∈ Ioo q (2 * r - q)) (y : (K k).Space) :
      (W'.endAt (.inl k)).map (t, y) ∈ X.left.source := by
    refine X.isNeckHalf_left.source_eq.superset
      (hJ.isEndTime_left.lt_of_lt (by linarith [X.pos]) ?_)
    have h3 : W'.time ((W'.endAt (.inl k)).map (t, y)) = 1 * t :=
      W'.isEndSystem.apply_map (.inl k) (t, y) (hs k ht.1 y)
    rw [W'.time_late, h3]
    linarith [ht.2]
  have h4 (k : η) {t : ℝ} (ht : t ∈ Ioo q (2 * r - q)) (y : (K k).Space) (h0 : b t ≠ 0) :
      w.toFun (X.left ((W'.endAt (.inl k)).map (t, y))) = (S k).signs.unitForm.toFun y :=
    hw.apply_eq hα hT (e := (W'.endAt (.inl k)).map.trans X.left)
      ((W'.endAt (.inl k)).isIdentification.trans hJ.isIdentification_left).toIsIdentification
      ⟨hs k ht.1 y, h3 k ht y⟩ (mem_univ _) ((hb t ht).2 h0 k y)
  have h5 (k : η) {t : ℝ} (ht : t ∈ Ioo q (2 * r - q)) (y : (K k).Space) :
      w.toFun (X.left ((W'.endAt (.inl k)).map (t, y))) = (S k).signs.unitForm.toFun y := by
    by_cases h0 : b t = 0
    · refine (QuaternionBundle.TwoForm.apply_eq_of_frequently (hw.isSmooth hα hT rfl)
        (hw'.isSmooth hα hT' hls) hi (h3 k ht y) ?_).trans (h1 k ht.1 y)
      have h5 : Tendsto (fun u => (W'.endAt (.inl k)).map (u, y)) (𝓝[≠] t)
          (𝓝 ((W'.endAt (.inl k)).map (t, y))) :=
        (ContinuousAt.comp (f := fun u : ℝ => (u, y)) ((W'.endAt (.inl k)).map.continuousAt
          (hs k ht.1 y)) (by fun_prop)).mono_left nhdsWithin_le_nhds
      refine h5.frequently (Eventually.frequently ?_)
      filter_upwards [(hb t ht).1.2.hasDerivAt.eventually_ne (c := 0) (hb t ht).1.1.ne',
        mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht)] with u hu hut
      exact (h4 k hut y hu).trans (h1 k hut.1 y).symm
    · exact h4 k ht y h0
  have h0 : 0 < r - ρ - 3 := by linarith
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases lt_or_ge (s x) (r - ρ - 3) with h6 | h6
    · refine QuaternionBundle.TwoForm.apply_eq_of_eventuallyEq hw hw' hα hT' hi
        (X.isNeckHalf_left.source_eq.superset (show s x < 2 * r by linarith)) (hls ▸ mem_univ x) ?_
      filter_upwards [hJ.isEndTime_left.contMDiff.continuous.continuousAt.eventually_lt_const h6]
        with z hz
      exact hX.left_eq fun k hk => (time_le hJ.isEndTime_left h0 hz hk).trans_eq (by ring)
    · obtain ⟨k, t, y, -, rfl, h7, -⟩ := IsEndTime.exists_map_eq
        (Φ := fun k => ((W'.late hρ).toEnd k).toEnd) (f := .inl) hJ.isEndTime_left
          (W'.late hρ).isEndSystem (h0.trans_le h6)
      replace h7 := h7.trans (congrArg (· - 3) (one_mul t))
      have h8 : q < t + 1 * ρ := by linarith
      exact (h5 k ⟨h8, by linarith⟩ y).trans (h1 k h8 y).symm
  · rcases lt_or_ge (s' x) (r - ρ - 3) with h6 | h6
    · refine QuaternionBundle.TwoForm.apply_eq_of_eventuallyEq hw hw'' hα hT'' hi'
        (X.isNeckHalf_right.source_eq.superset (show s' x < 2 * r by linarith))
          (hrs ▸ mem_univ x) ?_
      filter_upwards [hJ.isEndTime_right.contMDiff.continuous.continuousAt.eventually_lt_const h6]
        with z hz
      exact hX.right_eq fun k hk => (time_le hJ.isEndTime_right h0 hz hk).trans_eq (by ring)
    · obtain ⟨k, t, y, -, rfl, h7, -⟩ := IsEndTime.exists_map_eq
        (Φ := fun k => ((W''.late hρ).toEnd k).toEnd) (f := .inl) hJ.isEndTime_right
          (W''.late hρ).isEndSystem (h0.trans_le h6)
      replace h7 := h7.trans (congrArg (· - 3) (neg_one_mul t))
      have h8 := hJ.apply_neck k (2 * r + 6 + t) y ⟨by linarith, by linarith⟩
      rw [add_sub_cancel_left] at h8
      refine (congrArg w.toFun h8.symm).trans ((h5 k (t := 2 * r + 6 + t + 1 * ρ)
        ⟨by linarith, by linarith⟩ y).trans ?_)
      refine ((congrArg (fun u => w''.toFun ((W''.endAt (.inl k)).map (u, y))) ?_).trans
        (h2 k (t := ρ - t) (by linarith) y)).symm
      show t + -1 * ρ = -(ρ - t)
      ring

end LongNeck

namespace Bordism

variable {ι₁ ι₂ κ₁ κ₂ η η' : Type} [Finite η] {N₁ : ι₁ → FloerSlice} {N₂ : ι₂ → FloerSlice}
  {N₁' : κ₁ → FloerSlice} {N₂' : κ₂ → FloerSlice} {K : η → FloerSlice} {K' : η' → FloerSlice}
  [IsEmpty η'] {X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')}
  {L : Bordism (Sum.elim N₁ K') (Sum.elim N₁' K)} {R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' K')}
  {S₁ : ∀ i, (N₁ i).Symmetry} {S₂ : ∀ i, (N₂ i).Symmetry} {S₁' : ∀ k, (N₁' k).Symmetry}
  {S₂' : ∀ k, (N₂' k).Symmetry} {SK : ∀ k, (K k).Symmetry} {SK' : ∀ k, (K' k).Symmetry}
  {left right c c'} {a : X.OrientingForm (Sum.rec S₁ S₂) (Sum.rec S₁' S₂')}
  {a₁ : L.OrientingForm (Sum.rec S₁ SK') (Sum.rec S₁' SK)}
  {a₂ : R.OrientingForm (Sum.rec S₂ SK) (Sum.rec S₂' SK')} {m₁ : L.Model} {m₂ : R.Model}
  {s : L.Space → ℝ} {s' : R.Space → ℝ} {ι : Type} {l : Filter ι} {ρ : ι → ℝ} {m : ι → X.Model}
  {Y : ∀ i, LongNeck m₁.frame s m₂.frame s' (m i).frame (ρ i)} {w₁ : m₁.bundle.TwoForm}
  {w₂ : m₂.bundle.TwoForm} {w : ∀ i, (m i).bundle.TwoForm} {q : ℝ} {hq : 0 ≤ q}

/-- **On composites with long necks** the self-dual parts of a two-form are those of the parts. -/
theorem IsComposite.eventually_areGluedForms (h : X.IsComposite L R left right c c')
    (ha₁ : a₁.IsPullback a left) (ha₂ : a₂.IsPullback a right)
    (hw₁ : w₁.IsPartOf L.frame (.refl _) a₁.toFun) (hw₂ : w₂.IsPartOf R.frame (.refl _) a₂.toFun)
    (hw : ∀ i, (w i).IsPartOf X.frame (.refl _) a.toFun) (hρ : Tendsto ρ l atTop)
    (hY : ∀ i, (Y i).JoinsEnds (m i).bundle (m₁.leftEnds.late hq) (m₂.rightEnds.late hq))
    (hYc : ∀ i, (Y i).LiesAlong m₁.leftEnds m₂.rightEnds left right fun k => c k) :
    ∀ᶠ i in l, LongNeck.AreGluedForms (Y i) w₁ w₂ (w i) := by
  have hJ := h.isJoin m₁ m₂
  have key {ι₀ κ₀ : Type} {N₀ : ι₀ → FloerSlice} {N₀' : κ₀ → FloerSlice} {Z : Bordism N₀ N₀'}
      {G : ∀ i, (N₀ i).Symmetry} {G' : ∀ k, (N₀' k).Symmetry} {b : Z.OrientingForm G G'}
      {j : OpenPartialHomeomorph Z.Space X.Space} (hb : b.IsPullback a j)
      (hjs : j.source = univ) (hj : Z.frame.IsPositive X.frame j) {N : FloerSlice}
      {S : N.Symmetry} {i : OpenPartialHomeomorph (ℝ × N.Space) Z.Space} {p : ℝ × N.Space}
      (hp : p ∈ i.source) (hf : S.IsFormAt Z.frame i b.toFun p) {f : ℝ × N.Space → Z.Space}
      (hfi : f =ᶠ[𝓝 p] i) : S.IsFormNear X.frame (j ∘ f) a.toFun p := by
    obtain ⟨e, he, h1⟩ := hf
    refine FloerSlice.Symmetry.IsFormNear.comp (T' := Z.frame) (b := b.toFun)
      (fun i' hi' hi'' _ => ⟨e, he.congr hi' (hi''.trans hfi), h1⟩)
      ((i.continuousAt hp).congr hfi.symm) (hjs ▸ mem_univ _) hj (hb _ (hjs ▸ mem_univ _))
  have h1 : ∀ᶠ t : ℝ in atTop, ∀ k (p : ℝ × (K k).Space), t < p.1 → (SK k).IsFormNear X.frame
      (left ∘ (m₁.leftEnds.endAt (.inl k)).map) a.toFun p := eventually_all.2 fun k => by
    obtain ⟨r, hr⟩ := a₁.exists_outgoing (.inr k)
    obtain ⟨r', hr'⟩ := m₁.exists_outgoing (.inr k)
    filter_upwards [eventually_ge_atTop (max 0 (max r r'))] with t ht p hp
    simp only [max_le_iff] at ht
    refine key ha₁ h.source_left h.agreesAlong_left.isPositive
      ((L.source_outgoing (.inr k)).ge (ht.1.trans_lt hp)) (hr p (ht.2.1.trans_lt hp)) ?_
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp] with x hx
    exact hr' x (ht.2.2.trans_lt hx)
  have h2 : ∀ᶠ t : ℝ in atTop, ∀ k (p : ℝ × (K k).Space), p.1 < -t → (SK k).IsFormNear X.frame
      (right ∘ (m₂.rightEnds.endAt (.inl k)).map) a.toFun p := eventually_all.2 fun k => by
    obtain ⟨r, hr⟩ := a₂.exists_incoming (.inr k)
    obtain ⟨r', hr'⟩ := m₂.exists_incoming (.inr k)
    filter_upwards [eventually_ge_atTop (max 0 (max r r'))] with t ht p hp
    simp only [max_le_iff] at ht
    refine key ha₂ h.source_right h.agreesAlong_right.isPositive
      ((R.source_incoming (.inr k)).ge (show p.1 < 0 by linarith)) (hr p (by linarith)) ?_
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hp] with x hx
    exact hr' x (lt_of_lt_of_le hx (neg_le_neg ht.2.2))
  obtain ⟨t, ht, h1, h2⟩ := ((eventually_ge_atTop 0).and (h1.and h2)).exists
  filter_upwards [hρ.eventually_gt_atTop (2 * (t + q + 6))] with i hi
  exact (hYc i).areGluedForms (hY i) a.isOrientingForm (m i).agreesAlong.isPositive.symm
    hJ.agreesAlong_left.isPositive hJ.agreesAlong_right.isPositive h.source_left h.source_right
      (hw i) (left.refl_trans ▸ hw₁.trans ha₁) (right.refl_trans ▸ hw₂.trans ha₂) ht h1 h2 hi

end Bordism

end FurtherProofs.Orbifold
