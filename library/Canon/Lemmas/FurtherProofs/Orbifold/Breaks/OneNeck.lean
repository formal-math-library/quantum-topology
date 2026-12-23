/-
Lower bounds of indices on four-dimensional orbifolds with a long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.CalmTimes
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.CalmTimes
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.HalvesBefore
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.NeckChain
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.LateFamily
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.NeckIndices

/-!
# Indices on long necks over orbifolds

On a sequence of four-dimensional orbifolds with longer and longer necks the sum of lower bounds of
the indices on both halves is a lower bound of the indices on the whole.  The charge of solutions
bounds their energy on the neck, so there are calm times in it.  A solution is cut into two
solutions at such a time.

## Main result

* `FurtherProofs.Orbifold.LongNeck.hasIndicesFrom_add`.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot (exists_quiet_time)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open QuaternionBundle QuaternionBundle.Ends

/-- Later times on two families of ends. -/
private theorem elim_add {κ κ' ι : Type*} (t : κ → ι → ℝ) (t' : κ' → ι → ℝ) (i : ι) (b : ℝ) :
    (fun k => Sum.elim t t' k i + b) = Sum.elim (fun k => t k i + b) fun k => t' k i + b :=
  Sum.comp_elim (fun f : ι → ℝ => f i + b) t t'

/-- Times on two families of ends. -/
private theorem elim_apply {κ κ' ι : Type*} (t : κ → ι → ℝ) (t' : κ' → ι → ℝ) (i : ι) :
    (fun k => Sum.elim t t' k i) = Sum.elim (t · i) (t' · i) :=
  Sum.comp_elim (fun f : ι → ℝ => f i) t t'

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {η κ κ' : Type*}
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}

section One

variable {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {A : M → FormSpace}

/-- The energy on an end before given times. -/
private theorem QuaternionBundle.Ends.integral_sliceEnergy_le {W : F.Ends N ε} {k : κ}
    (hA : F.IsConnection A) {D : ℝ × (N k).Slice → FormSpace}
    (hD : (N k).bundle.cylinder.IsConnection D)
    (hDA : ∀ p : ℝ × (N k).Slice, 1 ≤ ε k * p.1 → D =ᶠ[𝓝 p] A ∘ (W.endAt k).map) {t : κ → ℝ}
    (ht : ∀ k, 0 ≤ t k) {b C : ℝ} (hb : 1 ≤ b) (hbt : b ≤ t k) (hC : 0 ≤ C)
    (h : ∫⁻ x in W.before t ∩ {x | 0 < W.time x}, F.endDensity W.time A x ∂T.volume ≤
      ENNReal.ofReal C) : |∫ t in (ε k * 1)..(ε k * b), (N k).bundle.sliceEnergy D t| ≤ C := by
  refine (ENNReal.ofReal_le_ofReal_iff hC).1 ((W.ofReal_abs_integral_sliceEnergy hA hD zero_le_one
    hb fun p hp => hDA p hp.le).trans_le ((lintegral_mono_set ?_).trans h))
  rintro x ⟨⟨h2, h3⟩, h4⟩
  obtain ⟨p, hp, rfl⟩ := (W.endAt k).map.image_source_eq_target.ge h4
  have h5 : 0 < ε k * p.1 := ((W.endAt k).mem_source_map p).1 hp
  rw [W.time_map k h5] at h3
  exact ⟨(map_mem_before ht h5).2 (h3.trans hbt), zero_lt_one.trans h2⟩

/-- The charge of the connection `A` before the times `t` is at least `-C`, and it bounds the energy
on the ends. -/
private structure QuaternionBundle.Ends.IsBounded (W : F.Ends N ε) (A : M → FormSpace) (t : κ → ℝ)
    (C : ℝ) : Prop where
  nonneg : 0 ≤ W.chargeBefore A t + C
  energy_le : ∫⁻ x in W.before t ∩ {x | 0 < W.time x}, F.endDensity W.time A x ∂T.volume ≤
    ENNReal.ofReal (C * (W.chargeBefore A t + C))

/-- All solutions up to times after `C` are bounded. -/
private def QuaternionBundle.Ends.HasBound (W : F.Ends N ε) (P : Family F Unit) (C : ℝ) : Prop :=
  ∀ A, F.IsConnection A → ∀ t : κ → ℝ, (∀ k, C ≤ t k) →
    (∀ x ∈ W.before t, (P.problem fun _ _ => ()).equation ((), A) x = 0) → W.IsBounded A t C

variable {L : Type*} [TopologicalSpace L] [OrbifoldSpace I L] [MeasurableSpace L] [BorelSpace L]
  {R : Type*} [TopologicalSpace R] [OrbifoldSpace I R] [MeasurableSpace R] [BorelSpace R]
  {T' : MetricFrame I L 4} {T'' : MetricFrame I R 4} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {X : LongNeck T' s T'' s' T r}
  {B : L → FormSpace} {B' : R → FormSpace} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')}

omit [J.Boundaryless] in
/-- **Both halves are bounded**, cut at two times which add up to the length of the neck. -/
private theorem LongNeck.HasHalves.isBounded (hB : X.HasHalves F' F'' A B B')
    (hX : X.JoinsEnds F W' W'') (hW : X.HasOuterEnds W' W'' W) (hA : F.IsConnection A)
    {P : Family F Unit} {P' : Family F' Unit} {P'' : Family F'' Unit} {c C C' : ℝ} (hc : 1 ≤ c)
    (hP : X.IsHalfAt c P () P' ()) (hP' : X.swap.IsHalfAt c P () P'' ()) (hC0 : 0 ≤ C)
    (hC0' : 0 ≤ C') (hC : W'.HasBound P' C) (hC' : W''.HasBound P'' C') {t : κ → ℝ} {t' : κ' → ℝ}
    (ht : ∀ k, C ≤ t k) (ht' : ∀ k, C' ≤ t' k)
    (h0 : ∀ y ∈ W.before (Sum.elim t t'), (P.problem fun _ _ => ()).equation ((), A) y = 0)
    {a b : ℝ} (ha : c + 3 < a) (hb : c + 3 < b) (haC : C ≤ a) (hbC : C' ≤ b)
    (hab : a + b = 2 * r + 6) :
    W'.IsBounded B (Sum.elim (fun _ => a) t) C ∧
      W''.IsBounded B' (Sum.elim (fun _ => b) t') C' := by
  have h1 (k : κ) : 0 ≤ t k := hC0.trans (ht k)
  have h2 (k : κ') : 0 ≤ t' k := hC0'.trans (ht' k)
  refine ⟨hC B hB.isConnection_left _ (Sum.forall.2 ⟨fun _ => haC, ht⟩) fun x hx => ?_,
    hC' B' hB.isConnection_right _ (Sum.forall.2 ⟨fun _ => hbC, ht'⟩) fun x hx => ?_⟩
  · exact equation_left_eq_zero hX.isEndTime_left hX.isEndTime_right hW.apply_left hW.apply_right
      h1 h2 hX.isIdentification_left hA hB.eventuallyEq_left hP hB.isConnection_left hc
      (by linarith) h0 (fun _ => by linarith) (fun _ => by linarith) hx
  · exact equation_left_eq_zero (X := X.swap) (W := W.swap) hX.isEndTime_right hX.isEndTime_left
      hW.apply_right hW.apply_left h2 h1 hX.isIdentification_right hA hB.eventuallyEq_right hP'
      hB.isConnection_right hc (by linarith) (by rwa [before_swap]) (fun _ => by linarith)
      (fun _ => by linarith) hx

end One

variable {ι : Type*} {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, OrbifoldSpace I (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {F : ∀ i, QuaternionBundle (T i)}
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {P : ∀ i, Family (F i) Unit}
  {A : ∀ i, M i → FormSpace} {t : κ → ι → ℝ} {t' : κ' → ι → ℝ} {u : ∀ k, (N k).CriticalClass}
  {u' : ∀ k, (N' k).CriticalClass}

/-- Solutions up to late times, with the ends in the other order. -/
private theorem QuaternionBundle.Ends.IsPartial.swap {l : Filter ι}
    (h : IsPartial l W P A (Sum.elim t t') (Sum.rec u u')) :
    IsPartial l (fun i => (W i).swap) P A (Sum.elim t' t) (Sum.rec u' u) := by
  refine ⟨Sum.forall.2 (Sum.forall.1 h.tendsto).symm, h.isConnection, fun b => ?_,
    Sum.rec (fun k => h.isCalmAt (.inr k)) fun k => h.isCalmAt (.inl k)⟩
  refine (h.equation_eq_zero b).mono fun i h1 x hx => h1 x ?_
  rw [elim_add, before_swap] at hx
  rwa [elim_add]

variable [Finite κ] [Finite κ'] {L : ι → Type*} [∀ i, TopologicalSpace (L i)]
  [∀ i, OrbifoldSpace I (L i)] [∀ i, MeasurableSpace (L i)] [∀ i, BorelSpace (L i)] {R : ι → Type*}
  [∀ i, TopologicalSpace (R i)] [∀ i, OrbifoldSpace I (R i)] {T' : ∀ i, MetricFrame I (L i) 4}
  {T'' : ∀ i, MetricFrame I (R i) 4} {F' : ∀ i, QuaternionBundle (T' i)}
  {F'' : ∀ i, QuaternionBundle (T'' i)} {s : ∀ i, L i → ℝ} {s' : ∀ i, R i → ℝ} {r : ι → ℝ}
  {X : ∀ i, LongNeck (T' i) (s i) (T'' i) (s' i) (T i) (r i)} {P' : ∀ i, Family (F' i) Unit} {c : ℝ}
  {B : ∀ i, L i → FormSpace}

section Left

variable {l : Filter ι} {σ σ' : ℝ} {W' : ∀ i, (F' i).Ends (Sum.elim K N) (Sum.elim (fun _ => σ) ε)}
  {W'' : ∀ i, (F'' i).Ends (Sum.elim K N') (Sum.elim (fun _ => σ') ε')} (hr : Tendsto r l atTop)
  (hs : ∀ i, IsEndTime (fun k => ((W' i).toEnd (.inl k)).toEnd) (s i))
  (hs' : ∀ i, IsEndTime (fun k => ((W'' i).toEnd (.inl k)).toEnd) (s' i))
  (hW : ∀ i (k : κ) (p : ℝ × (N k).Slice), 0 < ε k * p.1 →
    ((W i).endAt (.inl k)).map p = (X i).left (((W' i).endAt (.inr k)).map p))
  (hW' : ∀ i (k : κ') (p : ℝ × (N' k).Slice), 0 < ε' k * p.1 →
    ((W i).endAt (.inr k)).map p = (X i).right (((W'' i).endAt (.inr k)).map p))
  (hI : ∀ i, (F' i).toMetricBundle.IsIdentification (F i).toMetricBundle (X i).left) (hc : 1 ≤ c)
  (hP : ∀ i, (X i).IsHalfAt c (P i) () (P' i) ())
  (h : IsPartial l W P A (Sum.elim t t') (Sum.rec u u')) (hB : ∀ i, (F' i).IsConnection (B i))
  (hAB : ∀ i x, s i x ≤ 2 * r i - 1 → B i =ᶠ[𝓝 x] A i ∘ (X i).left) {τ : ι → ℝ}
  (hτ : Tendsto τ l atTop) (hτr : ∀ b, ∀ᶠ i in l, τ i + b ≤ 2 * r i)
include hr hs hs' hW hW' hI hc hP h hB hAB hτ hτr

/-- **The equation on the left halves**, up to times in the neck. -/
private theorem QuaternionBundle.Ends.IsPartial.eventually_left (b : ℝ) :
    ∀ᶠ i in l, ∀ x ∈ (W' i).before fun k => Sum.elim (fun _ => τ) t k i + b,
      ((P' i).problem fun _ _ => ()).equation ((), B i) x = 0 := by
  have h1 (k : κ) := (h.tendsto (.inl k)).eventually_ge_atTop (-b)
  have h2 (k : κ') := (h.tendsto (.inr k)).eventually_ge_atTop (-b)
  filter_upwards [h.equation_eq_zero b, eventually_all.2 h1, eventually_all.2 h2, hτr (b + c),
    hτ.eventually_ge_atTop (-b), hr.eventually_gt_atTop c] with i h3 h4 h5 h6 h7 h8 x hx
  rw [elim_add] at h3 hx
  exact LongNeck.equation_left_eq_zero (hs i) (hs' i) (hW i) (hW' i)
    (fun k => neg_le_iff_add_nonneg.1 (h4 k)) (fun k => neg_le_iff_add_nonneg.1 (h5 k)) (hI i)
    (h.isConnection i) (hAB i) (hP i) (hB i) hc h8 h3 (fun _ => neg_le_iff_add_nonneg.1 h7)
    (fun _ => by linarith) hx

/-- **Solutions on the left halves**, which are cut off at calm times in the neck. -/
private theorem QuaternionBundle.Ends.IsPartial.left
    {D : ∀ k, ι → ℝ × (K k).Slice → FormSpace} {ξ : ∀ k, (K k).CriticalClass}
    (hD : ∀ k i, (K k).bundle.cylinder.IsConnection (D k i))
    (hDB : ∀ k i (p : ℝ × (K k).Slice), 1 ≤ σ * p.1 →
      D k i =ᶠ[𝓝 p] B i ∘ ((W' i).endAt (.inl k)).map)
    (hξ : ∀ k, (K k).IsCalmAt l (D k) (fun i => σ * τ i) (ξ k)) :
    IsPartial l W' P' B (Sum.elim (fun _ => τ) t) (Sum.rec ξ u) := by
  refine ⟨Sum.forall.2 ⟨fun _ => hτ, fun k => h.tendsto (.inl k)⟩, hB,
    h.eventually_left hr hs hs' hW hW' hI hc hP hB hAB hτ hτr,
    Sum.rec (fun k => ⟨D k, hD k, hDB k, hξ k⟩) fun k => ?_⟩
  obtain ⟨C, hC, hCA, h1⟩ := h.isCalmAt (.inl k)
  refine ⟨C, hC, fun i p hp => (hCA i p hp).trans ?_, h1⟩
  have h2 : 0 < ε k * p.1 := zero_lt_one.trans_le hp
  have h3 := ((W' i).endAt (.inr k)).map.continuousAt
    (((W' i).endAt (.inr k)).mem_source_map p |>.2 h2)
  have h4 := hAB i _ (((hs i).apply_inr k h2).trans_le (by linarith [(X i).pos]))
  filter_upwards [h3.eventually h4, (isOpen_lt continuous_const
    (continuous_const.mul continuous_fst)).mem_nhds h2] with q h5 h6
  exact (congrArg (A i) (hW i k q h6)).trans h5.symm

end Left

variable [∀ i, MeasurableSpace (R i)] [∀ i, BorelSpace (R i)] [Finite η] {l : Ultrafilter ι}
  {W' : ∀ i, (F' i).Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : ∀ i, (F'' i).Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {P'' : ∀ i, Family (F'' i) Unit} {B' : ∀ i, R i → FormSpace}

/-- **Calm times in the necks** cut solutions into solutions on both halves. -/
private theorem LongNeck.exists_isPartial (hr : Tendsto r l atTop)
    (hX : ∀ i, (X i).JoinsEnds (F i) (W' i) (W'' i))
    (hW : ∀ i, (X i).HasOuterEnds (W' i) (W'' i) (W i)) (hK : ∀ k, (K k).IsMorse)
    (hP : ∀ i, (P' i).IsCylindricalAfter (W' i) c) (hc1 : 1 ≤ c)
    (hc : ∀ i, (X i).IsHalfAt c (P i) () (P' i) ())
    (hc' : ∀ i, (X i).swap.IsHalfAt c (P i) () (P'' i) ())
    (h : IsPartial l W P A (Sum.elim t t') (Sum.rec u u'))
    (hB : ∀ i, (X i).HasHalves (F' i) (F'' i) (A i) (B i) (B' i)) {C : ℝ} (hC : 0 ≤ C)
    (hE : ∀ᶠ i in l, ∫⁻ x in (W' i).before (Sum.elim (fun _ => r i + 3) (t · i)) ∩
      {x | 0 < (W' i).time x}, (F' i).endDensity (W' i).time (B i) x ∂(T' i).volume ≤
        ENNReal.ofReal C) :
    ∃ (τ : ι → ℝ) (ξ : ∀ k, (K k).CriticalClass), Tendsto τ l atTop ∧
      (∀ b, ∀ᶠ i in l, τ i + b ≤ r i) ∧
        IsPartial l W' P' B (Sum.elim (fun _ => τ) t) (Sum.rec ξ u) ∧
          IsPartial l W'' P'' B' (Sum.elim (fun _ i => 2 * r i + 6 - τ i) t') (Sum.rec ξ u') := by
  have h1 (k : η) (i : ι) := (W' i).exists_isConnection (k := .inl k) (hB i).isConnection_left
  choose D hD hDB hDs using h1
  have h2 (k : η) (i : ι) := (W'' i).exists_isConnection (k := .inl k) (hB i).isConnection_right
  choose G hG hGB _ using h2
  have hDG (k : η) (i : ι) : (K k).AgreeOnNeck (2 * r i + 6) (D k i) (G k i) :=
    ⟨hD k i, hG k i, fun p hp => (hX i).eventuallyEq_comp_translate (hB i).eventuallyEq_left
      (hB i).eventuallyEq_right k (fun p hp => hDB k i p (by simpa using hp)) (hGB k i)
        ⟨hp.1, by linarith [hp.2]⟩⟩
  -- the times
  obtain ⟨τ, hτ, hτr, hq⟩ := exists_quiet_time l (fun k i => (hD k i).continuous_sliceEnergy)
    (fun k i t => sliceEnergy_nonneg _ _) hr (C := C) (by
      have h3 (k : κ) := (h.tendsto (.inl k)).eventually_ge_atTop 0
      filter_upwards [hE, hr.eventually_ge_atTop 0, eventually_all.2 h3] with i h3 h4 h5 k b hb hbr
      have h6 := (W' i).integral_sliceEnergy_le (k := .inl k) (hB i).isConnection_left (hD k i)
        (hDB k i) (Sum.forall.2 ⟨fun _ => add_nonneg h4 zero_le_three, h5⟩) hb
        (by linarith : b ≤ r i + 3) hC h3
      simpa using (le_abs_self _).trans h6)
  have hτr' (b : ℝ) : ∀ᶠ i in l, τ i + b ≤ 2 * r i := by
    filter_upwards [hτr b, hr.eventually_ge_atTop 0] with i h3 h4
    linarith
  -- the classes
  have h3 := h.eventually_left hr (fun i => (hX i).isEndTime_left) (fun i => (hX i).isEndTime_right)
    (fun i => (hW i).apply_left) (fun i => (hW i).apply_right)
    (fun i => (hX i).isIdentification_left) hc1 hc (fun i => (hB i).isConnection_left)
    (fun i => (hB i).eventuallyEq_left) hτ hτr' 1
  have h4 (k : κ) := (h.tendsto (.inl k)).eventually_ge_atTop (-1)
  have h5 (k : η) : ∃ ξ, (K k).IsCalmAt l (D k) τ ξ := by
    refine (hK k).exists_isCalmAt ?_ (hq k)
    filter_upwards [h3, hτ.eventually_gt_atTop (c + 1), eventually_all.2 h4] with i h3 h4 h5
    refine (hP i).isSolutionOn hc1 (hB i).isConnection_left (k := .inl k) (hD k i) (hDs k i)
      (fun t ht => show c < 1 * t by linarith [ht.1]) fun t ht y => h3 _ ((map_mem_before
        (Sum.forall.2 ⟨fun _ => ?_, fun k => neg_le_iff_add_nonneg.1 (h5 k)⟩) ?_).2 ?_)
    · show 0 ≤ τ i + 1
      linarith
    · show 0 < 1 * t
      linarith [ht.1]
    · show 1 * t ≤ τ i + 1
      linarith [ht.2]
  choose ξ hξ using h5
  refine ⟨τ, ξ, hτ, hτr, h.left hr (fun i => (hX i).isEndTime_left)
    (fun i => (hX i).isEndTime_right) (fun i => (hW i).apply_left) (fun i => (hW i).apply_right)
    (fun i => (hX i).isIdentification_left) hc1 hc (fun i => (hB i).isConnection_left)
    (fun i => (hB i).eventuallyEq_left) hτ hτr' hD hDB (by simpa using hξ),
    h.swap.left (X := fun i => (X i).swap) hr (fun i => (hX i).isEndTime_right)
    (fun i => (hX i).isEndTime_left) (fun i => (hW i).apply_right) (fun i => (hW i).apply_left)
    (fun i => (hX i).isIdentification_right) hc1 hc' (fun i => (hB i).isConnection_right)
    (fun i => (hB i).eventuallyEq_right) ?_ ?_ hG hGB fun k => SliceDatum.AgreeOnNeck.isCalmAt
      (hDG k) hτ (fun b => (hτr' b).mono fun i hi => by linarith) (hξ k)⟩
  · exact tendsto_atTop.2 fun b => (hτr' b).mono fun i hi => by linarith
  · exact fun b => (hτ.eventually_ge_atTop (b + 6)).mono fun i hi => by linarith

/-- **One long neck.**  On longer and longer necks the lower bounds of the indices on both halves
have a sum.  The halves may change. -/
theorem LongNeck.hasIndicesFrom_add [∀ i, T2Space (M i)] [∀ i, T2Space (L i)]
    [∀ i, T2Space (R i)] (hr : Tendsto r l atTop) (hX : ∀ i, (X i).JoinsEnds (F i) (W' i) (W'' i))
    (hW : ∀ i, (X i).HasOuterEnds (W' i) (W'' i) (W i)) (hK : ∀ k, (K k).IsMorse)
    (hN : ∀ k, (N k).IsMorse) (hN' : ∀ k, (N' k).IsMorse) (hP : ∀ i, (P i).IsAdapted (W i))
    (hP' : ∀ i, (P' i).IsCylindricalAfter (W' i) c)
    (hP'' : ∀ i, (P'' i).IsCylindricalAfter (W'' i) c)
    (hc : ∀ i, (X i).IsHalfAt c (P i) () (P' i) ())
    (hc' : ∀ i, (X i).swap.IsHalfAt c (P i) () (P'' i) ()) {m m' : ℝ}
    (h : HasIndicesFrom (l : Filter ι) W' P' m) (h' : HasIndicesFrom (l : Filter ι) W'' P'' m') :
    HasIndicesFrom (l : Filter ι) W P (m + m') := by
  have (i : ι) : SigmaCompactSpace (L i) := OrbifoldSpace.sigmaCompactSpace_quotient I (L i)
  have (i : ι) : SigmaCompactSpace (R i) := OrbifoldSpace.sigmaCompactSpace_quotient I (R i)
  wlog hc1 : 1 ≤ c generalizing c
  · exact this (fun i => (hP' i).mono (le_max_left c 1)) (fun i => (hP'' i).mono (le_max_left c 1))
      (fun i => (hc i).mono (le_max_left c 1)) (fun i => (hc' i).mono (le_max_left c 1))
      (le_max_right c 1)
  obtain ⟨C, hC, h1⟩ := h.exists_energy_le
  obtain ⟨C', hC', h1'⟩ := h'.exists_energy_le
  replace h1 : ∀ᶠ i in l, (W' i).HasBound (P' i) C := h1.mono fun i h1 A hA t ht h0 =>
    ⟨(h1 A hA t ht h0).1, (h1 A hA t ht h0).2⟩
  replace h1' : ∀ᶠ i in l, (W'' i).HasBound (P'' i) C' := h1'.mono fun i h1 A hA t ht h0 =>
    ⟨(h1 A hA t ht h0).1, (h1 A hA t ht h0).2⟩
  refine ⟨⟨C + C', add_nonneg hC hC', ?_⟩, ?_, ?_⟩
  · filter_upwards [h1, h1', hr.eventually_gt_atTop c, hr.eventually_ge_atTop C,
      hr.eventually_ge_atTop C'] with i h1 h1' h2 h3 h4 A hA t ht h0
    obtain ⟨t, t', rfl⟩ : ∃ t₁ t₂, t = Sum.elim t₁ t₂ := ⟨_, _, (Sum.elim_comp_inl_inr t).symm⟩
    obtain ⟨h5, h6⟩ : (∀ k, C + C' ≤ t k) ∧ ∀ k, C + C' ≤ t' k := Sum.forall.1 ht
    obtain ⟨B, B', hB⟩ := exists_hasHalves (hX i).isIdentification_left
      (hX i).isIdentification_right hA
    have ht0 (k : κ) : 0 ≤ t k := (add_nonneg hC hC').trans (h5 k)
    have ht0' (k : κ') : 0 ≤ t' k := (add_nonneg hC hC').trans (h6 k)
    obtain ⟨g1, g2⟩ := hB.isBounded (hX i) (hW i) hA hc1 (hc i) (hc' i) hC hC' h1 h1'
      (fun k => (le_add_of_nonneg_right hC').trans (h5 k))
      (fun k => (le_add_of_nonneg_left hC).trans (h6 k)) h0 (a := r i + 3) (b := r i + 3)
      (by linarith) (by linarith) (by linarith) (by linarith) (by ring)
    have g3 := lintegral_before_le (hX i) (hW i) hA hB ht0 ht0' (by linarith)
      (a := fun _ => r i + 3) (b := fun _ => r i + 3) (fun _ => by linarith) fun _ => by linarith
    rw [chargeBefore_eq_add (hX i) (hW i) hA hB ht0 ht0' (by linarith) (a := fun _ => r i + 3)
      (b := fun _ => r i + 3) (fun _ => by linarith) (fun _ => by linarith) fun _ => by ring]
    refine ⟨by linarith [g1.nonneg, g2.nonneg],
      g3.trans ((add_le_add g1.energy_le g2.energy_le).trans ?_)⟩
    rw [← ENNReal.ofReal_add (mul_nonneg hC g1.nonneg) (mul_nonneg hC' g2.nonneg)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [mul_nonneg hC g2.nonneg, mul_nonneg hC' g1.nonneg]
  · filter_upwards [h.eventually_innerPart_le, h'.eventually_innerPart_le,
      eventually_all.2 fun k => (K k).eventually_hasGap, eventually_all.2 fun k =>
        (N k).eventually_hasGap, eventually_all.2 fun k => (N' k).eventually_hasGap]
      with δ ⟨b, hb⟩ ⟨b', hb'⟩ h2 h3 h4
    exact ⟨b + b', fun i => (congrArg abs ((hX i).innerPart_eq_add (hW i) h2 h3 h4)).trans_le
      ((abs_add_le _ _).trans (add_le_add (hb i) (hb' i)))⟩
  intro A t u h0 ⟨q, hq⟩ c₀ h₀ δ hδ
  obtain ⟨t, t', rfl⟩ : ∃ t₁ t₂, t = Sum.elim t₁ t₂ := ⟨_, _, (Sum.elim_comp_inl_inr t).symm⟩
  obtain ⟨u, u', rfl⟩ : ∃ (u₁ : ∀ k, (N k).CriticalClass) (u₂ : ∀ k, (N' k).CriticalClass),
      u = Sum.rec u₁ u₂ := ⟨fun k => u (.inl k), fun k => u (.inr k),
    funext (Sum.rec (fun _ => rfl) fun _ => rfl)⟩
  choose B B' hB using fun i => exists_hasHalves (X := X i) (hX i).isIdentification_left
    (hX i).isIdentification_right (h0.isConnection i)
  -- the numbers
  have hS (N : SliceDatum J) : ∃ R, ∀ i, (N.cylinder.toEnd i).IsSliceTermAfter
      N.perturbation.toFun R :=
    ⟨0, fun i A _ t y _ => by rcases i with i | i <;> exact one_smul ℝ _⟩
  choose c₁ _ a₁ _ using fun i => (W' i).exists_hasIndices
    (Sum.rec (fun k => (hK k).isRegular) fun k => (hN k).isRegular)
    (hP' i).isCylindrical.isAdapted fun k => hS _
  choose c₂ _ a₂ _ using fun i => (W'' i).exists_hasIndices
    (Sum.rec (fun k => (hK k).isRegular) fun k => (hN' k).isRegular)
    (hP'' i).isCylindrical.isAdapted fun k => hS _
  -- both halves
  have key {a b : ι → ℝ} (ha : Tendsto a l atTop) (hb : Tendsto b l atTop)
      (hab : ∀ i, a i + b i = 2 * r i + 6) : ∀ᶠ i in l,
      (W' i).IsBounded (B i) (Sum.elim (fun _ => a i) (t · i)) C ∧
      (W'' i).IsBounded (B' i) (Sum.elim (fun _ => b i) (t' · i)) C' ∧
      (W i).chargeBefore (A i) (Sum.elim (t · i) (t' · i)) =
        (W' i).chargeBefore (B i) (Sum.elim (fun _ => a i) (t · i)) +
          (W'' i).chargeBefore (B' i) (Sum.elim (fun _ => b i) (t' · i)) := by
    have h2 (k : κ) := (h0.tendsto (.inl k)).eventually_ge_atTop C
    have h3 (k : κ') := (h0.tendsto (.inr k)).eventually_ge_atTop C'
    filter_upwards [h1, h1', eventually_all.2 h2, eventually_all.2 h3, h0.equation_eq_zero 0,
      ha.eventually_gt_atTop (c + 3), hb.eventually_gt_atTop (c + 3), ha.eventually_ge_atTop C,
      hb.eventually_ge_atTop C'] with i h1 h1' h2 h3 h4 h5 h6 h7 h8
    simp only [add_zero, elim_apply] at h4
    obtain ⟨g1, g2⟩ := (hB i).isBounded (hX i) (hW i) (h0.isConnection i) hc1 (hc i) (hc' i) hC hC'
      h1 h1' h2 h3 h4 h5 h6 h7 h8 (hab i)
    exact ⟨g1, g2, chargeBefore_eq_add (hX i) (hW i) (h0.isConnection i) (hB i)
      (fun k => hC.trans (h2 k)) (fun k => hC'.trans (h3 k)) (by linarith [hab i])
      (fun _ => by linarith) (fun _ => by linarith) fun _ => hab i⟩
  have hr3 : Tendsto (fun i => r i + 3) l atTop := tendsto_atTop_add_const_right _ _ hr
  simp only [elim_apply] at hq
  obtain ⟨τ, ξ, hτ, hτr, p₁, p₂⟩ := exists_isPartial hr hX hW hK hP' hc1 hc hc' h0 hB
    (C := C * (|q| + C' + C)) (by positivity) (by
      filter_upwards [key hr3 hr3 fun i => by ring, hq] with i ⟨h2, h3, h4⟩ h5
      exact h2.energy_le.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (by linarith [le_abs_self q, h3.nonneg]) hC)))
  have h2 := key hτ (b := fun i => 2 * r i + 6 - τ i) (tendsto_atTop.2 fun b => by
    filter_upwards [hτr b, hr.eventually_ge_atTop 0] with i h2 h3
    linarith) fun i => by ring
  have h3 := h.le p₁ ⟨q + C', by
    filter_upwards [h2, hq] with i ⟨_, h3, h4⟩ h5
    rw [elim_apply]
    linarith [h3.nonneg]⟩ a₁ (δ / 2) (half_pos hδ)
  have h4 := h'.le p₂ ⟨q + C, by
    filter_upwards [h2, hq] with i ⟨h3, _, h4⟩ h5
    rw [elim_apply]
    linarith [h3.nonneg]⟩ a₂ (δ / 2) (half_pos hδ)
  filter_upwards [h2, h3, h4] with i ⟨_, _, h5⟩ h3 h4
  rw [elim_apply] at h3 h4
  rw [elim_apply, h5, (hX i).eq_add_of_hasIndices (hW i) (fun k => (hK k).isRegular)
    (fun k => (hN k).isRegular) (fun k => (hN' k).isRegular) (hP i)
    (hP' i).isCylindrical.isAdapted (hP'' i).isCylindrical.isAdapted (h₀ i) (a₁ i) (a₂ i) ξ]
  linarith

end FurtherProofs.Orbifold
