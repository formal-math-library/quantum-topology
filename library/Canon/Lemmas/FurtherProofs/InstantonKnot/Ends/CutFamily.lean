/-
Families of connections on a four-manifold with ends, which are cut at quiet times.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.EndCut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.EndSlices

/-!
# Families which are cut at quiet times

The members of a family of connections on a four-manifold with ends solve the perturbed equation of
anti-self-duality near times which tend to infinity, and their energy there tends to zero.  Then
they are replaced by constant connections from these times on.  The limits at the ends are the same
for all members of a set of the given ultrafilter.

## Main definitions

* `FurtherProofs.InstantonKnot.IsQuietCut Φ τ Q l A t u A'`: from the times `t n` on the
  connections `A n` are replaced by `A' n`.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.exists_isQuietCut`: such connections exist.
* `FurtherProofs.InstantonKnot.IsQuietCut.mem_withLimits`: they have the given limits.
* `FurtherProofs.InstantonKnot.IsQuietCut.tendsto_energy`,
  `FurtherProofs.InstantonKnot.IsQuietCut.tendsto_charge`: after the cuts they have little energy
  and charge.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace selfDualForm)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {τ : M → ℝ} {Φ : κ → F.End J}
  {ι : Type*} {A : ι → M → FormSpace} {t : ι → ℝ} {Q : (M → FormSpace) → M → FormSpace} {R : ℝ}

/-- From the times `t n` on the connections `A n` are replaced by connections with the limits `u`,
which solve the equation with the term `Q` up to errors which tend to zero. -/
structure IsQuietCut (Φ : κ → F.End J) (τ : M → ℝ) (Q : (M → FormSpace) → M → FormSpace)
    (l : Filter ι) (A : ι → M → FormSpace) (t : ι → ℝ) (u : ∀ k, (Φ k).term.CriticalClass)
    (A' : ι → M → FormSpace) : Prop where
  isConnection (n : ι) : F.IsConnection (A' n)
  apply_eq {n : ι} {x : M} : τ x ≤ t n → A' n x = A n x
  isConstantAfter : ∀ᶠ n in l, ∀ k, (Φ k).IsConstantAfter (A' n) (u k) (t n + 1)
  norm_le {δ : ℝ} : 0 < δ → ∀ᶠ n in l, ∀ x, t n ≤ τ x →
    ‖selfDualForm (F.selfDualCurvature (A' n)) x + Q (A' n) x‖ ≤ δ ∧
      ∀ i, ‖F.curvature (A' n) 0 i x‖ ≤ δ
  exists_near {δ : ℝ} : 0 < δ → ∀ᶠ n in l, ∀ k s, t n ≤ (Φ k).toEnd.sign * s →
    ∃ X, (⟦X⟧ : (Φ k).term.CriticalClass) = u k ∧ ∃ g ∈ (Φ k).bundle.gaugeGroup, ∀ y,
      ‖(Φ k).bundle.gaugeTransform g ((Φ k).slice (A' n) s) y - X.1 y‖ ≤ δ
  /-- They are close to the limits some time after each time `a` from which on the connections `A n`
  solve the equation and have little energy. -/
  exists_isQuiet : ∃ ε : ℝ≥0, 0 < ε ∧ ∀ δ : ℝ≥0, 0 < δ → ∃ r : ℝ, ∀ᶠ n in l,
    ∀ (a : ℝ) (B : M → FormSpace), r ≤ a →
      (∀ x, a < τ x → τ x ≤ t n → selfDualForm (F.selfDualCurvature (A n)) x + Q (A n) x = 0) →
      ∫⁻ x in {x | a < τ x ∧ τ x ≤ t n}, F.endDensity τ (A n) x ∂T.volume ≤ ε →
      IsEndModel Φ u B → F.IsQuiet {B} (A' n) {x | a + r < τ x} δ

/-- Properties which hold eventually also hold along a family of numbers which tends to infinity. -/
private theorem exists_tendsto_eventually {l : Filter ι} (ht : Tendsto t l atTop)
    {W : ℕ → ι → Prop} (hW : ∀ m, ∀ᶠ n in l, W m n) :
    ∃ m : ι → ℕ, Tendsto m l atTop ∧ ∀ᶠ n in l, W (m n) n := by
  classical
  have h1 (m : ℕ) : ∀ᶠ n in l, m ≤ ⌊t n⌋₊ :=
    (tendsto_nat_floor_atTop.comp ht).eventually_ge_atTop m
  refine ⟨fun n => Nat.findGreatest (W · n) ⌊t n⌋₊, tendsto_atTop.2 fun m => ?_, ?_⟩
  · filter_upwards [h1 m, hW m] with n hn hn' using Nat.le_findGreatest hn hn'
  · filter_upwards [h1 0, hW 0] with n hn hn' using Nat.findGreatest_spec (P := (W · n)) hn hn'

omit [J.Boundaryless] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M] in
/-- The slices of a transform by a gauge transformation which is defined near the slice. -/
theorem QuaternionBundle.End.slice_gaugeTransform_of_forall (e : F.End J) {w : M → ℍ[ℝ]} {s : ℝ}
    (hs : 0 < e.toEnd.sign * s) (hw : ∀ y, F.IsSmoothAt w (e.toEnd.map (s, y)) ∧
      ‖w (e.toEnd.map (s, y))‖ = 1) : (fun y => w (e.toEnd.map (s, y))) ∈ e.bundle.gaugeGroup ∧
        ∀ A : M → FormSpace, e.slice (F.gaugeTransform w A) s =
          e.bundle.gaugeTransform (fun y => w (e.toEnd.map (s, y))) (e.slice A s) := by
  have hp (y : e.toEnd.Slice) := (e.toEnd.mem_source_map (s, y)).2 hs
  have hws (y : e.toEnd.Slice) := (e.isIdentification.isSmoothAt_comp_iff (hp y)).2 (hw y).1
  refine ⟨⟨MetricBundle.isSmooth_slice_of_isSmoothAt hws, fun y => (hw y).2⟩,
    fun A => funext fun y => PiLp.ext fun i => ?_⟩
  refine congrArg (fun v => (w (e.toEnd.map (s, y)))⁻¹ * A (e.toEnd.map (s, y)) i.succ *
    w (e.toEnd.map (s, y)) + (w (e.toEnd.map (s, y)))⁻¹ * v) ?_
  rw [← e.isIdentification.deriv_comp (hp y) (hw y).1.isDiffAt]
  exact MetricBundle.cylinder_deriv_succ (hws y).isDiffAt i

omit [J.Boundaryless] [I.Boundaryless] in
/-- The slices of a connection which is close to a constant one. -/
theorem IsEndModel.exists_near {u : ∀ k, (Φ k).term.CriticalClass} {A B : M → FormSpace} {U : Set M}
    {δ : ℝ≥0} (hB : IsEndModel Φ u B) (h : F.IsQuiet {B} A U δ) {k : κ} {s : ℝ}
    (hs : 1 < (Φ k).toEnd.sign * s) (hU : ∀ y, (Φ k).toEnd.map (s, y) ∈ U) :
    ∃ g ∈ (Φ k).bundle.gaugeGroup, ∀ y,
      ‖(Φ k).bundle.gaugeTransform g ((Φ k).slice A s) y - (u k).out.1 y‖ ≤ δ := by
  obtain ⟨_, rfl, w, hw, -⟩ := h
  obtain ⟨hg, hgA⟩ := (Φ k).slice_gaugeTransform_of_forall (one_pos.trans hs) fun y =>
    ⟨(hw _ (hU y)).1, (hw _ (hU y)).2.1⟩
  refine ⟨_, hg, fun y => ?_⟩
  have h1 := (norm_tailForm_le (F.gaugeTransform w A ((Φ k).toEnd.map (s, y)) -
    liftForm ((u k).out.1 y))).trans ((congrArg (fun v => ‖_ - v‖) (hB k s y hs)).symm.trans_le
      (hw _ (hU y)).2.2)
  rw [map_sub] at h1
  rw [← hgA A]
  exact h1

variable [Finite κ] [∀ k, ConnectedSpace (Φ k).toEnd.Slice]

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [Finite κ] [∀ k, ConnectedSpace (Φ k).toEnd.Slice] in
/-- There are connections with given constant values on the ends. -/
theorem exists_isEndModel (hΦ : IsEndSystem τ fun k => (Φ k).toEnd)
    (x : ∀ k, (Φ k).term.CriticalClass) : ∃ B, F.IsConnection B ∧ IsEndModel Φ x B :=
  exists_isConnection_eq hΦ fun k => (x k).out.2.1

/-- **Families are cut at quiet times.**  Near the times `t n` the connections `A n` solve the
equation with less and less energy.  Then they are replaced by constant ones from these times on. -/
theorem IsEndSystem.exists_isQuietCut (hΦ : IsEndSystem τ fun k => (Φ k).toEnd)
    (hS : ∀ k, (Φ k).term.IsRegular) (hQ : ∀ k, (Φ k).IsSliceTermAfter Q R) {l : Ultrafilter ι}
    (hA : ∀ n, F.IsConnection (A n)) (ht : Tendsto t l atTop)
    (h0 : ∀ r, ∀ᶠ n in l, ∀ x, |τ x - t n| < r →
      selfDualForm (F.selfDualCurvature (A n)) x + Q (A n) x = 0)
    (hE : ∀ r, Tendsto (fun n => ∫⁻ x in {x | |τ x - t n| < r}, F.endDensity τ (A n) x ∂T.volume) l
      (𝓝 0)) : ∃ u A', IsQuietCut Φ τ Q l A t u A' := by
  classical
  have (k : κ) : Finite (Φ k).term.CriticalClass := (Φ k).term.finite_criticalClass (hS k)
  obtain ⟨ε, hε, r, hr, h⟩ := hΦ.exists_endCut hS
  -- the windows around the times
  set η : ℕ → ℝ≥0 := fun m => (1 / 2) ^ m
  have hη0 (m : ℕ) : 0 < η m := by positivity
  have hη : Tendsto η atTop (𝓝 0) := NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (by rw [← NNReal.coe_lt_coe]; norm_num)
  set ρ : ℕ → ℝ := fun m => r (η m) + m
  set W : ℕ → ι → Prop := fun m n => max R 0 + ρ m + 2 ≤ t n ∧ (∀ x, |τ x - t n| < ρ m + 2 →
    selfDualForm (F.selfDualCurvature (A n)) x + Q (A n) x = 0) ∧
      ∫⁻ x in {x | |τ x - t n| < ρ m + 2}, F.endDensity τ (A n) x ∂T.volume ≤ (ε / 2 : ℝ≥0)
  obtain ⟨m, hm, hW⟩ := exists_tendsto_eventually (W := W) ht fun m =>
    (ht.eventually_ge_atTop _).and ((h0 _).and ((hE _).eventually_le_const
      (ENNReal.coe_pos.2 (half_pos hε))))
  -- the first times from which on the connections are solutions with little energy
  set P : ι → ℕ → Prop := fun n a => R ≤ a ∧ a + ρ (m n) ≤ t n ∧ (∀ x, a < τ x →
    τ x < t n + ρ (m n) → selfDualForm (F.selfDualCurvature (A n)) x + Q (A n) x = 0) ∧
      ∫⁻ x in {x | a < τ x ∧ τ x < t n + ρ (m n)}, F.endDensity τ (A n) x ∂T.volume ≤ ε
  have hρ (n : ι) : r (η (m n)) + m n = ρ (m n) := rfl
  have hρ3 (n : ι) : 3 + (m n : ℝ) ≤ ρ (m n) := add_le_add (hr _) le_rfl
  have key (n : ι) : ∃ A', F.IsConnection A' ∧ (∀ x, τ x ≤ t n → A' x = A n x) ∧ ((∃ a, P n a) →
      ∃ x : ∀ k, (Φ k).term.CriticalClass, (∀ k, (Φ k).IsConstantAfter A' (x k) (t n + 1)) ∧
        (∀ y, t n ≤ τ y → ‖selfDualForm (F.selfDualCurvature A') y + Q A' y‖ ≤ η (m n) ∧
          ∀ i, ‖F.curvature A' 0 i y‖ ≤ η (m n)) ∧ ∀ (δ : ℝ≥0) (B : M → FormSpace) (a : ℕ),
            η (m n) ≤ δ → IsEndModel Φ x B → P n a → F.IsQuiet {B} A' {y | a + r δ < τ y} δ) := by
    by_cases hP : ∃ a, P n a
    · obtain ⟨h1, h2, h3, h4⟩ := Nat.find_spec hP
      have h5 := (m n).cast_nonneg (α := ℝ)
      obtain ⟨A', x, hA', hA'A, hA'x, hn, hq⟩ := h (η (m n)) (hη0 _) Q (A n) (Nat.find hP) (t n)
        (hA n) (fun k B hB s y hs => hQ k B hB s y (h1.trans_lt hs)) (Nat.cast_nonneg _)
        (by linarith [hρ n]) (fun y hy hy' => h3 y hy (by linarith [hρ n]))
        (by
          refine (lintegral_mono_set fun y hy => ?_).trans h4
          exact ⟨hy.1, by linarith [hy.2, hρ n]⟩)
      refine ⟨A', hA', hA'A, fun _ => ⟨x, hA'x, hn, fun δ B a hδ hB ha => ?_⟩⟩
      refine (hq δ B hδ hB).mono (fun y hy => ?_) le_rfl
      have h6 : (Nat.find hP : ℝ) ≤ a := Nat.cast_le.2 (Nat.find_min' hP ha)
      exact (add_le_add h6 le_rfl).trans_lt hy
    · exact ⟨A n, hA n, fun _ _ => rfl, fun h => absurd h hP⟩
  -- the first times are small
  have hPa {n : ι} (hn : W (m n) n) {a : ℝ} (ha : max R 0 ≤ a) (h1 : ∀ x, a < τ x → τ x ≤ t n →
        selfDualForm (F.selfDualCurvature (A n)) x + Q (A n) x = 0)
      (h2 : ∫⁻ x in {x | a < τ x ∧ τ x ≤ t n}, F.endDensity τ (A n) x ∂T.volume ≤
        (ε / 2 : ℝ≥0)) : ∃ b : ℕ, (b : ℝ) ≤ a + 1 ∧ b + ρ (m n) ≤ t n ∧ P n b := by
    obtain ⟨haR, ha0⟩ := max_le_iff.1 ha
    set c := min a (t n - ρ (m n) - 1)
    have hc : max R 0 ≤ c := le_min ha (by linarith [hn.1])
    have hc1 := Nat.ceil_lt_add_one ((le_max_right R 0).trans hc)
    have hc2 := Nat.le_ceil c
    have hb : (⌈c⌉₊ : ℝ) + ρ (m n) ≤ t n := by linarith [min_le_right a (t n - ρ (m n) - 1)]
    have hx (x : M) (hx : ⌈c⌉₊ < τ x) (hx' : τ x < t n + ρ (m n)) :
        (a < τ x ∧ τ x ≤ t n) ∨ |τ x - t n| < ρ (m n) + 2 := by
      rcases min_lt_iff.1 (hc2.trans_lt hx) with h3 | h3
      · rcases le_or_gt (τ x) (t n) with h4 | h4
        · exact .inl ⟨h3, h4⟩
        · exact .inr (abs_lt.2 ⟨by linarith, by linarith⟩)
      · exact .inr (abs_lt.2 ⟨by linarith, by linarith⟩)
    refine ⟨⌈c⌉₊, by linarith [min_le_left a (t n - ρ (m n) - 1)], hb,
      ((le_max_left R 0).trans hc).trans hc2, hb, fun x h3 h4 => ?_, ?_⟩
    · exact (hx x h3 h4).elim (fun h => h1 x h.1 h.2) (hn.2.1 x)
    · refine (lintegral_mono_set (t := {x | a < τ x ∧ τ x ≤ t n} ∪ {x | |τ x - t n| < ρ (m n) + 2})
        fun x h => hx x h.1 h.2).trans ((lintegral_union_le _ _ _).trans ((add_le_add h2
          hn.2.2).trans_eq ?_))
      rw [← ENNReal.coe_add, add_halves]
  choose A' hA' hA'A hA'P using key
  have hP0 {n : ι} (hn : W (m n) n) : ∃ b : ℕ, b + ρ (m n) ≤ t n ∧ P n b := by
    have h1 (x : M) (hx : t n - ρ (m n) - 1 < τ x ∧ τ x ≤ t n) : |τ x - t n| < ρ (m n) + 2 :=
      abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2, hρ3 n, (m n).cast_nonneg (α := ℝ)]⟩
    obtain ⟨b, -, hb⟩ := hPa hn (a := t n - ρ (m n) - 1) (by linarith [hn.1])
      (fun x hx hx' => hn.2.1 x (h1 x ⟨hx, hx'⟩)) ((lintegral_mono_set h1).trans hn.2.2)
    exact ⟨b, hb⟩
  obtain ⟨u, hu⟩ := Ultrafilter.eventually_exists_iff.1 (hW.mono fun n hn =>
    hA'P n ((hP0 hn).imp fun _ h => h.2))
  have hηδ {δ : ℝ≥0} (hδ : 0 < δ) : ∀ᶠ n in l, η (m n) ≤ δ :=
    (hη.comp hm).eventually_le_const hδ
  refine ⟨u, A', hA', hA'A _ _, hu.mono fun n hn => hn.1, fun {δ} hδ => ?_, fun {δ} hδ => ?_,
    ε / 2, half_pos hε, fun δ hδ => ⟨max (max R 0) (r δ + 1), ?_⟩⟩
  · filter_upwards [hu, hηδ (Real.toNNReal_pos.2 hδ)] with n hn hn' x hx
    have h1 : (η (m n) : ℝ) ≤ δ := by
      rw [← Real.coe_toNNReal δ hδ.le]
      exact hn'
    exact ⟨(hn.2.1 x hx).1.trans h1, fun i => ((hn.2.1 x hx).2 i).trans h1⟩
  · obtain ⟨B, -, hB⟩ := exists_isEndModel hΦ u
    filter_upwards [hu, hηδ (Real.toNNReal_pos.2 hδ), hW, (tendsto_natCast_atTop_atTop.comp
      hm).eventually_ge_atTop (r δ.toNNReal)] with n hn hn' hW' hm' k s hs
    obtain ⟨b, hb, hPb⟩ := hP0 hW'
    have hm'' : r δ.toNNReal ≤ m n := hm'
    have h1 := hρ3 n
    have h2 : 1 < (Φ k).toEnd.sign * s := by
      linarith [hW'.1, le_max_right R 0, (m n).cast_nonneg (α := ℝ)]
    obtain ⟨g, hg, hgX⟩ := hB.exists_near (hn.2.2 _ B b hn' hB hPb) h2 fun y => by
      rw [mem_ofPred_eq, hΦ.apply_map k _ (((Φ k).toEnd.mem_source_map _).2 (one_pos.trans h2))]
      linarith
    exact ⟨(u k).out, (u k).out_eq, g, hg, fun y => (hgX y).trans_eq (Real.coe_toNNReal δ hδ.le)⟩
  · filter_upwards [hu, hηδ hδ, hW] with n hn hn' hW' a B ha h1 h2 hB
    obtain ⟨b, hba, -, hb⟩ := hPa hW' ((le_max_left _ _).trans ha) h1 h2
    refine (hn.2.2 δ B b hn' hB hb).mono (fun x hx => ?_) le_rfl
    have h3 : b + r δ ≤ a + max (max R 0) (r δ + 1) := by
      linarith [le_max_right (max R 0) (r δ + 1)]
    exact h3.trans_lt hx

omit [I.Boundaryless] [∀ k, ConnectedSpace (Φ k).toEnd.Slice] in
/-- Norms of functions which tend to zero and vanish some time after the cuts. -/
private theorem tendsto_eLpNorm_of_le {V : Type*} [NormedAddCommGroup V] {l : Filter ι}
    (hΦ : IsEndSystem τ fun k => (Φ k).toEnd) (ht : Tendsto t l atTop) {f : ι → M → V}
    (h0 : ∀ᶠ n in l, ∀ x, t n + 1 < τ x → f n x = 0)
    (hf : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in l, ∀ x, t n ≤ τ x → ‖f n x‖ ≤ δ) (p : ℝ≥0∞) :
    Tendsto (fun n => eLpNorm (f n) p (T.volume.restrict {x | t n ≤ τ x})) l (𝓝 0) := by
  have hτ := hΦ.contMDiff.continuous
  obtain ⟨V, hV⟩ := hΦ.exists_volume_Icc_le
  have hV' : (V : ℝ≥0∞) ^ p.toReal⁻¹ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simp)
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_nnreal_pos_mul_lt hV' hε.ne'
  filter_upwards [h0, hf δ hδ, ht.eventually_gt_atTop 0] with n hn hn' ht'
  have h1 : MeasurableSet {x | τ x ≤ t n + 1} := (isClosed_le hτ continuous_const).measurableSet
  have h2 : MeasurableSet {x | t n ≤ τ x} := (isClosed_le continuous_const hτ).measurableSet
  rw [← eLpNorm_restrict_eq_of_support_subset (s := {x | τ x ≤ t n + 1}) fun x hx =>
    not_lt.1 fun h => hx (hn x h), Measure.restrict_restrict h1]
  refine (eLpNorm_le_of_ae_enorm_bound (C := δ) ((ae_restrict_mem (h1.inter h2)).mono
    fun x hx => ?_)).trans (le_trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow ?_
      (by positivity))) hδε.le)
  · exact enorm_le_coe.2 (hn' x hx.2)
  · rw [Measure.restrict_apply_univ]
    refine (measure_mono fun x hx => ?_).trans ((hV (t n) (t n + 1)).trans_eq (by simp))
    exact ⟨ht'.trans_le hx.2, hx.2, hx.1⟩

namespace IsQuietCut

variable {l : Filter ι} {u : ∀ k, (Φ k).term.CriticalClass} {A' : ι → M → FormSpace}

omit [J.Boundaryless] [I.Boundaryless] [Finite κ] [∀ k, ConnectedSpace (Φ k).toEnd.Slice] in
/-- **The connections have the given limits.** -/
theorem mem_withLimits (h : IsQuietCut Φ τ Q l A t u A') : ∀ᶠ n in l, A' n ∈ withLimits Φ u :=
  h.isConstantAfter.mono fun n hn =>
    ⟨A' n, t n + 1, h.isConnection n, .of_isNear ⟨by simp, 0, by simp⟩, hn⟩

variable (h : IsQuietCut Φ τ Q l A t u A') (hΦ : IsEndSystem τ fun k => (Φ k).toEnd)
  (hQ : ∀ k, (Φ k).IsSliceTermAfter Q R) (ht : Tendsto t l atTop)
include h hΦ hQ ht

omit [Finite κ] [∀ k, ConnectedSpace (Φ k).toEnd.Slice] in
/-- Some time after the cuts the connections are solutions without energy. -/
private theorem eventually_eq_zero : ∀ᶠ n in l, ∀ x, t n + 1 < τ x →
    selfDualForm (F.selfDualCurvature (A' n)) x + Q (A' n) x = 0 ∧
      ∀ i, F.curvature (A' n) 0 i x = 0 := by
  filter_upwards [h.isConstantAfter, ht.eventually_ge_atTop (max R 0)] with n hn ht' x hx
  obtain ⟨hR, h0⟩ := max_le_iff.1 ht'
  obtain ⟨k, p, hp, rfl⟩ := hΦ.exists_map_eq (x := x) (by linarith)
  rw [hΦ.apply_map k p hp] at hx
  exact (hn k).equation_eq_zero (hQ k) (h.isConnection n) hx (by linarith) (by linarith)

omit [Finite κ] [∀ k, ConnectedSpace (Φ k).toEnd.Slice] in
/-- **The equation** holds some time after the cuts. -/
theorem equation_eq_zero : ∀ᶠ n in l, ∀ x, t n + 1 < τ x →
    selfDualForm (F.selfDualCurvature (A' n)) x + Q (A' n) x = 0 :=
  (h.eventually_eq_zero hΦ hQ ht).mono fun _ hn x hx => (hn x hx).1

omit [∀ k, ConnectedSpace (Φ k).toEnd.Slice] in
/-- **The errors of the equation** after the cuts tend to zero. -/
theorem tendsto_eLpNorm (p : ℝ≥0∞) : Tendsto (fun n => eLpNorm (fun x =>
    selfDualForm (F.selfDualCurvature (A' n)) x + Q (A' n) x) p (T.volume.restrict {x | t n ≤ τ x}))
    l (𝓝 0) :=
  tendsto_eLpNorm_of_le hΦ ht (h.equation_eq_zero hΦ hQ ht)
    (fun _ hδ => (h.norm_le hδ).mono fun _ hn x hx => (hn x hx).1) p

omit [∀ k, ConnectedSpace (Φ k).toEnd.Slice] in
/-- **The energy** after the cuts tends to zero. -/
theorem tendsto_energy : Tendsto (fun n => ∫⁻ x in {x | t n ≤ τ x}, F.endDensity τ (A' n) x
    ∂T.volume) l (𝓝 0) := by
  have h1 := tendsto_eLpNorm_of_le hΦ ht
    (f := fun n x => ∑ i : Fin 3, ‖F.curvature (A' n) 0 i.succ x‖ ^ 2)
    ((h.eventually_eq_zero hΦ hQ ht).mono fun n hn x hx => by simp [(hn x hx).2]) (fun δ hδ => ?_) 1
  · refine h1.congr' ?_
    filter_upwards [ht.eventually_gt_atTop 0] with n hn
    rw [eLpNorm_one_eq_lintegral_enorm]
    refine setLIntegral_congr_fun (isClosed_le continuous_const
      hΦ.contMDiff.continuous).measurableSet fun x hx => ?_
    have h2 : 0 < τ x := hn.trans_le hx
    simp only [endDensity, if_pos h2]
    exact Real.enorm_of_nonneg (by positivity)
  · filter_upwards [h.norm_le (lt_min one_pos (div_pos hδ three_pos))] with n hn x hx
    rw [Real.norm_of_nonneg (by positivity)]
    refine (Finset.sum_le_sum (g := fun _ => δ / 3) fun i _ => ?_).trans_eq (by simp; ring)
    have h2 := (hn x hx).2 i.succ
    have h3 := h2.trans (min_le_left _ _)
    nlinarith [h2.trans (min_le_right _ _), norm_nonneg (F.curvature (A' n) 0 i.succ x)]

omit [∀ k, ConnectedSpace (Φ k).toEnd.Slice] in
/-- **The charge** after the cuts tends to zero. -/
theorem tendsto_charge : Tendsto (fun n => ∫⁻ x in {x | t n ≤ τ x}, ‖F.chargeDensity (A' n) x‖ₑ
    ∂T.volume) l (𝓝 0) := by
  simp only [← eLpNorm_one_eq_lintegral_enorm]
  refine tendsto_eLpNorm_of_le hΦ ht ((h.eventually_eq_zero hΦ hQ ht).mono fun n hn x hx => by
    simp [chargeDensity, (hn x hx).2]) (fun δ hδ => ?_) 1
  obtain ⟨D, hD⟩ := (finite_range fun k => (Φ k).term.bound).bddAbove
  set m : ℝ := δ / (3 * (2 + D))
  have hm : 3 * (m * (2 + D)) = δ := by
    show 3 * (δ / (3 * (2 + D)) * (2 + D)) = δ
    field_simp
  filter_upwards [h.norm_le (lt_min one_pos (by positivity : 0 < m)),
    ht.eventually_gt_atTop (max R 0)] with n hn ht' x hx
  obtain ⟨hR, h0⟩ := max_lt_iff.1 ht'
  obtain ⟨h1, h2⟩ := hn x hx
  have hQD : ‖Q (A' n) x‖ ≤ D := by
    obtain ⟨k, p, hp, rfl⟩ := hΦ.exists_map_eq (h0.trans_le hx)
    rw [hΦ.apply_map k p hp] at hx
    rw [hQ k _ (h.isConnection n) p.1 p.2 (hR.trans_le hx), norm_liftForm]
    have h3 := (Φ k).term.enorm_le p.2 ((Φ k).isConnection_slice (h.isConnection n)
      (h0.trans_le hx))
    exact (enorm_le_coe.1 h3).trans (hD (mem_range_self k))
  have h3 (i : Fin 3) : ‖F.curvature (A' n) (i + 1).succ (i + 2).succ x‖ ≤ 2 + D := by
    have h4 : F.curvature (A' n) (i + 1).succ (i + 2).succ x =
        (selfDualForm (F.selfDualCurvature (A' n)) x + Q (A' n) x) i.succ -
          (Q (A' n) x i.succ + F.curvature (A' n) 0 i.succ x) := by
      have h5 : selfDualForm (F.selfDualCurvature (A' n)) x i.succ = F.curvature (A' n) 0 i.succ x +
        F.curvature (A' n) (i + 1).succ (i + 2).succ x := rfl
      rw [PiLp.add_apply, h5]
      abel
    rw [h4]
    have h5 := (norm_sub_le _ _).trans (add_le_add (((PiLp.norm_apply_le _ i.succ).trans h1).trans
      (min_le_left _ _)) ((norm_add_le _ _).trans (add_le_add ((PiLp.norm_apply_le _ i.succ).trans
        hQD) ((h2 i.succ).trans (min_le_left _ _)))))
    linarith
  refine (norm_neg _).trans_le ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
    (norm_inner_le_norm _ _).trans (mul_le_mul ((h2 i.succ).trans (min_le_right _ _)) (h3 i)
      (norm_nonneg _) (by positivity))).trans_eq ?_))
  rw [← hm]
  simp

end IsQuietCut

end FurtherProofs.InstantonKnot
