/-
Gauge transformations and distances of pairs on long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.BoundedCalculus
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.JetBound
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.OfDimension
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Decaying
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.MatchedPairs
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.Within
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.CircleProduct
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.DistanceGauge

/-!
# Distances of gauge transforms

A gauge transformation whose form is bounded with its derivative changes the distance of two pairs
in the norm of `L²_2` at most by a factor.  Gauge transformations between matched pairs on the
halves of a long neck are of this kind, with one bound for all lengths of the neck.  So pairs near a
glued pair are carried to pairs near each other glued pair of its class.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.norm_pairSecondJets_le`: products with bounded
  sections.
* `FurtherProofs.MonopoleKnot.SpincBundle.IsWithin.gauge`: distances of gauge transforms.
* `FurtherProofs.MonopoleKnot.IsMatched.exists_isWithin_glue`: pairs near a glued pair.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Manifold Filter MonopoleFloer WithLp

noncomputable section

namespace FurtherProofs

namespace InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {V'' : Type*} [NormedAddCommGroup V''] [InnerProductSpace ℝ V''] [FiniteDimensional ℝ V'']
  {F : MetricBundle T V} {F' : MetricBundle T V'} {F'' : MetricBundle T V''} {b c : ℝ≥0}

/-- **The norm of the product with a bounded section** in `L²_2`. -/
theorem norm_pairSecondJets_le {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''} (hB : IsParallelPairing F F' F'' B)
    (h : ∀ p q, ‖B p q‖ ≤ b * ‖p‖ * ‖q‖) {a : M → V} (ha : F.IsBounded a)
    (ha' : F.forms.IsBounded (F.gradient a))
    (hc : ∀ x, ‖a x‖ ≤ c ∧ ‖F.gradient a x‖ ≤ c ∧ ‖F.forms.gradient (F.gradient a) x‖ ≤ c)
    (J : F'.secondJets) : ‖pairSecondJets hB ha ha' J‖ ≤ 9 * (b * c) * ‖J‖ := by
  have h1 := norm_pairJets_le hB h ha (fun x => ⟨(hc x).1, (hc x).2.1⟩) (F'.toJet J)
  have h2 := norm_pairJets_le hB.forms (b := b) (fun p q =>
    norm_mapForm_le_mul (by positivity) (h p) q) ha (fun x => ⟨(hc x).1, (hc x).2.1⟩)
      (F'.gradientJet J)
  have h3 := norm_pairJets_le hB.flip.forms.flip (b := b) (fun p q =>
    (norm_mapForm_le_mul (L := B.flip q) (c := b * ‖q‖) (by positivity) (fun p =>
      (h p q).trans_eq (mul_right_comm _ _ _)) p).trans_eq (mul_right_comm _ _ _)) ha'
        (fun x => (hc x).2) (F'.toJet J)
  have h4 : ‖F'.toJet J‖ ≤ ‖J‖ := WithLp.norm_fst_le _ J.1
  have h5 : ‖F'.gradientJet J‖ ≤ ‖J‖ := WithLp.norm_snd_le _ J.1
  have h6 : ‖pairSecondJets hB ha ha' J‖ ≤ ‖pairJets hB ha (F'.toJet J)‖ +
      (‖pairJets hB.forms ha (F'.gradientJet J)‖ +
        ‖pairJets hB.flip.forms.flip ha' (F'.toJet J)‖) :=
    (norm_le_norm_fst_add_norm_snd (pairSecondJet B ha ha' J.1)).trans
      (add_le_add le_rfl (norm_add_le _ _))
  refine h6.trans ?_
  have h7 : (0 : ℝ) ≤ b * c := by positivity
  nlinarith

end InstantonKnot.MetricBundle

namespace MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4}

private theorem norm_phasePair_le (z : ℂ) (p : PairSpace) :
    ‖phasePair z p‖ ≤ (1 : ℝ≥0) * ‖z‖ * ‖p‖ := by
  refine (norm_toLp_snd 2 _ _ (phase z p.snd)).trans_le ?_
  rw [norm_phase, NNReal.coe_one, one_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (WithLp.norm_snd_le _ p) (norm_nonneg z)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
private theorem gauge_sub_gauge (g : M → ℂ) (v w : M → PairSpace) (x : M) :
    gauge T g v x - gauge T g w x = v x - w x + phasePair (g x - 1) (v x - w x) := by
  rw [add_phasePair]
  exact ofLp_injective 2 (Prod.ext (sub_sub_sub_cancel_right _ _ _) (map_sub _ _ _).symm)

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The derivatives of a gauge transformation are bounded by those of its form. -/
private theorem norm_gradient_sub_one_le {g : M → ℂ} (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g)
    (hg1 : ∀ x, ‖g x‖ = 1) {c : ℝ≥0} (hc : ∀ x, ‖gaugeForm T g x‖ ≤ c ∧
      ‖(MetricBundle.trivial T ℝ).forms.gradient (gaugeForm T g) x‖ ≤ c) (x : M) :
    ‖g x - 1‖ ≤ (2 + c + c ^ 2 : ℝ≥0) ∧
      ‖(MetricBundle.trivial T ℂ).gradient (fun x => g x - 1) x‖ ≤ (2 + c + c ^ 2 : ℝ≥0) ∧
        ‖(MetricBundle.trivial T ℂ).forms.gradient
          ((MetricBundle.trivial T ℂ).gradient fun x => g x - 1) x‖ ≤ (2 + c + c ^ 2 : ℝ≥0) := by
  have hd : MDifferentiable I 𝓘(ℝ, ℂ) g := hg.mdifferentiable (by simp)
  have hgs : (MetricBundle.trivial T ℂ).IsSmooth g := MetricBundle.isSmooth_trivial.2 hg
  have hA := isSmooth_gaugeForm (T := T) hg hg1
  have hI : IsParallel (MetricBundle.trivial T ℂ) (MetricBundle.trivial T ℂ)
      (LinearMap.mulLeft ℝ Complex.I) := ⟨fun _ _ => rfl, fun _ _ _ => (mul_zero _).symm⟩
  have hB := (MetricBundle.trivial T ℂ).isParallelPairing_smul.flip.forms.comp hI
  set B := (mapForm 4 ∘ₗ (LinearMap.lsmul ℝ ℂ).flip) ∘ₗ LinearMap.mulLeft ℝ Complex.I
  have h0 (z : ℂ) (A : PiLp 2 fun _ : Fin 4 => ℝ) : ‖B z A‖ = ‖A‖ * ‖z‖ :=
    norm_mapForm (norm_nonneg z) (fun r => by
      rw [LinearMap.flip_apply, LinearMap.lsmul_apply, norm_smul, LinearMap.mulLeft_apply,
        norm_mul, Complex.norm_I, one_mul]) A
  have h1 : (MetricBundle.trivial T ℂ).gradient g = fun x => B (g x) (gaugeForm T g x) :=
    funext (gradient_circle hd hg1)
  have h2 : ‖(MetricBundle.trivial T ℂ).gradient g x‖ ≤ c := by
    rw [norm_gradient_circle hd hg1]
    exact (hc x).1
  have h3 : ‖(MetricBundle.trivial T ℂ).forms.gradient ((MetricBundle.trivial T ℂ).gradient g) x‖ ≤
      c + c * c := by
    rw [h1, hB.gradient (hgs.isDiffAt x) (hA.isDiffAt x)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mapForm (norm_nonneg _) (h0 (g x)), hg1, mul_one]
      exact (hc x).2
    · rw [norm_mapForm (norm_nonneg _) fun z => (h0 z _).trans (mul_comm _ _)]
      exact mul_le_mul h2 (hc x).1 (norm_nonneg _) c.2
  have h4 : ‖g x - 1‖ ≤ 1 + 1 := (norm_sub_le _ _).trans_eq (by rw [hg1, norm_one])
  have hc0 : (0 : ℝ) ≤ c := c.2
  rw [gradient_sub_one hd]
  push_cast
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- The change of a pair of class `L²_2` under a gauge transformation. -/
private theorem exists_isSecondJet_phasePair (S : SpincBundle T) {g : M → ℂ}
    (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) (hg1 : ∀ x, ‖g x‖ = 1) {c : ℝ≥0}
    (hc : ∀ x, ‖gaugeForm T g x‖ ≤ c ∧
      ‖(MetricBundle.trivial T ℝ).forms.gradient (gaugeForm T g) x‖ ≤ c)
    {J : S.pairs.secondJets} {w : M → PairSpace} (hJ : S.pairs.IsSecondJet J.1 w) :
    ∃ K : S.pairs.secondJets, S.pairs.IsSecondJet K.1 (fun x => phasePair (g x - 1) (w x)) ∧
      ‖K‖ ≤ 9 * (2 + c + c ^ 2) * ‖J‖ := by
  have h1 := norm_gradient_sub_one_le hg hg1 hc
  have ha : (MetricBundle.trivial T ℂ).IsBounded fun x => g x - 1 :=
    ⟨MetricBundle.isSmooth_trivial.2 (hg.sub contMDiff_const), _, fun x =>
      ⟨(h1 x).1, (h1 x).2.1⟩⟩
  have ha' : (MetricBundle.trivial T ℂ).forms.IsBounded
      ((MetricBundle.trivial T ℂ).gradient fun x => g x - 1) :=
    ⟨MetricBundle.isSmooth_gradient ha.isSmooth, _, fun x => (h1 x).2⟩
  have hP := isParallelPairing_phasePair (B := (MetricBundle.trivial T ℝ).forms)
    S.isParallelPairing_phase
  have h2 := MetricBundle.norm_pairSecondJets_le hP norm_phasePair_le ha ha' h1 J
  push_cast at h2
  rw [one_mul] at h2
  exact ⟨_, hJ.pairSecondJet hP ha ha', h2⟩

/-- **Distances of gauge transforms.** -/
theorem SpincBundle.IsWithin.gauge {S : SpincBundle T} {d : ℝ} {v w : M → PairSpace}
    (h : S.IsWithin d v w) {g : M → ℂ} (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) (hg1 : ∀ x, ‖g x‖ = 1)
    {c : ℝ≥0} (hc : ∀ x, ‖gaugeForm T g x‖ ≤ c ∧
      ‖(MetricBundle.trivial T ℝ).forms.gradient (gaugeForm T g) x‖ ≤ c) :
    S.IsWithin ((1 + 9 * (2 + c + c ^ 2)) * d) (MonopoleKnot.gauge T g v)
      (MonopoleKnot.gauge T g w) := by
  obtain ⟨J, hJ, hJd⟩ := h
  obtain ⟨K, hK, hKJ⟩ := exists_isSecondJet_phasePair S hg hg1 hc hJ
  have h1 := hJ.add hK
  refine ⟨J + K, ?_, (norm_add_le J K).trans ?_⟩
  · rw [funext (gauge_sub_gauge (T := T) g v w)]
    exact h1
  · nlinarith [mul_le_mul_of_nonneg_left hJd (show (0 : ℝ) ≤ 9 * (2 + c + c ^ 2) by positivity)]

section Neck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H' L] [IsManifold I' ∞ L]
  {E'' : Type} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H'' R] [IsManifold I'' ∞ R]
  {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4} {S' : SpincBundle T'}
  {S'' : SpincBundle T''} {s : L → ℝ} {s' : R → ℝ}

omit [FiniteDimensional ℝ E''] in
/-- The form of a glued gauge transformation on the left half. -/
private theorem norm_gaugeForm_le {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {T : MetricFrame I M 4} {r : ℝ} (X : LongNeck T' s T'' s' T r) {G : M → ℂ}
    (hG : ContMDiff I 𝓘(ℝ, ℂ) ∞ G ∧ ∀ y, ‖G y‖ = 1) {f : L → ℂ}
    (h : ∀ x, s x ≤ 3 / 2 * r → G (X.left x) = f x) {c : ℝ≥0}
    (hc : ∀ x, ‖gaugeForm T' f x‖ ≤ c ∧
      ‖(MetricBundle.trivial T' ℝ).forms.gradient (gaugeForm T' f) x‖ ≤ c) {y : M}
    (hy : X.time y < r / 2) : ‖gaugeForm T G y‖ ≤ c ∧
      ‖(MetricBundle.trivial T ℝ).forms.gradient (gaugeForm T G) y‖ ≤ c := by
  have hr := X.pos
  obtain ⟨h1, h2⟩ := X.left_symm_eq (y := y) (by linarith)
  set x := X.left.symm y
  have hj := X.isNeckHalf_left.toIsIdentification
  have hO : ∀ᶠ z in 𝓝 x, s z < 3 / 2 * r :=
    (isOpen_lt X.isNeckTime_left.contMDiff.continuous continuous_const).mem_nhds
      (show s x < 3 / 2 * r by linarith)
  have hs {z : L} (hz : s z < 3 / 2 * r) : z ∈ X.left.source := by
    rw [X.isNeckHalf_left.source_eq]
    show s z < 2 * r
    linarith
  have h3 : gaugeForm T G ∘ X.left =ᶠ[𝓝 x] gaugeForm T' f := by
    filter_upwards [hO.eventually_nhds] with z hz
    have h3 := congrArg WithLp.fst (gauge_comp hj (hs hz.self_of_nhds)
      (hG.1.mdifferentiableAt (by simp)) 0)
    have h4 : G ∘ X.left =ᶠ[𝓝 z] f := hz.mono fun w hw => h w hw.le
    rw [gauge_congr h4] at h3
    exact neg_injective (((zero_sub _).symm.trans h3.symm).trans (zero_sub _))
  have hx := hs hO.self_of_nhds
  have h4 := (hj.trivial (V := ℝ)).forms.gradient_comp hx
    ((isSmooth_gaugeForm (T := T) hG.1 hG.2).isDiffAt _)
  rw [MetricBundle.gradient_congr h3, h1] at h4
  have h5 := h3.self_of_nhds
  rw [Function.comp_apply, h1] at h5
  rw [← h4, h5]
  exact hc x

/-- Gauge transformations between fields with limits have bounded forms. -/
private theorem exists_norm_gaugeForm_le {κ : Type*} [Finite κ] {N : κ → SliceDatum} {ε : κ → ℝ}
    {W : S'.Ends N ε} {a b : L → PairSpace} {x y : ∀ k, MonopoleFloer.Field (N k).Slice}
    (hx : ∀ k, IsSmoothField (x k)) (hy : ∀ k, IsSmoothField (y k))
    (ha : SpincBundle.IsAsymptotic W.toEnd a x) (hb : SpincBundle.IsAsymptotic W.toEnd b y)
    {g : L → ℂ} (hab : gauge T' g a = b) : ∃ c : ℝ≥0, ∀ p, ‖gaugeForm T' g p‖ ≤ c ∧
      ‖(MetricBundle.trivial T' ℝ).forms.gradient (gaugeForm T' g) p‖ ≤ c := by
  have h1 {u : L → PairSpace} {z : ∀ k, MonopoleFloer.Field (N k).Slice}
      (hz : ∀ k, IsSmoothField (z k)) (hu : SpincBundle.IsAsymptotic W.toEnd u z) :
      S'.pairs.IsBounded u := by
    obtain ⟨C, hC⟩ := SpincBundle.exists_orderSize_le_of_isAsymptotic W.isEndSystem hu.1 hz hu.2 1
    refine ⟨hu.1, C, fun p => ?_⟩
    have h2 := hC p
    rw [MetricBundle.orderSize_succ, MetricBundle.orderSize_zero] at h2
    exact ⟨enorm_le_coe.1 (le_self_add.trans h2), enorm_le_coe.1 (le_add_self.trans h2)⟩
  have h2 := (MetricBundle.isBounded_prod.1 ((h1 hx ha).sub (h1 hy hb))).1
  have h3 : (fun p => (a p - b p).fst) = gaugeForm T' g := by
    rw [← hab]
    exact funext fun p => sub_sub_cancel _ _
  rw [h3] at h2
  obtain ⟨C, hC⟩ := h2.exists_bound
  exact ⟨C.toNNReal, fun p => ⟨(hC p).1.trans (Real.le_coe_toNNReal C),
    (hC p).2.trans (Real.le_coe_toNNReal C)⟩⟩

variable {K κ κ' : Type*} [Finite K] [Finite κ] [Finite κ'] {N : K → SliceDatum}
  {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}
  {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)} {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)}
  {Λ Λ' Φ Φ' : Type*} [NormedAddCommGroup Φ] [NormedAddCommGroup Φ']
  {P' : Problem S'.theory Λ Φ} {P'' : Problem S''.theory Λ' Φ'}
  {c d : ∀ k, (N₁ k).CriticalClass} {c' d' : ∀ k, (N₂ k).CriticalClass}
  {z w : Λ × (L → PairSpace)} {z' w' : Λ' × (R → PairSpace)}
  {ι : Type*} {l : Filter ι} [MeasurableSpace E] [BorelSpace E] {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {S : ∀ i, SpincBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}

/-- **Pairs near a glued pair** are carried to pairs near each glued pair of the same class, with
one factor for all lengths of the neck. -/
theorem IsMatched.exists_isWithin_glue (h : IsMatched W' W'' P' P'' c c' z z')
    (h' : IsMatched W' W'' P' P'' d d' w w') (hX : ∀ i, IsNeckOf (X i) (S i) W' W'')
    (hr : Tendsto r l atTop) (hz : IsGaugeEquivalent T' z.2 w.2)
    (hz' : IsGaugeEquivalent T'' z'.2 w'.2) :
    ∃ C > 0, ∀ᶠ i in l, ∀ δ v, (S i).IsWithin δ v ((X i).glue z.2 z'.2) →
      ∃ v', IsGaugeEquivalent (T i) v v' ∧ (S i).IsWithin (C * δ) v' ((X i).glue w.2 w'.2) := by
  obtain ⟨x, y, y', hx, hy, hy', ha, hb⟩ := h.exists_limits
  obtain ⟨x₁, y₁, y₁', hx₁, hy₁, hy₁', ha₁, hb₁⟩ := h'.exists_limits
  obtain ⟨g, hg, hg1, hgz⟩ := hz
  obtain ⟨g', hg', hg1', hgz'⟩ := hz'
  obtain ⟨C, hC⟩ := exists_norm_gaugeForm_le (W := W') (fun
    | .inl k => (hx k).1.smooth
    | .inr k => (hy k).isMonopole.smooth) (fun
    | .inl k => (hx₁ k).1.smooth
    | .inr k => (hy₁ k).isMonopole.smooth) ha ha₁ hgz
  obtain ⟨C', hC'⟩ := exists_norm_gaugeForm_le (W := W'') (fun
    | .inl k => (hx k).1.smooth
    | .inr k => (hy' k).isMonopole.smooth) (fun
    | .inl k => (hx₁ k).1.smooth
    | .inr k => (hy₁' k).isMonopole.smooth) hb hb₁ hgz'
  set D := max C C'
  refine ⟨1 + 9 * (2 + D + D ^ 2), by positivity, ?_⟩
  filter_upwards [h.eventually_exists_gauge h' hX hr ⟨hg, hg1⟩ ⟨hg', hg1'⟩ hgz hgz'] with i hi
  obtain ⟨G, hG, hl, hr, hGz⟩ := hi
  intro δ v hv
  refine ⟨gauge (T i) G v, ⟨G, hG.1, hG.2, rfl⟩, hGz ▸ hv.gauge hG.1 hG.2 fun q => ?_⟩
  have hri := (X i).pos
  rcases le_total ((X i).time q) 0 with hq | hq
  · refine norm_gaugeForm_le (X i) hG hl (fun p => ?_) (y := q) (by linarith)
    exact ⟨(hC p).1.trans (le_max_left _ _), (hC p).2.trans (le_max_left _ _)⟩
  · refine norm_gaugeForm_le (X i).swap hG hr (fun p => ?_) (y := q) (by
      rw [LongNeck.swap_time]
      linarith)
    exact ⟨(hC' p).1.trans (le_max_right _ _), (hC' p).2.trans (le_max_right _ _)⟩

end Neck

end MonopoleKnot

end FurtherProofs
