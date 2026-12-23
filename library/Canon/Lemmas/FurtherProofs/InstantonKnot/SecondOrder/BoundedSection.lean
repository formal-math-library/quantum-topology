/-
Products of sections of class `L²_1` with bounded smooth sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormsParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Jets

/-!
# Products with bounded sections

A parallel pairing of two metric bundles pairs a smooth section of the one, which is bounded with
its covariant derivative, with the sections of class `L²_1` of the other.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricBundle.IsBounded`: the smooth sections which are bounded with
  their covariant derivatives.
* `FurtherProofs.InstantonKnot.MetricBundle.pairJets hB ha`: the product with such a section.

## Main results

* `FurtherProofs.InstantonKnot.IsParallelPairing.gradient`: the Leibniz rule.
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {V'' : Type*} [NormedAddCommGroup V''] [InnerProductSpace ℝ V'']
  {F : MetricBundle T V} {F' : MetricBundle T V'} {F'' : MetricBundle T V''}
  {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''} {a : M → V} {w : M → V'} {x : M}

/-- **The Leibniz rule** for the covariant derivative as a form. -/
theorem IsParallelPairing.gradient (hB : IsParallelPairing F F' F'' B) (ha : F.IsDiffAt a x)
    (hw : F'.IsDiffAt w x) : F''.gradient (fun y => B (a y) (w y)) x =
      mapForm n (B (a x)) (F'.gradient w x) + mapForm n (B.flip (w x)) (F.gradient a x) := by
  ext i : 1
  exact (hB.deriv ha hw i).trans (add_comm _ _)

namespace MetricBundle

omit [FiniteDimensional ℝ V] in
/-- The covariant derivative is local. -/
theorem gradient_congr {b : M → V} (h : a =ᶠ[𝓝 x] b) : F.gradient a x = F.gradient b x := by
  have h1 : F.read (T.index x) a =ᶠ[𝓝 x] F.read (T.index x) b :=
    h.mono fun y hy => congrArg (F.turn _ y) hy
  ext i : 1
  rw [gradient_apply, gradient_apply, deriv, deriv, frameDeriv, frameDeriv, h1.mfderiv_eq,
    h1.self_of_nhds]

variable (F a) in
/-- The section `a` is smooth, and it is bounded with its covariant derivative. -/
structure IsBounded : Prop where
  isSmooth : F.IsSmooth a
  exists_bound : ∃ C, ∀ x, ‖a x‖ ≤ C ∧ ‖F.gradient a x‖ ≤ C

variable [FiniteDimensional ℝ E]

/-- Smooth sections with compact support are bounded with their covariant derivatives. -/
theorem IsSmooth.isBounded (ha : F.IsSmooth a) (hc : HasCompactSupport a) : F.IsBounded a := by
  obtain ⟨C, hC⟩ := ha.continuous_norm.bounded_above_of_compact_support hc.norm
  obtain ⟨D, hD⟩ := (isSmooth_gradient ha).continuous_norm.bounded_above_of_compact_support
    (hasCompactSupport_gradient hc).norm
  exact ⟨ha, max C D, fun x => ⟨((norm_norm _).symm.trans_le (hC x)).trans (le_max_left _ _),
    ((norm_norm _).symm.trans_le (hD x)).trans (le_max_right _ _)⟩⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {J : JetSpace T V'}

private theorem memLp_top_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W'] (A : W →L[ℝ] W') {f : M → W} {C : ℝ}
    (hf : StronglyMeasurable f) (hC : ∀ x, ‖f x‖ ≤ C) : MemLp (fun x => A (f x)) ∞ T.volume :=
  memLp_top_of_bound (A.continuous.comp_stronglyMeasurable hf).aestronglyMeasurable (‖A‖ * C)
    (ae_of_all _ fun x => A.le_opNorm_of_le (hC x))

theorem IsBounded.memLp (ha : F.IsBounded a) (B : V →ₗ[ℝ] V' →ₗ[ℝ] V'') :
    MemLp (fun x => B.toContinuousBilinearMap (a x)) ∞ T.volume := by
  obtain ⟨C, hC⟩ := ha.exists_bound
  exact memLp_top_apply _ ha.isSmooth.stronglyMeasurable fun x => (hC x).1

theorem IsBounded.memLp_gradient (ha : F.IsBounded a)
    (B : (PiLp 2 fun _ : Fin n => V) →ₗ[ℝ] V' →ₗ[ℝ] V'') :
    MemLp (fun x => B.toContinuousBilinearMap (F.gradient a x)) ∞ T.volume := by
  obtain ⟨C, hC⟩ := ha.exists_bound
  exact memLp_top_apply _ ha.isSmooth.stronglyMeasurable_gradient fun x => (hC x).2

/-- The product of a pair with a bounded section. -/
def pairJet (B : V →ₗ[ℝ] V' →ₗ[ℝ] V'') (ha : F.IsBounded a) :
    JetSpace T V' →L[ℝ] JetSpace T V'' :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap ∘L
    (fieldMulL T.volume _ (ha.memLp B) ∘L WithLp.fstL 2 ℝ _ _).prod
      (fieldMulL T.volume _ (ha.memLp (mapForm n ∘ₗ B)) ∘L WithLp.sndL 2 ℝ _ _ +
        fieldMulL T.volume _ (ha.memLp_gradient (mapForm n ∘ₗ B.flip).flip) ∘L WithLp.fstL 2 ℝ _ _)

theorem coeFn_pairJet_fst (B : V →ₗ[ℝ] V' →ₗ[ℝ] V'') (ha : F.IsBounded a) (J : JetSpace T V') :
    (pairJet B ha J).fst =ᵐ[T.volume] fun x => B (a x) (J.fst x) :=
  coeFn_fieldMulL (ha.memLp B) J.fst

theorem coeFn_pairJet_snd (B : V →ₗ[ℝ] V' →ₗ[ℝ] V'') (ha : F.IsBounded a) (J : JetSpace T V') :
    (pairJet B ha J).snd =ᵐ[T.volume] fun x =>
      mapForm n (B (a x)) (J.snd x) + mapForm n (B.flip (J.fst x)) (F.gradient a x) := by
  have h := Lp.coeFn_add (fieldMulL T.volume _ (ha.memLp (mapForm n ∘ₗ B)) J.snd)
    (fieldMulL T.volume _ (ha.memLp_gradient (mapForm n ∘ₗ B.flip).flip) J.fst)
  filter_upwards [coeFn_fieldMulL (ha.memLp (mapForm n ∘ₗ B)) J.snd,
    coeFn_fieldMulL (ha.memLp_gradient (mapForm n ∘ₗ B.flip).flip) J.fst, h] with x h1 h2 h3
  refine h3.trans ?_
  rw [Pi.add_apply, h1, h2]
  rfl

private theorem tendsto_fieldMulL {X U W W' : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] (A : U →L[ℝ] W →L[ℝ] W') {c : ℕ → X → U} {c' : X → U}
    (hc : ∀ m, MemLp (fun x => A (c m x)) ∞ μ) (hc' : MemLp (fun x => A (c' x)) ∞ μ) {C : ℝ}
    (hC : ∀ m x, ‖c m x‖ ≤ C) (h : ∀ x, ∀ᶠ m in atTop, c m x = c' x) (u : Lp W 2 μ) :
    Tendsto (fun m => fieldMulL μ _ (hc m) u) atTop (𝓝 (fieldMulL μ _ hc' u)) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  have hC' (x : X) : ‖c' x‖ ≤ C := by
    obtain ⟨m, hm⟩ := (h x).exists
    exact hm ▸ hC m x
  refine FloerAnalysis.GLUA.tendsto_eLpNorm_zero_of_dominated two_ne_zero ENNReal.ofNat_ne_top
    ((Lp.memLp u).norm.const_mul (2 * (‖A‖ * C))) (Eventually.of_forall fun m =>
      (Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))
    (Eventually.of_forall fun m => ?_) ?_
  · filter_upwards [coeFn_fieldMulL (hc m) u, coeFn_fieldMulL hc' u] with x h1 h2
    rw [Pi.sub_apply, h1, h2, two_mul, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      ((A (c m x)).le_of_opNorm_le (A.le_opNorm_of_le (hC m x)) _)
      ((A (c' x)).le_of_opNorm_le (A.le_opNorm_of_le (hC' x)) _))
  · filter_upwards [ae_all_iff.2 fun m => coeFn_fieldMulL (hc m) u, coeFn_fieldMulL hc' u]
      with x h1 h2
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h x] with m hm
    rw [Pi.sub_apply, h1, h2, hm, sub_self]

/-- **Products with sections which are equal to a given one near each point from some index on.** -/
theorem tendsto_pairJet (B : V →ₗ[ℝ] V' →ₗ[ℝ] V'') {a : ℕ → M → V} {b : M → V}
    (ha : ∀ m, F.IsBounded (a m)) (hb : F.IsBounded b) {C : ℝ}
    (hC : ∀ m x, ‖a m x‖ ≤ C ∧ ‖F.gradient (a m) x‖ ≤ C)
    (h : ∀ x, ∀ᶠ m in atTop, a m =ᶠ[𝓝 x] b) (J : JetSpace T V') :
    Tendsto (fun m => pairJet B (ha m) J) atTop (𝓝 (pairJet B hb J)) := by
  have h1 (x : M) : ∀ᶠ m in atTop, a m x = b x := (h x).mono fun m hm => hm.self_of_nhds
  have h2 (x : M) : ∀ᶠ m in atTop, F.gradient (a m) x = F.gradient b x :=
    (h x).mono fun m hm => gradient_congr hm
  have h3 := tendsto_fieldMulL B.toContinuousBilinearMap (c := a) (c' := b)
    (fun m => (ha m).memLp B) (hb.memLp B) (fun m x => (hC m x).1) h1 J.fst
  have h4 := tendsto_fieldMulL (mapForm n ∘ₗ B).toContinuousBilinearMap (c := a) (c' := b)
    (fun m => (ha m).memLp _) (hb.memLp _) (fun m x => (hC m x).1) h1 J.snd
  have h5 := tendsto_fieldMulL (mapForm n ∘ₗ B.flip).flip.toContinuousBilinearMap
    (c := fun m => F.gradient (a m)) (c' := F.gradient b) (fun m => (ha m).memLp_gradient _)
    (hb.memLp_gradient _) (fun m x => (hC m x).2) h2 J.fst
  refine tendsto_jetSpace ?_ ?_
  · exact h3
  · exact h4.add h5

variable [FiniteDimensional ℝ V'']

theorem IsJet.pairJet (hB : IsParallelPairing F F' F'' B) (ha : F.IsBounded a)
    (hJ : F'.IsJet J w) : F''.IsJet (pairJet B ha J) fun x => B (a x) (w x) where
  isSmooth := hB.isSmooth ha.isSmooth hJ.isSmooth
  fst_ae_eq := by
    filter_upwards [coeFn_pairJet_fst B ha J, hJ.fst_ae_eq] with x h1 h2
    rw [h1, h2]
  snd_ae_eq := by
    filter_upwards [coeFn_pairJet_snd B ha J, hJ.fst_ae_eq, hJ.snd_ae_eq] with x h1 h2 h3
    rw [h1, h2, h3, hB.gradient (ha.isSmooth.isDiffAt x) (hJ.isSmooth.isDiffAt x)]

/-- **The product of a section of class `L²_1` with a bounded section.** -/
def pairJets (hB : IsParallelPairing F F' F'' B) (ha : F.IsBounded a) : F'.jets →L[ℝ] F''.jets :=
  (pairJet B ha).restrict fun _ hJ => map_mem_closure (pairJet B ha).continuous hJ
    fun _ ⟨_, hw, hK⟩ => ⟨_, hw.mono fun x hx h0 => hx (by rw [h0, map_zero]), hK.pairJet hB ha⟩

theorem coeFn_jetValue_pairJets (hB : IsParallelPairing F F' F'' B) (ha : F.IsBounded a)
    (J : F'.jets) : F''.jetValue (pairJets hB ha J) =ᵐ[T.volume] fun x =>
      B (a x) (F'.jetValue J x) :=
  coeFn_pairJet_fst B ha J.1

end MetricBundle

end FurtherProofs.InstantonKnot
