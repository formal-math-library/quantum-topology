/-
The terms of tame perturbations on necks at pairs of class `L²_1`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.LocalLimit
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SliceEquation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.BoundedJet
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Regularity.NeckTerm

/-!
# Terms on necks at pairs of low regularity

If smooth pairs converge in `L²_1` on compact sets, then so do the terms of a tame perturbation on a
neck, in square mean.  The limit has as many derivatives as that of the pairs.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.TendstoJet F K w f g`: on `K` the smooth sections `w`
  converge to `f` and their covariant derivatives to `g`.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.NeckTerm.exists_limit_term`: the limit of the
  terms.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (ConvergesLocally)

noncomputable section

namespace FurtherProofs

namespace InstantonKnot

/-- A sequence which converges in square mean is a Cauchy sequence. -/
private theorem tendsto_eLpNorm_sub {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {μ : Measure X} {u : ℕ → X → V} {f : X → V} (h : ConvergesInMean 2 μ u f) :
    Tendsto (fun p : ℕ × ℕ => eLpNorm (u p.1 - u p.2) 2 μ) atTop (𝓝 0) := by
  have h1 := (h.2.2.comp tendsto_fst).add (h.2.2.comp tendsto_snd)
  rw [prod_atTop_atTop_eq, add_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun p => ?_
  rw [← sub_sub_sub_cancel_right (u p.1) (u p.2) f]
  exact eLpNorm_sub_le ((h.1 _).sub h.2.1).1 ((h.1 _).sub h.2.1).1 one_le_two

/-- Two sequences with the same limit, taken in turns. -/
private theorem convergesInMean_turns {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V]
    {μ : Measure X} {u v : ℕ → X → V} {f : X → V} (hu : ConvergesInMean 2 μ u f)
    (hv : ConvergesInMean 2 μ v f) :
    ConvergesInMean 2 μ (fun k => if Even k then u (k / 2) else v (k / 2)) f := by
  have h2 : Tendsto (fun k : ℕ => k / 2) atTop atTop :=
    Nat.tendsto_div_const_atTop two_ne_zero
  refine ⟨fun k => ?_, hu.2.1, ?_⟩
  · dsimp only
    split_ifs
    exacts [hu.1 _, hv.1 _]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (hu.2.2.comp h2).add (hv.2.2.comp h2)) (fun _ => zero_le) fun k => ?_
    dsimp only [Function.comp_apply]
    split_ifs
    exacts [le_self_add, le_add_self]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {F : MetricBundle T V} {K L : Set M} {v w : ℕ → M → V} {f f' : M → V}
  {g g' : M → PiLp 2 fun _ : Fin n => V}

namespace MetricBundle

/-- On `K` the smooth sections `w` converge to `f` and their covariant derivatives to `g`, in square
mean. -/
structure TendstoJet (F : MetricBundle T V) (K : Set M) (w : ℕ → M → V) (f : M → V)
    (g : M → PiLp 2 fun _ : Fin n => V) : Prop where
  isSmooth (k : ℕ) : F.IsSmooth (w k)
  value : ConvergesInMean 2 (T.volume.restrict K) w f
  gradient : ConvergesInMean 2 (T.volume.restrict K) (fun k => F.gradient (w k)) g

namespace TendstoJet

/-- Sequences which converge on every compact set. -/
theorem isLocalJet (h : ∀ K, IsCompact K → F.TendstoJet K w f g) : F.IsLocalJet f g :=
  ⟨w, (h ∅ isCompact_empty).isSmooth, fun K hK => (h K hK).value, fun i K hK =>
    (h K hK).gradient.clm (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => V) i)⟩

/-- The sum with a smooth section. -/
theorem add_const [FiniteDimensional ℝ V] [BoundarylessManifold I M] [T2Space M]
    (h : F.TendstoJet K w f g) (hK : IsCompact K) {u : M → V} (hu : F.IsSmooth u) :
    F.TendstoJet K (fun k x => u x + w k x) (fun x => u x + f x) fun x => F.gradient u x + g x := by
  refine ⟨fun k => hu.add (h.isSmooth k), (ConvergesInMean.const (hu.memLp_restrict 2 hK)).add
    h.value, ((ConvergesInMean.const ((isSmooth_gradient hu).memLp_restrict 2 hK)).add
      h.gradient).congr (fun k => ae_of_all _ fun x => ?_) (ae_eq_refl _)⟩
  exact (gradient_add (hu.isDiffAt x) ((h.isSmooth k).isDiffAt x)).symm

/-- The sections are a Cauchy sequence. -/
theorem tendsto_orderSize [FiniteDimensional ℝ V] (h : F.TendstoJet K w f g) :
    Tendsto (fun p : ℕ × ℕ => eLpNorm (F.orderSize 1 fun x => w p.1 x - w p.2 x) 2
      (T.volume.restrict K)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (tendsto_eLpNorm_sub h.value).add (tendsto_eLpNorm_sub h.gradient))
    (fun _ => zero_le) fun p => ?_
  have h1 : F.gradient (fun x => w p.1 x - w p.2 x) = F.gradient (w p.1) - F.gradient (w p.2) :=
    funext fun x => PiLp.ext fun i =>
      deriv_sub ((h.isSmooth p.1).isDiffAt x) ((h.isSmooth p.2).isDiffAt x)
  refine (eLpNorm_add_le (f := fun x => ‖w p.1 x - w p.2 x‖ₑ)
    (g := fun x => ‖F.gradient (fun x => w p.1 x - w p.2 x) x‖ₑ) ?_ ?_ one_le_two).trans_eq ?_
  · exact ((h.value.1 p.1).1.sub (h.value.1 p.2).1).enorm.aestronglyMeasurable
  · rw [h1]
    exact ((h.gradient.1 p.1).1.sub (h.gradient.1 p.2).1).enorm.aestronglyMeasurable
  · rw [eLpNorm_enorm, eLpNorm_enorm, h1]
    rfl

/-- Two sequences with the same limits, taken in turns. -/
theorem turns (h : F.TendstoJet K v f g) (h' : F.TendstoJet K w f g) :
    F.TendstoJet K (fun k => if Even k then v (k / 2) else w (k / 2)) f g := by
  refine ⟨fun k => ?_, convergesInMean_turns h.value h'.value, ?_⟩
  · split_ifs
    exacts [h.isSmooth _, h'.isSmooth _]
  · convert convergesInMean_turns h.gradient h'.gradient using 2 with k
    split_ifs <;> rfl

end TendstoJet

variable [FiniteDimensional ℝ V]

/-- Smooth sections which converge in the space of sections of class `L²_1`. -/
theorem tendstoJet_of_isJet {J : ℕ → F.jets} {J₀ : F.jets} (hJ : ∀ k, F.IsJet (J k).1 (w k))
    (h : Tendsto J atTop (𝓝 J₀)) (hK : IsCompact K) :
    F.TendstoJet K w (F.jetValue J₀) (F.jetGradient J₀) := by
  have h1 : ConvergesInMean 2 T.volume (fun k => F.jetValue (J k)) (F.jetValue J₀) :=
    ⟨fun k => Lp.memLp _, Lp.memLp _, (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1
      ((F.jetValue.continuous.tendsto J₀).comp h)⟩
  have h2 : ConvergesInMean 2 T.volume (fun k => F.jetGradient (J k)) (F.jetGradient J₀) :=
    ⟨fun k => Lp.memLp _, Lp.memLp _, (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1
      ((F.jetGradient.continuous.tendsto J₀).comp h)⟩
  exact ⟨fun k => (hJ k).isSmooth,
    (h1.congr (fun k => (hJ k).fst_ae_eq) (ae_eq_refl _)).convergesLocally K hK,
    (h2.congr (fun k => (hJ k).snd_ae_eq) (ae_eq_refl _)).convergesLocally K hK⟩

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
/-- The covariant derivatives of a smooth section are square integrable on compact sets. -/
private theorem eLpNorm_orderSize_lt_top (hf : F.IsSmooth f) (hK : IsCompact K) (m : ℕ) :
    eLpNorm (F.orderSize m f) 2 (T.volume.restrict K) < ⊤ := by
  induction m generalizing V with
  | zero => exact (eLpNorm_enorm f).trans_lt (hf.memLp_restrict 2 hK).2
  | succ m ih =>
    exact (eLpNorm_add_le hf.stronglyMeasurable.enorm.aestronglyMeasurable
      (measurable_orderSize m (isSmooth_gradient hf)).aestronglyMeasurable one_le_two).trans_lt
        (ENNReal.add_lt_top.2 ⟨(eLpNorm_enorm f).trans_lt (hf.memLp_restrict 2 hK).2,
          ih (isSmooth_gradient hf)⟩)

/-- A Cauchy sequence in `L²_1` which tends to a section of class `L²_1` in square mean also does so
in `L²_1`. -/
private theorem tendstoJet_of_cauchy (hfg : F.IsLocalJet f g) (hL : IsCompact L) {θ : M → ℝ}
    (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) (hθL : ∀ x ∈ L, θ x = 1 ∧ ∀ i, frameDeriv T.frame i θ x = 0)
    (hθc : HasCompactSupport θ) (hv : ∀ k, F.IsSmooth (v k))
    (hc : Tendsto (fun p : ℕ × ℕ => eLpNorm (F.orderSize 1 fun x => v p.1 x - v p.2 x) 2 T.volume)
      atTop (𝓝 0))
    (hf : Tendsto (fun k => eLpNorm (v k - f) 2 (T.volume.restrict (tsupport θ))) atTop (𝓝 0)) :
    F.TendstoJet L v f g := by
  have := FiniteDimensional.complete ℝ V
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  obtain ⟨f', hf'⟩ := exists_convergesLocally (μ := T.volume) (u := v)
    (fun K hK k => (hv k).memLp_restrict 2 hK) fun K _ =>
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => zero_le) fun p =>
        (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
          (eLpNorm_mono_enorm fun x => F.enorm_le_orderSize 1 _ x)
  obtain ⟨g', hg'⟩ := exists_convergesLocally (μ := T.volume) (u := fun k => F.gradient (v k))
    (fun K hK k => (isSmooth_gradient (hv k)).memLp_restrict 2 hK) fun K _ =>
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc (fun _ => zero_le) fun p =>
        (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (eLpNorm_mono_enorm fun x => by
          have h1 : F.gradient (fun x => v p.1 x - v p.2 x) x =
              F.gradient (v p.1) x - F.gradient (v p.2) x :=
            PiLp.ext fun i => deriv_sub ((hv p.1).isDiffAt x) ((hv p.2).isDiffAt x)
          rw [orderSize_succ, orderSize_zero, h1]
          exact le_add_self)
  have h1 : F.IsLocalJet f' g' := TendstoJet.isLocalJet fun K hK => ⟨hv, hf' K hK, hg' K hK⟩
  have h2 : ∀ᵐ x ∂T.volume, θ x • f' x = θ x • f x := by
    have h3 := ae_eq_of_convergesInMean two_ne_zero two_ne_zero (hf' _ hθc.isCompact)
      ⟨fun k => (hv k).memLp_restrict 2 hθc.isCompact, hfg.memLp hθc.isCompact, hf⟩
    filter_upwards [(ae_restrict_iff' hθc.isCompact.measurableSet).1 h3] with x hx
    by_cases h : x ∈ tsupport θ
    · rw [hx h]
    · rw [image_eq_zero_of_notMem_tsupport h, zero_smul, zero_smul]
  have h3 := ((h1.smul hθ).congr h2 (ae_eq_refl _)).ae_eq (hfg.smul hθ)
  refine ⟨hv, (hf' L hL).congr (fun k => ae_eq_refl _) ?_,
    (hg' L hL).congr (fun k => ae_eq_refl _) ?_⟩
  · refine (ae_restrict_iff' hL.measurableSet).2 (h2.mono fun x hx hxL => ?_)
    rwa [(hθL x hxL).1, one_smul, one_smul] at hx
  · refine (ae_restrict_iff' hL.measurableSet).2 (h3.mono fun x hx hxL => PiLp.ext fun i => ?_)
    simpa [hθL x hxL] using congrArg (fun p : PiLp 2 fun _ : Fin n => V => p i) hx

end MetricBundle

end InstantonKnot

namespace MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {w : ℕ → M → PairSpace} {f : M → PairSpace}
  {g : M → PiLp 2 fun _ : Fin 4 => PairSpace}

/-- **The terms of a convergent sequence** of pairs converge, and their limit has as many
derivatives as that of the pairs. -/
theorem NeckTerm.exists_limit_term (N : S.NeckTerm)
    (h : ∀ K, IsCompact K → S.pairs.TendstoJet K w f g) :
    ∃ κ, ConvergesLocally 2 T.volume (fun k => N.term N.weight (w k)) κ ∧
      ∀ m, S.pairs.MemLoc (m + 1) f → S.targets.MemLoc (m + 1) κ := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have hw := (h ∅ isCompact_empty).isSmooth
  have key {K L : Set M} (hLK : ∀ m, 1 ≤ m → ∀ v : ℕ → M → PairSpace,
      (∀ a, S.pairs.IsSmooth (v a)) →
      Tendsto (fun p : ℕ × ℕ => eLpNorm (S.pairs.orderSize m fun x => v p.1 x - v p.2 x) 2
        (T.volume.restrict L)) atTop (𝓝 0) →
      Tendsto (fun p : ℕ × ℕ => eLpNorm (S.targets.orderSize m fun x =>
        N.term N.weight (v p.1) x - N.term N.weight (v p.2) x) 2 (T.volume.restrict K))
          atTop (𝓝 0)) {v : ℕ → M → PairSpace} (hv : S.pairs.TendstoJet L v f g) :
      Tendsto (fun p : ℕ × ℕ => eLpNorm (N.term N.weight (v p.1) - N.term N.weight (v p.2)) 2
        (T.volume.restrict K)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hLK 1 le_rfl v hv.isSmooth hv.tendsto_orderSize) (fun _ => zero_le) fun p =>
        eLpNorm_mono_enorm fun x =>
          (S.targets.enorm_le_orderSize 1 _ x).trans_eq (enorm_eq_self _).symm
  obtain ⟨κ, hκ⟩ := exists_convergesLocally (μ := T.volume) (u := fun k => N.term N.weight (w k))
    (fun K hK k => (N.isSmooth_term (hw k)).memLp_restrict 2 hK) fun K hK => by
      obtain ⟨L, hL, hLK⟩ := N.exists_tendsto_eLpNorm_sub hK
      exact key hLK (h L hL)
  refine ⟨κ, hκ, fun m hm => MetricBundle.memLoc_of_forall_exists_seq fun K hK => ?_⟩
  obtain ⟨L, hL, hLK⟩ := N.exists_tendsto_eLpNorm_sub hK
  obtain ⟨θ, hθ, hθc, hθ1⟩ := exists_testCutoff T.frame hL
  obtain ⟨-, v, -, hv, -, -, hcau, hlim⟩ := hm.exists_seq_cauchy hθc.isCompact
  have h1 : S.pairs.TendstoJet L v f g := by
    refine MetricBundle.tendstoJet_of_cauchy (MetricBundle.TendstoJet.isLocalJet h) hL hθ hθ1 hθc hv
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcau (fun _ => zero_le)
        fun p => eLpNorm_mono_enorm fun x => ?_) hlim
    exact MetricBundle.orderSize_le_orderSize (Nat.le_add_left 1 m)
  have h2 := hLK (m + 1) (Nat.le_add_left 1 m) v hv
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcau (fun _ => zero_le)
      fun p => eLpNorm_mono_measure _ Measure.restrict_le_self)
  obtain ⟨k, hk⟩ := eventually_atTop_prod_self.1 (h2.eventually (ge_mem_nhds zero_lt_one))
  have hs (a : ℕ) := N.isSmooth_term (hv a)
  have h3 := MetricBundle.eLpNorm_orderSize_lt_top (hs k) hK (m + 1)
  refine ⟨fun a => N.term N.weight (v (k + a)), 1 + (eLpNorm (S.targets.orderSize (m + 1)
    (N.term N.weight (v k))) 2 (T.volume.restrict K)).toNNReal, fun a => hs _, fun a => ?_,
      fun a => (hs _).memLp_restrict 2 hK, (hκ K hK).2.1, ?_⟩
  · rw [ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_toNNReal h3.ne]
    have h4 := MetricBundle.orderSize_add_le (m + 1) ((hs (k + a)).sub (hs k)) (hs k)
    simp only [sub_add_cancel] at h4
    exact (eLpNorm_mono_enorm h4).trans ((eLpNorm_add_le
      (MetricBundle.measurable_orderSize (m + 1) ((hs _).sub (hs _))).aestronglyMeasurable
        (MetricBundle.measurable_orderSize (m + 1) (hs k)).aestronglyMeasurable one_le_two).trans
          (add_le_add (hk _ _ (Nat.le_add_right k a) le_rfl) le_rfl))
  · have h4 : Tendsto (fun a : ℕ => (2 * a, 2 * a + 1)) atTop atTop := by
      rw [← prod_atTop_atTop_eq]
      have h5 (a : ℕ) : a ≤ 2 * a := Nat.le_mul_of_pos_left a two_pos
      exact (tendsto_atTop_mono h5 tendsto_id).prodMk
        (tendsto_atTop_mono (fun a => (h5 a).trans (Nat.le_succ _)) tendsto_id)
    have h5 := (key hLK (h1.turns (h L hL))).comp h4
    have h6 (a : ℕ) : (2 * a + 1) / 2 = a := by omega
    simp only [Function.comp_def, even_two_mul, if_true, Nat.not_even_two_mul_add_one, if_false,
      Nat.mul_div_cancel_left _ two_pos, h6] at h5
    refine Tendsto.comp (f := fun a => k + a) (g := fun a => eLpNorm (N.term N.weight (v a) - κ) 2
      (T.volume.restrict K)) ?_ (tendsto_atTop_mono (fun a => Nat.le_add_left a k) tendsto_id)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h5.add (hκ K hK).2.2) (fun _ => zero_le) fun a => ?_
    rw [← sub_add_sub_cancel _ (N.term N.weight (w a))]
    exact eLpNorm_add_le (((hs a).memLp_restrict 2 hK).1.sub ((hκ K hK).1 a).1)
      (((hκ K hK).1 a).1.sub (hκ K hK).2.1.1) one_le_two

end MonopoleKnot.SpincBundle

end FurtherProofs
