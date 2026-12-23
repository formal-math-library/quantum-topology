/-
Variations of pairs which converge solve the Seiberg-Witten equations with bounded derivatives.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Leibniz
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Regularity.Orders

/-!
# Variations of converging pairs

Let pairs `u a` converge with all derivatives, and let variations `v a` which tend to zero in `L²_1`
solve the difference of the Seiberg-Witten equations for `u a + v a` with gauge fixing and for
`u a`, with a tame perturbation on a neck.  Then all derivatives of the variations are bounded on
compact sets.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.exists_eventually_orderSize_le`: the bounds.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Module Filter

noncomputable section

namespace FurtherProofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]

namespace InstantonKnot

section Vanishing

universe w

variable {α : Type*} {l : Filter α} {m n : ℕ} {T : MetricFrame I M n} {K K' : Set M}
  {V V' V'' : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  [NormedAddCommGroup V''] [InnerProductSpace ℝ V''] [FiniteDimensional ℝ V'']
  {F : MetricBundle T V} {F' : MetricBundle T V'} {F'' : MetricBundle T V''} {f g : α → M → V}
  {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''}

/-- The sections tend to zero on `K` with their derivatives up to the order `m`, in square mean. -/
private structure Vanishes (F : MetricBundle T V) (K : Set M) (m : ℕ) (l : Filter α)
    (f : α → M → V) : Prop where
  isSmooth (a : α) : F.IsSmooth (f a)
  tendsto : Tendsto (fun a => eLpNorm (F.orderSize m (f a)) 2 (T.volume.restrict K)) l (𝓝 0)

namespace Vanishes

private theorem add (hf : Vanishes F K m l f) (hg : Vanishes F K m l g) :
    Vanishes F K m l fun a x => f a x + g a x where
  isSmooth a := (hf.isSmooth a).add (hg.isSmooth a)
  tendsto := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hf.tendsto.add hg.tendsto) (fun _ => zero_le) fun a => ?_
    exact (eLpNorm_mono_enorm fun x => MetricBundle.orderSize_add_le m (hf.isSmooth a)
      (hg.isSmooth a) x).trans (eLpNorm_add_le
        (MetricBundle.measurable_orderSize m (hf.isSmooth a)).aestronglyMeasurable
        (MetricBundle.measurable_orderSize m (hg.isSmooth a)).aestronglyMeasurable one_le_two)

private theorem neg (hf : Vanishes F K m l f) : Vanishes F K m l fun a x => -f a x where
  isSmooth a := (hf.isSmooth a).neg
  tendsto := by
    have h : IsParallel F F (-LinearMap.id) :=
      ⟨fun _ v => map_neg (F.turn _ _) v, fun _ i v => map_neg (F.form _ i _) v⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf.tendsto
      (fun _ => zero_le) fun a => eLpNorm_mono_enorm fun x =>
        h.orderSize_le (fun v => (norm_neg v).le) m (hf.isSmooth a) x

private theorem sub (hf : Vanishes F K m l f) (hg : Vanishes F K m l g) :
    Vanishes F K m l fun a x => f a x - g a x := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

private theorem comp {β : Type*} {l' : Filter β} {φ : β → α} (hf : Vanishes F K m l f)
    (h : Tendsto φ l' l) : Vanishes F K m l' fun b => f (φ b) where
  isSmooth b := hf.isSmooth (φ b)
  tendsto := hf.tendsto.comp h

private theorem difference {f : ℕ → M → V} (hf : Vanishes F K m atTop f) :
    Vanishes F K m atTop fun (p : ℕ × ℕ) x => f p.1 x - f p.2 x := by
  rw [← prod_atTop_atTop_eq]
  exact (hf.comp tendsto_fst).sub (hf.comp tendsto_snd)

end Vanishes

/-- Products with a factor which is bounded with its derivatives. -/
private theorem exists_eLpNorm_product_le [T2Space M] (hB : IsParallelPairing F F' F'' B)
    (hK : IsCompact K) (m : ℕ) : ∃ C : ℝ≥0, ∀ f g, F.IsSmooth f → F'.IsSmooth g → ∀ s : ℝ≥0,
      (∀ x ∈ K, F.orderSize m f x ≤ s) →
      eLpNorm (F''.orderSize m fun x => B (f x) (g x)) 2 (T.volume.restrict K) ≤
        (C * s : ℝ≥0) * eLpNorm (F'.orderSize m g) 2 (T.volume.restrict K) := by
  obtain ⟨C, hC⟩ := hB.exists_orderSize_le m
  refine ⟨C, fun f g hf hg s hs => eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul'
    (ae_restrict_of_forall_mem hK.measurableSet fun x hx => ?_) 2⟩
  simpa using hC f g hf hg x 1 s (F'.orderSize m g x) le_rfl
    (fun i hi => by simpa using (MetricBundle.orderSize_le_orderSize hi).trans (hs x hx))
    (fun i hi => by simpa using MetricBundle.orderSize_le_orderSize hi)

/-- Products of two sections, the first of which tends to zero uniformly. -/
private theorem Vanishes.product_left [T2Space M] (hB : IsParallelPairing F F' F'' B)
    (hK : IsCompact K) (hf : ∀ a, F.IsSmooth (f a)) {s : α → ℝ≥0} (hs : Tendsto s l (𝓝 0))
    (hfs : ∀ᶠ a in l, ∀ x ∈ K, F.orderSize m (f a) x ≤ s a) {g : α → M → V'}
    (hg : ∀ a, F'.IsSmooth (g a)) {D : ℝ≥0}
    (hD : ∀ᶠ a in l, eLpNorm (F'.orderSize m (g a)) 2 (T.volume.restrict K) ≤ D) :
    Vanishes F'' K m l fun a x => B (f a x) (g a x) where
  isSmooth a := hB.isSmooth (hf a) (hg a)
  tendsto := by
    obtain ⟨C, hC⟩ := exists_eLpNorm_product_le hB hK m
    have h1 : Tendsto (fun a => ((C * s a * D : ℝ≥0) : ℝ≥0∞)) l (𝓝 0) := by
      simpa using ENNReal.tendsto_coe.2 ((hs.const_mul C).mul_const D)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [hfs, hD] with a h2 h3
    exact (hC _ _ (hf a) (hg a) _ h2).trans ((mul_le_mul' le_rfl h3).trans_eq
      (ENNReal.coe_mul _ _).symm)

/-- Products of a fixed section with sections which tend to zero. -/
private theorem Vanishes.product_right [T2Space M] (hB : IsParallelPairing F F' F'' B)
    (hK : IsCompact K) {f : M → V} (hf : F.IsSmooth f) {g : α → M → V'}
    (hg : Vanishes F' K m l g) : Vanishes F'' K m l fun a x => B (f x) (g a x) where
  isSmooth a := hB.isSmooth hf (hg.isSmooth a)
  tendsto := by
    obtain ⟨C, hC⟩ := exists_eLpNorm_product_le hB hK m
    obtain ⟨A, hA⟩ := hf.exists_orderSize_le_of_isCompact hK m
    exact MonopoleKnot.tendsto_zero_of_le_mul (C := (C * A : ℝ≥0)) ENNReal.coe_ne_top hg.tendsto
      (.of_forall fun a => hC _ _ hf (hg.isSmooth a) _ hA)

/-- Uniform bounds are bounds in square mean. -/
private theorem exists_eLpNorm_le [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M]
    (T : MetricFrame I M n) (hK : IsCompact K) : ∃ C : ℝ≥0, ∀ (f : M → ℝ≥0∞) (s : ℝ≥0),
      (∀ x ∈ K, f x ≤ s) → eLpNorm f 2 (T.volume.restrict K) ≤ C * s := by
  have h0 : T.volume.restrict K univ ≠ ⊤ := by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top.ne
  lift T.volume.restrict K univ ^ (2 : ℝ≥0∞).toReal⁻¹ to ℝ≥0 using
    ENNReal.rpow_ne_top_of_nonneg (by positivity) h0 with C hC
  refine ⟨C, fun f s hf => (eLpNorm_le_of_ae_enorm_bound
    (ae_restrict_of_forall_mem hK.measurableSet hf)).trans_eq ?_⟩
  rw [← hC, smul_eq_mul, mul_comm]

end Vanishing

end InstantonKnot

open InstantonKnot

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- **Variations of centres which converge.** -/
theorem MonopoleKnot.SpincBundle.exists_eventually_orderSize_le {T : MetricFrame I M 4}
    {S : SpincBundle T} (N : S.NeckTerm) {u₀ : M → PairSpace} {u v : ℕ → M → PairSpace}
    (hu₀ : S.pairs.IsSmooth u₀) (hu : ∀ a, S.pairs.IsSmooth (u a))
    (hv : ∀ a, S.pairs.IsSmooth (v a))
    (hu' : ∀ m K, IsCompact K → ∃ s : ℕ → ℝ≥0, Tendsto s atTop (𝓝 0) ∧
      ∀ᶠ a in atTop, ∀ x ∈ K, S.pairs.orderSize m (fun y => u a y - u₀ y) x ≤ s a)
    (h1 : ∀ K, IsCompact K → Tendsto (fun a =>
      eLpNorm (S.pairs.orderSize 1 (v a)) 2 (T.volume.restrict K)) atTop (𝓝 0))
    (h0 : ∀ K, IsCompact K → ∀ᶠ a in atTop, ∀ x ∈ K, S.linearisation (u a) (v a) x +
      (1 / 2 : ℝ) • pairProduct (v a x) (v a x) + (N.term N.weight (fun y => u a y + v a y) x -
        N.term N.weight (u a) x) = 0)
    (m : ℕ) {K : Set M} (hK : IsCompact K) :
    ∃ A : ℝ≥0, ∀ᶠ a in atTop, ∀ x ∈ K, S.pairs.orderSize m (v a) x ≤ A := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hB := S.isParallelPairing_pairProduct
  have h2 (m : ℕ) (K : Set M) (hK : IsCompact K) :
      Vanishes S.pairs K m atTop fun (p : ℕ × ℕ) x => u p.1 x - u p.2 x := by
    obtain ⟨s, hs, hus⟩ := hu' m K hK
    obtain ⟨C, hC⟩ := exists_eLpNorm_le T hK
    have h : Vanishes S.pairs K m atTop fun a x => u a x - u₀ x :=
      ⟨fun a => (hu a).sub hu₀, MonopoleKnot.tendsto_zero_of_le_mul (C := (C : ℝ≥0∞))
        ENNReal.coe_ne_top (by simpa using ENNReal.tendsto_coe.2 hs)
          (hus.mono fun a ha => hC _ _ ha)⟩
    simpa only [sub_sub_sub_cancel_right] using h.difference
  have h3 (K : Set M) (hK : IsCompact K) : Vanishes S.pairs K 1 atTop v := ⟨hv, h1 K hK⟩
  have h4 (m : ℕ) (K : Set M) (hK : IsCompact K)
      (h : ∀ K, IsCompact K → Vanishes S.pairs K m atTop fun (p : ℕ × ℕ) x => v p.1 x - v p.2 x)
      (hm : 1 ≤ m) :
      Tendsto (fun p : ℕ × ℕ => eLpNorm (S.targets.orderSize m fun x =>
        (∑ i, pairSymbol i (S.pairs.deriv i (v p.1) x) +
          ((1 / 2 : ℝ) • pairProduct) (v p.1 x) (v p.1 x)) -
        (∑ i, pairSymbol i (S.pairs.deriv i (v p.2) x) +
          ((1 / 2 : ℝ) • pairProduct) (v p.2 x) (v p.2 x))) 2 (T.volume.restrict K)) atTop
            (𝓝 0) := by
    -- the products
    have h5 : Vanishes S.targets K m atTop fun (p : ℕ × ℕ) x =>
        pairProduct (u p.1 x) (v p.1 x) - pairProduct (u p.2 x) (v p.2 x) := by
      obtain ⟨s, hs, hus⟩ := hu' m K hK
      obtain ⟨D, hD⟩ : ∃ D : ℝ≥0, ∀ᶠ a in atTop,
          eLpNorm (S.pairs.orderSize m (v a)) 2 (T.volume.restrict K) ≤ D := by
        obtain ⟨n, hn⟩ := eventually_atTop_prod_self.1
          ((h K hK).tendsto.eventually_le_const one_pos)
        obtain ⟨A, hA⟩ := (hv n).exists_orderSize_le_of_isCompact hK m
        obtain ⟨C, hC⟩ := exists_eLpNorm_le T hK
        refine ⟨1 + C * A, eventually_atTop.2 ⟨n, fun a ha => ?_⟩⟩
        have h6 (x : M) : S.pairs.orderSize m (v a) x ≤
            S.pairs.orderSize m (fun x => v a x - v n x) x + S.pairs.orderSize m (v n) x := by
          simpa using MetricBundle.orderSize_add_le m ((hv a).sub (hv n)) (hv n) x
        refine (eLpNorm_mono_enorm h6).trans ((eLpNorm_add_le
          (MetricBundle.measurable_orderSize m ((hv a).sub (hv n))).aestronglyMeasurable
          (MetricBundle.measurable_orderSize m (hv n)).aestronglyMeasurable one_le_two).trans ?_)
        exact (add_le_add (hn a n ha le_rfl) (hC _ _ hA)).trans_eq (by simp)
      have h6 := Vanishes.product_left hB hK (fun a => (hu a).sub hu₀) hs hus hv hD
      refine (congrArg (Vanishes S.targets K m atTop) (funext fun p => funext fun x => ?_)).mp
        ((Vanishes.product_right hB hK hu₀ (h K hK)).add h6.difference)
      simp only [map_sub, LinearMap.sub_apply]
      abel
    -- the perturbations
    have h6 {w : ℕ → M → PairSpace} (hw : ∀ a, S.pairs.IsSmooth (w a))
        (hw' : ∀ K, IsCompact K → Vanishes S.pairs K m atTop fun (p : ℕ × ℕ) x =>
          w p.1 x - w p.2 x) :
        Vanishes S.targets K m atTop fun (p : ℕ × ℕ) x =>
          N.term N.weight (w p.1) x - N.term N.weight (w p.2) x := by
      obtain ⟨L, hL, h7⟩ := N.exists_tendsto_eLpNorm_sub hK
      exact ⟨fun p => (N.isSmooth_term (hw _)).sub (N.isSmooth_term (hw _)),
        h7 m hm w hw (hw' L hL).tendsto⟩
    have h7 := h6 (w := fun a x => u a x + v a x) (fun a => (hu a).add (hv a)) fun K hK => by
      simpa only [add_sub_add_comm] using (h2 m K hK).add (h K hK)
    have h8 := (h5.add (h7.sub (h6 hu fun K hK => h2 m K hK))).neg
    obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
    refine h8.tendsto.congr' ?_
    obtain ⟨n, hn⟩ := eventually_atTop.1 (h0 L hL)
    refine eventually_atTop_prod_self.2 ⟨n, fun a b ha hb => eLpNorm_congr_ae
      (ae_restrict_of_forall_mem hK.measurableSet fun x hx =>
        MetricBundle.orderSize_congr_of_eventuallyEq m ?_)⟩
    filter_upwards [mem_interior_iff_mem_nhds.1 (hKL hx)] with y hy
    have h9 (a : ℕ) (ha : n ≤ a) : ∑ i, pairSymbol i (S.pairs.deriv i (v a) y) +
        ((1 / 2 : ℝ) • pairProduct) (v a y) (v a y) = -(pairProduct (u a y) (v a y) +
          (N.term N.weight (fun y => u a y + v a y) y - N.term N.weight (u a) y)) := by
      rw [eq_neg_iff_add_eq_zero, ← hn a ha y hy, linearisation]
      simp only [LinearMap.smul_apply]
      abel
    rw [h9 a ha, h9 b hb]
    abel
  obtain ⟨K', hK', hKK⟩ := exists_compact_superset hK
  refine MetricBundle.exists_eventually_orderSize_le hK hKK hv ?_
  refine S.isParallelSymbol_pairSymbol.tendsto_eLpNorm_orderSize isDiracSymbol_pairSymbol
    (hB.const_smul (1 / 2)) hv (fun _ _ => rfl)
    (fun K hK => (h3 K hK).difference.tendsto)
    (fun m hm h K hK => h4 m K hK (fun K hK => ⟨fun p => (hv _).sub (hv _), h K hK⟩) hm) _ hK'

end FurtherProofs
