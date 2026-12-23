/-
Zeros of the equations of monopole trajectories which are near have bounded derivatives.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.JetSize
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.GaugedPath
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.SmoothZeros
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Regularity.Orders

/-!
# Zeros which are near

Near a path which is constant far out the equations of trajectories with gauge fixing are a map on
sections of class `L²_2`.  The zeros of this map which are near a given section have bounded
derivatives of each order on compact sets.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_eventually_orderSize_le`.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Manifold MeasureTheory MonopoleFloer Filter

noncomputable section

namespace FurtherProofs

/-- Bounds near a point by those for sequences. -/
private theorem exists_eventually_le {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {x : X} {S : X → ℝ≥0∞ → Prop} (h : ∀ k : ℕ → X, Tendsto k atTop (𝓝 x) → ∀ r : ℕ → ℝ≥0∞,
      (∀ n, S (k n) (r n)) → ∃ A : ℝ≥0, ∀ᶠ n in atTop, r n ≤ A) :
    ∃ A : ℝ≥0, ∀ᶠ y in 𝓝 x, ∀ r, S y r → r ≤ A := by
  by_contra! h'
  obtain ⟨s, hs⟩ := (𝓝 x).exists_antitone_basis
  have h1 (n : ℕ) : ∃ y ∈ s n, ∃ r, S y r ∧ (n : ℝ≥0) < r := by
    obtain ⟨y, hy, hys⟩ := ((h' n).and_eventually (eventually_mem_set.2 (hs.mem n))).exists
    exact ⟨y, hys, hy⟩
  choose k hk r hr hn using h1
  obtain ⟨A, hA⟩ := h k (hs.tendsto hk) r hr
  obtain ⟨n, h2, h3⟩ := (hA.and (eventually_ge_atTop ⌈A⌉₊)).exists
  exact (hn n).not_ge (h2.trans (by exact_mod_cast Nat.ceil_le.1 h3))

/-- Sequences of sections which converge in `L²_2` are Cauchy sequences in `L²_1`. -/
private theorem InstantonKnot.MetricBundle.tendsto_eLpNorm_orderSize_one {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    {n : ℕ} {T : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F : MetricBundle T V} {k : ℕ → F.secondJets} {K : F.secondJets}
    (hk : Tendsto k atTop (𝓝 K)) {w : ℕ → M → V} (hw : ∀ n, F.IsSecondJet (k n).1 (w n))
    (L : Set M) : Tendsto (fun q : ℕ × ℕ => eLpNorm (F.orderSize 1 fun x => w q.1 x - w q.2 x) 2
      (T.volume.restrict L)) atTop (𝓝 0) := by
  have h1 := (hk.comp tendsto_fst).edist (hk.comp tendsto_snd)
  rw [prod_atTop_atTop_eq, edist_self] at h1
  refine MonopoleKnot.tendsto_zero_of_le_mul (C := 2) ENNReal.ofNat_ne_top h1
    (.of_forall fun q => ?_)
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    (((hw q.1).sub (hw q.2)).fst.eLpNorm_orderSize_le.trans
      (mul_le_mul' le_rfl ((WithLp.enorm_fst_le _ _).trans_eq (edist_eq_enorm_sub _ _).symm)))

namespace MonopoleKnot.SliceDatum

open InstantonKnot

variable {D : SliceDatum} {p : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {C : Set (MonopoleFloer.Field D.Slice)} {b : ℝ → MonopoleFloer.Field D.Slice}
  {v : ℝ × D.Slice → PairSpace} {J K : D.spinc.pairs.secondJets}
  {F : D.spinc.pairs.secondJets → D.spinc.targets.jets}
  {B : D.spinc.pairs.secondJets →L[ℝ] D.spinc.targets.jets}

/-- Sequences of solutions which converge in `L²_2` converge with all derivatives. -/
private theorem tendsto_eLpNorm_orderSize (hp : IsTame D.isLocalFrameOn D.field p)
    {u : ℝ × D.Slice → PairSpace} (hu : D.spinc.pairs.IsSmooth u)
    {k : ℕ → D.spinc.pairs.secondJets} (hk : Tendsto k atTop (𝓝 K))
    {w : ℕ → ℝ × D.Slice → PairSpace} (hw : ∀ n, D.spinc.pairs.IsSecondJet (k n).1 (w n))
    (h0 : ∀ n x, D.equation p (u + w n) x + SpincBundle.fixing D.metric.cylinder u (w n) x = 0)
    (m : ℕ) {L : Set (ℝ × D.Slice)} (hL : IsCompact L) : Tendsto (fun q : ℕ × ℕ => eLpNorm
      (D.spinc.pairs.orderSize m fun x => w q.1 x - w q.2 x) 2
        (D.metric.cylinder.volume.restrict L)) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := exists_neckTerm hp
  simp only [hN] at h0
  exact D.spinc.tendsto_eLpNorm_orderSize (fun _ : Unit => N) (fun _ => 1) (η := 0) hu
    (fun n => (hw n).fst.isSmooth) (by simpa [Pi.add_def] using h0)
    (fun L _ => MetricBundle.tendsto_eLpNorm_orderSize_one hk hw L) m hL

/-- **Zeros which are near** in `L²_2` have bounded derivatives on compact sets. -/
theorem exists_eventually_orderSize_le (hp : IsTame D.isLocalFrameOn D.field p)
    (hb : IsBasePath C b) (hJ : D.spinc.pairs.IsSecondJet J.1 v) (hF : D.IsEquationMap b p F)
    (hB : D.IsFixingMap (D.pathEquiv (0, b) + v) B) {L : Set (ℝ × D.Slice)} (hL : IsCompact L)
    (m : ℕ) : ∃ A : ℝ≥0, ∀ᶠ K' in 𝓝 K, F (J + K') + B K' = 0 → ∀ w,
      D.spinc.pairs.IsSecondJet K'.1 w → ∀ x ∈ L, D.spinc.pairs.orderSize m w x ≤ A := by
  have key := exists_eventually_le (x := K) (S := fun K' r => F (J + K') + B K' = 0 ∧ ∃ w,
    D.spinc.pairs.IsSecondJet K'.1 w ∧ ∃ x ∈ L, D.spinc.pairs.orderSize m w x = r)
    fun k hk r hr => ?_
  · exact key.imp fun A h => h.mono fun K' hK' h0 w hw x hx => hK' _ ⟨h0, w, hw, x, hx, rfl⟩
  choose hk0 w hw x hxL hx using hr
  obtain ⟨L', hL', hLL⟩ := exists_compact_superset hL
  obtain ⟨A, hA⟩ := MetricBundle.exists_eventually_orderSize_le (m := m) hL hLL
    (fun n => (hw n).fst.isSmooth) (tendsto_eLpNorm_orderSize hp (isSmooth_pathEquiv_add hb hJ) hk
      hw (fun n => equation_add_fixing_eq_zero hp hb hJ hF hB (hk0 n) (hw n)) _ hL')
  exact ⟨A, hA.mono fun n hn => (hx n).symm.trans_le (hn _ (hxL n))⟩

end MonopoleKnot.SliceDatum

end FurtherProofs
