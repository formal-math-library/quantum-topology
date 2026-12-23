/-
Conjugations of convergent cocycles over an exhaustion by compact sets, one for each term of the
sequence.
-/
import Canon.Lemmas.Gauge.Patching.Cocycle
import Canon.Lemmas.Gauge.Patching.Extraction
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.Separation.Hausdorff

/-!
# Conjugations over an exhaustion

Let countably many open sets `U a` carry cocycles `gn n a b` that tend with all derivatives to a
cocycle `g`.  Near a compact set in their union they are eventually conjugate to `g` on every
`U a` by functions that tend to one (`GaugePatching.exists_conjugation_near`).  Over an increasing
sequence of compact sets a diagonal choice gives one family `h n a` for each term, which conjugates
`gn n` to `g` near every one of the compact sets for large `n` and tends to one with all
derivatives: the isomorphisms over the complement of the bubbling points in Uhlenbeck's compactness
theorem.

## Main results

* `SmoothConvergence.TendstoNearM.chart`: convergence read in a chart at another point.
* `GaugePatching.exists_conjugation_near`: conjugation on all the sets near one compact set.
* `GaugePatching.exists_conjugation_exhaustion`: the diagonal choice.
-/

open Filter Set Metric
open scoped Topology ContDiff Manifold

namespace SmoothConvergence

variable {ι : Type*} {l : Filter ι} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {f : ι → M → F} {g : M → F}

/-- Convergence near a point of the chart at `x` can be read in that chart. -/
theorem TendstoNearM.chart {x : M} {z : E} (hz : z ∈ (extChartAt I x).target)
    (h : TendstoNearM I l f g ((extChartAt I x).symm z)) :
    TendstoNear l (fun i => f i ∘ (extChartAt I x).symm) (g ∘ (extChartAt I x).symm) z := by
  set ex := extChartAt I x
  set ey := extChartAt I (ex.symm z)
  set O : Set E := ex.target ∩ ex.symm ⁻¹' ey.source
  have hO : IsOpen O := (continuousOn_extChartAt_symm x).isOpen_inter_preimage
    (isOpen_extChartAt_target x) (isOpen_extChartAt_source _)
  have hzO : z ∈ O := ⟨hz, mem_extChartAt_source (I := I) (ex.symm z)⟩
  have hφ : ContDiffOn ℝ ∞ (ey ∘ ex.symm) O := by
    refine contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (x := ex.symm z)).comp
      ((contMDiffOn_extChartAt_symm x).mono inter_subset_left) fun w hw => ?_)
    rw [← extChartAt_source I]
    exact hw.2
  have h' : TendstoNear l (fun i => f i ∘ ey.symm) (g ∘ ey.symm) ((ey ∘ ex.symm) z) := h
  refine (h'.comp_right hO hzO hφ).congr (hO.mem_nhds hzO)
    (Eventually.of_forall fun i w hw => ?_) fun w hw => ?_
  · simp only [Function.comp_apply]
    rw [ey.left_inv hw.2]
  · simp only [Function.comp_apply]
    rw [ey.left_inv hw.2]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Along a compact set of convergence each derivative of the difference is eventually small. -/
theorem eventually_norm_iteratedFDeriv_lt {K : Set E} (hK : IsCompact K) {f : ι → E → F}
    {g : E → F} (h : ∀ z ∈ K, TendstoNear l f g z) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ z ∈ K, ‖iteratedFDeriv ℝ j (f i - g) z‖ < ε := by
  refine hK.induction_on (p := fun s => ∀ᶠ i in l, ∀ z ∈ s, ‖iteratedFDeriv ℝ j (f i - g) z‖ < ε)
    (Eventually.of_forall fun _ _ h => absurd h (notMem_empty _))
    (fun s t hst ht => ht.mono fun i hi y hy => hi y (hst hy))
    (fun s t hs ht => by
      filter_upwards [hs, ht] with i hi hi' y hy
      exact hy.elim (hi y) (hi' y)) fun z hz => ?_
  obtain ⟨V, hV, hzV, -, -, hd⟩ := h z hz
  exact ⟨V, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hzV), hd j j le_rfl ε hε⟩

end SmoothConvergence

namespace GaugePatching

open SmoothConvergence

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  {S N : Set 𝔸} {r : 𝔸 → 𝔸} {κ : Type*} {U : κ → Set M} {gn : ℕ → κ → κ → M → 𝔸}
  {g : κ → κ → M → 𝔸}

/-- **Conjugation near a compact set.**  Near a compact set in the union of the sets `U a`,
cocycles tending to a cocycle are eventually conjugate to it on every `U a`, by functions tending
to one. -/
theorem exists_conjugation_near (hS : IsRetractGroup S N r) (hU : ∀ a, IsOpen (U a))
    (hconv : ∀ a b, ∀ x ∈ U a ∩ U b, TendstoNearM I atTop (fun n => gn n a b) (g a b) x)
    (hreg : ∀ a b, ∀ᶠ n in atTop, ∀ x ∈ U a ∩ U b,
      gn n a b x ∈ S ∧ ContMDiffAt I 𝓘(ℝ, 𝔸) ∞ (gn n a b) x)
    (hgmem : ∀ a b, ∀ x ∈ U a ∩ U b, g a b x ∈ S)
    (hcoc : ∀ a b c, ∀ᶠ n in atTop, ∀ x ∈ U a ∩ U b ∩ U c,
      gn n a b x * gn n b c x = gn n a c x)
    (hgcoc : ∀ a b c, ∀ x ∈ U a ∩ U b ∩ U c, g a b x * g b c x = g a c x)
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ ⋃ a, U a) :
    ∃ (W : Set M) (h : ℕ → κ → M → 𝔸), IsOpen W ∧ K ⊆ W ∧
      (∀ c, ∀ x ∈ W ∩ U c, TendstoNearM I atTop (fun n => h n c) (fun _ => 1) x) ∧
      ∀ c d, ∀ᶠ n in atTop, ∀ x ∈ W ∩ (U c ∩ U d), h n c x ∈ S ∧
        ContMDiffAt I 𝓘(ℝ, 𝔸) ∞ (h n c) x ∧ h n c x * gn n c d x = g c d x * h n d x := by
  classical
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU hKU
  obtain ⟨L, hL, hLU, hKL⟩ := hK.finite_compact_cover s U (fun a _ => hU a) hs
  obtain ⟨V, h, hV, hconvh, hev⟩ := exists_conjugation_of_tendsto (l := atTop) (I := I) hS
    (U := fun a : ↥s => U a) (fun a => hU a) (gn := fun n (a b : ↥s) => gn n a b)
    (g := fun a b : ↥s => g a b) (fun a b => hconv a b)
    (by
      filter_upwards [eventually_all.2 fun a : ↥s => eventually_all.2 fun b : ↥s => hreg a b]
        with n hn a b x hx
      exact (hn a b x hx).1)
    (fun a b => hgmem a b)
    (eventually_all.2 fun a : ↥s => eventually_all.2 fun b : ↥s => eventually_all.2 fun c : ↥s =>
      hcoc a b c)
    (fun a b c => hgcoc a b c) Finset.univ (fun a => L a) (fun a => hL a) (fun a => hLU a)
  set W : Set M := ⋃ a : ↥s, V a with hWdef
  let h' : ℕ → κ → M → 𝔸 := fun n c x =>
    if hx : ∃ a : ↥s, x ∈ V a then g c hx.choose x * h n hx.choose x * gn n hx.choose c x else 1
  have hunit : ∀ a b, ∀ x ∈ U a ∩ U b, IsUnit (g a b x) := fun a b x hx =>
    hS.isUnit _ (hgmem a b x hx)
  have hgaa : ∀ a, ∀ x ∈ U a, g a a x = 1 := fun a x hx => by
    refine (hunit a a x ⟨hx, hx⟩).mul_left_cancel ?_
    rw [mul_one]
    exact hgcoc a a a x ⟨⟨hx, hx⟩, hx⟩
  -- locally the new functions are given by one index
  have hlocal : ∀ (b : ↥s) (c : κ), ∀ᶠ n in atTop,
      EqOn (h' n c) (fun x => g c b x * h n b x * gn n b c x) (V b ∩ U c) := by
    intro b c
    filter_upwards [hev, eventually_all.2 fun a : ↥s => hreg a c,
      eventually_all.2 fun a : ↥s => hcoc a b c] with n hn _ hco x hx
    have hex : ∃ a : ↥s, x ∈ V a := ⟨b, hx.1⟩
    show (if hx : ∃ a : ↥s, x ∈ V a then g c hx.choose x * h n hx.choose x * gn n hx.choose c x
      else 1) = _
    rw [dif_pos hex]
    generalize hex.choose_spec = ha
    revert ha
    generalize hex.choose = a
    intro ha
    have hxa : x ∈ U a := (hV a).2.2 ha
    have hxb : x ∈ U b := (hV b).2.2 hx.1
    have hab := (hn a (Finset.mem_univ a) x ha).2.2 b (Finset.mem_univ b) hx.1
    rw [← hco a x ⟨⟨hxa, hxb⟩, hx.2⟩, mul_assoc (g c a x), ← mul_assoc (h n a x), hab,
      ← mul_assoc, ← mul_assoc, hgcoc c a b x ⟨⟨hx.2, hxa⟩, hxb⟩]
  have hWU : ∀ b : ↥s, V b ⊆ U b := fun b => (hV b).2.2
  refine ⟨W, h', isOpen_iUnion fun a => (hV a).1, fun x hx => ?_, fun c x hx => ?_, fun c d => ?_⟩
  · rw [hKL] at hx
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion.2 ⟨⟨a, ha⟩, (hV ⟨a, ha⟩).2.1 hxa⟩
  · obtain ⟨b, hxb⟩ := mem_iUnion.1 hx.1
    have hxU : x ∈ U b := hWU b hxb
    have hg : TendstoNearM I (atTop : Filter ℕ) (fun _ => g c b) (g c b) x := by
      obtain ⟨O, hO, hxO, -, hgO⟩ := (hconv c b x ⟨hx.2, hxU⟩).exists_contMDiffOn
      exact tendstoNearM_const hO hxO hgO
    have h1 := (hg.comp₂ (hconvh b (Finset.mem_univ b) x hxb) (Φ := (· * ·)) contDiff_mul).comp₂
      (hconv b c x ⟨hxU, hx.2⟩) (Φ := (· * ·)) contDiff_mul
    refine h1.congr (((hV b).1.inter (hU c)).mem_nhds ⟨hxb, hx.2⟩) (hlocal b c) fun y hy => ?_
    simp only [mul_one]
    rw [hgcoc c b c y ⟨⟨hy.2, hWU b hy.1⟩, hy.2⟩, hgaa c y hy.2]
  · filter_upwards [hev, eventually_all.2 fun b : ↥s => hreg b c,
      eventually_all.2 fun b : ↥s => hlocal b c, eventually_all.2 fun b : ↥s => hlocal b d,
      eventually_all.2 fun b : ↥s => hcoc b c d] with n hn hrc hlc hld hco x hx
    obtain ⟨b, hxb⟩ := mem_iUnion.1 hx.1
    have hxU : x ∈ U b := hWU b hxb
    have hnb := hn b (Finset.mem_univ b) x hxb
    rw [hlc b ⟨hxb, hx.2.1⟩, hld b ⟨hxb, hx.2.2⟩]
    refine ⟨hS.mul_mem _ (hS.mul_mem _ (hgmem c b x ⟨hx.2.1, hxU⟩) _ hnb.1) _
      (hrc b x ⟨hxU, hx.2.1⟩).1, ?_, ?_⟩
    · obtain ⟨O, hO, hxO, -, hgO⟩ := (hconv c b x ⟨hx.2.1, hxU⟩).exists_contMDiffOn
      refine ContMDiffAt.congr_of_eventuallyEq ?_ (eventually_of_mem
        (((hV b).1.inter (hU c)).mem_nhds ⟨hxb, hx.2.1⟩) (hlc b))
      exact (contDiff_mul (𝕜 := ℝ) (𝔸 := 𝔸)).contDiffAt.comp_contMDiffAt
        (((contDiff_mul (𝕜 := ℝ) (𝔸 := 𝔸)).contDiffAt.comp_contMDiffAt
          ((hgO.contMDiffAt (hO.mem_nhds hxO)).prodMk_space hnb.2.1)).prodMk_space
          (hrc b x ⟨hxU, hx.2.1⟩).2)
    · rw [mul_assoc, hco b x ⟨⟨hxU, hx.2.1⟩, hx.2.2⟩, ← mul_assoc, ← mul_assoc,
        hgcoc c d b x ⟨⟨hx.2.1, hx.2.2⟩, hxU⟩]

/-- **Conjugations over an exhaustion.**  For cocycles tending to a cocycle there is one family
`h n` for each term that, for large `n`, conjugates `gn n` to `g` on the interior of each set of
the exhaustion, and that tends to one with all derivatives. -/
theorem exists_conjugation_exhaustion [SecondCountableTopology M] [Countable κ]
    (hS : IsRetractGroup S N r) (hU : ∀ a, IsOpen (U a))
    (hconv : ∀ a b, ∀ x ∈ U a ∩ U b, TendstoNearM I atTop (fun n => gn n a b) (g a b) x)
    (hreg : ∀ a b, ∀ᶠ n in atTop, ∀ x ∈ U a ∩ U b,
      gn n a b x ∈ S ∧ ContMDiffAt I 𝓘(ℝ, 𝔸) ∞ (gn n a b) x)
    (hgmem : ∀ a b, ∀ x ∈ U a ∩ U b, g a b x ∈ S)
    (hcoc : ∀ a b c, ∀ᶠ n in atTop, ∀ x ∈ U a ∩ U b ∩ U c,
      gn n a b x * gn n b c x = gn n a c x)
    (hgcoc : ∀ a b c, ∀ x ∈ U a ∩ U b ∩ U c, g a b x * g b c x = g a c x)
    {K : ℕ → Set M} (hK : ∀ m, IsCompact (K m)) (hKmono : Monotone K)
    (hKU : ∀ m, K m ⊆ ⋃ a, U a) :
    ∃ h : ℕ → κ → M → 𝔸,
      (∀ a m, ∀ x ∈ interior (K m) ∩ U a,
        TendstoNearM I atTop (fun n => h n a) (fun _ => 1) x) ∧
      ∀ a b m, ∀ᶠ n in atTop, ∀ x ∈ interior (K m) ∩ (U a ∩ U b), h n a x ∈ S ∧
        ContMDiffAt I 𝓘(ℝ, 𝔸) ∞ (h n a) x ∧ h n a x * gn n a b x = g a b x * h n b x := by
  classical
  have : ProperSpace E := FiniteDimensional.proper_real E
  choose W hl hWo hKW hlconv hlev using fun m =>
    exists_conjugation_near hS hU hconv hreg hgmem hcoc hgcoc (hK m) (hKU m)
  -- small balls in charts
  have hball : ∀ (a : κ) (x : ↥(U a ∩ ⋃ m, interior (K m))), ∃ (ρ : ℝ) (m : ℕ), 0 < ρ ∧
      closedBall (extChartAt I (x : M) x) ρ ⊆
        (extChartAt I (x : M)).target ∩ (extChartAt I (x : M)).symm ⁻¹' (U a ∩ interior (K m)) := by
    rintro a ⟨x, hxa, hxK⟩
    obtain ⟨m, hxm⟩ := mem_iUnion.1 hxK
    obtain ⟨ρ, hρ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (((continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
        ((hU a).inter isOpen_interior)).mem_nhds
        (show extChartAt I x x ∈ (extChartAt I x).target ∩
            (extChartAt I x).symm ⁻¹' (U a ∩ interior (K m)) from
          ⟨mem_extChartAt_target x, by rw [mem_preimage, extChartAt_to_inv x]; exact ⟨hxa, hxm⟩⟩))
    exact ⟨ρ, m, hρ, hsub⟩
  choose ρ lev hρ hsub using hball
  let piece : ∀ a : κ, ↥(U a ∩ ⋃ m, interior (K m)) → Set M := fun a x =>
    (extChartAt I (x : M)).source ∩ extChartAt I (x : M) ⁻¹' ball (extChartAt I (x : M) x) (ρ a x)
  have hcover : ∀ a, ∃ t : Set ↥(U a ∩ ⋃ m, interior (K m)), t.Countable ∧
      ∀ y : ↥(U a ∩ ⋃ m, interior (K m)), ∃ x ∈ t, (y : M) ∈ piece a x := by
    intro a
    obtain ⟨t, htc, htu⟩ := TopologicalSpace.isOpen_iUnion_countable (piece a) fun x =>
      (continuousOn_extChartAt (I := I) (x : M)).isOpen_inter_preimage (isOpen_extChartAt_source _)
        isOpen_ball
    refine ⟨t, htc, fun y => ?_⟩
    have hy : (y : M) ∈ ⋃ x, piece a x := mem_iUnion.2
      ⟨y, mem_extChartAt_source (y : M), mem_ball_self (hρ a y)⟩
    rw [← htu] at hy
    simpa using hy
  choose t htc htcov using hcover
  have : ∀ a, Countable ↥(t a) := fun a => (htc a).to_subtype
  have : Encodable (Σ a, ↥(t a)) := Encodable.ofCountable _
  have : Encodable (κ × κ) := Encodable.ofCountable _
  -- the conditions at level `m`
  let Qd : ℕ → ℕ → Prop := fun m n => ∀ q : Σ a, ↥(t a), Encodable.encode q ≤ m →
    lev q.1 q.2.1 ≤ m → ∀ j : Fin (m + 1),
      ∀ z ∈ closedBall (extChartAt I (q.2.1 : M) q.2.1) (ρ q.1 q.2.1),
        ‖iteratedFDeriv ℝ j (hl m n q.1 ∘ (extChartAt I (q.2.1 : M)).symm -
          (fun _ => (1 : 𝔸)) ∘ (extChartAt I (q.2.1 : M)).symm) z‖ < 1 / (m + 1 : ℝ)
  let Qc : ℕ → ℕ → Prop := fun m n => ∀ p : κ × κ, Encodable.encode p ≤ m →
    ∀ x ∈ W m ∩ (U p.1 ∩ U p.2), hl m n p.1 x ∈ S ∧ ContMDiffAt I 𝓘(ℝ, 𝔸) ∞ (hl m n p.1) x ∧
      hl m n p.1 x * gn n p.1 p.2 x = g p.1 p.2 x * hl m n p.2 x
  have hQ : ∀ m, ∀ᶠ n in atTop, Qd m n ∧ Qc m n := by
    intro m
    refine Eventually.and ?_ ?_
    · have hfin : {q : Σ a, ↥(t a) | Encodable.encode q ≤ m}.Finite :=
        (finite_Iic m).preimage Encodable.encode_injective.injOn
      refine ((eventually_all_finite hfin).2 fun q _ => ?_).mono fun n hn q hq => hn q hq
      by_cases hlev' : lev q.1 q.2.1 ≤ m
      · refine (eventually_all.2 fun j : Fin (m + 1) => ?_).mono fun n hn _ => hn
        refine eventually_norm_iteratedFDeriv_lt (isCompact_closedBall _ _) (fun z hz => ?_) j
          (by positivity)
        have hz' := hsub q.1 q.2.1 hz
        exact TendstoNearM.chart hz'.1 (hlconv m q.1 _
          ⟨hKW m (hKmono hlev' (interior_subset hz'.2.2)), hz'.2.1⟩)
      · exact Eventually.of_forall fun n h => absurd h hlev'
    · have hfin : {p : κ × κ | Encodable.encode p ≤ m}.Finite :=
        (finite_Iic m).preimage Encodable.encode_injective.injOn
      exact ((eventually_all_finite hfin).2 fun p _ => hlev m p.1 p.2).mono fun n hn p hp => hn p hp
  choose N hN using fun m => eventually_atTop.1 (hQ m)
  let μ : ℕ → ℕ := fun n => Nat.findGreatest (fun m => N m ≤ n) n
  have hμ : ∀ m, ∀ᶠ n in atTop, m ≤ μ n ∧ N (μ n) ≤ n := fun m => by
    filter_upwards [eventually_ge_atTop (max m (N m))] with n hn
    exact ⟨Nat.le_findGreatest (le_of_max_le_left hn) (le_of_max_le_right hn),
      Nat.findGreatest_spec (P := fun m => N m ≤ n) (le_of_max_le_left hn) (le_of_max_le_right hn)⟩
  have hconj : ∀ a b m, ∀ᶠ n in atTop, ∀ x ∈ interior (K m) ∩ (U a ∩ U b), hl (μ n) n a x ∈ S ∧
      ContMDiffAt I 𝓘(ℝ, 𝔸) ∞ (hl (μ n) n a) x ∧
        hl (μ n) n a x * gn n a b x = g a b x * hl (μ n) n b x := by
    intro a b m
    filter_upwards [hμ (max m (Encodable.encode (a, b)))] with n hn x hx
    exact ((hN _ n hn.2).2 (a, b) (le_of_max_le_right hn.1) x
      ⟨hKW _ (hKmono (le_of_max_le_left hn.1) (interior_subset hx.1)), hx.2⟩)
  refine ⟨fun n a => hl (μ n) n a, fun a m x hx => ?_, hconj⟩
  obtain ⟨c, hct, hcx⟩ := htcov a ⟨x, hx.2, mem_iUnion.2 ⟨m, hx.1⟩⟩
  set e := extChartAt I (c : M)
  refine TendstoNearM.of_chart hcx.1 ⟨ball (e c) (ρ a c), isOpen_ball, hcx.2, ?_,
    contDiffOn_const, fun k j _ ε hε => ?_⟩
  · filter_upwards [hconj a a (lev a c)] with n hn
    refine contMDiffOn_iff_contDiffOn.1 fun z hz => ?_
    have hz' := hsub a c (ball_subset_closedBall hz)
    exact ((hn _ ⟨hz'.2.2, hz'.2.1, hz'.2.1⟩).2.1.comp z
      ((contMDiffOn_extChartAt_symm (c : M)).contMDiffAt
        ((isOpen_extChartAt_target (c : M)).mem_nhds hz'.1))).contMDiffWithinAt
  · obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt hε
    filter_upwards [hμ (max (max j M₀) (max (Encodable.encode
      (⟨a, c, hct⟩ : Σ a, ↥(t a))) (lev a c)))] with n hn z hz
    have hjn : j ≤ μ n := le_of_max_le_left (le_of_max_le_left hn.1)
    have hMn : M₀ ≤ μ n := le_of_max_le_right (le_of_max_le_left hn.1)
    refine lt_of_lt_of_le ((hN _ n hn.2).1 ⟨a, c, hct⟩
      (le_of_max_le_left (le_of_max_le_right hn.1)) (le_of_max_le_right (le_of_max_le_right hn.1))
      ⟨j, Nat.lt_succ_of_le hjn⟩ z (ball_subset_closedBall hz)) (le_trans ?_ hM₀.le)
    gcongr

end GaugePatching
