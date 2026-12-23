/-
Elementary properties of distances to a link in the boundary.
-/
import Canon.Gauge.NahmPole.Knot.Condition
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Global.AxisDist
import Mathlib.Topology.PartitionOfUnity

/-!
# Distances to a link

Distances to one link are comparable near every point, a distance keeps its bounds in every chart
that straightens the link and may be multiplied by a positive continuous function, and in compact
manifolds every link has one.

## Main results

* `KapustinWitten.IsKnotDistance.eventually_comparable`: two distances are comparable near every
  point.
* `KapustinWitten.IsKnotDistance.mul_pos`: products with positive continuous functions.
* `KapustinWitten.exists_isKnotDistance`: existence.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {k : ℕ} {K : Fin k → Set W} {ρ ρ' : W → ℝ}

namespace KnotLink

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- A chart cut down to an open set. -/
theorem exists_restr {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {V : Set W} (hV : IsOpen V) :
    ∃ φ' ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W, φ'.source = φ.source ∩ V ∧
      coords φ' = coords φ ∧ param φ' = param φ := by
  refine ⟨φ.restr V, restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡∂ 4)) hφ hV, ?_, ?_, ?_⟩
  · rw [φ.restr_source, hV.interior_eq]
  · funext x; rfl
  · funext z; rfl

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- Two sided bounds by the distance to the axis near a point of a link, gathered in one chart. -/
theorem exists_chart_of_eventually {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) {S : Set W} (hS : IsStraightAlong φ S) {x : W}
    (hx : x ∈ φ.source) {f : W → ℝ} {c C : ℝ} (hc : 0 < c)
    (h : ∀ᶠ y in 𝓝 x, c * axisDist (coords φ y) ≤ f y ∧ f y ≤ C * axisDist (coords φ y)) :
    ∃ φ' ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W, ∃ c C : ℝ,
      x ∈ φ'.source ∧ IsStraightAlong φ' S ∧ 0 < c ∧
        ∀ z ∈ domain φ', c * axisDist z ≤ f (param φ' z) ∧ f (param φ' z) ≤ C * axisDist z := by
  obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 h
  obtain ⟨φ', hφ', hsrc, hco, hpa⟩ := exists_restr hφ hVo
  refine ⟨φ', hφ', c, C, hsrc ▸ ⟨hx, hxV⟩, fun y hy => ?_, hc, fun z hz => ?_⟩
  · rw [hco]; exact hS y (hsrc.subst (motive := fun s => y ∈ s) hy).1
  · have hz' := param_mem_source hz
    rw [hsrc] at hz'
    have := hV _ hz'.2
    rwa [← hco, coords_param hz] at this

end KnotLink

open KnotLink

namespace IsKnotDistance

omit [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] in
/-- The bounds and the zero set of a distance straighten the link by themselves. -/
theorem isStraightAlong_of_bounds (hzero : ∀ x, ρ x = 0 ↔ x ∈ ⋃ j, K j)
    {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {c C : ℝ} (hc : 0 < c)
    (hb : ∀ z ∈ domain φ, c * axisDist z ≤ ρ (param φ z) ∧ ρ (param φ z) ≤ C * axisDist z) :
    IsStraightAlong φ (⋃ j, K j) := fun y hy => by
  have hd : axisDist (coords φ y) = 0 ↔ coords φ y 1 = 0 ∧ coords φ y 2 = 0 ∧ coords φ y 3 = 0 := by
    rw [axisDist, Real.sqrt_eq_zero (by positivity),
      add_eq_zero_iff_of_nonneg (by positivity) (sq_nonneg _),
      add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), pow_eq_zero_iff two_ne_zero,
      pow_eq_zero_iff two_ne_zero, pow_eq_zero_iff two_ne_zero, and_assoc]
  obtain ⟨h1, h2⟩ := hb _ (coords_mem_domain hy)
  rw [param_coords hy] at h1 h2
  have h0 : (0 : ℝ) ≤ axisDist (coords φ y) := Real.sqrt_nonneg _
  rw [← hzero, ← hd]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [h] at h1; nlinarith
  · rw [h, mul_zero] at h1 h2; linarith

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- **A distance keeps its bounds in every chart that straightens the link.** -/
theorem eventually_bounds (hρ : IsKnotDistance K ρ)
    {ψ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hψS : IsStraightAlong ψ (⋃ j, K j)) {x : W}
    (hx : x ∈ ⋃ j, K j) (hxψ : x ∈ ψ.source) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ y in 𝓝 x, c * axisDist (coords ψ y) ≤ ρ y ∧ ρ y ≤ C * axisDist (coords ψ y) := by
  obtain ⟨-, -, -, hloc⟩ := hρ
  obtain ⟨φ, hφ, c, C, hxφ, hφS, hc, hb⟩ := hloc x hx
  obtain ⟨L, hL, hev⟩ := exists_axisDist_comparable hφ hψ hφS hψS hxφ hxψ hx
  refine ⟨c / L, max C 1 * L, div_pos hc hL, by positivity, ?_⟩
  have hlim : Tendsto (coords φ) (𝓝 x) (𝓝[domain φ] (coords φ x)) :=
    tendsto_nhdsWithin_iff.2 ⟨(contMDiffOn_coords hφ).continuousOn.continuousAt
      (φ.open_source.mem_nhds hxφ), (φ.open_source.eventually_mem hxφ).mono
        fun y hy => coords_mem_domain hy⟩
  filter_upwards [hlim.eventually hev, φ.open_source.eventually_mem hxφ] with y ⟨_, h1, h2⟩ hy
  rw [param_coords hy] at h1 h2
  obtain ⟨b1, b2⟩ := hb _ (coords_mem_domain hy)
  rw [param_coords hy] at b1 b2
  have h0 : (0 : ℝ) ≤ axisDist (coords φ y) := Real.sqrt_nonneg _
  refine ⟨?_, b2.trans ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ hL]
    nlinarith
  · rw [mul_assoc]
    exact mul_le_mul (le_max_left _ _) h2 h0 (by positivity)

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- **Two distances to a link are comparable near every point.** -/
theorem eventually_comparable (hρ : IsKnotDistance K ρ) (hρ' : IsKnotDistance K ρ') (x : W) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ y in 𝓝 x, ρ y ≤ L * ρ' y ∧ ρ' y ≤ L * ρ y := by
  by_cases hx : x ∈ ⋃ j, K j
  · obtain ⟨φ, hφ, c, C, hxφ, hφS, hc, hb⟩ := hρ.2.2.2 x hx
    obtain ⟨c', C', hc', hC', hev⟩ := hρ'.eventually_bounds hφ hφS hx hxφ
    refine ⟨max C 1 / c' + C' / c, by positivity, ?_⟩
    filter_upwards [hev, φ.open_source.eventually_mem hxφ] with y ⟨b1', b2'⟩ hy
    obtain ⟨b1, b2⟩ := hb _ (coords_mem_domain hy)
    rw [param_coords hy] at b1 b2
    have ha : (0 : ℝ) ≤ axisDist (coords φ y) := Real.sqrt_nonneg _
    have hρy := hρ.2.1 y
    have hρy' := hρ'.2.1 y
    have e1 : max C 1 / c' * (c' * axisDist (coords φ y)) = max C 1 * axisDist (coords φ y) := by
      field_simp
    have e2 : C' / c * (c * axisDist (coords φ y)) = C' * axisDist (coords φ y) := by field_simp
    have u1 : C * axisDist (coords φ y) ≤ max C 1 * axisDist (coords φ y) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) ha
    have u2 := mul_le_mul_of_nonneg_left b1' (show 0 ≤ max C 1 / c' by positivity)
    have u3 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ C' / c by positivity)
    have u4 : 0 ≤ C' / c * ρ' y := by positivity
    have u5 : 0 ≤ max C 1 / c' * ρ y := by positivity
    constructor <;> rw [add_mul] <;> linarith
  · have hpos : ∀ {r : W → ℝ}, IsKnotDistance K r → 0 < r x := fun {r} hr =>
      lt_of_le_of_ne (hr.2.1 x) fun h => hx ((hr.2.2.1 x).1 h.symm)
    set L := 2 * ρ x / ρ' x + 2 * ρ' x / ρ x + 1 with hL
    have h1 := hpos hρ
    have h2 := hpos hρ'
    have hlt : ∀ {r r' : W → ℝ}, Continuous r → Continuous r' → 0 < r x → 0 < r' x →
        2 * r x / r' x < L → ∀ᶠ y in 𝓝 x, r y ≤ L * r' y := fun {r r'} hc hc' h h' hlt =>
      ((hc.tendsto x).eventually_lt ((hc'.tendsto x).const_mul L) (by
        rw [div_lt_iff₀ h'] at hlt; linarith)).mono fun y hy => hy.le
    have p1 : 0 < ρ x / ρ' x := div_pos h1 h2
    have p2 : 0 < ρ' x / ρ x := div_pos h2 h1
    refine ⟨L, by positivity, (hlt hρ.1 hρ'.1 h1 h2 ?_).and (hlt hρ'.1 hρ.1 h2 h1 ?_)⟩ <;>
      rw [hL, mul_div_assoc, mul_div_assoc] <;> linarith

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- **A distance times a positive continuous function is a distance.** -/
theorem mul_pos (hρ : IsKnotDistance K ρ) {u : W → ℝ} (hu : Continuous u) (hpos : ∀ x, 0 < u x) :
    IsKnotDistance K fun x => u x * ρ x := by
  obtain ⟨hc, h0, hz, hloc⟩ := hρ
  refine ⟨hu.mul hc, fun x => mul_nonneg (hpos x).le (h0 x), fun x => ?_, fun x hx => ?_⟩
  · rw [mul_eq_zero, or_iff_right (hpos x).ne', hz]
  obtain ⟨φ, hφ, c, C, hxφ, hS, hc0, hb⟩ := hloc x hx
  refine exists_chart_of_eventually hφ hS hxφ (f := fun x => u x * ρ x)
    (c := u x / 2 * c) (C := 2 * u x * max C 0)
    (by have := hpos x; positivity) ?_
  filter_upwards [φ.open_source.eventually_mem hxφ,
    hu.tendsto x (Ioo_mem_nhds (show u x / 2 < u x by linarith [hpos x])
      (show u x < 2 * u x by linarith [hpos x]))] with y hy ⟨hl, hr⟩
  obtain ⟨b1, b2⟩ := hb _ (coords_mem_domain hy)
  rw [param_coords hy] at b1 b2
  have ha : (0 : ℝ) ≤ axisDist (coords φ y) := Real.sqrt_nonneg _
  have hux := hpos x
  constructor
  · rw [mul_assoc]
    exact mul_le_mul hl.le b1 (by positivity) (hpos y).le
  · rw [mul_assoc (2 * u x)]
    exact mul_le_mul hr.le (b2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ha)) (h0 y)
      (by positivity)

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- A positive multiple of a distance is a distance. -/
theorem const_mul (hρ : IsKnotDistance K ρ) {a : ℝ} (ha : 0 < a) :
    IsKnotDistance K fun x => a * ρ x :=
  hρ.mul_pos continuous_const fun _ => ha

end IsKnotDistance

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- **On a compact manifold every link has a distance.** -/
theorem exists_isKnotDistance [CompactSpace W] [T2Space W] (hK : IsBoundaryLink K) :
    ∃ ρ : W → ℝ, IsKnotDistance K ρ := by
  set S := ⋃ j, K j with hSdef
  have hScl : IsClosed S := isClosed_iUnion_of_finite fun j => (hK.2 j).1
  have hchart : ∀ a : S, ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W,
      (a : W) ∈ φ.source ∧ IsStraightAlong φ S := fun a => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 a.2
    obtain ⟨φ, hφ, ha, hs⟩ := (hK.2 j).2.2.2 _ hj
    have hV : IsOpen (⋂ l, ⋂ _ : l ≠ j, (K l)ᶜ) :=
      isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun _ => (hK.2 l).1.isOpen_compl
    obtain ⟨φ', hφ', hsrc, hco, -⟩ := exists_restr hφ hV
    refine ⟨φ', hφ', hsrc ▸ ⟨ha, mem_iInter₂.2 fun l hl =>
      disjoint_left.1 (hK.1 hl.symm) hj⟩, fun y hy => ?_⟩
    rw [hsrc] at hy
    rw [hco, ← hs y hy.1, hSdef, mem_iUnion]
    refine ⟨fun ⟨l, hl⟩ => ?_, fun h => ⟨j, h⟩⟩
    rcases eq_or_ne l j with rfl | hne
    · exact hl
    · exact absurd hl (mem_iInter₂.1 hy.2 l hne)
  choose φ hφ hmem hstr using hchart
  let U : Option S → Set W := fun a => a.elim Sᶜ fun b => (φ b).source
  have hU : ∀ a, IsOpen (U a) := fun a => by
    cases a
    exacts [hScl.isOpen_compl, (φ _).open_source]
  obtain ⟨f, hf⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hU fun x _ => by
    by_cases hx : x ∈ S
    exacts [mem_iUnion.2 ⟨some ⟨x, hx⟩, hmem ⟨x, hx⟩⟩, mem_iUnion.2 ⟨none, hx⟩]
  let g : Option S → W → ℝ := fun a y => a.elim 1 fun b => axisDist (coords (φ b) y)
  have hg0 : ∀ a y, 0 ≤ g a y := fun a y => by
    cases a
    exacts [zero_le_one, Real.sqrt_nonneg _]
  refine ⟨fun y => ∑ᶠ a, f a y • g a y, ?_, fun y => finsum_nonneg fun a =>
    mul_nonneg (f.nonneg a y) (hg0 a y), fun y => ?_, fun x hx => ?_⟩
  · refine f.continuous_finsum_smul fun a y hy => ?_
    cases a with
    | none => exact continuousAt_const
    | some b =>
      exact ((by unfold axisDist; fun_prop : Continuous axisDist).continuousAt.comp
        ((contMDiffOn_coords (hφ b)).continuousOn.continuousAt
          ((φ b).open_source.mem_nhds (hf (some b) hy))) :)
  · have hzero : ∀ b, y ∈ (φ b).source → (axisDist (coords (φ b) y) = 0 ↔ y ∈ S) := by
      intro b hb
      rw [hstr b y hb, axisDist, Real.sqrt_eq_zero (by positivity),
        add_eq_zero_iff_of_nonneg (by positivity) (sq_nonneg _),
        add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), pow_eq_zero_iff two_ne_zero,
        pow_eq_zero_iff two_ne_zero, pow_eq_zero_iff two_ne_zero, and_assoc]
    obtain ⟨a, ha⟩ : ∃ a, 0 < f a y := f.exists_pos (mem_univ y)
    have hfin : (Function.support fun a => f a y • g a y).Finite :=
      (f.locallyFinite.point_finite y).subset fun a ha => left_ne_zero_of_smul ha
    have hmemU : ∀ a, f a y ≠ 0 → y ∈ U a := fun a ha =>
      hf a (subset_tsupport _ ha)
    refine ⟨fun h => ?_, fun hy => finsum_eq_zero_of_forall_eq_zero fun a => ?_⟩
    · have hterm : f a y * g a y = 0 := le_antisymm (h ▸ single_le_finsum a hfin fun b =>
        mul_nonneg (f.nonneg b y) (hg0 b y)) (mul_nonneg ha.le (hg0 a y))
      have hga := (mul_eq_zero.1 hterm).resolve_left ha.ne'
      cases a with
      | none => exact absurd hga one_ne_zero
      | some b => exact (hzero b (hmemU _ ha.ne')).1 hga
    · by_cases ha : f a y = 0
      · simp [ha]
      cases a with
      | none => exact absurd hy (hmemU none ha)
      | some b => simp [g, (hzero b (hmemU _ ha)).2 hy]
  obtain ⟨T, hT⟩ := f.exists_finset_nhds x
  obtain ⟨φ₀, hφ₀, hxφ₀, hS₀⟩ : ∃ φ₀ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W,
      x ∈ φ₀.source ∧ IsStraightAlong φ₀ S :=
    ⟨_, hφ ⟨x, hx⟩, hmem ⟨x, hx⟩, hstr ⟨x, hx⟩⟩
  have hlim : Tendsto (coords φ₀) (𝓝 x) (𝓝[domain φ₀] (coords φ₀ x)) :=
    tendsto_nhdsWithin_iff.2 ⟨(contMDiffOn_coords hφ₀).continuousOn.continuousAt
      (φ₀.open_source.mem_nhds hxφ₀), (φ₀.open_source.eventually_mem hxφ₀).mono
        fun y hy => coords_mem_domain hy⟩
  have hone : ∀ a, ∃ L : ℝ, 1 ≤ L ∧ ∀ᶠ y in 𝓝 x, f a y ≠ 0 →
      g a y ≤ L * axisDist (coords φ₀ y) ∧ axisDist (coords φ₀ y) ≤ L * g a y := fun a => by
    by_cases hxa : x ∈ tsupport (f a)
    · cases a with
      | none => exact absurd hx (hf none hxa)
      | some b =>
        obtain ⟨L, hL, hev⟩ :=
          exists_axisDist_comparable hφ₀ (hφ b) hS₀ (hstr b) hxφ₀ (hf _ hxa) hx
        refine ⟨L + 1, by linarith, ?_⟩
        filter_upwards [hlim.eventually hev, φ₀.open_source.eventually_mem hxφ₀]
          with y ⟨_, h1, h2⟩ hy _
        rw [param_coords hy] at h1 h2
        have a1 : (0 : ℝ) ≤ axisDist (coords φ₀ y) := Real.sqrt_nonneg _
        have a2 : (0 : ℝ) ≤ axisDist (coords (φ b) y) := Real.sqrt_nonneg _
        exact ⟨h1.trans (by nlinarith), h2.trans (by simp only [g, Option.elim_some]; nlinarith)⟩
    · exact ⟨1, le_rfl, ((isClosed_tsupport _).isOpen_compl.eventually_mem hxa).mono
        fun y hy h => absurd (image_eq_zero_of_notMem_tsupport hy) h⟩
  choose L hL hev using hone
  set M := ∑ a ∈ T, L a + 1 with hMdef
  have hM : 0 < M := by
    have := Finset.sum_nonneg fun a (_ : a ∈ T) => zero_le_one.trans (hL a)
    positivity
  refine exists_chart_of_eventually (f := fun y => ∑ᶠ a, f a y • g a y) hφ₀ hS₀ hxφ₀ (c := M⁻¹)
    (C := M) (inv_pos.2 hM) ?_
  filter_upwards [hT, (T.eventually_all).2 fun a _ => hev a] with y ⟨hsum, hsub⟩ hy
  have hsupp : (Function.support fun a => f a y • g a y) ⊆ T := fun a ha =>
    hsub (left_ne_zero_of_smul ha)
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  simp only [smul_eq_mul]
  set r := axisDist (coords φ₀ y)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hle : ∀ a ∈ T, L a ≤ M := fun a ha => by
    have := Finset.single_le_sum (fun b _ => zero_le_one.trans (hL b)) ha
    rw [hMdef]; linarith
  constructor
  · calc M⁻¹ * r = ∑ a ∈ T, f a y * (M⁻¹ * r) := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ a ∈ T, f a y * g a y := Finset.sum_le_sum fun a ha => by
          rcases eq_or_ne (f a y) 0 with h | h
          · simp [h]
          refine mul_le_mul_of_nonneg_left ?_ (f.nonneg a y)
          rw [inv_mul_le_iff₀ hM]
          exact ((hy a ha h).2).trans (mul_le_mul_of_nonneg_right (hle a ha) (hg0 a y))
  · calc ∑ a ∈ T, f a y * g a y ≤ ∑ a ∈ T, f a y * (M * r) := Finset.sum_le_sum fun a ha => by
          rcases eq_or_ne (f a y) 0 with h | h
          · simp [h]
          exact mul_le_mul_of_nonneg_left
            ((hy a ha h).1.trans (mul_le_mul_of_nonneg_right (hle a ha) hr)) (f.nonneg a y)
      _ = M * r := by rw [← Finset.sum_mul, hsum, one_mul]

end KapustinWitten

end
