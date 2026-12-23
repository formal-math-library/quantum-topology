/-
Convergence with all derivatives of maps on a manifold, read in the chart at each point.
-/
import Canon.Lemmas.Gauge.Patching.SmoothConvergence
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Convergence with all derivatives on a manifold

A family of maps `f i` on a manifold without boundary, with values in a normed space, tends to
`g` with all derivatives near `x` when it does so in the extended chart at `x`.  Convergence near
every point of a compact set gives, eventually, smoothness and uniform closeness of the values
along the whole compact set.

## Main definitions

* `SmoothConvergence.TendstoNearM`: convergence with all derivatives near a point of a manifold.

## Main results

* `SmoothConvergence.TendstoNearM.comp`, `SmoothConvergence.TendstoNearM.comp₂`: composition with
  smooth maps of one and of two variables.
* `SmoothConvergence.eventually_contMDiffAt_of_isCompact`: eventual smoothness along a compact
  set.
* `SmoothConvergence.eventually_mem_of_isCompact`: eventually the values along a compact set lie
  in an open set that contains those of the limit.
-/

open Filter Set
open scoped Topology ContDiff Manifold

namespace SmoothConvergence

variable {ι : Type*} {l : Filter ι} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f f' : ι → M → F} {g g' : M → F} {x : M}

variable (I) in
/-- The maps `f i` tend to `g` with all derivatives near the point `x` of the manifold, in the
chart at `x`. -/
def TendstoNearM (l : Filter ι) (f : ι → M → F) (g : M → F) (x : M) : Prop :=
  TendstoNear l (fun i => f i ∘ (extChartAt I x).symm) (g ∘ (extChartAt I x).symm)
    (extChartAt I x x)

omit [I.Boundaryless] in
/-- Convergence near a point depends only on the maps near the point. -/
theorem TendstoNearM.congr (h : TendstoNearM I l f g x) {W : Set M} (hW : W ∈ 𝓝 x)
    (hf : ∀ᶠ i in l, EqOn (f' i) (f i) W) (hg : EqOn g' g W) : TendstoNearM I l f' g' x := by
  refine TendstoNear.congr h (W := (extChartAt I x).symm ⁻¹' W) ?_
    (hf.mono fun i hi y hy => hi hy) fun y hy => hg hy
  exact (continuousAt_extChartAt_symm x).preimage_mem_nhds (by rwa [extChartAt_to_inv x])

omit [I.Boundaryless] in
/-- Pairs converge when both entries do. -/
theorem TendstoNearM.prodMk {a : ι → M → G} {b : M → G} (h : TendstoNearM I l f g x)
    (h' : TendstoNearM I l a b x) :
    TendstoNearM I l (fun i y => (f i y, a i y)) (fun y => (g y, b y)) x :=
  TendstoNear.prodMk h h'

omit [I.Boundaryless] in
/-- Composition with a map that is smooth near `g x` preserves convergence. -/
theorem TendstoNearM.comp [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (h : TendstoNearM I l f g x) {W : Set F} (hW : IsOpen W) {Φ : F → G}
    (hΦ : ContDiffOn ℝ ∞ Φ W) (hx : g x ∈ W) :
    TendstoNearM I l (fun i => Φ ∘ f i) (Φ ∘ g) x :=
  TendstoNear.comp h hW hΦ (by rw [Function.comp_apply, extChartAt_to_inv x]; exact hx)

omit [I.Boundaryless] in
/-- Composition with a smooth map of two variables preserves convergence. -/
theorem TendstoNearM.comp₂ [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {F' : Type}
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    {a : ι → M → F'} {b : M → F'} (h : TendstoNearM I l f g x) (h' : TendstoNearM I l a b x)
    {Φ : F → F' → G} (hΦ : ContDiff ℝ ∞ fun p : F × F' => Φ p.1 p.2) :
    TendstoNearM I l (fun i y => Φ (f i y) (a i y)) (fun y => Φ (g y) (b y)) x :=
  (h.prodMk h').comp isOpen_univ hΦ.contDiffOn (mem_univ _)

variable [IsManifold I ∞ M]

/-- A constant family tends to its value at a point near which it is smooth. -/
theorem tendstoNearM_const {O : Set M} (hO : IsOpen O) (hx : x ∈ O)
    (hg : ContMDiffOn I 𝓘(ℝ, F) ∞ g O) : TendstoNearM I l (fun _ => g) g x := by
  have hopen : IsOpen ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' O) :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hO
  refine tendstoNear_const hopen ⟨mem_extChartAt_target x, by
    rw [mem_preimage, extChartAt_to_inv x]; exact hx⟩ ?_
  exact contMDiffOn_iff_contDiffOn.1 (hg.comp
    ((contMDiffOn_extChartAt_symm x).mono inter_subset_left) fun y hy => hy.2)

omit [IsManifold I ∞ M] [I.Boundaryless] in
/-- Near the point the values converge uniformly. -/
theorem TendstoNearM.exists_nhds_norm_sub_lt (h : TendstoNearM I l f g x) :
    ∃ O ∈ 𝓝 x, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ y ∈ O, ‖f i y - g y‖ < ε := by
  obtain ⟨V, hV, hxV, -, -, hd⟩ := h
  refine ⟨(extChartAt I x).source ∩ extChartAt I x ⁻¹' V,
    inter_mem (extChartAt_source_mem_nhds x)
      ((continuousAt_extChartAt x).preimage_mem_nhds (hV.mem_nhds hxV)), fun ε hε => ?_⟩
  filter_upwards [(hd 0).eventually_norm_sub_lt hε] with i hi y hy
  have := hi _ hy.2
  rwa [Function.comp_apply, Function.comp_apply, (extChartAt I x).left_inv hy.1] at this

omit [I.Boundaryless] in
/-- Near the point the maps are eventually smooth. -/
theorem TendstoNearM.exists_contMDiffOn (h : TendstoNearM I l f g x) :
    ∃ O, IsOpen O ∧ x ∈ O ∧ (∀ᶠ i in l, ContMDiffOn I 𝓘(ℝ, F) ∞ (f i) O) ∧
      ContMDiffOn I 𝓘(ℝ, F) ∞ g O := by
  obtain ⟨V, hV, hxV, hfV, hgV, -⟩ := h
  have key : ∀ φ : M → F, ContDiffOn ℝ ∞ (φ ∘ (extChartAt I x).symm) V →
      ContMDiffOn I 𝓘(ℝ, F) ∞ φ ((extChartAt I x).source ∩ extChartAt I x ⁻¹' V) := by
    intro φ hφ
    refine (hφ.contMDiffOn.comp ((contMDiffOn_extChartAt (x := x)).mono fun y hy => ?_)
      fun y hy => hy.2).congr fun y hy => ?_
    · rw [← extChartAt_source I]; exact hy.1
    · rw [Function.comp_apply, Function.comp_apply, (extChartAt I x).left_inv hy.1]
  exact ⟨_, (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x) hV,
    ⟨mem_extChartAt_source x, hxV⟩, hfV.mono fun i hi => key _ hi, key _ hgV⟩

omit [I.Boundaryless] in
/-- Along a compact set of convergence the maps are eventually smooth. -/
theorem eventually_contMDiffAt_of_isCompact {K : Set M} (hK : IsCompact K)
    (h : ∀ y ∈ K, TendstoNearM I l f g y) :
    ∀ᶠ i in l, ∀ y ∈ K, ContMDiffAt I 𝓘(ℝ, F) ∞ (f i) y := by
  refine hK.induction_on (p := fun s => ∀ᶠ i in l, ∀ y ∈ s, ContMDiffAt I 𝓘(ℝ, F) ∞ (f i) y)
    (Eventually.of_forall fun _ _ h => absurd h (notMem_empty _))
    (fun s t hst ht => ht.mono fun i hi y hy => hi y (hst hy))
    (fun s t hs ht => by
      filter_upwards [hs, ht] with i hi hi' y hy
      exact hy.elim (hi y) (hi' y)) fun y hy => ?_
  obtain ⟨O, hO, hyO, hf, -⟩ := (h y hy).exists_contMDiffOn
  exact ⟨O, mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hyO),
    hf.mono fun i hi z hz => hi.contMDiffAt (hO.mem_nhds hz)⟩

omit [IsManifold I ∞ M] [I.Boundaryless] in
/-- Along a compact set of convergence the values are eventually close to those of the limit. -/
theorem eventually_norm_sub_lt_of_isCompact {K : Set M} (hK : IsCompact K)
    (h : ∀ y ∈ K, TendstoNearM I l f g y) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ y ∈ K, ‖f i y - g y‖ < ε := by
  refine hK.induction_on (p := fun s => ∀ᶠ i in l, ∀ y ∈ s, ‖f i y - g y‖ < ε)
    (Eventually.of_forall fun _ _ h => absurd h (notMem_empty _))
    (fun s t hst ht => ht.mono fun i hi y hy => hi y (hst hy))
    (fun s t hs ht => by
      filter_upwards [hs, ht] with i hi hi' y hy
      exact hy.elim (hi y) (hi' y)) fun y hy => ?_
  obtain ⟨O, hO, hf⟩ := (h y hy).exists_nhds_norm_sub_lt
  exact ⟨O, mem_nhdsWithin_of_mem_nhds hO, hf ε hε⟩

omit [I.Boundaryless] in
/-- Along a compact set of convergence the values eventually lie in any open set that contains
those of the limit. -/
theorem eventually_mem_of_isCompact [FiniteDimensional ℝ F] {K : Set M} (hK : IsCompact K)
    (h : ∀ y ∈ K, TendstoNearM I l f g y) {W : Set F} (hW : IsOpen W) (hg : MapsTo g K W) :
    ∀ᶠ i in l, ∀ y ∈ K, f i y ∈ W := by
  have hgc : ContinuousOn g K := fun y hy => by
    obtain ⟨O, hO, hyO, -, hg'⟩ := (h y hy).exists_contMDiffOn
    exact (hg'.continuousOn.continuousAt (hO.mem_nhds hyO)).continuousWithinAt
  obtain ⟨δ, hδ, hsub⟩ := (hK.image_of_continuousOn hgc).exists_cthickening_subset_open hW
    (image_subset_iff.2 hg)
  filter_upwards [eventually_norm_sub_lt_of_isCompact hK h hδ] with i hi y hy
  exact hsub (Metric.mem_cthickening_of_dist_le _ (g y) δ _ (mem_image_of_mem g hy)
    (by rw [dist_eq_norm]; exact (hi y hy).le))

end SmoothConvergence
