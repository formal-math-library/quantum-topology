/-
Motions of a manifold given inside disjoint charts.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Inverse
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Motions inside disjoint charts

A motion of space off a closed set `Z`, which moves only points in a compact part of an open set
`W`, acts on a manifold through finitely many disjoint charts on `W`: inside a chart it is the
motion read in the chart, elsewhere the identity. Off the images of `Z` this is a smooth family of
injective maps that keep the orientation.

## Main definitions and results

* `LatticeConjectures.Skein.IsChartFamily`: disjoint charts on one set.
* `LatticeConjectures.Skein.IsPush`: a motion of space off a closed set.
* `LatticeConjectures.Skein.chartPush`: the action on the manifold.
* `LatticeConjectures.Skein.injOn_chartPush`, `LatticeConjectures.Skein.contMDiffAt_chartPush`,
  `LatticeConjectures.Skein.preservesAt_chartPush`: its properties.
-/

open Set Function Filter RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

namespace LatticeConjectures.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {ι : Type*}
  {φ : ι → ℝ × ℝ × ℝ → M} {W Z K : Set (ℝ × ℝ × ℝ)}

/-- Charts on one open set of space with disjoint images. -/
structure IsChartFamily (o : Manifold.Orientation I M) (φ : ι → ℝ × ℝ × ℝ → M)
    (W : Set (ℝ × ℝ × ℝ)) : Prop where
  isSpaceChart : ∀ i, IsSpaceChart o (φ i) W
  disjoint : Pairwise fun i j => Disjoint (φ i '' W) (φ j '' W)

/-- A motion `g t` of `W` off the closed set `Z`, from the identity at the time `0`, which moves
only points of the compact set `K`, by injective maps of positive Jacobian. -/
structure IsPush (W Z K : Set (ℝ × ℝ × ℝ)) (g : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : Prop where
  isClosed : IsClosed Z
  isCompact : IsCompact K
  subset : K ⊆ W
  zero : ∀ p, g 0 p = p
  fixed : ∀ t, ∀ p ∈ W \ K, g t p = p
  mapsTo : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (g t) (W \ Z) (W \ Z)
  injOn : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (g t) (W \ Z)
  contDiffOn : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ => g q.1 q.2) {q | q.2 ∈ W \ Z}
  det_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ W \ Z,
    0 < det3 (fderiv ℝ (g t) p (1, 0, 0)) (fderiv ℝ (g t) p (0, 1, 0))
      (fderiv ℝ (g t) p (0, 0, 1))

open scoped Classical in
/-- The map of space `g` acting on the manifold inside the charts. -/
def chartPush (φ : ι → ℝ × ℝ × ℝ → M) (W : Set (ℝ × ℝ × ℝ))
    (g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (y : M) : M :=
  if h : ∃ i, y ∈ φ i '' W then φ h.choose (g (invFunOn (φ h.choose) W y)) else y

/-- Inside a chart the action is the map read in the chart. -/
theorem chartPush_apply (hF : IsChartFamily o φ W) (g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (i : ι)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ W) : chartPush φ W g (φ i q) = φ i (g q) := by
  have hmem : φ i q ∈ φ i '' W := mem_image_of_mem _ hq
  have h : ∃ j, φ i q ∈ φ j '' W := ⟨i, hmem⟩
  have hc : h.choose = i := by
    by_contra hne
    exact Set.disjoint_left.1 (hF.disjoint hne) h.choose_spec hmem
  rw [chartPush, dif_pos h, hc, (hF.isSpaceChart i).injOn.leftInvOn_invFunOn hq]

omit [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace M] in
/-- Outside the charts the action is the identity. -/
theorem chartPush_of_notMem {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {y : M}
    (h : ∀ i, y ∉ φ i '' W) : chartPush φ W g y = y :=
  dif_neg fun ⟨i, hi⟩ => h i hi

/-- Near a point of a chart the action is the map read in the chart. -/
theorem chartPush_comp_eventuallyEq (hF : IsChartFamily o φ W)
    (g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (i : ι) {q : ℝ × ℝ × ℝ} (hq : q ∈ W) :
    chartPush φ W g ∘ φ i =ᶠ[𝓝 q] φ i ∘ g :=
  eventually_of_mem ((hF.isSpaceChart i).isOpen.mem_nhds hq) fun _ hz =>
    chartPush_apply hF g i hz

variable [T2Space M] [Finite ι]

/-- Off the images of the compact part all stages are the identity nearby. -/
theorem eventually_chartPush_eq (hF : IsChartFamily o φ W)
    {g : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hg : IsPush W Z K g) {y : M}
    (hy : ∀ i, y ∉ φ i '' K) : ∀ᶠ z in 𝓝 y, ∀ t, chartPush φ W (g t) z = z := by
  have hclosed : IsClosed (⋃ i, φ i '' K) := isClosed_iUnion_of_finite fun i =>
    (hg.isCompact.image_of_continuousOn
      ((hF.isSpaceChart i).contMDiffOn.continuousOn.mono hg.subset)).isClosed
  filter_upwards [hclosed.isOpen_compl.mem_nhds (by simpa using hy)] with z hz t
  by_cases h : ∃ i, z ∈ φ i '' W
  · obtain ⟨i, q, hq, rfl⟩ := h
    rw [chartPush_apply hF _ i hq, hg.fixed t q ⟨hq, fun hK =>
      hz (mem_iUnion.2 ⟨i, mem_image_of_mem _ hK⟩)⟩]
  · exact chartPush_of_notMem fun i hi => h ⟨i, hi⟩

variable {g : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

omit [T2Space M] [Finite ι] in
/-- The action starts at the identity. -/
theorem chartPush_zero (hF : IsChartFamily o φ W) (hg : IsPush W Z K g) (y : M) :
    chartPush φ W (g 0) y = y := by
  by_cases h : ∃ i, y ∈ φ i '' W
  · obtain ⟨i, q, hq, rfl⟩ := h
    rw [chartPush_apply hF _ i hq, hg.zero]
  · exact chartPush_of_notMem fun i hi => h ⟨i, hi⟩

omit [T2Space M] [Finite ι] in
/-- The action is injective off the images of `Z`. -/
theorem injOn_chartPush (hF : IsChartFamily o φ W) (hg : IsPush W Z K g) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    InjOn (chartPush φ W (g t)) (⋃ i, φ i '' (W ∩ Z))ᶜ := by
  have key : ∀ y ∈ (⋃ i, φ i '' (W ∩ Z))ᶜ, ∀ i q, q ∈ W → φ i q = y →
      q ∈ W \ Z := fun y hy i q hq hqy =>
    ⟨hq, fun hZ => hy (mem_iUnion.2 ⟨i, hqy ▸ mem_image_of_mem _ ⟨hq, hZ⟩⟩)⟩
  intro y hy y' hy' he
  by_cases h : ∃ i, y ∈ φ i '' W
  · obtain ⟨i, q, hq, rfl⟩ := h
    have hq' := key _ hy i q hq rfl
    rw [chartPush_apply hF _ i hq] at he
    by_cases h' : ∃ j, y' ∈ φ j '' W
    · obtain ⟨j, r, hr, rfl⟩ := h'
      have hr' := key _ hy' j r hr rfl
      rw [chartPush_apply hF _ j hr] at he
      obtain rfl : i = j := by
        by_contra hne
        exact Set.disjoint_left.1 (hF.disjoint hne) (mem_image_of_mem _ (hg.mapsTo t ht hq').1)
          (he ▸ mem_image_of_mem _ (hg.mapsTo t ht hr').1)
      rw [hg.injOn t ht hq' hr'
        ((hF.isSpaceChart i).injOn (hg.mapsTo t ht hq').1 (hg.mapsTo t ht hr').1 he)]
    · rw [chartPush_of_notMem fun j hj => h' ⟨j, hj⟩] at he
      exact absurd ⟨i, he ▸ mem_image_of_mem _ (hg.mapsTo t ht hq').1⟩ h'
  · rw [chartPush_of_notMem fun i hi => h ⟨i, hi⟩] at he
    by_cases h' : ∃ j, y' ∈ φ j '' W
    · obtain ⟨j, r, hr, rfl⟩ := h'
      rw [chartPush_apply hF _ j hr] at he
      exact absurd ⟨j, he ▸ mem_image_of_mem _ (hg.mapsTo t ht (key _ hy' j r hr rfl)).1⟩ h
    · rwa [chartPush_of_notMem fun i hi => h' ⟨i, hi⟩] at he

variable [CompleteSpace E]

/-- The action is smooth in the time and the point off the images of `Z`. -/
theorem contMDiffAt_chartPush (hF : IsChartFamily o φ W) (hg : IsPush W Z K g) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {y : M} (hy : y ∈ (⋃ i, φ i '' (W ∩ Z))ᶜ) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => chartPush φ W (g p.1) p.2) (t, y) := by
  by_cases h : ∃ i, y ∈ φ i '' K
  · obtain ⟨i, q, hqK, rfl⟩ := h
    have hq : q ∈ W := hg.subset hqK
    have hc := hF.isSpaceChart i
    have hqZ : q ∈ W \ Z := ⟨hq, fun hZ => hy (mem_iUnion.2 ⟨i, mem_image_of_mem _ ⟨hq, hZ⟩⟩)⟩
    have hgq : g t q ∈ W := (hg.mapsTo t ht hqZ).1
    have hopen : IsOpen {p : ℝ × ℝ × ℝ × ℝ | p.2 ∈ W \ Z} :=
      (hc.isOpen.sdiff hg.isClosed).preimage continuous_snd
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) ∞
        (fun p : ℝ × M => (p.1, invFunOn (φ i) W p.2)) (t, φ i q) :=
      contMDiffAt_fst.prodMk_space ((hc.inverse.2.contMDiffAt
        (hc.inverse.1.mem_nhds (mem_image_of_mem _ hq))).comp (t, φ i q) contMDiffAt_snd)
    have h2 := ContMDiffAt.comp (t, φ i q) (show ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ)
      𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (fun p : ℝ × ℝ × ℝ × ℝ => g p.1 p.2)
      (t, invFunOn (φ i) W (φ i q)) by
        rw [hc.injOn.leftInvOn_invFunOn hq]
        exact (hg.contDiffOn.contDiffAt (hopen.mem_nhds hqZ)).contMDiffAt) h1
    have h3 := ContMDiffAt.comp (t, φ i q) (show ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (φ i)
      (g t (invFunOn (φ i) W (φ i q))) by
        rw [hc.injOn.leftInvOn_invFunOn hq]
        exact hc.contMDiffOn.contMDiffAt (hc.isOpen.mem_nhds hgq)) h2
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (hc.inverse.1.mem_nhds (mem_image_of_mem _ hq))] with p hp
    obtain ⟨r, hr, hrp⟩ := hp
    simp only [Function.comp_apply, ← hrp, hc.injOn.leftInvOn_invFunOn hr,
      chartPush_apply hF _ i hr]
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually
      (eventually_chartPush_eq hF hg fun i hi => h ⟨i, hi⟩)] with p hp
    exact hp p.1

/-- The action keeps the orientation off the images of `Z`. -/
theorem preservesAt_chartPush (hF : IsChartFamily o φ W) (hg : IsPush W Z K g) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {y : M} (hy : y ∈ (⋃ i, φ i '' (W ∩ Z))ᶜ) :
    o.PreservesAt o (chartPush φ W (g t)) y := by
  by_cases h : ∃ i, y ∈ φ i '' K
  · obtain ⟨i, q, hqK, rfl⟩ := h
    have hq : q ∈ W := hg.subset hqK
    have hc := hF.isSpaceChart i
    have hqZ : q ∈ W \ Z := ⟨hq, fun hZ => hy (mem_iUnion.2 ⟨i, mem_image_of_mem _ ⟨hq, hZ⟩⟩)⟩
    have hgq := hg.mapsTo t ht hqZ
    have hd : DifferentiableAt ℝ (g t) q :=
      ((hg.contDiffOn.contDiffAt (((hc.isOpen.sdiff hg.isClosed).preimage
        continuous_snd).mem_nhds hqZ)).comp q
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    have hm : MDifferentiableAt I I (chartPush φ W (g t)) (φ i q) :=
      ((contMDiffAt_chartPush hF hg ht hy).comp (φ i q)
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    exact Manifold.Orientation.PreservesAt.of_comp_right (hc.preservesAt q hq)
      (((hc.preservesAt _ hgq.1).comp (preservesAt_space_of_det3_pos (hg.det_pos t ht q hqZ))
        (hc.mdifferentiableAt hgq.1) hd.mdifferentiableAt).congr_of_eventuallyEq
          (chartPush_comp_eventuallyEq hF (g t) i hq).symm) hm (hc.mdifferentiableAt hq)
  · refine (Manifold.Orientation.preservesAt_id o y).congr_of_eventuallyEq ?_
    filter_upwards [eventually_chartPush_eq hF hg fun i hi => h ⟨i, hi⟩] with z hz
    exact (hz t).symm

end LatticeConjectures.Skein
