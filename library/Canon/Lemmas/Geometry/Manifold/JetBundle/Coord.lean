import Canon.Geometry.Manifold.GenericMap.Singularity
import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Coordinates of jets in charts

For smooth manifolds `M`, `N` the coordinates `Manifold.jetCoord` of a jet in a chart of `M` and a
chart of `N`, taken in the maximal atlases, do not depend on the smooth map that represents the
jet; two pairs of charts give coordinates related by the chain rule for higher derivatives
(`Manifold.JetSpace.jetCoordChange`), a continuous change of coordinates; and the topology of the
jet space over the domains of a pair of charts is the topology of the coordinates in that pair.

## Main statements

* `Manifold.JetSpace.jet_eq_jet_iff_of_mem_maximalAtlas`: equality of jets, read in any charts.
* `Manifold.JetSpace.jetCoord_eq_of_jet_eq`: the coordinates of a jet are well defined.
* `Manifold.JetSpace.jetCoord_eq_jetCoordChange`: the change of coordinates.
* `Manifold.JetSpace.isOpen_iff_exists_chartSet`: the topology over the domains of two charts.
-/

open Set Filter IsManifold
open scoped Manifold ContDiff Topology

noncomputable section
namespace Manifold.JetSpace

/-! ### Taylor series -/

/-- The term of order `i` of a Taylor composition only involves the terms of order at most `i`
of the two series. -/
theorem taylorComp_congr {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {q q' : FormalMultilinearSeries ℝ F G} {p p' : FormalMultilinearSeries ℝ E F} {i : ℕ}
    (hq : ∀ j ≤ i, q j = q' j) (hp : ∀ j ≤ i, p j = p' j) :
    q.taylorComp p i = q'.taylorComp p' i := by
  unfold FormalMultilinearSeries.taylorComp
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold FormalMultilinearSeries.compAlongOrderedFinpartition
  rw [hq _ c.length_le]
  congr 1
  funext m
  exact hp _ (c.partSize_le m)

/-- Agreement to order `k` at a point survives a change of coordinates on both sides: if `u₁` and
`u₂` have the same value and the same derivatives of order at most `k` at `T x₀`, then so do
`T' ∘ u₁ ∘ T` and `T' ∘ u₂ ∘ T` at `x₀`, for maps `T`, `T'` of class `C^k`. -/
theorem iteratedFDerivWithin_conj_congr {E₀ E F G : Type*} [NormedAddCommGroup E₀]
    [NormedSpace ℝ E₀] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {s₀ : Set E₀} {s : Set E}
    {t : Set F} (hs₀ : UniqueDiffOn ℝ s₀) (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    {T : E₀ → E} {T' : F → G} {u₁ u₂ : E → F} {x₀ : E₀} {k : ℕ} (hx₀ : x₀ ∈ s₀)
    (hT : ContDiffWithinAt ℝ k T s₀ x₀) (hTs : ∀ᶠ y in 𝓝[s₀] x₀, T y ∈ s)
    (hu₁ : ContDiffWithinAt ℝ k u₁ s (T x₀)) (hu₂ : ContDiffWithinAt ℝ k u₂ s (T x₀))
    (hu₁t : ∀ᶠ y in 𝓝[s] (T x₀), u₁ y ∈ t) (hu₂t : ∀ᶠ y in 𝓝[s] (T x₀), u₂ y ∈ t)
    (hT' : ContDiffWithinAt ℝ k T' t (u₁ (T x₀))) (h0 : u₁ (T x₀) = u₂ (T x₀))
    (h : ∀ m ≤ k, iteratedFDerivWithin ℝ m u₁ s (T x₀) = iteratedFDerivWithin ℝ m u₂ s (T x₀)) :
    ∀ m ≤ k, iteratedFDerivWithin ℝ m (T' ∘ u₁ ∘ T) s₀ x₀ =
      iteratedFDerivWithin ℝ m (T' ∘ u₂ ∘ T) s₀ x₀ := by
  intro m hm
  have hmk : (m : WithTop ℕ∞) ≤ k := by exact_mod_cast hm
  have hTt : Tendsto T (𝓝[s₀] x₀) (𝓝[s] (T x₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨hT.continuousWithinAt, hTs⟩
  have hT'₂ : ContDiffWithinAt ℝ k T' t (u₂ (T x₀)) := h0 ▸ hT'
  -- the inner compositions
  have hc₁ : ContDiffWithinAt ℝ k (u₁ ∘ T) s₀ x₀ :=
    hu₁.comp_of_preimage_mem_nhdsWithin x₀ hT hTs
  have hc₂ : ContDiffWithinAt ℝ k (u₂ ∘ T) s₀ x₀ :=
    hu₂.comp_of_preimage_mem_nhdsWithin x₀ hT hTs
  have hin : ∀ j ≤ m, iteratedFDerivWithin ℝ j (u₁ ∘ T) s₀ x₀ =
      iteratedFDerivWithin ℝ j (u₂ ∘ T) s₀ x₀ := by
    intro j hj
    have hjk : (j : WithTop ℕ∞) ≤ k := by exact_mod_cast hj.trans hm
    rw [iteratedFDerivWithin_comp_of_eventually_mem hu₁ hT hs hs₀ hx₀ hTs hjk,
      iteratedFDerivWithin_comp_of_eventually_mem hu₂ hT hs hs₀ hx₀ hTs hjk]
    exact taylorComp_congr (fun i hi => h i ((hi.trans hj).trans hm)) fun _ _ => rfl
  rw [iteratedFDerivWithin_comp_of_eventually_mem (f := u₁ ∘ T) (x := x₀) hT' hc₁ ht hs₀ hx₀
      (hTt.eventually hu₁t) hmk,
    iteratedFDerivWithin_comp_of_eventually_mem (f := u₂ ∘ T) (x := x₀) hT'₂ hc₂ ht hs₀ hx₀
      (hTt.eventually hu₂t) hmk]
  refine taylorComp_congr (fun j _ => ?_) fun j hj => hin j hj
  simp only [Function.comp_apply, h0]

/-- Where a map is smooth within a set with unique derivatives, its iterated derivatives within
the set are continuous within it. -/
theorem continuousWithinAt_iteratedFDerivWithin {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E}
    (hs : UniqueDiffOn ℝ s) {f : E → F} {x : E} (hx : x ∈ s) (hf : ContDiffWithinAt ℝ ∞ f s x)
    (m : ℕ) : ContinuousWithinAt (iteratedFDerivWithin ℝ m f s) s x := by
  obtain ⟨u, hu, hxu, hfu⟩ := hf.contDiffOn' (m := m) (by exact_mod_cast le_top) (by simp)
  rw [insert_eq_of_mem hx] at hfu
  have hc : ContinuousWithinAt (iteratedFDerivWithin ℝ m f (s ∩ u)) (s ∩ u) x :=
    hfu.continuousOn_iteratedFDerivWithin le_rfl (hs.inter hu) x ⟨hx, hxu⟩
  have hc' : ContinuousWithinAt (iteratedFDerivWithin ℝ m f s) (s ∩ u) x :=
    hc.congr (fun y hy => (iteratedFDerivWithin_inter_open hu hy.2).symm)
      (iteratedFDerivWithin_inter_open hu hxu).symm
  exact (continuousWithinAt_inter (hu.mem_nhds hxu)).1 hc'

/-- The Taylor composition of two formal series that depend continuously on a parameter, term by
term, depends continuously on the parameter, term by term. -/
theorem continuousWithinAt_taylorComp {X E F G : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {q : X → FormalMultilinearSeries ℝ F G}
    {p : X → FormalMultilinearSeries ℝ E F} {s : Set X} {x : X}
    (hq : ∀ n : ℕ, ContinuousWithinAt (fun y => q y n) s x)
    (hp : ∀ n : ℕ, ContinuousWithinAt (fun y => p y n) s x) (m : ℕ) :
    ContinuousWithinAt (fun y => (q y).taylorComp (p y) m) s x := by
  unfold FormalMultilinearSeries.taylorComp
  refine tendsto_finsetSum _ fun c _ => ?_
  have h2 : ContinuousWithinAt (fun y =>
      ((q y c.length, fun i => p y (c.partSize i)) :
        (F [×c.length]→L[ℝ] G) × (∀ i : Fin c.length, E [×c.partSize i]→L[ℝ] F))) s x :=
    (hq c.length).prodMk (continuousWithinAt_pi.2 fun i => hp (c.partSize i))
  exact ContinuousAt.comp_continuousWithinAt
    (c.compAlongOrderedFinpartitionL ℝ E F G).continuous_uncurry_of_multilinear.continuousAt h2

/-! ### Jets in charts -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners ℝ E' H') {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- Two jets are equal exactly when they sit at the same point and the two maps agree there to
the order of the jet. -/
theorem jet_eq_jet_iff (k : ℕ) (f g : C^∞⟮I, M; I', N⟯) (x y : M) :
    jet I I' k f x = jet I I' k g y ↔ x = y ∧ AgreeToOrder I I' k x f g :=
  Quotient.eq

/-- The source and the target of the jet of `f` at `x` are `x` and `f x`. -/
theorem ends_jet (k : ℕ) (f : C^∞⟮I, M; I', N⟯) (x : M) : (jet I I' k f x).ends = (x, f x) :=
  rfl

/-- Every point of the jet space is the jet of a smooth map at a point. -/
theorem exists_jet_eq (k : ℕ) (p : JetSpace I I' M N k) :
    ∃ (f : C^∞⟮I, M; I', N⟯) (x : M), jet I I' k f x = p :=
  Quotient.inductionOn p fun q => ⟨q.2, q.1, rfl⟩


/-- On smooth manifolds, agreement of the derivatives of order at most `k` of two smooth maps at
a point does not depend on the charts in which the maps are written: if it holds in one pair of
charts of the maximal atlases around `x` and `f x = g x`, it holds in any other. -/
theorem iteratedFDerivWithin_extend_congr [IsManifold I ∞ M] [IsManifold I' ∞ N] {k : ℕ}
    (f g : C^∞⟮I, M; I', N⟯) {x : M} {e₁ e₂ : OpenPartialHomeomorph M H}
    {e₁' e₂' : OpenPartialHomeomorph N H'} (he₁ : e₁ ∈ maximalAtlas I ∞ M)
    (he₂ : e₂ ∈ maximalAtlas I ∞ M) (he₁' : e₁' ∈ maximalAtlas I' ∞ N)
    (he₂' : e₂' ∈ maximalAtlas I' ∞ N) (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source)
    (hy₁ : f x ∈ e₁'.source) (hy₂ : f x ∈ e₂'.source) (hfg : f x = g x)
    (h : ∀ m ≤ k,
      iteratedFDerivWithin ℝ m (e₁'.extend I' ∘ f ∘ (e₁.extend I).symm) (range I)
          (e₁.extend I x) =
        iteratedFDerivWithin ℝ m (e₁'.extend I' ∘ g ∘ (e₁.extend I).symm) (range I)
          (e₁.extend I x)) :
    ∀ m ≤ k,
      iteratedFDerivWithin ℝ m (e₂'.extend I' ∘ f ∘ (e₂.extend I).symm) (range I)
          (e₂.extend I x) =
        iteratedFDerivWithin ℝ m (e₂'.extend I' ∘ g ∘ (e₂.extend I).symm) (range I)
          (e₂.extend I x) := by
  set T : E → E := e₁.extend I ∘ (e₂.extend I).symm with hTdef
  set T' : E' → E' := e₂'.extend I' ∘ (e₁'.extend I').symm with hT'def
  set x₀ : E := e₂.extend I x with hx₀def
  have hTx₀ : T x₀ = e₁.extend I x := by
    simp only [hTdef, hx₀def, Function.comp_apply, e₂.extend_left_inv hx₂]
  have hkinf : ((k : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  -- the two maps in the second pair of charts are conjugates of those in the first pair
  have key : ∀ F : C^∞⟮I, M; I', N⟯, F x ∈ e₁'.source →
      (e₂'.extend I' ∘ F ∘ (e₂.extend I).symm) =ᶠ[𝓝[range I] x₀]
        T' ∘ (e₁'.extend I' ∘ F ∘ (e₁.extend I).symm) ∘ T ∧
      (e₂'.extend I' ∘ F ∘ (e₂.extend I).symm) x₀ =
        (T' ∘ (e₁'.extend I' ∘ F ∘ (e₁.extend I).symm) ∘ T) x₀ := by
    intro F hF
    have hW : e₁.source ∩ F ⁻¹' e₁'.source ∈ 𝓝 x :=
      inter_mem (e₁.open_source.mem_nhds hx₁)
        (F.contMDiff.continuous.continuousAt.preimage_mem_nhds (e₁'.open_source.mem_nhds hF))
    have hpt : ∀ y, (e₂.extend I).symm y ∈ e₁.source ∩ F ⁻¹' e₁'.source →
        (e₂'.extend I' ∘ F ∘ (e₂.extend I).symm) y =
          (T' ∘ (e₁'.extend I' ∘ F ∘ (e₁.extend I).symm) ∘ T) y := by
      intro y hy
      simp only [hTdef, hT'def, Function.comp_apply, e₁.extend_left_inv hy.1,
        e₁'.extend_left_inv hy.2]
    refine ⟨?_, hpt x₀ ?_⟩
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (e₂.extend_preimage_mem_nhds (I := I) hx₂ hW)]
        with y hy using hpt y hy
    · rw [hx₀def, e₂.extend_left_inv hx₂]
      exact mem_of_mem_nhds hW
  have hgy₁ : g x ∈ e₁'.source := hfg ▸ hy₁
  obtain ⟨hf_ev, hf_pt⟩ := key f hy₁
  obtain ⟨hg_ev, hg_pt⟩ := key g hgy₁
  intro m hm
  rw [hf_ev.iteratedFDerivWithin_eq hf_pt, hg_ev.iteratedFDerivWithin_eq hg_pt]
  have hx₀I : x₀ ∈ range I := by
    rw [hx₀def, OpenPartialHomeomorph.extend_coe]; exact mem_range_self _
  have hT : ContDiffWithinAt ℝ k T (range I) x₀ :=
    (I.contDiffWithinAt_extendCoordChange' he₂ he₁ hx₂ hx₁).of_le hkinf
  have hTs : ∀ᶠ y in 𝓝[range I] x₀, T y ∈ range I :=
    Eventually.of_forall fun y => by
      simp only [hTdef, Function.comp_apply, OpenPartialHomeomorph.extend_coe]
      exact mem_range_self _
  have hu : ∀ F : C^∞⟮I, M; I', N⟯, F x ∈ e₁'.source →
      ContDiffWithinAt ℝ k (e₁'.extend I' ∘ F ∘ (e₁.extend I).symm) (range I) (T x₀) := by
    intro F hF
    rw [hTx₀]
    exact (((contMDiffAt_iff_of_mem_maximalAtlas he₁ he₁' hx₁ hF).1
      (F.contMDiff.contMDiffAt)).2).of_le hkinf
  have hut : ∀ F : C^∞⟮I, M; I', N⟯,
      ∀ᶠ y in 𝓝[range I] (T x₀), (e₁'.extend I' ∘ F ∘ (e₁.extend I).symm) y ∈ range I' :=
    fun F => Eventually.of_forall fun y => by
      simp only [Function.comp_apply, OpenPartialHomeomorph.extend_coe]
      exact mem_range_self _
  have hval : ∀ F : C^∞⟮I, M; I', N⟯,
      (e₁'.extend I' ∘ F ∘ (e₁.extend I).symm) (T x₀) = e₁'.extend I' (F x) := by
    intro F
    simp only [hTx₀, Function.comp_apply, e₁.extend_left_inv hx₁]
  have hT' : ContDiffWithinAt ℝ k T' (range I')
      ((e₁'.extend I' ∘ f ∘ (e₁.extend I).symm) (T x₀)) := by
    rw [hval f]
    exact (I'.contDiffWithinAt_extendCoordChange' he₁' he₂' hy₁ hy₂).of_le hkinf
  refine iteratedFDerivWithin_conj_congr I.uniqueDiffOn I.uniqueDiffOn I'.uniqueDiffOn hx₀I hT hTs
    (hu f hy₁) (hu g hgy₁) (hut f) (hut g) hT' ?_ ?_ m hm
  · rw [hval f, hval g, hfg]
  · rw [hTx₀]; exact h

/-- The preferred charts in `AgreeToOrder` are a harmless choice on smooth manifolds: two smooth
maps agree to order `k` at `x` exactly when they take the same value there and have the same
derivatives of order at most `k` at `x` when written in any charts `e`, `e'` of the maximal
atlases around `x` and around the common value. -/
theorem agreeToOrder_iff_of_mem_maximalAtlas [IsManifold I ∞ M] [IsManifold I' ∞ N] (k : ℕ)
    (f g : C^∞⟮I, M; I', N⟯) {x : M} {e : OpenPartialHomeomorph M H}
    {e' : OpenPartialHomeomorph N H'} (he : e ∈ maximalAtlas I ∞ M)
    (he' : e' ∈ maximalAtlas I' ∞ N) (hx : x ∈ e.source) (hy : f x ∈ e'.source) :
    AgreeToOrder I I' k x f g ↔ f x = g x ∧ ∀ m ≤ k,
      iteratedFDerivWithin ℝ m (e'.extend I' ∘ f ∘ (e.extend I).symm) (range I) (e.extend I x) =
        iteratedFDerivWithin ℝ m (e'.extend I' ∘ g ∘ (e.extend I).symm) (range I)
          (e.extend I x) := by
  have hc : chartAt H x ∈ maximalAtlas I ∞ M := chart_mem_maximalAtlas x
  have hc' : chartAt H' (f x) ∈ maximalAtlas I' ∞ N := chart_mem_maximalAtlas (f x)
  have hg : ∀ h : f x = g x, writtenInExtChartAt I I' x g =
      (chartAt H' (f x)).extend I' ∘ g ∘ ((chartAt H x).extend I).symm := by
    intro h; rw [h]; rfl
  constructor
  · rintro ⟨hfg, h⟩
    refine ⟨hfg, iteratedFDerivWithin_extend_congr I I' f g hc he hc' he' (mem_chart_source H x)
      hx (mem_chart_source H' (f x)) hy hfg fun m hm => ?_⟩
    have := h m hm
    rw [hg hfg] at this
    exact this
  · rintro ⟨hfg, h⟩
    refine ⟨hfg, fun m hm => ?_⟩
    rw [hg hfg]
    exact iteratedFDerivWithin_extend_congr I I' f g he hc he' hc' hx (mem_chart_source H x) hy
      (mem_chart_source H' (f x)) hfg h m hm

/-- The jet of a smooth map of smooth manifolds does not depend on the charts: `j^k f (x)` and
`j^k g (x)` are equal exactly when `f x = g x` and the derivatives of order at most `k` of `f`
and `g` at `x` agree in any charts of the maximal atlases around `x` and `f x`. -/
theorem jet_eq_jet_iff_of_mem_maximalAtlas [IsManifold I ∞ M] [IsManifold I' ∞ N] (k : ℕ)
    (f g : C^∞⟮I, M; I', N⟯) {x : M} {e : OpenPartialHomeomorph M H}
    {e' : OpenPartialHomeomorph N H'} (he : e ∈ maximalAtlas I ∞ M)
    (he' : e' ∈ maximalAtlas I' ∞ N) (hx : x ∈ e.source) (hy : f x ∈ e'.source) :
    jet I I' k f x = jet I I' k g x ↔ f x = g x ∧ ∀ m ≤ k,
      iteratedFDerivWithin ℝ m (e'.extend I' ∘ f ∘ (e.extend I).symm) (range I) (e.extend I x) =
        iteratedFDerivWithin ℝ m (e'.extend I' ∘ g ∘ (e.extend I).symm) (range I)
          (e.extend I x) :=
  (jet_eq_jet_iff I I' k f g x x).trans <| (and_iff_right rfl).trans <|
    agreeToOrder_iff_of_mem_maximalAtlas I I' k f g he he' hx hy

/-- The coordinates of a jet of smooth manifolds in charts of the maximal atlases do not depend on
the smooth map that represents it. -/
theorem jetCoord_eq_of_jet_eq [IsManifold I ∞ M] [IsManifold I' ∞ N] {k : ℕ}
    {f g : C^∞⟮I, M; I', N⟯} {x : M} {e : OpenPartialHomeomorph M H}
    {e' : OpenPartialHomeomorph N H'} (he : e ∈ maximalAtlas I ∞ M)
    (he' : e' ∈ maximalAtlas I' ∞ N) (hx : x ∈ e.source) (hy : f x ∈ e'.source)
    (h : jet I I' k f x = jet I I' k g x) :
    jetCoord I I' e e' k f x = jetCoord I I' e e' k g x := by
  have h' := (jet_eq_jet_iff_of_mem_maximalAtlas I I' k f g he he' hx hy).1 h
  refine Prod.ext rfl (funext fun m => ?_)
  by_cases hm : m ≤ k
  · simp only [jetCoord, if_pos hm]
    exact h'.2 m hm
  · simp only [jetCoord, if_neg hm]

/-- On smooth manifolds the jet of `f` at `x` lies in a basic set of the topology, given by charts
`e`, `e'` of the maximal atlases and a set `W` of coordinates, exactly when `x` and `f x` lie in
the domains of the charts and the coordinates of `f` at `x` lie in `W`. -/
theorem jet_mem_chartSet_iff [IsManifold I ∞ M] [IsManifold I' ∞ N] (k : ℕ)
    (f : C^∞⟮I, M; I', N⟯) (x : M) {e : OpenPartialHomeomorph M H}
    {e' : OpenPartialHomeomorph N H'} (he : e ∈ maximalAtlas I ∞ M)
    (he' : e' ∈ maximalAtlas I' ∞ N) (W : Set (E × ∀ m : ℕ, E [×m]→L[ℝ] E')) :
    jet I I' k f x ∈ JetSpace.chartSet I I' k e e' W ↔
      x ∈ e.source ∧ f x ∈ e'.source ∧ jetCoord I I' e e' k f x ∈ W := by
  constructor
  · rintro ⟨g, y, hgy, hy, hgy', hW⟩
    obtain ⟨rfl, hag⟩ := (jet_eq_jet_iff I I' k g f y x).1 hgy
    have hgf : g y = f y := hag.1
    exact ⟨hy, hgf ▸ hgy', jetCoord_eq_of_jet_eq I I' he he' hy hgy' hgy ▸ hW⟩
  · rintro ⟨hx, hy, hW⟩
    exact ⟨f, x, rfl, hx, hy, hW⟩

/-- The sets of jets whose coordinates in charts of the maximal atlases lie in an open set are
open. -/
theorem isOpen_chartSet (k : ℕ) {e : OpenPartialHomeomorph M H}
    {e' : OpenPartialHomeomorph N H'} (he : e ∈ maximalAtlas I ∞ M)
    (he' : e' ∈ maximalAtlas I' ∞ N) {W : Set (E × ∀ m : ℕ, E [×m]→L[ℝ] E')} (hW : IsOpen W) :
    IsOpen (JetSpace.chartSet I I' k e e' W) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨e, he, e', he', W, hW, rfl⟩

/-- The coordinates of the jets of a smooth map, in charts of the maximal atlases, depend
continuously on the point. -/
theorem continuousAt_jetCoord [IsManifold I ∞ M] [IsManifold I' ∞ N] (k : ℕ)
    (f : C^∞⟮I, M; I', N⟯) {e : OpenPartialHomeomorph M H} {e' : OpenPartialHomeomorph N H'}
    (he : e ∈ maximalAtlas I ∞ M) (he' : e' ∈ maximalAtlas I' ∞ N) {x : M} (hx : x ∈ e.source)
    (hy : f x ∈ e'.source) : ContinuousAt (jetCoord I I' e e' k f) x := by
  refine ContinuousAt.prodMk (e.continuousAt_extend hx) (continuousAt_pi.2 fun m => ?_)
  by_cases hm : m ≤ k
  · simp only [if_pos hm]
    have hF : ContDiffWithinAt ℝ ∞ (e'.extend I' ∘ f ∘ (e.extend I).symm) (range I)
        (e.extend I x) :=
      ((contMDiffAt_iff_of_mem_maximalAtlas he he' hx hy).1 f.contMDiff.contMDiffAt).2
    have hmem : e.extend I x ∈ range I := by
      rw [OpenPartialHomeomorph.extend_coe]; exact mem_range_self _
    have hc := continuousWithinAt_iteratedFDerivWithin I.uniqueDiffOn hmem hF m
    have hmaps : MapsTo (e.extend I) univ (range I) := fun y _ => by
      rw [OpenPartialHomeomorph.extend_coe]; exact mem_range_self _
    exact (continuousWithinAt_univ _ _).1
      (hc.comp (e.continuousAt_extend hx).continuousWithinAt hmaps)
  · simp only [if_neg hm]
    exact continuousAt_const

/-- The projection of the jet space to `M × N`, by the source and the target of a jet, is
continuous. -/
theorem continuous_ends [IsManifold I ∞ M] [IsManifold I' ∞ N] (k : ℕ) :
    Continuous (JetSpace.ends I I' : JetSpace I I' M N k → M × N) := by
  refine continuous_def.2 fun O hO => isOpen_iff_forall_mem_open.2 fun σ hσ => ?_
  obtain ⟨f, x, rfl⟩ := exists_jet_eq I I' k σ
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := isOpen_prod_iff.1 hO x (f x) hσ
  have he : (chartAt H x).restr U ∈ maximalAtlas I ∞ M :=
    restr_mem_maximalAtlas _ (chart_mem_maximalAtlas x) hU
  have he' : (chartAt H' (f x)).restr V ∈ maximalAtlas I' ∞ N :=
    restr_mem_maximalAtlas _ (chart_mem_maximalAtlas (f x)) hV
  refine ⟨JetSpace.chartSet I I' k _ _ univ, ?_, isOpen_chartSet I I' k he he' isOpen_univ, ?_⟩
  · rintro τ ⟨g, y, rfl, hy, hgy, -⟩
    rw [OpenPartialHomeomorph.restr_source' _ _ hU] at hy
    rw [OpenPartialHomeomorph.restr_source' _ _ hV] at hgy
    exact hUV ⟨hy.2, hgy.2⟩
  · refine ⟨f, x, rfl, ?_, ?_, mem_univ _⟩
    · rw [OpenPartialHomeomorph.restr_source' _ _ hU]
      exact ⟨mem_chart_source H x, hxU⟩
    · rw [OpenPartialHomeomorph.restr_source' _ _ hV]
      exact ⟨mem_chart_source H' (f x), hyV⟩

omit [ChartedSpace H M] [ChartedSpace H' N] in
/-- The term of order `0` of the coordinates of a jet is its target point, read in the chart. -/
theorem jetCoord_snd_zero (k : ℕ) (f : M → N) {x : M} {e : OpenPartialHomeomorph M H}
    (e' : OpenPartialHomeomorph N H') (hx : x ∈ e.source) :
    (jetCoord I I' e e' k f x).2 0 =
      (continuousMultilinearCurryFin0 ℝ E E').symm (e'.extend I' (f x)) := by
  simp only [jetCoord, if_pos (Nat.zero_le k), iteratedFDerivWithin_zero_eq_comp,
    Function.comp_apply, e.extend_left_inv hx]

omit [ChartedSpace H M] [ChartedSpace H' N] in
/-- The term of order `0` of the coordinates of a jet, evaluated, is its target point read in
the chart. -/
theorem jetCoord_snd_zero_apply (k : ℕ) (f : M → N) {x : M} {e : OpenPartialHomeomorph M H}
    (e' : OpenPartialHomeomorph N H') (hx : x ∈ e.source) :
    (jetCoord I I' e e' k f x).2 0 0 = e'.extend I' (f x) := by
  rw [jetCoord_snd_zero I I' k f e' hx]
  rfl

/-- A map written in one pair of charts is, near the point, the conjugate by the changes of
charts of the map written in another pair. -/
theorem extend_comp_eventuallyEq (f : C^∞⟮I, M; I', N⟯) {x : M}
    {e₁ e₂ : OpenPartialHomeomorph M H} {e₁' : OpenPartialHomeomorph N H'}
    (e₂' : OpenPartialHomeomorph N H') (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source)
    (hy₁ : f x ∈ e₁'.source) :
    (e₂'.extend I' ∘ f ∘ (e₂.extend I).symm) =ᶠ[𝓝[range I] (e₂.extend I x)]
      (e₂'.extend I' ∘ (e₁'.extend I').symm) ∘ (e₁'.extend I' ∘ f ∘ (e₁.extend I).symm) ∘
        (e₁.extend I ∘ (e₂.extend I).symm) := by
  have hW : e₁.source ∩ f ⁻¹' e₁'.source ∈ 𝓝 x :=
    inter_mem (e₁.open_source.mem_nhds hx₁)
      (f.contMDiff.continuous.continuousAt.preimage_mem_nhds (e₁'.open_source.mem_nhds hy₁))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (e₂.extend_preimage_mem_nhds (I := I) hx₂ hW)]
    with y hy
  simp only [Function.comp_apply, e₁.extend_left_inv hy.1, e₁'.extend_left_inv hy.2]

/-- The change of coordinates of jets of order `k`, from charts `e₁` of `M` and `e₁'` of `N` to
charts `e₂` and `e₂'`: the point is moved by the change of charts of `M`, and the derivatives by
the chain rule for higher derivatives, from the Taylor series of the two changes of charts. -/
def jetCoordChange (e₁ e₂ : OpenPartialHomeomorph M H) (e₁' e₂' : OpenPartialHomeomorph N H')
    (k : ℕ) (pc : E × ∀ m : ℕ, E [×m]→L[ℝ] E') : E × ∀ m : ℕ, E [×m]→L[ℝ] E' :=
  (e₂.extend I ((e₁.extend I).symm pc.1), fun m => if m ≤ k then
    (ftaylorSeriesWithin ℝ (e₂'.extend I' ∘ (e₁'.extend I').symm) (range I')
      (pc.2 0 0)).taylorComp
      (FormalMultilinearSeries.taylorComp pc.2
        (ftaylorSeriesWithin ℝ (e₁.extend I ∘ (e₂.extend I).symm) (range I)
          (e₂.extend I ((e₁.extend I).symm pc.1)))) m else 0)

/-- On smooth manifolds the coordinates of a jet in two pairs of charts of the maximal atlases
are related by the change of coordinates. -/
theorem jetCoord_eq_jetCoordChange [IsManifold I ∞ M] [IsManifold I' ∞ N] (k : ℕ)
    (f : C^∞⟮I, M; I', N⟯) {x : M} {e₁ e₂ : OpenPartialHomeomorph M H}
    {e₁' e₂' : OpenPartialHomeomorph N H'} (he₁ : e₁ ∈ maximalAtlas I ∞ M)
    (he₂ : e₂ ∈ maximalAtlas I ∞ M) (he₁' : e₁' ∈ maximalAtlas I' ∞ N)
    (he₂' : e₂' ∈ maximalAtlas I' ∞ N) (hx₁ : x ∈ e₁.source) (hx₂ : x ∈ e₂.source)
    (hy₁ : f x ∈ e₁'.source) (hy₂ : f x ∈ e₂'.source) :
    jetCoord I I' e₂ e₂' k f x =
      jetCoordChange I I' e₁ e₂ e₁' e₂' k (jetCoord I I' e₁ e₁' k f x) := by
  have h1 : e₂.extend I ((e₁.extend I).symm (jetCoord I I' e₁ e₁' k f x).1) = e₂.extend I x := by
    simp only [jetCoord, e₁.extend_left_inv hx₁]
  have h00 : (jetCoord I I' e₁ e₁' k f x).2 0 0 = e₁'.extend I' (f x) :=
    jetCoord_snd_zero_apply I I' k f e₁' hx₁
  refine Prod.ext h1.symm (funext fun m => ?_)
  by_cases hm : m ≤ k
  swap
  · simp only [jetCoord, jetCoordChange, if_neg hm]
  have hLHS : (jetCoord I I' e₂ e₂' k f x).2 m = iteratedFDerivWithin ℝ m
      (e₂'.extend I' ∘ f ∘ (e₂.extend I).symm) (range I) (e₂.extend I x) := by
    simp only [jetCoord, if_pos hm]
  have hRHS : (jetCoordChange I I' e₁ e₂ e₁' e₂' k (jetCoord I I' e₁ e₁' k f x)).2 m =
      (ftaylorSeriesWithin ℝ (e₂'.extend I' ∘ (e₁'.extend I').symm) (range I')
        (e₁'.extend I' (f x))).taylorComp
        (FormalMultilinearSeries.taylorComp (jetCoord I I' e₁ e₁' k f x).2
          (ftaylorSeriesWithin ℝ (e₁.extend I ∘ (e₂.extend I).symm) (range I)
            (e₂.extend I x))) m := by
    simp only [jetCoordChange, if_pos hm, h1, h00]
  rw [hLHS, hRHS]
  set T : E → E := e₁.extend I ∘ (e₂.extend I).symm with hTdef
  set T' : E' → E' := e₂'.extend I' ∘ (e₁'.extend I').symm with hT'def
  set F₁ : E → E' := e₁'.extend I' ∘ f ∘ (e₁.extend I).symm with hF₁def
  set x₂ : E := e₂.extend I x with hx₂def
  have hTx₂ : T x₂ = e₁.extend I x := by
    simp only [hTdef, hx₂def, Function.comp_apply, e₂.extend_left_inv hx₂]
  have hF₁T : (F₁ ∘ T) x₂ = e₁'.extend I' (f x) := by
    simp only [Function.comp_apply, hTx₂]
    simp only [hF₁def, Function.comp_apply, e₁.extend_left_inv hx₁]
  have hx₂I : x₂ ∈ range I := by
    rw [hx₂def, OpenPartialHomeomorph.extend_coe]; exact mem_range_self _
  have hT : ContDiffWithinAt ℝ ∞ T (range I) x₂ :=
    I.contDiffWithinAt_extendCoordChange' he₂ he₁ hx₂ hx₁
  have hF₁ : ContDiffWithinAt ℝ ∞ F₁ (range I) (T x₂) := by
    rw [hTx₂]
    exact ((contMDiffAt_iff_of_mem_maximalAtlas he₁ he₁' hx₁ hy₁).1 f.contMDiff.contMDiffAt).2
  have hT' : ContDiffWithinAt ℝ ∞ T' (range I') ((F₁ ∘ T) x₂) := by
    rw [hF₁T]
    exact I'.contDiffWithinAt_extendCoordChange' he₁' he₂' hy₁ hy₂
  have hTs : ∀ᶠ y in 𝓝[range I] x₂, T y ∈ range I :=
    Eventually.of_forall fun y => by
      simp only [hTdef, Function.comp_apply, OpenPartialHomeomorph.extend_coe]
      exact mem_range_self _
  have hF₁s : ∀ᶠ y in 𝓝[range I] x₂, (F₁ ∘ T) y ∈ range I' :=
    Eventually.of_forall fun y => by
      simp only [hF₁def, Function.comp_apply, OpenPartialHomeomorph.extend_coe]
      exact mem_range_self _
  have hF₁T_cd : ContDiffWithinAt ℝ ∞ (F₁ ∘ T) (range I) x₂ :=
    hF₁.comp_of_preimage_mem_nhdsWithin x₂ hT hTs
  have hev := extend_comp_eventuallyEq I I' f e₂' hx₁ hx₂ hy₁
  have hpt : (e₂'.extend I' ∘ f ∘ (e₂.extend I).symm) x₂ = (T' ∘ F₁ ∘ T) x₂ :=
    hev.self_of_nhdsWithin hx₂I
  have hmtop : (m : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  rw [hev.iteratedFDerivWithin_eq hpt,
    iteratedFDerivWithin_comp_of_eventually_mem (f := F₁ ∘ T) (x := x₂) hT' hF₁T_cd
      I'.uniqueDiffOn I.uniqueDiffOn hx₂I hF₁s hmtop, hF₁T]
  refine taylorComp_congr (fun _ _ => rfl) fun j hj => ?_
  have hjtop : (j : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hj' : ftaylorSeriesWithin ℝ (F₁ ∘ T) (range I) x₂ j =
      iteratedFDerivWithin ℝ j (F₁ ∘ T) (range I) x₂ := rfl
  rw [hj', iteratedFDerivWithin_comp_of_eventually_mem hF₁ hT I.uniqueDiffOn I.uniqueDiffOn hx₂I
    hTs hjtop]
  refine taylorComp_congr (fun i hi => ?_) fun _ _ => rfl
  have hik : i ≤ k := hi.trans (hj.trans hm)
  simp only [jetCoord, if_pos hik, ftaylorSeriesWithin, hTx₂, hF₁def]

/-- On smooth manifolds the change of coordinates of jets is continuous, among the coordinates
whose term of order `0` lies in the range of the model of `N`, at every point where it is
meaningful: the point lies in the image of the first chart of `M` and in the domain of the second
one, and likewise the target point for the charts of `N`. -/
theorem continuousWithinAt_jetCoordChange [IsManifold I ∞ M] [IsManifold I' ∞ N] (k : ℕ)
    {e₁ e₂ : OpenPartialHomeomorph M H} {e₁' e₂' : OpenPartialHomeomorph N H'}
    (he₁ : e₁ ∈ maximalAtlas I ∞ M) (he₂ : e₂ ∈ maximalAtlas I ∞ M)
    (he₁' : e₁' ∈ maximalAtlas I' ∞ N) (he₂' : e₂' ∈ maximalAtlas I' ∞ N)
    {pc : E × ∀ m : ℕ, E [×m]→L[ℝ] E'} (h1 : pc.1 ∈ (e₁.extend I).target)
    (h2 : (e₁.extend I).symm pc.1 ∈ e₂.source) (h1' : pc.2 0 0 ∈ (e₁'.extend I').target)
    (h2' : (e₁'.extend I').symm (pc.2 0 0) ∈ e₂'.source) :
    ContinuousWithinAt (jetCoordChange I I' e₁ e₂ e₁' e₂' k) {q | q.2 0 0 ∈ range I'} pc := by
  have hx₁ : (e₁.extend I).symm pc.1 ∈ e₁.source := by
    have := (e₁.extend I).map_target h1
    rwa [e₁.extend_source] at this
  have hy₁ : (e₁'.extend I').symm (pc.2 0 0) ∈ e₁'.source := by
    have := (e₁'.extend I').map_target h1'
    rwa [e₁'.extend_source] at this
  -- the point
  set S : (E × ∀ m : ℕ, E [×m]→L[ℝ] E') → E := fun q => e₂.extend I ((e₁.extend I).symm q.1)
    with hSdef
  have hS : ContinuousAt S pc :=
    ContinuousAt.comp (g := e₂.extend I) (f := fun q : E × ∀ m : ℕ, E [×m]→L[ℝ] E' =>
      (e₁.extend I).symm q.1) (e₂.continuousAt_extend h2)
      (ContinuousAt.comp (g := (e₁.extend I).symm) (f := Prod.fst)
        (e₁.continuousAt_extend_symm' h1) continuousAt_fst)
  have hSmaps : MapsTo S univ (range I) := fun q _ => by
    simp only [hSdef, OpenPartialHomeomorph.extend_coe, Function.comp_apply]
    exact mem_range_self _
  -- the Taylor series of the change of charts of `M`
  have hT : ContDiffWithinAt ℝ ∞ (e₁.extend I ∘ (e₂.extend I).symm) (range I) (S pc) :=
    I.contDiffWithinAt_extendCoordChange' he₂ he₁ h2 hx₁
  have hτ : ∀ j : ℕ, ContinuousAt (fun q : E × ∀ m : ℕ, E [×m]→L[ℝ] E' =>
      ftaylorSeriesWithin ℝ (e₁.extend I ∘ (e₂.extend I).symm) (range I) (S q) j) pc := fun j =>
    (continuousWithinAt_univ _ _).1 (ContinuousWithinAt.comp
      (g := iteratedFDerivWithin ℝ j (e₁.extend I ∘ (e₂.extend I).symm) (range I)) (f := S)
      (continuousWithinAt_iteratedFDerivWithin I.uniqueDiffOn (hSmaps (mem_univ pc)) hT j)
      hS.continuousWithinAt hSmaps)
  -- the Taylor series of the change of charts of `N`
  set ev : (E × ∀ m : ℕ, E [×m]→L[ℝ] E') → E' := fun q => q.2 0 0 with hevdef
  have hev : Continuous ev :=
    (continuous_eval_const (0 : Fin 0 → E)).comp ((continuous_apply 0).comp continuous_snd)
  have hpc' : ev pc ∈ range I' := e₁'.extend_target_subset_range h1'
  have hT' : ContDiffWithinAt ℝ ∞ (e₂'.extend I' ∘ (e₁'.extend I').symm) (range I')
      (ev pc) := by
    have := I'.contDiffWithinAt_extendCoordChange' he₁' he₂' hy₁ h2'
    rwa [(e₁'.extend I').right_inv h1'] at this
  have hτ' : ∀ j : ℕ, ContinuousWithinAt (fun q : E × ∀ m : ℕ, E [×m]→L[ℝ] E' =>
      ftaylorSeriesWithin ℝ (e₂'.extend I' ∘ (e₁'.extend I').symm) (range I') (ev q) j)
      {q | ev q ∈ range I'} pc := fun j =>
    ContinuousWithinAt.comp
      (g := iteratedFDerivWithin ℝ j (e₂'.extend I' ∘ (e₁'.extend I').symm) (range I')) (f := ev)
      (continuousWithinAt_iteratedFDerivWithin I'.uniqueDiffOn hpc' hT' j)
      hev.continuousAt.continuousWithinAt fun q hq => hq
  -- the composition
  refine ContinuousWithinAt.prodMk hS.continuousWithinAt (continuousWithinAt_pi.2 fun m => ?_)
  by_cases hm : m ≤ k
  · simp only [if_pos hm]
    have hq2 : ∀ n : ℕ, ContinuousWithinAt (fun q : E × ∀ m : ℕ, E [×m]→L[ℝ] E' => q.2 n)
        {q | ev q ∈ range I'} pc := fun n =>
      ((continuous_apply n).comp continuous_snd).continuousWithinAt
    exact continuousWithinAt_taylorComp hτ'
      (fun n => continuousWithinAt_taylorComp hq2 (fun j => (hτ j).continuousWithinAt) n) m
  · simp only [if_neg hm]
    exact continuousWithinAt_const

/-- On smooth manifolds a basic set of the topology, given by one pair of charts, meets the jets
over the domains of another pair of charts in a set given by open conditions on the coordinates
in that other pair. -/
theorem exists_isOpen_chartSet_inter_eq [IsManifold I ∞ M] [IsManifold I' ∞ N] (k : ℕ)
    {e₁ e₂ : OpenPartialHomeomorph M H} {e₁' e₂' : OpenPartialHomeomorph N H'}
    (he₁ : e₁ ∈ maximalAtlas I ∞ M) (he₂ : e₂ ∈ maximalAtlas I ∞ M)
    (he₁' : e₁' ∈ maximalAtlas I' ∞ N) (he₂' : e₂' ∈ maximalAtlas I' ∞ N)
    {W₂ : Set (E × ∀ m : ℕ, E [×m]→L[ℝ] E')} (hW₂ : IsOpen W₂) :
    ∃ W, IsOpen W ∧ JetSpace.chartSet I I' k e₂ e₂' W₂ ∩ JetSpace.chartSet I I' k e₁ e₁' univ =
      JetSpace.chartSet I I' k e₁ e₁' W := by
  set R₁ : Set (E × ∀ m : ℕ, E [×m]→L[ℝ] E') :=
    {q | q.1 ∈ (e₁.extend I).target ∧ q.2 0 0 ∈ (e₁'.extend I').target} with hR₁
  set A : Set (E × ∀ m : ℕ, E [×m]→L[ℝ] E') :=
    {q | q ∈ R₁ ∧ (e₁.extend I).symm q.1 ∈ e₂.source ∧
      (e₁'.extend I').symm (q.2 0 0) ∈ e₂'.source ∧
      jetCoordChange I I' e₁ e₂ e₁' e₂' k q ∈ W₂} with hA
  have hev : Continuous fun q : E × ∀ m : ℕ, E [×m]→L[ℝ] E' => q.2 0 0 :=
    (continuous_eval_const (0 : Fin 0 → E)).comp ((continuous_apply 0).comp continuous_snd)
  have hnhds : ∀ q ∈ A, A ∪ R₁ᶜ ∈ 𝓝 q := by
    rintro q ⟨⟨h1, h1'⟩, h2, h2', hq⟩
    have hU₁ : {q' : E × ∀ m : ℕ, E [×m]→L[ℝ] E' | (e₁.extend I).symm q'.1 ∈ e₂.source} ∈ 𝓝 q :=
      (ContinuousAt.comp (g := (e₁.extend I).symm) (f := Prod.fst)
        (e₁.continuousAt_extend_symm' h1) continuousAt_fst).preimage_mem_nhds
        (e₂.open_source.mem_nhds h2)
    have hU₂ : {q' : E × ∀ m : ℕ, E [×m]→L[ℝ] E' |
        (e₁'.extend I').symm (q'.2 0 0) ∈ e₂'.source} ∈ 𝓝 q :=
      (ContinuousAt.comp (g := (e₁'.extend I').symm)
        (f := fun q : E × ∀ m : ℕ, E [×m]→L[ℝ] E' => q.2 0 0)
        (e₁'.continuousAt_extend_symm' h1') hev.continuousAt).preimage_mem_nhds
        (e₂'.open_source.mem_nhds h2')
    obtain ⟨u, hu, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
      ((continuousWithinAt_jetCoordChange I I' k he₁ he₂ he₁' he₂' h1 h2 h1'
        h2').preimage_mem_nhdsWithin (hW₂.mem_nhds hq))
    filter_upwards [hU₁, hU₂, hu] with q' hq'1 hq'2 hq'u
    by_cases hq'R : q' ∈ R₁
    · exact Or.inl ⟨hq'R, hq'1, hq'2, hsub ⟨hq'u, e₁'.extend_target_subset_range hq'R.2⟩⟩
    · exact Or.inr hq'R
  refine ⟨interior (A ∪ R₁ᶜ), isOpen_interior, ?_⟩
  ext σ
  obtain ⟨f, x, rfl⟩ := exists_jet_eq I I' k σ
  rw [mem_inter_iff, jet_mem_chartSet_iff I I' k f x he₂ he₂',
    jet_mem_chartSet_iff I I' k f x he₁ he₁', jet_mem_chartSet_iff I I' k f x he₁ he₁']
  constructor
  · rintro ⟨⟨hx₂, hy₂, hW⟩, hx₁, hy₁, -⟩
    refine ⟨hx₁, hy₁, mem_interior_iff_mem_nhds.2 (hnhds _ ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩)⟩
    · exact (e₁.extend I).map_source (by rwa [e₁.extend_source])
    · rw [jetCoord_snd_zero_apply I I' k f e₁' hx₁]
      exact (e₁'.extend I').map_source (by rwa [e₁'.extend_source])
    · simpa only [jetCoord, e₁.extend_left_inv hx₁] using hx₂
    · rw [jetCoord_snd_zero_apply I I' k f e₁' hx₁, e₁'.extend_left_inv hy₁]
      exact hy₂
    · rw [← jetCoord_eq_jetCoordChange I I' k f he₁ he₂ he₁' he₂' hx₁ hx₂ hy₁ hy₂]
      exact hW
  · rintro ⟨hx₁, hy₁, hW⟩
    have hR : jetCoord I I' e₁ e₁' k f x ∈ R₁ := by
      refine ⟨(e₁.extend I).map_source (by rwa [e₁.extend_source]), ?_⟩
      rw [jetCoord_snd_zero_apply I I' k f e₁' hx₁]
      exact (e₁'.extend I').map_source (by rwa [e₁'.extend_source])
    obtain ⟨-, h2, h2', hq⟩ : jetCoord I I' e₁ e₁' k f x ∈ A :=
      (interior_subset hW).resolve_right fun h => h hR
    have hx₂ : x ∈ e₂.source := by
      simpa only [jetCoord, e₁.extend_left_inv hx₁] using h2
    have hy₂ : f x ∈ e₂'.source := by
      rwa [jetCoord_snd_zero_apply I I' k f e₁' hx₁, e₁'.extend_left_inv hy₁] at h2'
    refine ⟨⟨hx₂, hy₂, ?_⟩, hx₁, hy₁, mem_univ _⟩
    rw [jetCoord_eq_jetCoordChange I I' k f he₁ he₂ he₁' he₂' hx₁ hx₂ hy₁ hy₂]
    exact hq

/-- On smooth manifolds the topology of the jet space, over the domains of a pair of charts of
the maximal atlases, is the topology of the coordinates in these charts: a set of jets with
source and target in the two domains is open exactly when it is given by an open condition on
the coordinates. In particular the topology does not depend on the charts used. -/
theorem isOpen_iff_exists_chartSet [IsManifold I ∞ M] [IsManifold I' ∞ N] (k : ℕ)
    {e : OpenPartialHomeomorph M H} {e' : OpenPartialHomeomorph N H'}
    (he : e ∈ maximalAtlas I ∞ M) (he' : e' ∈ maximalAtlas I' ∞ N)
    {S : Set (JetSpace I I' M N k)} (hS : S ⊆ JetSpace.chartSet I I' k e e' univ) :
    IsOpen S ↔ ∃ W, IsOpen W ∧ S = JetSpace.chartSet I I' k e e' W := by
  constructor
  swap
  · rintro ⟨W, hW, rfl⟩
    exact isOpen_chartSet I I' k he he' hW
  intro hSo
  suffices h : ∃ W, IsOpen W ∧ S ∩ JetSpace.chartSet I I' k e e' univ =
      JetSpace.chartSet I I' k e e' W by
    rwa [inter_eq_left.2 hS] at h
  clear hS
  have hmem : ∀ (f : C^∞⟮I, M; I', N⟯) (x : M) (W : Set (E × ∀ m : ℕ, E [×m]→L[ℝ] E')),
      jet I I' k f x ∈ JetSpace.chartSet I I' k e e' W ↔
        jet I I' k f x ∈ JetSpace.chartSet I I' k e e' univ ∧ jetCoord I I' e e' k f x ∈ W := by
    intro f x W
    rw [jet_mem_chartSet_iff I I' k f x he he', jet_mem_chartSet_iff I I' k f x he he']
    simp only [mem_univ, and_true, and_assoc]
  induction hSo with
  | basic s hs =>
    obtain ⟨e₂, he₂, e₂', he₂', W₂, hW₂, rfl⟩ := hs
    exact exists_isOpen_chartSet_inter_eq I I' k he he₂ he' he₂' hW₂
  | univ => exact ⟨univ, isOpen_univ, univ_inter _⟩
  | inter s t _ _ ihs iht =>
    obtain ⟨Ws, hWs, hs⟩ := ihs
    obtain ⟨Wt, hWt, ht⟩ := iht
    refine ⟨Ws ∩ Wt, hWs.inter hWt, ?_⟩
    ext σ
    obtain ⟨f, x, rfl⟩ := exists_jet_eq I I' k σ
    have h1 := congrArg (fun A => jet I I' k f x ∈ A) hs
    have h2 := congrArg (fun A => jet I I' k f x ∈ A) ht
    simp only [mem_inter_iff, eq_iff_iff] at h1 h2
    rw [hmem f x Ws] at h1
    rw [hmem f x Wt] at h2
    rw [hmem f x (Ws ∩ Wt)]
    simp only [mem_inter_iff]
    tauto
  | sUnion 𝒮 _ ih =>
    choose W hWo hWeq using ih
    refine ⟨⋃ (s) (hs : s ∈ 𝒮), W s hs, isOpen_iUnion fun s => isOpen_iUnion fun hs => hWo s hs, ?_⟩
    ext σ
    obtain ⟨f, x, rfl⟩ := exists_jet_eq I I' k σ
    rw [hmem]
    simp only [mem_inter_iff, mem_sUnion, mem_iUnion]
    constructor
    · rintro ⟨⟨s, hs, hσ⟩, hdom⟩
      have h1 := congrArg (fun A => jet I I' k f x ∈ A) (hWeq s hs)
      simp only [mem_inter_iff, eq_iff_iff] at h1
      rw [hmem f x (W s hs)] at h1
      exact ⟨hdom, s, hs, (h1.1 ⟨hσ, hdom⟩).2⟩
    · rintro ⟨hdom, s, hs, hW⟩
      have h1 := congrArg (fun A => jet I I' k f x ∈ A) (hWeq s hs)
      simp only [mem_inter_iff, eq_iff_iff] at h1
      rw [hmem f x (W s hs)] at h1
      exact ⟨⟨s, hs, (h1.2 ⟨hdom, hW⟩).1⟩, hdom⟩

end Manifold.JetSpace
