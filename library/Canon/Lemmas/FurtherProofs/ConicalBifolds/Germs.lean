/-
Bifolds from charts which are determined up to diffeomorphisms.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Charts
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FacetCover

/-!
# Germs of charts

Two maps to a space have the same germ at two points if near these they differ by a diffeomorphism.
A property of germs which determines them in this sense is enough to make a bifold.

## Main definition

* `FoamBifolds.IsGermEquiv`: maps with the same germ.

## Main results

* `FoamBifolds.IsCoverAt.isGermEquiv`: branched double covers have the same germ.
* `FoamBifolds.exists_bifoldAtlas_of_isGermEquiv`: bifolds whose charts have a given property.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb Manifold FurtherProofs.FoamMaps FurtherProofs.Orbifold

noncomputable section

namespace FoamBifolds

section

variable {V V' V'' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] [NormedAddCommGroup V''] [NormedSpace ℝ V''] {M : Type*} {c : V → M} {x : V}
  {c' : V' → M} {x' : V'} {c'' : V'' → M} {x'' : V''}

/-- Near `x` the map `c` is the map `c'` near `x'`, up to a diffeomorphism. -/
def IsGermEquiv (c : V → M) (x : V) (c' : V' → M) (x' : V') : Prop :=
  ∃ ψ : V → V', ψ x = x' ∧ IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, V') ∞ ψ x ∧
    ∀ᶠ r in 𝓝 x, c' (ψ r) = c r

namespace IsGermEquiv

protected theorem refl (c : V → M) (x : V) : IsGermEquiv c x c x :=
  ⟨id, rfl, (Diffeomorph.refl _ _ _).isLocalDiffeomorph x, .of_forall fun _ => rfl⟩

/-- The points are over the same point. -/
theorem apply_eq (h : IsGermEquiv c x c' x') : c x = c' x' := by
  obtain ⟨ψ, rfl, -, hc⟩ := h
  exact hc.self_of_nhds.symm

protected theorem symm (h : IsGermEquiv c x c' x') : IsGermEquiv c' x' c x := by
  obtain ⟨ψ, rfl, hψ, hc⟩ := h
  have h1 : hψ.localInverse (ψ x) = x := hψ.localInverse_left_inv hψ.localInverse_mem_target
  refine ⟨hψ.localInverse, h1, hψ.localInverse_isLocalDiffeomorphAt, ?_⟩
  have h2 : Tendsto hψ.localInverse (𝓝 (ψ x)) (𝓝 x) := by
    simpa only [ContinuousAt, h1] using hψ.localInverse_contMDiffAt.continuousAt
  filter_upwards [h2.eventually hc, hψ.localInverse_eventuallyEq_right] with r h3 h4
  exact h3.symm.trans (congrArg c' h4)

protected theorem trans (h : IsGermEquiv c x c' x') (h' : IsGermEquiv c' x' c'' x'') :
    IsGermEquiv c x c'' x'' := by
  obtain ⟨ψ, rfl, hψ, hc⟩ := h
  obtain ⟨θ, rfl, hθ, hc'⟩ := h'
  refine ⟨θ ∘ ψ, rfl, hψ.comp (g := θ) _ _ hθ, ?_⟩
  filter_upwards [hc, hψ.contMDiffAt.continuousAt.eventually hc'] with r h1 h2 using h2.trans h1

end IsGermEquiv

/-- Local diffeomorphisms have the same germ over each point. -/
theorem isGermEquiv_of_isLocalDiffeomorphAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] (hc : IsLocalDiffeomorphAt 𝓘(ℝ, V) I ∞ c x)
    (hc' : IsLocalDiffeomorphAt 𝓘(ℝ, V') I ∞ c' x') (h : c x = c' x') :
    IsGermEquiv c x c' x' := by
  have h1 := hc'.localInverse_isLocalDiffeomorphAt
  have h2 := hc'.localInverse_eventuallyEq_right
  rw [← h] at h1 h2
  refine ⟨hc'.localInverse ∘ c, ?_, hc.comp (g := hc'.localInverse) _ _ h1,
    hc.contMDiffAt.continuousAt.eventually h2⟩
  rw [Function.comp_apply, h]
  exact hc'.localInverse_left_inv hc'.localInverse_mem_target

end

/-- **Branched double covers** of a surface have the same germ over each of its points. -/
theorem IsCoverAt.isGermEquiv {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
    {S : Set SpaceTime} {ι : Type} {U : ι → Set SpaceTime} {f : ι → SpaceTime → ℂ}
    {c : V → SpaceTime} {x : V} {c' : V' → SpaceTime} {x' : V'}
    (hf : IsEquationSystem 𝓘(ℝ, SpaceTime) S U f) (hc : IsCoverAt S U f c x)
    (hc' : IsCoverAt S U f c' x') (h : c x = c' x') (hV : Module.finrank ℝ V = 4)
    (hV' : Module.finrank ℝ V' = 4) (hS : c x ∈ S) {i : ι} (hi : c x ∈ U i) :
    IsGermEquiv c x c' x' := by
  obtain ⟨w, hw⟩ := hc hS i hi
  obtain ⟨w', hw'⟩ := hc' (h ▸ hS) i (h ▸ hi)
  have h4 : Module.finrank ℝ SpaceTime = 4 := by simp
  obtain ⟨φ, h1, h2, h3, h5, h6⟩ := hw.exists_openPartialHomeomorph hw' h.symm (hV.trans h4.symm)
    (hV'.trans h4.symm) (by
      filter_upwards [(hf.isOpen i).mem_nhds hi] with y hy
      exact (hf.contMDiffOn i).contMDiffAt ((hf.isOpen i).mem_nhds hy)) fun _ => hf.surjective hi hS
  exact ⟨φ, h2, ⟨⟨φ.toPartialEquiv, φ.open_source, φ.open_target, h3, h5⟩, h1, eqOn_refl _ _⟩,
    eventually_of_mem (φ.open_source.mem_nhds h1) h6⟩

/-- Branched double covers are determined by their germs. -/
theorem IsCoverAt.of_isGermEquiv {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V'] {S : Set SpaceTime} {ι : Type}
    {U : ι → Set SpaceTime} {f : ι → SpaceTime → ℂ} {c : V → SpaceTime} {x : V}
    {c' : V' → SpaceTime} {x' : V'} (hc : IsCoverAt S U f c' x') (h : IsGermEquiv c x c' x') :
    IsCoverAt S U f c x := by
  obtain ⟨ψ, rfl, hψ, he⟩ := h
  have h1 : c' (ψ x) = c x := he.self_of_nhds
  intro hS i hi
  obtain ⟨w, hw⟩ := hc (h1 ▸ hS) i (h1 ▸ hi)
  exact ⟨w ∘ ψ, (hw.comp hψ).congr (he.mono fun r hr => hr.symm)⟩

section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M}

/-- Small balls in the charts of a bifold are charts of all bifolds with the same singular set near
the centre. -/
theorem _root_.InstantonWeb.BifoldAtlas.exists_isBifoldChart {S' : Set M}
    (B : BifoldAtlas n I M S') {i : B.Index} {x : Coord n} (hx : x ∈ B.domain i)
    (hS : ∀ᶠ q in 𝓝 (B.chart i x), q ∈ S' ↔ q ∈ S) :
    ∃ D, x ∈ D ∧ IsBifoldChart I S {k ∈ B.axes i | x k = 0} D (B.chart i) := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 ((B.continuousAt_chart hx).eventually hS)
  obtain ⟨r, ⟨h, hr⟩, hr0⟩ := (((eventually_isChartOf_ball hx).and
    (nhdsWithin_le_nhds (Iio_mem_nhds hε))).and self_mem_nhdsWithin).exists
  exact ⟨Metric.ball x r, Metric.mem_ball_self hr0, { h.toIsBifoldChart with
    mem_iff := fun y hy => (hb (Metric.ball_subset_ball (le_of_lt hr) hy)).symm.trans
      (h.mem_iff y hy) }⟩

variable [CompleteSpace E] [IsManifold I ∞ M]

/-- Charts are local diffeomorphisms at free points. -/
theorem _root_.FurtherProofs.FoamMaps.IsBifoldChart.isLocalDiffeomorphAt {T : Finset (Fin n)}
    {D : Set (Coord n)} {c : Coord n → M} (h : IsBifoldChart I S T D c) (hS : IsClosed S)
    {x : Coord n} (hx : x ∈ D) (hxS : c x ∉ S) :
    IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) I ∞ c x := by
  have hD := h.isOpen_domain.mem_nhds hx
  have h1 : ∀ᶠ y in 𝓝 x, y ∈ D ∧ c y ∉ S :=
    inter_mem hD ((h.continuousOn.continuousAt hD).eventually (hS.isOpen_compl.mem_nhds hxS))
  exact isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (h1.mono fun y hy => h.contMDiffAt y hy.1 (not_not.1 (mt (h.mem_iff y hy.1).2 hy.2)))
    (h.bijective_mfderiv x hx (not_not.1 (mt (h.mem_iff x hx).2 hxS)))

/-- **Bifolds whose charts have a given property** `Q`: it determines the charts at singular points
up to diffeomorphisms, and each point has a chart with this property. -/
theorem exists_bifoldAtlas_of_isGermEquiv (hS : IsClosed S) {Q : (Coord n → M) → Coord n → Prop}
    (hQ : ∀ {c c' x x'}, Q c x → Q c' x' → c x = c' x' → c x ∈ S → IsGermEquiv c x c' x')
    {P : M → BifoldAtlas n I M S → Prop}
    (h : ∀ p, ∃ T c x, (∃ D, x ∈ D ∧ IsBifoldChart I S T D c) ∧ (∀ k ∈ T, x k = 0) ∧ c x = p ∧
      (∀ᶠ y in 𝓝 x, c y ∈ S → Q c y) ∧ ∀ (A : BifoldAtlas n I M S) (i : A.Index), x ∈ A.domain i →
        A.axes i = T → A.chart i = c → P p A) : ∃ A, ∀ p, P p A := by
  choose T c x hD hT hx hQx hP using h
  obtain ⟨A, hA⟩ := exists_bifoldAtlas (fun p => ⟨hD p, hT p, hx p⟩) fun p => by
    obtain ⟨D, hxD, h1⟩ := hD p
    filter_upwards [h1.isOpen_domain.mem_nhds hxD, hQx p] with y hy h2
    by_cases hyS : c p y ∈ S
    · exact hQ (h2 hyS) ((hQx _).self_of_nhds (by rwa [hx])) (hx _).symm hyS
    · obtain ⟨D', hxD', h3⟩ := hD (c p y)
      exact isGermEquiv_of_isLocalDiffeomorphAt (h1.isLocalDiffeomorphAt hS hy hyS)
        (h3.isLocalDiffeomorphAt hS hxD' (by rwa [hx])) (hx _).symm
  refine ⟨A, fun p => ?_⟩
  obtain ⟨i, hi, ha, hc⟩ := hA p
  exact hP p A i hi ha hc

end

end FoamBifolds
