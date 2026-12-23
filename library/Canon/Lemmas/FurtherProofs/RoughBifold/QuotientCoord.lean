/-
Coordinates of a manifold in which the charts of a bifold are a given quotient map.
-/
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherProofs.ConicalBifolds.LocalIso
import Canon.Lemmas.FurtherProofs.RoughBifold.Quotient
import Canon.Lemmas.FurtherProofs.TightWeb.Web

/-!
# Coordinates of a bifold

Near a singular point the charts of a bifold are the quotient of space by sign changes.  Another map
with the same fibres gives coordinates of the manifold in which the charts are this map, up to
diffeomorphisms before it.

## Main definition

* `FurtherProofs.RoughBifold.IsQuotientCoord`

## Main results

* `FurtherProofs.RoughBifold.exists_isQuotientCoord`: such coordinates exist.
* `FurtherProofs.RoughBifold.IsQuotientCoord.isIsoAt`,
  `FurtherProofs.RoughBifold.IsQuotientCoord.exists_lift`: isomorphisms in these coordinates.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function
open InstantonWeb

noncomputable section

namespace FurtherProofs.RoughBifold

open TightWeb

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] {K : Set M}
  {A C : BifoldAtlas 3 (𝓡 3) M K} {E E' X X' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace X] [TopologicalSpace X'] {q : E → X}
  {q' : E' → X'} {d : OpenPartialHomeomorph M X} {e : OpenPartialHomeomorph M X'} {F : M → M}
  {p : E}

/-- In the coordinates `e` the charts of the bifold are the map `q`, up to diffeomorphisms before
it. -/
structure IsQuotientCoord (A : BifoldAtlas 3 (𝓡 3) M K) (q : E → X)
    (e : OpenPartialHomeomorph M X) : Prop where
  exists_chart {p : E} : q p ∈ e.target → ∃ (i : A.Index) (ψ : E → Coord 3), ψ p ∈ A.domain i ∧
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, Coord 3) ∞ ψ p ∧ ∀ᶠ r in 𝓝 p, A.chart i (ψ r) = e.symm (q r)

namespace IsQuotientCoord

/-- Maps which lift to diffeomorphisms before the quotient maps are isomorphisms. -/
theorem isIsoAt (hd : IsQuotientCoord A q d) (he : IsQuotientCoord C q' e) (hp : q p ∈ d.target)
    {Φ : E → E'} (hΦ : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ Φ p) (hΦp : q' (Φ p) ∈ e.target)
    (hF : ∀ᶠ r in 𝓝 p, F (d.symm (q r)) = e.symm (q' (Φ r))) :
    A.IsIsoAt C F (d.symm (q p)) := by
  obtain ⟨i, ψ, hi, hψ, h1⟩ := hd.exists_chart hp
  obtain ⟨j, θ, hj, hθ, h2⟩ := he.exists_chart hΦp
  have h3 : hψ.localInverse (ψ p) = p := hψ.localInverse_eventuallyEq_left.self_of_nhds
  have h4 : IsLocalDiffeomorphAt 𝓘(ℝ, Coord 3) 𝓘(ℝ, E') ∞ (Φ ∘ hψ.localInverse) (ψ p) :=
    hψ.localInverse_isLocalDiffeomorphAt.comp (hg := h3.symm ▸ hΦ)
  have h5 : (Φ ∘ hψ.localInverse) (ψ p) = Φ p := congrArg Φ h3
  refine ⟨i, j, θ ∘ Φ ∘ hψ.localInverse, ψ p, hi, h1.self_of_nhds, ?_,
    h4.comp (hg := h5.symm ▸ hθ), ?_⟩
  · rwa [comp_apply, h5]
  have h6 : Tendsto hψ.localInverse (𝓝 (ψ p)) (𝓝 p) := by
    simpa only [ContinuousAt, h3] using hψ.localInverse_contMDiffAt.continuousAt
  have h7 := h4.contMDiffAt.continuousAt.tendsto
  rw [h5] at h7
  filter_upwards [h7.eventually h2, h6.eventually hF, h6.eventually h1,
    hψ.localInverse_eventuallyEq_right] with r h8 h9 h10 h11
  rw [comp_apply, h8, comp_apply, ← h9, ← h10]
  exact congrArg (fun r => F (A.chart i r)) h11

/-- Isomorphisms lift to diffeomorphisms before the quotient maps. -/
theorem exists_lift (hd : IsQuotientCoord A q d) (he : IsQuotientCoord C q' e)
    (hp : q p ∈ d.target) (hF : A.IsIsoAt C F (d.symm (q p))) {r : E'} (hr : q' r ∈ e.target)
    (hpr : e.symm (q' r) = F (d.symm (q p))) : ∃ Φ : E → E', Φ p = r ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ Φ p ∧
        ∀ᶠ r in 𝓝 p, F (d.symm (q r)) = e.symm (q' (Φ r)) := by
  obtain ⟨i, ψ, hi, hψ, h1⟩ := hd.exists_chart hp
  obtain ⟨j, θ, hj, hθ, h2⟩ := he.exists_chart hr
  obtain ⟨κ, hκ0, hκ, h3⟩ := hF.exists_lift hi h1.self_of_nhds hj (h2.self_of_nhds.trans hpr)
  have h4 : hθ.localInverse (θ r) = r := hθ.localInverse_eventuallyEq_left.self_of_nhds
  have h5 : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, Coord 3) ∞ (κ ∘ ψ) p := hψ.comp (hg := hκ)
  have h6 := hθ.localInverse_isLocalDiffeomorphAt
  have h7 : (κ ∘ ψ) p = θ r := hκ0
  have h8 : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ (hθ.localInverse ∘ κ ∘ ψ) p :=
    h5.comp (hg := h7.symm ▸ h6)
  have h9 : (hθ.localInverse ∘ κ ∘ ψ) p = r := (congrArg hθ.localInverse h7).trans h4
  refine ⟨_, h9, h8, ?_⟩
  have h10 := h8.contMDiffAt.continuousAt.tendsto
  have h11 := h5.contMDiffAt.continuousAt.tendsto
  rw [h9] at h10
  rw [h7] at h11
  filter_upwards [h1, h10.eventually h2, h11.eventually hθ.localInverse_eventuallyEq_right,
    hψ.contMDiffAt.continuousAt.eventually h3] with s h12 h13 h14 h15
  rw [← h12, ← h13, ← h15]
  exact congrArg (C.chart j) h14.symm

/-- The coordinates may be restricted. -/
theorem restrOpen (hd : IsQuotientCoord A q d) {U : Set X} (hU : IsOpen U) :
    IsQuotientCoord A q (d.symm.restrOpen U hU).symm :=
  ⟨fun hp => hd.exists_chart hp.1⟩

end IsQuotientCoord

/-- **Quotient maps with the fibres of a chart** are the chart in some coordinates. -/
theorem exists_isQuotientCoord {X : Type*} [PseudoMetricSpace X] {q : E → X} {i : A.Index}
    {x₀ : Coord 3} (hx₀ : x₀ ∈ A.domain i) {J : Finset (Fin 3)}
    (h : ∀ᶠ v in 𝓝 0, A.chart i (x₀ + v) ∈ K ↔ ¬ IsFree J v)
    (h' : ∀ᶠ p : Coord 3 × Coord 3 in 𝓝 0, A.chart i (x₀ + p.1) = A.chart i (x₀ + p.2) ↔
      ∃ s ∈ signGroup J, p.2 = signAct s p.1) (T : Coord 3 ≃L[ℝ] E)
    (hq : ∀ p, map q (𝓝 p) = 𝓝 (q p)) (hqs : Surjective q) (hq0 : comap q (𝓝 (q 0)) ≤ 𝓝 0)
    (hqT : ∀ v v', q (T v) = q (T v') ↔ ∃ s ∈ signGroup J, v' = signAct s v) {R : Set X}
    (hR : ∀ v, q (T v) ∈ R ↔ ¬ IsFree J v) {U : Set M} (hU : U ∈ 𝓝 (A.chart i x₀)) :
    ∃ (e : OpenPartialHomeomorph M X) (r : ℝ), IsQuotientCoord A q e ∧ 0 < r ∧
      e.target = Metric.ball (q 0) r ∧ A.chart i x₀ ∈ e.source ∧ e (A.chart i x₀) = q 0 ∧
        e.source ⊆ U ∧ ∀ x ∈ e.source, x ∈ K ↔ e x ∈ R := by
  have h3 (v) : map (fun v => x₀ + v) (𝓝 v) = 𝓝 (x₀ + v) := (Homeomorph.addLeft x₀).map_nhds_eq v
  have h4 : ∀ᶠ v in 𝓝 0, x₀ + v ∈ A.domain i :=
    ((continuous_const_add x₀).tendsto' 0 x₀ (add_zero x₀)).eventually
      ((A.isOpen_domain i).mem_nhds hx₀)
  have h5 {v} (hv : x₀ + v ∈ A.domain i) :
      map (fun v => A.chart i (x₀ + v)) (𝓝 v) = 𝓝 (A.chart i (x₀ + v)) := by
    refine (map_map (m := fun v => x₀ + v) (m' := A.chart i)).symm.trans ?_
    rw [h3]
    exact le_antisymm (BifoldAtlas.continuousAt_chart hv) (BifoldAtlas.nhds_le_map hv)
  obtain ⟨e, he, h6⟩ := exists_openPartialHomeomorph (g := fun v => q (T v))
    (h4.mono fun v => h5) (.of_forall fun v => (map_map (m := T) (m' := q)).symm.trans
      ((congrArg (map q) (T.toHomeomorph.map_nhds_eq v)).trans (hq _)))
    (h'.mono fun p hp => hp.trans (hqT p.1 p.2).symm)
  have h7 : ∀ᶠ v in 𝓝 0, A.chart i (x₀ + v) ∈ U := by
    have h := h5 (v := 0) ((add_zero x₀).symm ▸ hx₀)
    rw [add_zero] at h
    exact h.le hU
  have h8 : Tendsto T.symm (𝓝 0) (𝓝 0) := T.symm.continuous.tendsto' _ _ (map_zero _)
  obtain ⟨O, hO, h9⟩ := mem_comap.1 (hq0 (h8.eventually (h6.and (h.and (h4.and h7)))))
  obtain ⟨r, hr, hBO⟩ := Metric.mem_nhds_iff.1 hO
  have h10 {p : E} (hp : q p ∈ Metric.ball (q 0) r) :
      q p ∈ e.target ∧ e.symm (q p) = A.chart i (x₀ + T.symm p) := by
    obtain ⟨⟨a1, a2⟩, -⟩ := h9 (hBO hp)
    rw [T.apply_symm_apply] at a2
    exact ⟨a2 ▸ e.map_source a1, a2 ▸ e.left_inv a1⟩
  have h11 : e (A.chart i x₀) = q 0 := by
    have h := h6.self_of_nhds.2
    rwa [add_zero, map_zero] at h
  rw [add_zero] at he
  have h12 {y : M} (hy : y ∈ e.source) (hyB : e y ∈ Metric.ball (q 0) r) :
      ∃ p, q p ∈ Metric.ball (q 0) r ∧ q p = e y ∧ y = A.chart i (x₀ + T.symm p) := by
    obtain ⟨p, hp⟩ := hqs (e y)
    exact ⟨p, hp ▸ hyB, hp, by rw [← (h10 (hp ▸ hyB)).2, hp, e.left_inv hy]⟩
  refine ⟨(e.symm.restrOpen _ (Metric.isOpen_ball (x := q 0) (ε := r))).symm, r,
    ⟨fun {p} hp => ?_⟩, hr, ?_, ⟨he, ?_⟩, h11, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨-, -, a1, -⟩ := h9 (hBO hp.2)
    have : FiniteDimensional ℝ E := T.toLinearEquiv.finiteDimensional
    have : CompleteSpace E := FiniteDimensional.complete ℝ E
    refine ⟨i, fun p => x₀ + T.symm p, a1, ?_, ?_⟩
    · exact Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
        (.of_forall fun p => (contDiff_const.add T.symm.contDiff).contDiffAt)
        (T.symm.hasFDerivAt.const_add x₀) T.symm.bijective
    · have h : ContinuousAt q p := (hq p).le
      filter_upwards [h.eventually (Metric.isOpen_ball.mem_nhds hp.2)] with r hr
        using (h10 hr).2.symm
  · refine (inter_eq_right (s := e.target)).2 fun y hy => ?_
    obtain ⟨p, rfl⟩ := hqs y
    exact (h10 hy).1
  · exact (congrArg (· ∈ Metric.ball (q 0) r) h11).mpr (Metric.mem_ball_self hr)
  · obtain ⟨p, hp, -, rfl⟩ := h12 hy.1 hy.2
    exact (h9 (hBO hp)).2.2.2
  · obtain ⟨p, hpB, hp, h13⟩ := h12 hy.1 hy.2
    obtain ⟨-, a2, -⟩ := h9 (hBO hpB)
    rw [← h13, ← hR, T.apply_symm_apply, hp] at a2
    exact a2

end FurtherProofs.RoughBifold
