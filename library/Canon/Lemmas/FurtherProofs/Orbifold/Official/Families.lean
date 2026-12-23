/-
Smooth families of sections and one-forms of a bifold bundle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Family
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Calculus
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Readings

/-!
# Smooth families of sections and one-forms of a bifold bundle

Sections and one-forms with values in the adjoint bundle, given by their components in the charts
of a bifold, are functions on its orbifold.  A family is smooth in one sense exactly when it is
smooth in the other.

## Main results

* `isSmoothFamily_toSection`, `isSmoothFamily_toForm`: the functions of smooth components.
* `contDiffOn_ofSection_family`, `contDiffOn_ofForm_family`: the components of smooth functions.
-/

open scoped Manifold ContDiff Topology Quaternion
open Filter InstantonWeb
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} [LindelofSpace M] [T2Space M] {A : BifoldAtlas n I M S}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}
  {B : FrameOneForm A} (hB : P.IsConnection B) {Q : Type*} [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] {U : Set Q}

/-- The charts are open in the manifold over a bifold. -/
theorem Over.eventually_index (y : Over A) : ∀ᶠ z in 𝓝 y, z.index = y.index := by
  rw [Over.nhds_eq, eventually_map]
  exact .of_forall fun x => Over.index_mk _ x

/-- A smooth linear image of components which are smooth in the parameter and the point. -/
private theorem contMDiffAt_clm_apply {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {O : Set (Over A)} {L : Over A → V →L[ℝ] W}
    (hO : IsOpen O) (hL : ContMDiffOn 𝓘(ℝ, Coord n) 𝓘(ℝ, V →L[ℝ] W) ∞ L O) {y : Over A}
    (hy : y ∈ O) {c : Q → A.Index → Coord n → V} {q : Q} (hU : U ∈ 𝓝 q)
    (hc : ContDiffOn ℝ ∞ (fun r : Q × Coord n => c r.1 y.index r.2) (U ×ˢ A.domain y.index)) :
    ContMDiffAt (𝓘(ℝ, Q).prod 𝓘(ℝ, Coord n)) 𝓘(ℝ, W) ∞
      (fun r : Q × Over A => L r.2 (c r.1 r.2.index r.2.coord)) (q, y) := by
  have h1 : ContMDiffAt (𝓘(ℝ, Q).prod 𝓘(ℝ, Coord n)) 𝓘(ℝ, V) ∞
      (fun r : Q × Over A => c r.1 y.index r.2.coord) (q, y) :=
    (hc.contDiffAt (prod_mem_nhds hU ((A.isOpen_domain y.index).mem_nhds
      y.coord_mem))).contMDiffAt.comp (q, y) (contMDiffAt_fst.prodMk_space
        ((Over.contMDiff_coord.contMDiffAt).comp (q, y) contMDiffAt_snd))
  have h2 : ContMDiffAt (𝓘(ℝ, Q).prod 𝓘(ℝ, Coord n)) 𝓘(ℝ, V →L[ℝ] W) ∞
      (fun r : Q × Over A => L r.2) (q, y) :=
    (hL.contMDiffAt (hO.mem_nhds hy)).comp (q, y) contMDiffAt_snd
  refine (h2.clm_apply h1).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.eventually y.eventually_index] with r hr
  rw [hr]

include hB

/-- **A smooth family of sections** is a smooth family of functions. -/
theorem isSmoothFamily_toSection (hU : IsOpen U) {γ : Q → FrameZeroForm A}
    (hγ : ∀ q, P.IsZeroForm (γ q)) (hs : ∀ i, ContDiffOn ℝ ∞ (fun r : Q × Coord n => γ r.1 i r.2)
      (U ×ˢ A.domain i)) :
    (quaternionBundle g ho hA hB).IsSmoothFamily U fun q => toSection (γ q) := by
  rintro k ⟨q, y⟩ ⟨hq, hy⟩
  obtain ⟨W, L, hW, hyW, -, hL, h⟩ := exists_read_toSection g ho hA hB hy
  refine ((contMDiffAt_clm_apply hW hL hyW (hU.mem_nhds hq) (hs _)).congr_of_eventuallyEq
    ?_).contMDiffWithinAt
  filter_upwards [continuousAt_snd.preimage_mem_nhds (hW.mem_nhds hyW)] with r hr
    using h _ (hγ r.1) r.2 hr

/-- **A smooth family of one-forms** is a smooth family of functions. -/
theorem isSmoothFamily_toForm (hU : IsOpen U) {b : Q → FrameOneForm A}
    (hb : ∀ q, P.IsOneForm (b q)) (hs : ∀ i μ, ContDiffOn ℝ ∞
      (fun r : Q × Coord n => b r.1 i r.2 μ) (U ×ˢ A.domain i)) :
    (quaternionBundle g ho hA hB).forms.IsSmoothFamily U fun q => toForm g hA (b q) := by
  rintro k ⟨q, y⟩ ⟨hq, hy⟩
  obtain ⟨W, L, hW, hyW, -, hL, h⟩ := exists_read_toForm g ho hA hB hy
  refine ((contMDiffAt_clm_apply hW hL hyW (hU.mem_nhds hq)
    (contDiffOn_pi.2 (hs _))).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [continuousAt_snd.preimage_mem_nhds (hW.mem_nhds hyW)] with r hr
    using h _ (hb r.1) r.2 hr

/-- **A smooth family of functions** is a smooth family of sections. -/
theorem contDiffOn_ofSection_family (hU : IsOpen U) {f : Q → Bifold A → ℍ[ℝ]}
    (hf : (quaternionBundle g ho hA hB).IsSmoothFamily U f) (i : A.Index) :
    ContDiffOn ℝ ∞ (fun r : Q × Coord n => ofSection P (f r.1) i r.2) (U ×ˢ A.domain i) := by
  rintro ⟨q, x⟩ ⟨hq, hx⟩
  obtain ⟨V, φ, L, hV, hxV, -, hφx, hφ, hφk, hL, h⟩ := exists_ofSection_eq g ho hA hB
    ((metricFrame g ho hA).cover.mem_source_index _) hx
    (proj_lift (I := 𝓘(ℝ, Coord n)) (X := Bifold A) _)
  have h1 := (hf _).contMDiffAt (prod_mem_nhds (hU.mem_nhds hq)
    (((metricFrame g ho hA).cover.isOpen_source _).mem_nhds (hφk hxV)))
  have h2 := h1.comp (q, x) (contDiffAt_fst.contMDiffAt.prodMk
    ((hφ.contMDiffAt (hV.mem_nhds hxV)).comp (q, x) contDiffAt_snd.contMDiffAt))
  have h3 := ((hL.contDiffAt (hV.mem_nhds hxV)).comp (q, x) contDiffAt_snd).clm_apply h2.contDiffAt
  refine (h3.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [prod_mem_nhds (hU.mem_nhds hq) (hV.mem_nhds hxV)] with r hr
    using h _ (hf.isSmooth hr.1) r.2 hr.2

/-- **A smooth family of functions** is a smooth family of one-forms. -/
theorem contDiffOn_ofForm_family (hU : IsOpen U) {a : Q → Bifold A → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (ha : (quaternionBundle g ho hA hB).forms.IsSmoothFamily U a) (i : A.Index) (μ : Fin n) :
    ContDiffOn ℝ ∞ (fun r : Q × Coord n => ofForm g hA P (a r.1) i r.2 μ) (U ×ˢ A.domain i) := by
  rintro ⟨q, x⟩ ⟨hq, hx⟩
  obtain ⟨V, φ, L, hV, hxV, -, hφx, hφ, hφk, hL, h⟩ := exists_ofForm_eq g ho hA hB
    ((metricFrame g ho hA).cover.mem_source_index _) hx
    (proj_lift (I := 𝓘(ℝ, Coord n)) (X := Bifold A) _)
  have h1 := (ha _).contMDiffAt (prod_mem_nhds (hU.mem_nhds hq)
    (((metricFrame g ho hA).cover.isOpen_source _).mem_nhds (hφk hxV)))
  have h2 := h1.comp (q, x) (contDiffAt_fst.contMDiffAt.prodMk
    ((hφ.contMDiffAt (hV.mem_nhds hxV)).comp (q, x) contDiffAt_snd.contMDiffAt))
  have h3 := ((hL.contDiffAt (hV.mem_nhds hxV)).comp (q, x) contDiffAt_snd).clm_apply h2.contDiffAt
  refine ((contDiffAt_pi.1 h3 μ).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [prod_mem_nhds (hU.mem_nhds hq) (hV.mem_nhds hxV)] with r hr
    using congrFun (h _ (ha.isSmooth hr.1) r.2 hr.2) μ

end FurtherProofs.Orbifold.Official
