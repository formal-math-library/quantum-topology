/-
Local sections of the charts of a bifold atlas without singular set, and the cocycles that a bundle
has in them.
-/
import Canon.InstantonFloer.Webs.BifoldConnection
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Local sections of the charts of a bifold without singular set

Where the singular set is empty every chart is a local diffeomorphism, so it has smooth local
sections through each of its points.  Read through such sections the changes of frames of a bifold
bundle are smooth functions on the overlaps, with the cocycle law.

## Main definitions

* `GaugeAnalysis.Marking.ChartSection`: a smooth section of one chart over an open set.
* `GaugeAnalysis.Marking.cocycle`: the changes of frames between two sections.

## Main results

* `GaugeAnalysis.Marking.exists_chartSection`: there is a section through each point of each chart.
* `GaugeAnalysis.Marking.contMDiffAt_cocycle`: the changes of frames are smooth.
* `GaugeAnalysis.Marking.cocycle_mul`: the cocycle law.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace GaugeAnalysis.Marking

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {A : BifoldAtlas n I M (∅ : Set M)}

/-- Without singular set every point of a chart domain is free. -/
theorem isFree_of_mem_domain {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i) :
    IsFree (A.axes i) x :=
  not_not.1 fun h => ((A.chart_mem_iff i x hx).2 h).elim

/-- Without singular set every point of a chart domain is regular. -/
theorem isRegularPoint_of_mem_domain {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i) :
    A.IsRegularPoint i x :=
  ⟨hx, isFree_of_mem_domain hx⟩

/-- A smooth section of the chart with index `index` over the open set `baseSet`. -/
structure ChartSection (A : BifoldAtlas n I M (∅ : Set M)) where
  /-- The chart. -/
  index : A.Index
  /-- The set on which the section is given. -/
  baseSet : Set M
  /-- The section. -/
  toFun : M → Coord n
  /-- The set is open. -/
  isOpen_baseSet : IsOpen baseSet
  /-- The values lie in the domain of the chart. -/
  mapsTo : MapsTo toFun baseSet (A.domain index)
  /-- It is a section. -/
  chart_toFun : ∀ p ∈ baseSet, A.chart index (toFun p) = p
  /-- It is smooth. -/
  contMDiffOn_toFun : ContMDiffOn I 𝓘(ℝ, Coord n) ∞ toFun baseSet

namespace ChartSection

variable (σ : ChartSection A) {p : M}

/-- The values of a section are regular points. -/
theorem isRegularPoint (hp : p ∈ σ.baseSet) : A.IsRegularPoint σ.index (σ.toFun p) :=
  isRegularPoint_of_mem_domain (σ.mapsTo hp)

/-- A section is continuous at each point of its set. -/
theorem continuousAt_toFun (hp : p ∈ σ.baseSet) : ContinuousAt σ.toFun p :=
  σ.contMDiffOn_toFun.continuousOn.continuousAt (σ.isOpen_baseSet.mem_nhds hp)

end ChartSection

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- At a point of a chart the chart is a local diffeomorphism: there it is injective and has a
smooth section. -/
theorem exists_injOn_chartSection (i : A.Index) {x : Coord n} (hx : x ∈ A.domain i) :
    ∃ σ : ChartSection A, σ.index = i ∧ A.chart i x ∈ σ.baseSet ∧ σ.toFun (A.chart i x) = x ∧
      ∃ W ∈ 𝓝 x, InjOn (A.chart i) W ∧
        ∀ r ∈ W, A.chart i r ∈ σ.baseSet ∧ σ.toFun (A.chart i r) = r := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hev : ∀ᶠ r in 𝓝 x, ContMDiffAt 𝓘(ℝ, Coord n) I ∞ (A.chart i) r :=
    eventually_of_mem ((A.isOpen_domain i).mem_nhds hx) fun r hr =>
      A.contMDiffAt_chart i r hr (isFree_of_mem_domain hr)
  obtain ⟨φ, hxφ, hφ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, Coord n))) hev
    (A.bijective_mfderiv i x hx (isFree_of_mem_domain hx))
  have hxx : φ x = A.chart i x := (hφ hxφ).symm
  let σ : ChartSection A :=
    { index := i
      baseSet := φ.target ∩ φ.symm ⁻¹' A.domain i
      toFun := φ.symm
      isOpen_baseSet :=
        φ.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage φ.open_target (A.isOpen_domain i)
      mapsTo := fun p hp => hp.2
      chart_toFun := fun p hp => (hφ (φ.map_target hp.1)).trans (φ.right_inv hp.1)
      contMDiffOn_toFun := φ.contMDiffOn_invFun.mono inter_subset_left }
  have hσ : ∀ r ∈ φ.source ∩ A.domain i,
      A.chart i r ∈ σ.baseSet ∧ σ.toFun (A.chart i r) = r := fun r hr => by
    have h1 : φ.symm (A.chart i r) = r := by rw [hφ hr.1]; exact φ.left_inv hr.1
    exact ⟨⟨(hφ hr.1).symm ▸ φ.map_source hr.1, show φ.symm (A.chart i r) ∈ A.domain i by
      rw [h1]; exact hr.2⟩, h1⟩
  refine ⟨σ, rfl, (hσ x ⟨hxφ, hx⟩).1, (hσ x ⟨hxφ, hx⟩).2, φ.source ∩ A.domain i,
    (φ.open_source.inter (A.isOpen_domain i)).mem_nhds ⟨hxφ, hx⟩, fun r hr r' hr' h => ?_, hσ⟩
  rw [← (hσ r hr).2, h, (hσ r' hr').2]

/-- **Local sections.**  There is a section through every point of every chart. -/
theorem exists_chartSection (i : A.Index) {x : Coord n} (hx : x ∈ A.domain i) :
    ∃ σ : ChartSection A, σ.index = i ∧ A.chart i x ∈ σ.baseSet ∧ σ.toFun (A.chart i x) = x := by
  obtain ⟨σ, h1, h2, h3, -⟩ := exists_injOn_chartSection i hx
  exact ⟨σ, h1, h2, h3⟩

variable (A) in
/-- Every point of the manifold lies in the set of some section. -/
theorem exists_chartSection_mem (p : M) : ∃ σ : ChartSection A, p ∈ σ.baseSet := by
  obtain ⟨i, x, hx, rfl⟩ := A.exists_chart p
  obtain ⟨σ, -, h, -⟩ := exists_chartSection i hx
  exact ⟨σ, h⟩

/-- The change of frames of the bundle `P` from the section `σ` to the section `ρ`. -/
def cocycle (P : BifoldBundle A) (ρ σ : ChartSection A) (p : M) : End3 :=
  P.transition σ.index ρ.index (σ.toFun p) (ρ.toFun p)

variable {P : BifoldBundle A} {ρ σ θ : ChartSection A} {p : M}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The changes of frames between sections are rotations. -/
theorem isRotation_cocycle (hρ : p ∈ ρ.baseSet) (hσ : p ∈ σ.baseSet) :
    IsRotation (cocycle P ρ σ p) :=
  P.isRotation _ _ _ _ (σ.isRegularPoint hσ) (ρ.isRegularPoint hρ)
    (by rw [σ.chart_toFun p hσ, ρ.chart_toFun p hρ])

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The cocycle law. -/
theorem cocycle_mul (hρ : p ∈ ρ.baseSet) (hσ : p ∈ σ.baseSet) (hθ : p ∈ θ.baseSet) :
    cocycle P ρ σ p * cocycle P σ θ p = cocycle P ρ θ p :=
  P.transition_comp _ _ _ _ _ _ (θ.isRegularPoint hθ) (σ.isRegularPoint hσ)
    (ρ.isRegularPoint hρ) (by rw [θ.chart_toFun p hθ, σ.chart_toFun p hσ])
    (by rw [σ.chart_toFun p hσ, ρ.chart_toFun p hρ])

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A section has the identity for its change of frames to itself. -/
theorem cocycle_self (hσ : p ∈ σ.baseSet) : cocycle P σ σ p = 1 :=
  P.transition_self _ _ (σ.isRegularPoint hσ)

/-- **Smoothness.**  The changes of frames between two sections are smooth. -/
theorem contMDiffAt_cocycle (hρ : p ∈ ρ.baseSet) (hσ : p ∈ σ.baseSet) :
    ContMDiffAt I 𝓘(ℝ, End3) ∞ (cocycle P ρ σ) p := by
  obtain ⟨U, ψ, hUo, hxU, hUd, hψx, hψm, hψs, hψc⟩ :=
    A.exists_lift σ.index ρ.index _ (σ.mapsTo hσ) _ (ρ.mapsTo hρ)
      (by rw [σ.chart_toFun p hσ, ρ.chart_toFun p hρ])
  obtain ⟨h, hh, hhr⟩ := P.exists_extension _ _ U ψ ⟨hUo, hUd, hψm, hψs, hψc⟩
  obtain ⟨-, -, -, -, W, hW, hinj, -⟩ := exists_injOn_chartSection ρ.index (ρ.mapsTo hρ)
  have hσc := σ.continuousAt_toFun hσ
  have hev1 : ∀ᶠ q in 𝓝 p, σ.toFun q ∈ U := hσc.preimage_mem_nhds (hUo.mem_nhds hxU)
  have hev2 : ∀ᶠ q in 𝓝 p, ρ.toFun q ∈ W := (ρ.continuousAt_toFun hρ).preimage_mem_nhds hW
  have hev3 : ∀ᶠ q in 𝓝 p, ψ (σ.toFun q) ∈ W := by
    refine (ContinuousAt.comp (g := ψ) ?_ hσc).preimage_mem_nhds (by simpa [hψx] using hW)
    exact hψs.continuousOn.continuousAt (hUo.mem_nhds hxU)
  refine (((hh.contDiffAt (hUo.mem_nhds hxU)).contMDiffAt).comp p
    (σ.contMDiffOn_toFun.contMDiffAt (σ.isOpen_baseSet.mem_nhds hσ))).congr_of_eventuallyEq ?_
  filter_upwards [hev1, hev2, hev3, σ.isOpen_baseSet.mem_nhds hσ, ρ.isOpen_baseSet.mem_nhds hρ]
    with q hqU hqW hψW hqσ hqρ
  have heq : ψ (σ.toFun q) = ρ.toFun q := hinj hψW hqW
    (by rw [hψc _ hqU, σ.chart_toFun q hqσ, ρ.chart_toFun q hqρ])
  show cocycle P ρ σ q = h (σ.toFun q)
  rw [hhr _ hqU (isFree_of_mem_domain (hUd hqU)), heq]
  rfl

end GaugeAnalysis.Marking

end
