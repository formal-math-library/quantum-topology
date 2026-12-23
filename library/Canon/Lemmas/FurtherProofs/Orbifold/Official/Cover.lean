/-
The manifold over a bifold, as a bifold without singular points.
-/
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.GaugeAnalysis.BifoldSigns
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Space

/-!
# The manifold over a bifold

The domains of countably many charts of a bifold are a manifold over it.  With the same charts this
manifold is a bifold without singular points, and the metrics, bundles and connections of the bifold
are metrics, trivial bundles and connections over it.

## Main definitions

* `FurtherProofs.Orbifold.Official.Over A`: the manifold over the bifold.
* `FurtherProofs.Orbifold.Official.overAtlas A`: its charts.
* `FurtherProofs.Orbifold.Official.overMetric g`,
  `FurtherProofs.Orbifold.Official.overBundle A`,
  `FurtherProofs.Orbifold.Official.overForm b`: metrics, bundles and forms over it.

## Main results

* `FurtherProofs.Orbifold.Official.isOriented_overAtlas`
* `FurtherProofs.Orbifold.Official.isConnection_overForm`
-/

open scoped Manifold ContDiff Topology
open Set InstantonWeb TopologicalSpace
open GaugeAnalysis (jacobian_id)
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} [LindelofSpace M] [T2Space M]

/-- The manifold over the bifold: the domains of countably many charts. -/
abbrev Over (A : BifoldAtlas n I M S) : Type := Cover 𝓘(ℝ, Coord n) (Bifold A)

variable {A : BifoldAtlas n I M S}

namespace Over

/-- The chart of a point of the manifold over the bifold. -/
def index (y : Over A) : charts A := Sigma.fst (β := fun i : charts A => piece A i) y

/-- The coordinates of a point of the manifold over the bifold. -/
def coord (y : Over A) : Coord n := (Sigma.snd (β := fun i : charts A => piece A i) y).1

theorem coord_mem (y : Over A) : y.coord ∈ A.domain y.index :=
  (Sigma.snd (β := fun i : charts A => piece A i) y).2

open scoped Classical in
/-- The point with given coordinates, for points of the domain. -/
def mk (i : charts A) (x : Coord n) : Over A :=
  if h : x ∈ A.domain i then (⟨i, x, h⟩ : Σ i : charts A, piece A i) else
    (⟨i, _, ((exists_charts A).choose_spec.2.1 i i.2).choose_spec⟩ : Σ i : charts A, piece A i)

/-- The domain of a chart in the manifold over the bifold. -/
private def member (i : charts A) (x : piece A i) : Over A := (⟨i, x⟩ : Σ i : charts A, piece A i)

private theorem isLocalDiffeomorph_member (i : charts A) :
    IsLocalDiffeomorph 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ (member i) :=
  FieldTheoryResults.RTDefect.isLocalDiffeomorph_sigmaMk (fun i : charts A => piece A i) 𝓘(ℝ, Coord n) i

private theorem mk_val (i : charts A) (x : piece A i) : mk i x = member i x := dif_pos x.2

@[simp]
theorem index_mk (i : charts A) (x : Coord n) : (mk i x).index = i := by
  by_cases h : x ∈ A.domain i
  · exact congrArg index (mk_val i ⟨x, h⟩)
  · exact congrArg index (dif_neg h)

theorem coord_mk {i : charts A} {x : Coord n} (hx : x ∈ A.domain i) : (mk i x).coord = x :=
  congrArg coord (mk_val i ⟨x, hx⟩)

@[simp]
theorem mk_coord (y : Over A) : mk y.index y.coord = y := dif_pos y.coord_mem

theorem contMDiff_coord : ContMDiff 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ (coord (A := A)) := fun y =>
  ((isLocalDiffeomorph_member y.index ⟨y.coord, y.coord_mem⟩).contMDiffAt_comp_iff).1
    contMDiff_subtype_val.contMDiffAt

theorem contMDiffOn_mk (i : charts A) :
    ContMDiffOn 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ (mk i) (A.domain i) := fun x hx => by
  refine (contMDiffAt_subtype_iff (U := piece A i) (x := ⟨x, hx⟩).1 ?_).contMDiffWithinAt
  exact (isLocalDiffeomorph_member i ⟨x, hx⟩).contMDiffAt.congr_of_eventuallyEq
    (.of_forall (mk_val i))

theorem isOpen_index_eq (i : charts A) : IsOpen {y : Over A | y.index = i} := by
  convert (isLocalDiffeomorph_member i).isOpen_range using 1
  ext y
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨⟨y.coord, y.coord_mem⟩, rfl⟩
  · rintro ⟨x, rfl⟩
    rfl

variable (A) in
/-- The chart of the manifold over the bifold. -/
def diffeomorph (i : charts A) :
    PartialDiffeomorph 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) (Coord n) (Over A) ∞ where
  toFun := mk i
  invFun := coord
  source := A.domain i
  target := {y | y.index = i}
  map_source' x _ := index_mk i x
  map_target' y := by
    rintro rfl
    exact y.coord_mem
  left_inv' x hx := coord_mk hx
  right_inv' y := by
    rintro rfl
    exact mk_coord y
  open_source := A.isOpen_domain i
  open_target := isOpen_index_eq i
  contMDiffOn_toFun := contMDiffOn_mk i
  contMDiffOn_invFun := contMDiff_coord.contMDiffOn

theorem nhds_eq (y : Over A) : 𝓝 y = Filter.map (mk y.index) (𝓝 y.coord) := by
  have h := (diffeomorph A y.index).toOpenPartialHomeomorph.map_nhds_eq (x := y.coord) y.coord_mem
  exact (congrArg 𝓝 (mk_coord y)).symm.trans h.symm

end Over

theorem chart_coord (y : Over A) : A.chart y.index y.coord = (proj y : Bifold A) := rfl

private theorem eq_one_of_mem {s : Fin n → ℤˣ} (hs : s ∈ signGroup (∅ : Finset (Fin n))) : s = 1 :=
  funext fun k => hs.1 k (Finset.notMem_empty k)

private theorem signAct_one (x : Coord n) : signAct 1 x = x := by
  ext k
  simp [signAct]

private theorem isFree_empty (x : Coord n) : IsFree ∅ x := fun _ hs _ => eq_one_of_mem hs

private theorem mk_eq_mk {i j : charts A} {x y : Coord n} (hx : x ∈ A.domain i)
    (hy : y ∈ A.domain j) (h : Over.mk i x = Over.mk j y) : i = j ∧ x = y := by
  refine ⟨?_, ?_⟩
  · rw [← Over.index_mk i x, h, Over.index_mk]
  · rw [← Over.coord_mk hx, h, Over.coord_mk hy]

variable (A) in
/-- The manifold over the bifold, with the same charts and without singular points. -/
def overAtlas : BifoldAtlas n 𝓘(ℝ, Coord n) (Over A) (∅ : Set (Over A)) where
  Index := charts A
  axes _ := ∅
  card_axes _ := by simp
  domain i := A.domain i
  isOpen_domain i := A.isOpen_domain i
  stable_domain i s hs x hx := by
    rwa [eq_one_of_mem hs, signAct_one]
  chart := Over.mk
  continuousOn_chart i := (Over.contMDiffOn_mk i).continuousOn
  isOpen_image i U hU hUd :=
    (Over.diffeomorph A i).toOpenPartialHomeomorph.isOpen_image_of_subset_source hU hUd
  chart_eq_iff i x hx y hy := by
    refine ⟨fun h => ⟨1, ⟨fun _ _ => rfl, by simp⟩, ?_⟩, ?_⟩
    · rw [signAct_one]
      exact (mk_eq_mk hx hy h).2.symm
    · rintro ⟨s, hs, rfl⟩
      rw [eq_one_of_mem hs, signAct_one]
  chart_mem_iff i x _ := iff_of_false (notMem_empty _) (not_not.2 (isFree_empty x))
  exists_chart y := ⟨y.index, y.coord, y.coord_mem, Over.mk_coord y⟩
  contMDiffAt_chart i x hx _ :=
    (Over.contMDiffOn_mk i).contMDiffAt ((A.isOpen_domain i).mem_nhds hx)
  bijective_mfderiv i x hx _ := by
    have h : IsLocalDiffeomorphAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ (Over.mk i) x :=
      ⟨Over.diffeomorph A i, hx, fun _ _ => rfl⟩
    exact (h.mfderivToContinuousLinearEquiv (by simp)).bijective
  exists_lift i j x hx y hy h := by
    obtain ⟨rfl, rfl⟩ := mk_eq_mk hx hy h
    exact ⟨A.domain i, id, A.isOpen_domain i, hx, subset_rfl, rfl, mapsTo_id _, contDiffOn_id,
      fun _ _ => rfl⟩

/-- The changes of these charts are the identity. -/
theorem eventuallyEq_of_isLift {i j : charts A} {U : Set (Coord n)} {ψ : Coord n → Coord n}
    (h : (overAtlas A).IsLift i j U ψ) {r : Coord n} (hr : r ∈ U) : i = j ∧ ψ =ᶠ[𝓝 r] id := by
  have h1 {r : Coord n} (hr : r ∈ U) := mk_eq_mk (h.2.2.1 hr) (h.2.1 hr) (h.2.2.2.2 r hr)
  exact ⟨(h1 hr).1.symm, Filter.eventually_of_mem (h.1.mem_nhds hr) fun _ hr => (h1 hr).2⟩

private theorem jacobian_of_isLift {i j : charts A} {U : Set (Coord n)} {ψ : Coord n → Coord n}
    (h : (overAtlas A).IsLift i j U ψ) {r : Coord n} (hr : r ∈ U) : jacobian ψ r = 1 := by
  rw [← jacobian_id r, jacobian, jacobian, (eventuallyEq_of_isLift h hr).2.fderiv_eq]

/-- The metric on the manifold over the bifold. -/
def overMetric (g : BifoldMetric A) : BifoldMetric (overAtlas A) where
  gram i := g.gram i.1
  contDiffOn_gram i := g.contDiffOn_gram i.1
  posDef_gram i := g.posDef_gram i.1
  gram_lift i j U ψ h r hr := by
    obtain ⟨rfl, h1⟩ := eventuallyEq_of_isLift h hr
    rw [jacobian_of_isLift h hr, h1.self_of_nhds, Matrix.transpose_one, one_mul, mul_one, id]

variable (A) in
theorem isOriented_overAtlas : (overAtlas A).IsOriented := fun i j U ψ h r hr => by
  rw [jacobian_of_isLift h hr, Matrix.det_one]
  exact one_pos

variable (A) in
/-- The trivial bundle on the manifold over the bifold. -/
def overBundle : BifoldBundle (overAtlas A) where
  transition _ _ _ _ := 1
  isRotation _ _ _ _ _ _ _ := ⟨by simp, LinearMap.det_id⟩
  transition_self _ _ _ := rfl
  transition_comp _ _ _ _ _ _ _ _ _ _ _ := one_mul 1
  exists_extension _ _ _ _ _ := ⟨fun _ => 1, contDiffOn_const, fun _ _ _ => rfl⟩
  nontrivial_action _ _ _ s hs h1 := absurd (eq_one_of_mem hs) h1

/-- A one-form on the manifold over the bifold. -/
def overForm (b : FrameOneForm A) : FrameOneForm (overAtlas A) := fun i => b i.1

theorem isConnection_overForm {P : BifoldBundle A} {B : FrameOneForm A} (hB : P.IsConnection B) :
    (overBundle A).IsConnection (overForm B) := by
  refine ⟨fun i => hB.1 i.1, fun i => hB.2.1 i.1, fun i => hB.2.2.1 i.1,
    fun i j U ψ h r hr _ μ => ?_⟩
  obtain ⟨rfl, h1⟩ := eventuallyEq_of_isLift h hr
  have h2 : ∑ ν, (1 : Matrix (Fin n) (Fin n) ℝ) ν μ • overForm B i r ν = overForm B i r μ := by
    rw [Finset.sum_eq_single μ (fun ν _ h => ?_) (by simp), Matrix.one_apply_eq]
    · exact one_smul ℝ (overForm B i r μ)
    · rw [Matrix.one_apply_ne h]
      exact zero_smul ℝ (overForm B i r ν)
  rw [jacobian_of_isLift h hr, h1.self_of_nhds, id, h2]
  simp [overBundle, pderiv]

end FurtherProofs.Orbifold.Official
