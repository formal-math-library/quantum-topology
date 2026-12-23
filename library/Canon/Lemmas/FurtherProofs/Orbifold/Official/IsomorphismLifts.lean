/-
Isomorphisms of bifolds as maps of orbifolds.
-/
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Atlas
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FreePoints
import Canon.Lemmas.FurtherProofs.Orbifold.ExistsLift
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Moves
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Piece
import Canon.Lemmas.FurtherProofs.Orbifold.Product

/-!
# Isomorphisms of bifolds lift

An isomorphism of bifolds is a map of their orbifolds which lifts to the manifolds over them.  So is
an isomorphism with the product of the line and a bifold.

## Main results

* `FurtherProofs.Orbifold.Official.exists_isLift_of_isIsoAt`
* `FurtherProofs.Orbifold.Official.exists_isLift_of_isIsoAt_atlas`: products with the line.
-/

open scoped Manifold ContDiff Topology
open Set InstantonWeb
open GaugeAnalysis.WebProductCylinder (atlas isFree_map)
open FurtherProofs.Orbifold.OrbifoldSpace

namespace FurtherProofs.Orbifold.Official

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} {M M' : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [LindelofSpace M] [T2Space M] [TopologicalSpace M'] [ChartedSpace H' M']
  [LindelofSpace M'] [T2Space M'] {S : Set M} {S' : Set M'} {n : ℕ}

/-- Isomorphisms lift if the orbifold has the charts of a bifold as coordinates. -/
private theorem exists_isLift_of_coord {F K X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [TopologicalSpace X]
    [OrbifoldSpace J X] {_ : ChartedSpace H X} {S : Set X} {A : BifoldAtlas n I X S}
    {A' : BifoldAtlas n I' M' S'} {j : OpenPartialHomeomorph X (Bifold A')} {x : X}
    (hx : x ∈ j.source) (h : A.IsIsoAt A' j x) {k : A.Index} {τ : Cover J X → Coord n}
    (hτ : IsLocalDiffeomorphAt J 𝓘(ℝ, Coord n) ∞ τ (lift x))
    (hc : ∀ᶠ z in 𝓝 (lift x : Cover J X), τ z ∈ A.domain k ∧ A.chart k (τ z) = proj z ∧
      (z ∈ regular ↔ IsFree (A.axes k) (τ z))) :
    ∃ e, OrbifoldSpace.IsLift (I' := J) (I := 𝓘(ℝ, Coord n)) j x e := by
  let i := Over.index (lift (j x) : Over A')
  obtain ⟨ψ, hψx, hψ, hc'⟩ := h.exists_lift hc.self_of_nhds.1
    (hc.self_of_nhds.2.1.trans (proj_lift x)) (Over.coord_mem (lift (j x) : Over A'))
      ((chart_coord _).trans (proj_lift (j x)))
  have h1 := hτ.comp (g := ψ) _ _ hψ
  have h2 : ψ (τ (lift x)) ∈ A'.domain i := hψx ▸ Over.coord_mem (lift (j x) : Over A')
  have h3 : Filter.Tendsto (proj : Cover J X → X) (𝓝 (lift x)) (𝓝 x) :=
    continuous_proj.tendsto' _ _ (proj_lift x)
  refine exists_isLift hx (φ := fun z => Over.mk i (ψ (τ z))) (h1.comp (g := Over.mk i) _ _
    ⟨Over.diffeomorph A' i, h2, fun _ _ => rfl⟩) ?_
  filter_upwards [hc, hτ.contMDiffAt.continuousAt hc', h3 h.eventually,
    h1.contMDiffAt.continuousAt ((A'.isOpen_domain i).mem_nhds h2),
    h3 (j.open_source.mem_nhds hx)] with z ⟨h4, h5, h6⟩ h7 h8 h9 h10
  have h11 := BifoldAtlas.IsIsoAt.mem_iff h8 (j.open_source.mem_nhds h10) j.injOn
  have h9 : ψ (τ z) ∈ A'.domain i := h9
  have h12 : A'.chart i (ψ (τ z)) = j (proj z) := h7.trans (congrArg j h5)
  refine ⟨(proj_mk h9).trans h12, ?_⟩
  rw [mem_regular_iff, Over.index_mk, Over.coord_mk h9, h6, ← not_iff_not,
    ← A'.chart_mem_iff _ _ h9, ← A.chart_mem_iff _ _ h4, h12, h5]
  exact h11

/-- **Isomorphisms of bifolds** lift to the manifolds over them. -/
theorem exists_isLift_of_isIsoAt {A : BifoldAtlas n I M S} {A' : BifoldAtlas n I' M' S'}
    {j : OpenPartialHomeomorph (Bifold A) (Bifold A')} {p : Bifold A} (hp : p ∈ j.source)
    (h : A.IsIsoAt A' j p) :
    ∃ e, OrbifoldSpace.IsLift (I' := 𝓘(ℝ, Coord n)) (I := 𝓘(ℝ, Coord n)) j p e := by
  let y : Over A := lift p
  refine exists_isLift_of_coord (X := Bifold A) (τ := Over.coord) hp h (k := y.index)
    ⟨(Over.diffeomorph A y.index).symm, rfl, fun _ _ => rfl⟩ ?_
  filter_upwards [(Over.isOpen_index_eq y.index).mem_nhds rfl] with z hz
  rw [← hz]
  exact ⟨Over.coord_mem z, chart_coord z, mem_regular_iff⟩

/-- Times and the coordinates of charts are coordinates of the product of the line and the manifold
over a bifold. -/
theorem isLocalDiffeomorph_timeEquiv_coord {A : BifoldAtlas 3 I M S} :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) 𝓘(ℝ, Coord 4) ∞
      fun z : ℝ × Over A => timeEquiv (z.1, Over.coord z.2) := fun z => by
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × Coord 3) 𝓘(ℝ, Coord 4) ∞ timeEquiv (z.1, z.2.coord) :=
    timeEquiv.toDiffeomorph.isLocalDiffeomorph _
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h1
  have h2 := ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph z.1).prodMap
    (⟨(Over.diffeomorph A z.2.index).symm, rfl, fun _ _ => rfl⟩ :
      IsLocalDiffeomorphAt 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 3) ∞ (Over.coord (A := A)) z.2)
  exact h2.comp (g := timeEquiv) _ _ h1

/-- **Isomorphisms with products** of the line and a bifold lift to the manifolds over them. -/
theorem exists_isLift_of_isIsoAt_atlas {A : BifoldAtlas 3 I M S} {A' : BifoldAtlas 4 I' M' S'}
    {j : OpenPartialHomeomorph (ℝ × Bifold A) (Bifold A')} {q : ℝ × Bifold A} (hq : q ∈ j.source)
    (h : (atlas A).IsIsoAt A' j q) :
    ∃ e, OrbifoldSpace.IsLift (I' := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) (I := 𝓘(ℝ, Coord 4)) j q e := by
  let y : Over A := lift q.2
  refine exists_isLift_of_coord (X := ℝ × Bifold A) (τ := fun z => timeEquiv (z.1, Over.coord z.2))
    hq h (k := (none, y.index)) (isLocalDiffeomorph_timeEquiv_coord _) ?_
  filter_upwards [((Over.isOpen_index_eq y.index).preimage continuous_snd).mem_nhds rfl] with z hz
  have hz : Over.index z.2 = y.index := hz
  rw [← hz]
  refine ⟨⟨mem_univ _, Over.coord_mem z.2⟩, Prod.ext rfl (chart_coord z.2), ?_⟩
  exact (and_iff_right (mem_univ _)).trans (mem_regular_iff.trans
    (isFree_map (z := timeEquiv (z.1, Over.coord z.2))).symm)

end FurtherProofs.Orbifold.Official
