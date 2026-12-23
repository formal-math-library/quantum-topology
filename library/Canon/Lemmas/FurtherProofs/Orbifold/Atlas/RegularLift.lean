/-
Partial homeomorphisms of orbifolds with given lifts.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.Charts
import Canon.Lemmas.FurtherProofs.Orbifold.LocalDiffeomorph
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Space

/-!
# Orbifolds with all regular points

The regular points of an orbifold may be fewer than those near which the projection is injective.
If they are the same, then local diffeomorphisms of the manifolds over partial homeomorphisms of the
orbifolds keep them.

## Main definition

* `FurtherProofs.Orbifold.OrbifoldSpace.IsSharp I X`: all points near which the projection is
  injective are regular.

## Main results

* `FurtherProofs.Orbifold.OrbifoldSpace.IsSharp.isLift`,
  `FurtherProofs.Orbifold.OrbifoldSpace.IsSharp.isLocalDiffeomorphAt`: local diffeomorphisms.
* `FurtherProofs.Orbifold.OrbifoldSpace.IsSharp.prod`,
  `FurtherProofs.Orbifold.IsFiniteQuotient.isSharp`: cylinders and quotients by finite groups.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {Y : Type*}
  [TopologicalSpace Y] [OrbifoldSpace J Y]

namespace OrbifoldSpace

/-- All points near which the projection is injective are regular. -/
def IsSharp (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X] [OrbifoldSpace I X] :
    Prop :=
  ∀ y : Cover I X, (∃ V ∈ 𝓝 y, InjOn (proj : Cover I X → X) V) → y ∈ regular

/-- **Cylinders** over orbifolds with all regular points. -/
theorem IsSharp.prod (h : IsSharp I X) : IsSharp (𝓘(ℝ, ℝ).prod I) (ℝ × X) := by
  rintro (y : ℝ × Cover I X) ⟨V, hV, hi⟩
  exact ⟨mem_univ _, h _ ⟨_, (Continuous.prodMk_right y.1).continuousAt hV,
    fun u hu v hv e => congrArg Prod.snd (hi hu hv (Prod.ext rfl e))⟩⟩

/-- A local diffeomorphism over a partial homeomorphism keeps regular points. -/
private theorem IsSharp.mem_regular (hX : IsSharp I X) {j : OpenPartialHomeomorph X Y}
    {φ : OpenPartialHomeomorph (Cover I X) (Cover J Y)}
    (h : ∀ u ∈ φ.source, proj u ∈ j.source ∧ proj (φ u) = j (proj u)) {y : Cover I X}
    (hy : y ∈ φ.source) (hr : φ y ∈ regular) : y ∈ regular := by
  obtain ⟨W, hW, hyW, -, hi⟩ := exists_injOn_proj hr
  refine hX y ⟨φ.source ∩ φ ⁻¹' W, inter_mem (φ.open_source.mem_nhds hy)
    ((φ.continuousAt hy).preimage_mem_nhds (hW.mem_nhds hyW)), fun u hu v hv e => ?_⟩
  refine φ.injOn hu.1 hv.1 (hi hu.2 hv.2 ?_)
  rw [(h u hu.1).2, (h v hv.1).2, e]

/-- **Local diffeomorphisms of the manifolds** over a partial homeomorphism of orbifolds are
lifts. -/
theorem IsSharp.isLift (hX : IsSharp I X) (hY : IsSharp J Y) {j : OpenPartialHomeomorph X Y} {x : X}
    {φ : OpenPartialHomeomorph (Cover I X) (Cover J Y)} (h1 : ContMDiffOn I J ∞ φ φ.source)
    (h2 : ContMDiffOn J I ∞ φ.symm φ.target) (hx : lift x ∈ φ.source) (hφ : φ (lift x) = lift (j x))
    (h : ∀ u ∈ φ.source, proj u ∈ j.source ∧ proj (φ u) = j (proj u)) : IsLift j x φ := by
  refine ⟨h1, h2, hx, hφ, fun hy => (h _ hy).1, fun hy => (h _ hy).2,
    fun {y} hy => ⟨hX.mem_regular h hy, fun hr => ?_⟩⟩
  refine hY.mem_regular (j := j.symm) (φ := φ.symm) (fun u hu => ?_) (φ.map_source hy)
    (by rwa [φ.left_inv hy])
  obtain ⟨h3, h4⟩ := h _ (φ.map_target hu)
  rw [φ.right_inv hu] at h4
  exact ⟨h4 ▸ j.map_source h3, by rw [h4, j.left_inv h3]⟩

/-- **Local diffeomorphisms of the manifolds** over a partial homeomorphism of orbifolds make it a
local diffeomorphism. -/
theorem IsSharp.isLocalDiffeomorphAt (hX : IsSharp I X) (hY : IsSharp J Y)
    {j : OpenPartialHomeomorph X Y} {x : X} {φ : OpenPartialHomeomorph (Cover I X) (Cover J Y)}
    (h1 : ContMDiffOn I J ∞ φ φ.source) (h2 : ContMDiffOn J I ∞ φ.symm φ.target)
    (hx : lift x ∈ φ.source) (hφ : φ (lift x) = lift (j x))
    (h : ∀ u ∈ φ.source, proj u ∈ j.source ∧ proj (φ u) = j (proj u)) :
    IsLocalDiffeomorphAt I J j x :=
  (hX.isLift hY h1 h2 hx hφ h).isLocalDiffeomorphAt

end OrbifoldSpace

/-- **Quotients by finite groups** have all regular points. -/
theorem IsFiniteQuotient.isSharp [I.Boundaryless] {G : Type} [Group G] [Finite G] {N : Type}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [SigmaCompactSpace N]
    [MeasurableSpace N] [BorelSpace N] [MulAction G N] {Z : Type*} [TopologicalSpace Z] {p : N → Z}
    (h : IsFiniteQuotient I G p) :
    letI := h.orbifoldSpace
    OrbifoldSpace.IsSharp I Z := by
  rintro (y : N) ⟨V, hV, hi⟩ g hg
  refine h.eq_one_of_eventually (u := y) ?_
  filter_upwards [hV, (h.contMDiff_smul g).continuous.continuousAt (hg.symm ▸ hV)] with v hv hv'
  exact hi hv' hv (h.eq_iff.2 ⟨g⁻¹, inv_smul_smul g v⟩)

end FurtherProofs.Orbifold
