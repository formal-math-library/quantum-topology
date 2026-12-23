/-
The strata of a bifold and the marked region of a cobordism in the charts of two atlases.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TwoAtlases
import Canon.Lemmas.FurtherProofs.Webs.MarkedRegion

/-!
# Strata and marked regions over two atlases

Two atlases of one bifold, with smooth changes of charts between them, give the same strata and the
same local groups.  So cobordisms over the two atlases have the same marked regions.

## Main results

* `InstantonWeb.BifoldAtlas.HasLifts.isClopenOnStrata`: the strata.
* `InstantonWeb.BifoldAtlas.HasLifts.hasIndexStep`: the local groups.
* `InstantonWeb.CylinderCobordism.IsMarkedRegion.of_hasLifts`: the marked regions.
-/

open scoped Manifold ContDiff
open FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.Orbifold.OrbifoldSpace

namespace InstantonWeb

section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [LindelofSpace M] [T2Space M] {S : Set M} {A A' : BifoldAtlas n I M S}
  (h : A.HasLifts A') (h' : A'.HasLifts A)
include h h'

/-- Two atlases of one bifold give the same strata. -/
theorem BifoldAtlas.HasLifts.isClopenOnStrata {V : Set M}
    (hV : IsClopenOnStrata (X := Bifold A) 𝓘(ℝ, Coord n) V) :
    IsClopenOnStrata (X := Bifold A') 𝓘(ℝ, Coord n) V :=
  hV.preimage (exists_isLift_identity h h')

/-- Two atlases of one bifold give the same local groups. -/
theorem BifoldAtlas.HasLifts.hasIndexStep {ν : ℕ}
    (hA : HasIndexStep ν 𝓘(ℝ, Coord n) (Bifold A)) : HasIndexStep ν 𝓘(ℝ, Coord n) (Bifold A') := by
  refine ⟨hA.dvd, fun y => ?_⟩
  obtain ⟨e, he⟩ := exists_isLift_identity h' h (proj y : Bifold A')
  have h1 := (hA.hasOrder _).apply he.lift_mem_source
    (fun u hu v hv => by rw [he.proj_apply hu, he.proj_apply hv]; rfl)
      fun u hu => (he.mem_regular_iff hu).1
  rw [he.apply_lift, show identity A A' (proj y : Bifold A') = proj y from rfl] at h1
  have h2 := h1.apply (lift_mem_source y) (fun u hu v hv => by rw [proj_move _ hu, proj_move _ hv])
    fun u hu => (move_mem_regular_iff _ hu).1
  rwa [move_base] at h2

end

namespace CylinderCobordism

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M]
  {S U w S' U' w' : Set M} {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'}
  {S₄ U₄ w₄ : Set (ℝ × M)}
  {X Y : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄}

/-- **Marked regions** do not depend on the atlas. -/
theorem IsMarkedRegion.of_hasLifts {C : Set (ℝ × M)} (hC : X.IsMarkedRegion C)
    (h : X.atlas.HasLifts Y.atlas) (h' : Y.atlas.HasLifts X.atlas) : Y.IsMarkedRegion C where
  isClosed := hC.isClosed
  mem_of_lt := hC.mem_of_lt
  subset := hC.subset
  exists_motion := hC.exists_motion
  exists_lt t hp hV hpV := hC.exists_lt t hp (h'.isClopenOnStrata h hV) hpV

end CylinderCobordism

end InstantonWeb
