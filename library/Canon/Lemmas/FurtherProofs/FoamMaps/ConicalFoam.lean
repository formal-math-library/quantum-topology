/-
The cobordisms of foams are cones near their tetrahedral points.
-/
import Canon.Lemmas.InstantonFloer.Webs.StandardPosition
import Canon.Lemmas.FurtherProofs.FoamMaps.FoamCobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FoamPoints
import Canon.Lemmas.FurtherProofs.Orbifold.TetrahedralEnd.FoamPoint
import Canon.Lemmas.FurtherProofs.Orbifold.TetrahedralEnd.Link
import Canon.Lemmas.FurtherProofs.Webs.ConicalPoints
import Canon.Lemmas.FurtherProofs.Webs.FoamRegion

/-!
# The tetrahedral points of the cobordisms of foams

At a tetrahedral point all four axes of a bifold vanish, so the point is a stratum.  Near it the
cobordism of the foam is a cone over the link of a tetrahedral point, with all its bundles.

## Main definition

* `FurtherProofs.FoamMaps.tetrahedralLink`: the link of the tetrahedral points.

## Main result

* `FurtherProofs.FoamMaps.FoamCobordism.exists_isConical`
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter TopologicalSpace InstantonWeb FoamBifolds FurtherProofs.Orbifold
open FurtherProofs.Orbifold.Official FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FurtherProofs.FoamMaps

variable {K₀ K₁ : Web} {F : Foam K₀ K₁} {a : SharpData K₀} {b : SharpData K₁} {ρ : ℝ → ℝ}

attribute [local instance] borel Quaternion.fact_finrank_eq_three_add_one TetrahedralEnd.action

local instance : BorelSpace ℍ[ℝ] := ⟨rfl⟩

/-- The link of the tetrahedral points: the 3-sphere modulo the even sign changes of four axes. -/
def tetrahedralLink : ModTwoSlice :=
  have := TetrahedralEnd.isFiniteQuotient_sphere_orbits.continuousConstSMul
  (TetrahedralEnd.isRegularModTwo TetrahedralEnd.isFiniteQuotient_sphere_orbits).slice

/-- The singular points of the link are slight. -/
theorem isSlight_tetrahedralLink :
    IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) tetrahedralLink.datum.Slice))ᶜ :=
  have := TetrahedralEnd.isFiniteQuotient_sphere_orbits.continuousConstSMul
  TetrahedralEnd.isSlight_slice TetrahedralEnd.isFiniteQuotient_sphere_orbits

/-- **The cobordism of a foam is a cone** near its tetrahedral points. -/
theorem FoamCobordism.exists_isConical (X : FoamCobordism F a b ρ)
    (hρ : IsBallPath F a.radius b.radius ρ) (hX : ∀ i, Convex ℝ (X.atlas.domain i))
    (hX' : IsFoamMetric X.metric) {B : Set CylinderSpace} (hB : IsClosed B)
    (hBS : Disjoint B (foamSharpSet F ρ)) :
    ∃ (c : F.tetrahedralPoints → OpenPartialHomeomorph (ℝ × tetrahedralLink.datum.Slice)
        (Bifold X.atlas)) (r : F.tetrahedralPoints → ℝ) (O : Opens (Bifold X.atlas)),
      X.IsConical hX tetrahedralLink (fun z => (toCylinder z.1 : CylinderSpace)) c r O
        ({p | p.1 ≤ 0 ∨ 1 ≤ p.1} ∪ closure (markedTube ρ) ∪ B : Set CylinderSpace) 2 := by
  have := (StandardPosition.finite_tetrahedralPoints F).to_subtype
  have h := TetrahedralEnd.isFiniteQuotient_sphere_orbits
  have := h.continuousConstSMul
  let q (z : F.tetrahedralPoints) : Bifold X.atlas := toCylinder z.1
  have hq (z : F.tetrahedralPoints) := hX'.2 z.1 z.2
  choose c r _ hc using fun z => TetrahedralEnd.exists_forall_isConeAt X.metric X.isOriented hX h
    (x := q z) (hq z) Filter.univ_mem
  have hO (x : Bifold X.atlas) (hx : x ∈ (range q)ᶜ) (z) (hz : z ∈ F.tetrahedralPoints) :
      toCylinder z ≠ x := fun e => hx ⟨⟨z, hz⟩, e⟩
  exact ⟨c, r, ⟨(range q)ᶜ, (finite_range q).isClosed.isOpen_compl⟩,
    { isMarkedRegion := hρ.isMarkedRegion X hB hBS
      isLink := TetrahedralEnd.isLink h
      injective := fun z w e => Subtype.ext (injective_toCylinder e)
      isConeAt := fun hB => fun hT hG i => hc i hB hT hG
      isClopenOnStrata := fun z =>
        have ⟨h0, h1, _⟩ := (hq z).exists_flatChart (Over.coord_mem (lift (q z) : Over X.atlas))
          (proj_lift (I := 𝓘(ℝ, Coord 4)) (X := Bifold X.atlas) (q z))
        BifoldAtlas.isClopenOnStrata_singleton h1 h0
      mem_iff := fun x => ⟨fun h i e => h ⟨i, e.symm⟩, fun h ⟨i, e⟩ => h i e.symm⟩
      hasIndexStep := ⟨by norm_num, fun y =>
        (hasOrderAt_four hρ (y := y.1) fun z hz e => y.2 ⟨⟨z, hz⟩, e⟩).openPart⟩
      not_isClopenOnStrata := fun x hx => not_isClopenOnStrata hρ (hO x hx)
      notMem := fun z => by
        rintro ((h1 | h1) | h1)
        · exact h1.elim z.2.2.1.1.not_ge z.2.2.1.2.not_ge
        · exact hρ.2.2.2.2 z.1.1 z.1.2 z.2.1 (hρ.isClosed_balls.closure_subset_iff.2
            (fun p => (image_mono Metric.ball_subset_closedBall ·)) h1)
        · exact disjoint_left.1 hBS h1 (.inl ⟨_, .inl z.2.1, rfl⟩) }⟩

end FurtherProofs.FoamMaps
