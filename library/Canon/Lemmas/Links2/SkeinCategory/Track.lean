/-
The track of an isotopy of embeddings of surfaces, on the ends of a ribbon diagram.
-/
import Canon.Lemmas.RibbonGraph.Surface.LevelMap

/-!
# The track of an isotopy on the ends of a ribbon diagram

The track of an isotopy `σ t`, `t ∈ [0, 1]`, of maps of surfaces is the level-preserving map
`(p, h) ↦ (σ t p, h)`, where `t` is the time of the height `h`. It carries the ends of a ribbon
diagram to their images under the first and the last map.

## Main definitions

* `RibbonGraphB.isotopyTrack`: the track of an isotopy.

## Main statements

* `RibbonGraphB.injOn_isotopyTrack`, `RibbonGraphB.det3_isotopyTrack_pos`: for an isotopy of
  orientation-preserving embeddings the track is injective and keeps the orientation of space.
* `RibbonGraphB.isotopyTrack_end`: the track near an end of a diagram.
* `RibbonGraphB.SurfaceDiagram.figure_mapLevel_verticals`: the track carries vertical ribbons to the
  ribbon tangle traced out by the isotopy.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]

/-- The track of the family `σ` of maps of surfaces: it moves the points at the height `h` by the
map `σ t`, where `t` is the time of that height. The time runs from `0` to `1` and stands still near
the bottom and the top. -/
def isotopyTrack (σ : ℝ → M → N) (q : M × ℝ) : N × ℝ :=
  (σ (SkeinCat.traced.time q.2) q.1, q.2)

omit [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N] in
/-- The track of an isotopy of embeddings is injective. -/
theorem injOn_isotopyTrack {σ : ℝ → M → N} {U : Set M}
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (σ t) U) : InjOn (isotopyTrack σ) (U ×ˢ univ) := by
  intro q hq q' hq' h
  have h2 : q.2 = q'.2 := (congrArg Prod.snd h :)
  have h1 : σ (SkeinCat.traced.time q.2) q.1 = σ (SkeinCat.traced.time q'.2) q'.1 :=
    (congrArg Prod.fst h :)
  rw [← h2] at h1
  exact Prod.ext (hinj _ (SkeinCat.traced.time_mem_Icc _) hq.1 hq'.1 h1) h2

/-- The track of an isotopy of orientation-preserving embeddings keeps the orientation of space. -/
theorem det3_isotopyTrack_pos {σ : ℝ → M → N} {U : Set M}
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ fun z : ℝ × M => σ z.1 z.2)
    (hdet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U,
      0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (σ t) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
    {q : M × ℝ} (hq : q.1 ∈ U) :
    0 < det3 (spaceMapCLM (isotopyTrack σ) q (1, 0, 0)) (spaceMapCLM (isotopyTrack σ) q (0, 1, 0))
      (spaceMapCLM (isotopyTrack σ) q (0, 0, 1)) := by
  have h := det3_spaceMapCLM_levelMap hσ SkeinCat.traced.contDiff_time contDiff_id q
  rw [deriv_id, mul_one] at h
  exact (hdet _ (SkeinCat.traced.time_mem_Icc _) _ hq).trans_eq h.symm

/-- Near the bottom and near the top the time stands still. -/
theorem eventually_time_eq_level (top : Bool) :
    ∀ᶠ h in 𝓝 (level top), SkeinCat.traced.time h = level top := by
  cases top
  · exact isLevelChange_time.time_bottom
  · exact isLevelChange_time.time_top

/-- The track carries the vertical line over a framed point near an end to the vertical line over
the image of the point, with the image of the framing. -/
theorem isotopyTrack_end {σ : ℝ → M → N}
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ fun z : ℝ × M => σ z.1 z.2)
    (top : Bool) (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) :
    isotopyTrack σ (ξ.proj, level top) = (σ (level top) ξ.proj, level top) ∧
      ∀ᶠ h in 𝓝 (level top), (isotopyTrack σ (ξ.proj, h)).1 = σ (level top) ξ.proj ∧
        spaceMapCLM (isotopyTrack σ) (ξ.proj, h) ((ξ.snd : ℝ × ℝ).1, (ξ.snd : ℝ × ℝ).2, 0) =
          mapDeriv (σ (level top)) ξ.proj ((ξ.snd : ℝ × ℝ).1, (ξ.snd : ℝ × ℝ).2, 0) := by
  refine ⟨by rw [isotopyTrack, (eventually_time_eq_level top).self_of_nhds], ?_⟩
  filter_upwards [eventually_time_eq_level top] with h hh
  refine ⟨by rw [isotopyTrack, hh], ?_⟩
  have := spaceMapCLM_levelMap_horizontal hσ SkeinCat.traced.contDiff_time contDiff_id (ξ.proj, h)
    (ξ.snd : ℝ × ℝ).1 (ξ.snd : ℝ × ℝ).2
  rw [hh] at this
  exact this

/-- The track of an isotopy carries the vertical ribbons over a boundary to the ribbon tangle that
the isotopy traces out on it. -/
theorem SurfaceDiagram.figure_mapLevel_verticals [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U : Opens M}
    {σ : ℝ → M → M} (hσ : IsEmbeddingIsotopy σ U U) (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C) :
    ((verticals X).mapLevel hσ isLevelChange_time).figure =
      (SurfaceDiagram.trace σ hσ.contMDiff hσ.mapsTo hσ.injOn
        (fun t ht p hp => injective_of_det_pos (hσ.det_pos t ht p hp)) X).figure := by
  have e (r : Fin (Nat.card X.pts)) (s : ℝ) :
      ((verticals X).mapLevel hσ isLevelChange_time).framing r s =
        SkeinCat.traced.framing σ (X.enum r).1.1 s :=
    spaceMapCLM_levelMap_horizontal hσ.contMDiff SkeinCat.traced.contDiff_time contDiff_id
      ((X.enum r).1.1.proj, s) _ _
  refine Prod.ext ?_ ?_
  · ext z
    refine exists_congr fun r => exists_congr fun s => and_congr_right fun _ =>
      exists_congr fun a => and_congr_right fun _ => exists_congr fun b => and_congr_right fun _ =>
        exists_congr fun c => ?_
    rw [e r s]
    rfl
  · ext w
    exact exists_congr fun c => c.elim0

end RibbonGraphB
