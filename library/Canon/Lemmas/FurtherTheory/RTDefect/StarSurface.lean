/-
Decorated surfaces with a cut edge.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.CircleWall
import Canon.Lemmas.DefectTQFT.TrivialRT.Inv.StarLinks
import Canon.Lemmas.FurtherTheory.RTDefect.StarRealisation
import Canon.Lemmas.FieldTheoryResults.RTDefect.RealisedSpace

/-!
# Re-triangulated defect surfaces

Cutting an edge of the complex of a defect surface leaves every old vertex modelled on the data,
and gives a triangulation of the same surface with the same point for each point of the complex.

## Main results

* `FurtherTheory.RTDefect.isModelledAt_starEdge`: the old vertices stay modelled.
* `FurtherTheory.RTDefect.exists_realise_starEdge`: the triangulation of the same surface.
* `FurtherTheory.RTDefect.isModelledAt_dividedTetrahedron_midpoint`: the new vertex on the wall
  of the divided sphere.
-/

open scoped Manifold ContDiff
open Finset
open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect

noncomputable section

universe u

namespace FurtherTheory.RTDefect

variable {D : DefectData.{u} 3} {P : StratifiedComplex D.Label 1} {p q w : ℕ}

/-- An old vertex of a complex with a cut edge is modelled on the data if it was in the complex. -/
theorem isModelledAt_starEdge (hpq : p ≠ q) (hw : w ∉ P.vertices) (hedge : {p, q} ∈ P.faces)
    {v : ℕ} (hv : v ≠ w) (h : IsModelledAt D.adjacency P v) :
    IsModelledAt D.adjacency (P.starEdge p q w) v := by
  have hnot : ¬ ({p, q} : Finset ℕ) ⊆ {v} := fun h' =>
    hpq ((mem_singleton.1 (h' (by simp))).trans (mem_singleton.1 (h' (by simp))).symm)
  have hl : (P.starEdge p q w).label {v} = P.label {v} := by
    rw [label_starEdge, starLabel, if_neg hnot,
      starParent_of_notMem fun h' => hv (mem_singleton.1 h').symm]
  have ho : (P.starEdge p q w).orient {v} = P.orient {v} := by
    by_cases hT : (P.starEdge p q w).IsTop {v}
    · exact orient_starEdge_of_notMem hT fun h' => hv (mem_singleton.1 h').symm
    · rw [(P.starEdge p q w).orient_eq_one _ fun x hx hc => hT ⟨x, hx, hc⟩,
        P.orient_eq_one _ fun x hx hc => hT ⟨x, hl.trans hx, hc⟩]
  obtain ⟨Ψ, -⟩ := exists_linkIso_starEdge hpq hw hedge hv
  obtain ⟨x, o, hx, hc, hm⟩ := h
  refine ⟨x, o, hl.trans hx, hc, ?_⟩
  rw [ho]
  rcases hm with ⟨h1, h2, h3⟩ | ⟨i, y, ε, S, h1, h2, h3, h4, h5, h6⟩
  · exact Or.inl ⟨h1, h2, equivalence_equivalent.trans ⟨Ψ⟩ h3⟩
  · exact Or.inr ⟨i, y, ε, S, h1, h2, h3, h4, h5, equivalence_equivalent.trans ⟨Ψ⟩ h6⟩

/-- The complex of a defect surface with a cut edge triangulates the same oriented surface, each
point of the complex at its old place. -/
theorem exists_realise_starEdge (S : DefectSurface D) (hpq : p ≠ q)
    (hw : w ∉ S.shape.complex.vertices) (hedge : {p, q} ∈ S.shape.complex.faces) :
    ∃ (T : TriangulationB S.surface.carrier) (v : Fin T.numVertices → ℕ)
      (h : IsRealisation (S.shape.complex.starEdge p q w) T v S.surface.orientation 2),
      T.numVertices = S.triangulation.numVertices + 1 ∧
        ∀ z : S.shape.complex.Space,
          FieldTheoryResults.RTDefect.realise h ((isoStarEdge hpq hw hedge).toHomeomorph z) =
            FieldTheoryResults.RTDefect.surfaceSpace S z := by
  classical
  obtain ⟨T, v, h, hn, happly⟩ := exists_isRealisation_starEdge S.isRealisation hpq hw hedge
  refine ⟨T, v, h, hn, fun z => ?_⟩
  rw [FieldTheoryResults.RTDefect.surfaceSpace,
    FieldTheoryResults.RTDefect.realise_eq h _
      ⟨_, FieldTheoryResults.RTDefect.mem_stdRealization_of_realisation h _⟩ fun _ => rfl,
    FieldTheoryResults.RTDefect.realise_eq S.isRealisation z
      ⟨_, FieldTheoryResults.RTDefect.mem_stdRealization_of_realisation S.isRealisation z⟩ fun _ => rfl]
  refine happly _ _ fun k => ?_
  set y := (isoStarEdge hpq hw hedge).toHomeomorph z
  show z.1 (S.vertex k) = ∑ i, y.1 (v i) * starPosition p q w (v i) (S.vertex k)
  have himg : univ.image v = (S.shape.complex.starEdge p q w).vertexFinset := by
    ext u
    rw [mem_vertexFinset]
    constructor
    · intro hu
      obtain ⟨i, -, rfl⟩ := mem_image.1 hu
      have := (h.2.2.1 {i}).1 (T.singleton_mem i)
      rwa [image_singleton] at this
    · intro hu
      obtain ⟨i, rfl⟩ := h.2.2.2.1 _ hu (mem_singleton_self u)
      exact mem_image_of_mem v (mem_univ i)
  conv_lhs => rw [← evalAt_isoStarEdge hpq hw hedge z]
  rw [evalAt, ← himg, sum_image fun _ _ _ _ e => h.2.1 e, Finset.sum_apply]
  rfl

/-- The new vertex on the wall of the divided sphere is modelled on the data: it lies on the wall
between the two regions. -/
theorem isModelledAt_dividedTetrahedron_midpoint {x : D.Label 2} {a b : D.Label 3}
    (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere a b)) :
    IsModelledAt D.adjacency
      ((dividedTetrahedron.mapLabel (shadeMap x a b)).starEdge 0 2 8) 8 := by
  have hstar : (dividedTetrahedron.mapLabel (shadeMap x a b)).starEdge 0 2 8 =
      (dividedTetrahedron.starEdge 0 2 8).mapLabel (shadeMap x a b) := by
    have hl : ∀ s, ((dividedTetrahedron.mapLabel (shadeMap x a b)).starEdge 0 2 8).label s =
        ((dividedTetrahedron.starEdge 0 2 8).mapLabel (shadeMap x a b)).label s := fun s => by
      simp only [label_starEdge, starLabel, StratifiedComplex.mapLabel]
      split_ifs <;> rfl
    refine ext_of_isTop hl fun s hs => ?_
    have hs' : (dividedTetrahedron.starEdge 0 2 8).IsTop s := by
      obtain ⟨y, hy, hc⟩ := hs
      exact (isTop_mapLabel _).1 ⟨y, (hl s).symm.trans hy, hc⟩
    by_cases h8 : 8 ∈ s
    · exact (orient_starEdge_of_mem hs h8).trans (orient_starEdge_of_mem hs' h8).symm
    · exact (orient_starEdge_of_notMem hs h8).trans (orient_starEdge_of_notMem hs' h8).symm
  rw [hstar]
  have hl : (dividedTetrahedron.starEdge 0 2 8).label {8} = some wallShade := by decide +kernel
  have hlink : ∃ o : ℤˣ,
      Equivalent ((dividedTetrahedron.starEdge 0 2 8).link 8) (circleModel o) := by
    refine ⟨1, equivalent_of_table ((hasSigns_dividedTetrahedron.starEdge 0 2 8).link 8)
      (hasSigns_circleModel _) (V := {0, 2, 4, 6}) (fun u hu => ?_) (liesIn_circleModel _)
      (f := fun k => if k = 0 then 0 else if k = 2 then 2 else if k = 4 then 1
        else if k = 6 then 3 else k + 10) ?_ ?_ ?_⟩
    · obtain ⟨h8, -, hins⟩ := mem_faces_link.1 hu
      obtain ⟨-, hpar⟩ := mem_faces_starEdge.1 hins
      intro k hk
      refine liesIn_dividedTetrahedron _ hpar ?_
      unfold starParent
      rw [if_pos (mem_insert_self _ _)]
      exact mem_union_left _ (mem_erase.2 ⟨fun e => h8 (e ▸ hk), mem_insert_of_mem hk⟩)
    all_goals decide +kernel
  obtain ⟨o, h⟩ := hlink
  refine ⟨⟨2, x⟩, o, ?_, by norm_num, Or.inr ⟨2, x, 1, twoPointSphere a b, rfl, hx.symm,
    fun h' => absurd h' (by decide), fun _ => rfl, fun h' => absurd h' (by decide), ?_⟩⟩
  · simp only [StratifiedComplex.mapLabel, hl, Option.map_some]
    rfl
  · have h' := h.mapLabel (shadeMap x a b)
    rw [joinSphere_mapLabel, ← link_mapLabel] at h'
    have e : shadePair.mapLabel (shadeMap x a b) = twoPointSphere a b := by
      simp only [StratifiedComplex.mapLabel, twoPointSphere, StratifiedComplex.mk.injEq, and_true]
      funext s
      split_ifs <;> rfl
    exact (congrArg (fun S : StratifiedComplex D.Label 3 =>
      Equivalent _ (joinSphere 2 (⟨2, x⟩ : Σ i, D.Label i) o S)) e).mp h'

end FurtherTheory.RTDefect

end
