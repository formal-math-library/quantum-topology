/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.LoopsLens
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Kernel

/-!
# Degrees in the collar of the disc of the triangles at a vertex

## Main results

* `FurtherTheorems.GraphHQFT.Region.Star.exists_colourDeg_newEdge`: the edge between the old vertex and
  the new one.
* `FurtherTheorems.GraphHQFT.Region.Star.colourDeg_inner`: the edges on the inner end.
-/

open Function Set DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT FieldTheoryResults.DeltaSurface
  FieldTheoryResults.RimSystem
open FieldTheoryResults.Orbifold (freshPosition oldPosition faceMapping)
open FurtherProofs.HQFTComparison (succAbove_side_lt)

universe w' v'

noncomputable section

namespace FurtherTheorems.GraphHQFT.Region.Star

theorem sideMiddlePoint_eq_edgeMiddle (s : Fin 3) :
    sideMiddlePoint s = edgeMiddle (s.succAbove 0) (s.succAbove 1) := by
  refine (stdSimplex.ext (funext fun r => (edgeMiddle_apply
    ((Fin.succAbove_right_injective (p := s)).ne zero_ne_one) r).trans ?_)).symm
  rw [sideMiddlePoint_apply, one_div, ite_congr (propext ((predAbove_position false s 0).2.2 r).2)
    (fun _ => rfl) fun _ => rfl, ite_not]

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x} {w : P.around.W} {l : Fin 3}
  {ι α β : Type} (K : P.Star w l ι α β) [Fintype ι] {n : ℕ} {e : Fin n ≃ P.Index}
  {positive : Fin n → Bool} {mate : Fin n × Fin 3 → Fin n × Fin 3}
  (h : IsClosedPattern (fun i => P.rimFace (e i)) positive mate)
  {sgn : ι → Bool} (hs : ∀ i j, sgn (K.across h i j) = !sgn i) (after : Bool)
  {G : Type w'} [Group G] (ρ : PathDegree (K.pattern h hs).Space G)

/-- **The edge between the old vertex and the new one** runs over the vertex. -/
theorem exists_colourDeg_newEdge [Nonempty ι] :
    ∃ (i : ι) (a b : (K.pattern h hs).Space) (p : Path a b),
    colourDeg ρ (K.collar h hs after) (K.newEdge h hs after none) = ρ.deg p ∧
      (∀ t, (p t).1.1 = K.discTri i (stdSimplex.vertex l)) ∧ a.1.2 = (bif after then 1 else 0) ∧
        b.1.2 = bif after then 0 else 1 := by
  have hT := (K.pattern h hs).isGlued_collarSystem fun _ => after
  let i := Classical.arbitrary ι
  let p := (K.collar h hs after).edge (K.tet h hs after i)
  have hp : ∀ a b, l.predAbove a = l → l.predAbove b = l → ∀ t,
      (p a b t).1.1 = K.discTri i (stdSimplex.vertex l) := fun a b ha hb t => by
    refine (congrArg Prod.fst (K.cell_tet h hs after i (edgeCurve a b t))).trans
      (congrArg (K.discTri i) ?_)
    rw [map_edgeCurve, ha, hb]
    change stdSimplex.map ![l, l] _ = _
    rw [show (![l, l] : Fin 2 → Fin 3) = (fun _ : Fin 1 => l) ∘ (fun _ => 0) from
      funext fun i => by fin_cases i <;> rfl, ← stdSimplex.map_comp_apply, Subsingleton.elim
        (stdSimplex.map (fun _ : Fin 2 => (0 : Fin 1)) _) (stdSimplex.vertex 0),
      stdSimplex.map_vertex]
  have hv : ∀ a, ((K.collar h hs after).cell (K.tet h hs after i) (stdSimplex.vertex a)).1.2 =
      if freshPosition after l = a then 1 else 0 := fun a => by
    rw [cell_tet]
    dsimp only
    rw [stdSimplex.vertex_coe, Pi.single_apply]
  obtain ⟨hne, ho, hf, -⟩ := FieldTheoryResults.Orbifold.position_spec after l
  cases after
  · refine ⟨i, _, _, p (oldPosition false l) (freshPosition false l), ?_, hp _ _ ho hf, ?_, ?_⟩
    · rw [← K.edgeCentre_old_fresh h hs false i, edgeCentre_comm _ _ hne]
      exact colourDeg_edgeCentre ρ _ hT Fin.castSucc_lt_succ
    · rw [hv, if_neg hne.symm]
      rfl
    · rw [hv, if_pos rfl]
      rfl
  · refine ⟨i, _, _, p (freshPosition true l) (oldPosition true l), ?_, hp _ _ hf ho, ?_, ?_⟩
    · rw [← K.edgeCentre_old_fresh h hs true i]
      exact colourDeg_edgeCentre ρ _ hT Fin.castSucc_lt_succ
    · rw [hv, if_pos rfl]
      rfl
    · rw [hv, if_neg hne.symm]
      rfl

/-- The inner copy of a triangle. -/
theorem cell_map_fresh (i : ι) (q : stdSimplex ℝ (Fin 3)) :
    (K.collar h hs after).cell (K.tet h hs after i)
        (stdSimplex.map (freshPosition after l).succAbove q) =
      (K.pattern h hs).inner (K.discTri i q) := by
  refine Subtype.ext ((K.cell_tet h hs after i _).trans (Prod.ext ?_ ?_))
  · refine congrArg (K.discTri i) ?_
    rw [stdSimplex.map_comp_apply, show l.predAbove ∘ (freshPosition after l).succAbove = id from
      funext (FieldTheoryResults.Orbifold.position_spec after l).2.2.2.1, stdSimplex.map_id_apply]
  · exact stdSimplex.map_succAbove_apply_self _ q

variable {M : Type} [TopologicalSpace M] {B : Set M} {E : TetraSystem M B} (hE : E.IsGlued)
  {σ : PathDegree M G} {f : C(K.disc, M)}
  (hρ : ∀ {a b}, a ∈ range (K.pattern h hs).inner → b ∈ range (K.pattern h hs).inner →
    ∀ p : Path a b, ρ.deg p =
      σ.deg (p.map (f.continuous.comp (continuous_fst.comp continuous_subtype_val))))
  {i : ι} {a : Fin E.card × Fin 4} (ha : ∀ q, faceMapping E a q = f (K.discTri i q)) (s : Fin 3)

include hE hρ ha in
/-- **The edges on the inner end** have the degrees that they have under the disc. -/
theorem colourDeg_inner :
    colourDeg ρ (K.collar h hs after) ((K.pattern h hs).inner (K.discTri i (sideMiddlePoint s))) =
      colourDeg σ E (f (K.discTri i (sideMiddlePoint s))) := by
  have hT := (K.pattern h hs).isGlued_collarSystem fun _ => after
  have h₁ : (K.collar h hs after).edgeCentre (K.tet h hs after i)
      ((freshPosition after l).succAbove (s.succAbove 0))
      ((freshPosition after l).succAbove (s.succAbove 1)) =
        (K.pattern h hs).inner (K.discTri i (sideMiddlePoint s)) := by
    rw [edgeCentre, ← map_edgeMiddle, cell_map_fresh, sideMiddlePoint_eq_edgeMiddle]
  have h₂ : E.edgeCentre a.1 (a.2.succAbove (s.succAbove 0)) (a.2.succAbove (s.succAbove 1)) =
      f (K.discTri i (sideMiddlePoint s)) := by
    rw [edgeCentre, ← map_edgeMiddle, sideMiddlePoint_eq_edgeMiddle]
    exact ha _
  rw [← h₁, ← h₂, colourDeg_edgeCentre _ _ hT (succAbove_side_lt _ s),
    colourDeg_edgeCentre _ _ hE (succAbove_side_lt a.2 s), hρ ?_ ?_]
  · refine PathDegree.deg_eq_of_apply_eq _ _ _ fun u => ?_
    change f ((K.collar h hs after).cell (K.tet h hs after i) (edgeCurve _ _ u)).1.1 =
      E.cell a.1 (edgeCurve _ _ u)
    rw [← map_edgeCurve, cell_map_fresh, ← map_edgeCurve a.2.succAbove]
    exact (ha _).symm
  all_goals rw [← stdSimplex.map_vertex, cell_map_fresh]; exact mem_range_self _

end FurtherTheorems.GraphHQFT.Region.Star

end
