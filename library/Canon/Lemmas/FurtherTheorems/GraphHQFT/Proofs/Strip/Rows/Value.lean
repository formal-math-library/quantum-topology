/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Sides
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.Colours
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.PlexusWeight
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Rows.States
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.StandardStates
import Canon.Lemmas.StateSum.AssignFinsum

/-!
# The state sum of a plexus as the state sum of a region

The triangulation of a plexus, cut open along the strips, is a system in the exterior of the graph.
Its state sum with the weight of the graph is the state sum of the plexus.

## Main results

* `FurtherTheory.GraphHQFT.PlexusPresentation.CutSystem.value_eq`
-/

open Set Function CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT.StateSum
open DefectTQFT.SurgeryHQFT
open FieldTheoryResults.DeltaSurface (sideMiddlePoint)

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.PlexusPresentation

open RibbonGraph

variable {X : Type v'} [TopologicalSpace X] {x₀ : X} {P : GGraph X x₀} {Q : PlexusPresentation P}
  {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x₀ ≃* G} {x : ∀ l, Row (Q.mark l)}
  {A : P.graph.StripMap} {η : ∀ q, Path (Q.map.1.1 q) x₀}
  {S : (P.graph.region Q.map.1.1 η (A.rowTri x)).System φ}
  {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}

/-- **The state sum of the tetrahedra of a plexus**, cut open along the strips. -/
theorem CutSystem.value_eq (h : Q.CutSystem S)
    (hreg : (P.graph.region Q.map.1.1 η (A.rowTri x)).IsRegular)
    (hη : ∀ v, (η ⟨Q.T.vertex v, Q.vertex_mem v⟩).Homotopic
      ((Path.refl x₀).cast (Q.map_vertex v) rfl))
    (hγ : γ.IsGFusion k) {n : G → ℕ} {I : ∀ a, Fin (n a) → C}
    (hI : ∀ a, γ.IsRepresentativeSimples k a (I a)) [Nonempty (Reps.ofFamily hγ n I hI).Label]
    [RightRigidCategory γ.GCentre] [PivotalCategoryB γ.GCentre] {B : BraidedGCrossed k G γ.GCentre}
    (hB : IsGCentreConstruction γ B) {U : P.graph.Leg → γ.GCentre}
    {V : Fin P.graph.arcs → γ.GCentre}
    (g : P.graph.Leg → G) (ψ : ∀ l, signed (l.tip.2 != false) (V l.tip.1) ⟶
      (B.action.F (g l)⁻¹).obj (signed (l.tip.2 != false) (U l)))
    (f : ∀ d : Fin P.graph.coupons,
      tensorObj (fun i => signed (((P.graph.legs d false).get i).2 != false) (U ⟨d, false, i⟩)) ⟶
        tensorObj fun i => signed (((P.graph.legs d true).get i).2 != true) (U ⟨d, true, i⟩)) :
    S.value (Reps.ofFamily hγ n I hI) (fun χ s => rowWeight (Grading.GCentre.forget γ) U V
        (crossing hB g ψ) f (P.graph.steps (Reps.ofFamily hγ n I hI) Q.mark (A.rowTri x) χ s)) =
      (PivotalCategoryB.categoryDim k (I 1))⁻¹ ^ Q.T.numVertices *
        ∑ᶠ c : Q.FaceColouring φ I, (∏ᶠ r, StateSum.sphericalTrace k (c.1 r) (𝟙 _)) *
          scalar hB g ψ f c := by
  let R := Reps.ofFamily hγ n I hI
  obtain ⟨E, hE, hE', hlab⟩ := h.exists_edgeCentre hη
  let χ (z : Q.FaceColouring φ I) : S.Space → R.Label :=
    extend E z.labels fun _ => Classical.arbitrary R.Label
  have hχ : ∀ z r, χ z (E r) = z.labels r := fun z r =>
    (injOn_univ.1 hE.injOn).extend_apply _ _ r
  have hcol : BijOn χ univ {c | (∀ p ∈ S.system.edgeCentres,
      c p ∈ R.labelsOfDegree (colourDeg S.degree S.system p)) ∧
        ∀ p ∉ S.system.edgeCentres, c p = Classical.arbitrary R.Label} := by
    simp only [R.mem_labelsOfDegree]
    exact bijOn_colour hE hlab (fun a => (hI a).injective) _
  unfold FurtherTheorems.GraphHQFT.Region.System.value FieldTheoryResults.RimSystem.systemSumWith
  rw [h.card_vertexPoints]
  refine congrArg _ (_root_.StateSum.assignSum_eq_finsum hcol (fun z _ => ?_)
    fun z hz => (hz (mem_univ z)).elim)
  rw [scalar_eq_rowWeight]
  have hz : ∀ t i j, χ z (S.system.edgeCentre t (i.succAbove (j.succAbove 0))
      (i.succAbove (j.succAbove 1))) = z.labels (Quot.mk _ (Q.side (h.tet t) i, j)) :=
    fun t i j => (congrArg (χ z) (hE' t i j)).symm.trans (hχ z _)
  have hob : ∀ t i j, R.obj (χ z (S.system.edgeCentre t (i.succAbove (j.succAbove 0))
      (i.succAbove (j.succAbove 1)))) = z.1 (Quot.mk _ (Q.side (h.tet t) i, j)) := fun t i j =>
    (congrArg R.obj (hz t i j)).trans (z.labels_spec _)
  have hcell : ∀ s t, cellWeight S.system R.gp R.gn t (χ z) (h.state s) =
      sixJ k (Q.sign (h.tet t) = -1) (z.1 (Quot.mk _ (Q.side (h.tet t) 3, 2)))
        (z.1 (Quot.mk _ (Q.side (h.tet t) 3, 1))) (z.1 (Quot.mk _ (Q.side (h.tet t) 3, 0)))
        (z.1 (Quot.mk _ (Q.side (h.tet t) 0, 0))) (z.1 (Quot.mk _ (Q.side (h.tet t) 0, 1)))
        (z.1 (Quot.mk _ (Q.side (h.tet t) 1, 1))) fun i => s.1 (Q.side (h.tet t) i) := by
    intro s t
    refine (cellWeight_ofFamily hγ hI S.system (h.positive_iff t) (hz t 3 2) (hz t 3 1)
      (hz t 3 0) (hz t 0 0) (hz t 0 1) (hz t 1 1) fun i => h.state_faceCentre s (t, i)).trans ?_
    congr 1 <;> exact z.labels_spec _
  refine congrArg₂ _ ?_ ?_
  · refine (finprod_mem_coe_finset _ _).symm.trans ((finprod_mem_eq_of_bijOn E hE
      fun r _ => ?_).symm.trans (finprod_mem_univ _))
    rw [← z.labels_spec]
    exact congrArg R.weight (hχ z r).symm
  refine _root_.StateSum.assignSum_eq_finsum (h.bijOn_state _) (fun s _ => ?_) fun s hs => ?_
  · refine (mul_comm _ _).trans (congrArg₂ _ (Fintype.prod_equiv h.tet _ _ (hcell s)) ?_)
    refine congrArg (rowWeight _ U V _ f) (funext fun l => congrArg List.ofFn (funext fun j => ?_))
    have key : ∀ o, ∃ a, h.sideEquiv a = ((Q.strip l j).1, o) ∧ ∀ q, A.rowTri x (⟨l, j⟩, o) q =
        S.place (FieldTheoryResults.Orbifold.faceMapping S.system a q) := fun o => by
      obtain ⟨a, ha⟩ := h.sideEquiv.surjective ((Q.strip l j).1, o)
      refine ⟨a, ha, fun q => ?_⟩
      rw [h.place_face hreg (congrArg Prod.fst ha),
        show (Q.side (h.tet a.1) a.2).2 = o from congrArg Prod.snd ha]
    refine congrArg₂ (Step.mk _) (funext fun o => funext fun i => ?_) (funext fun o => ?_)
    · obtain ⟨a, ha, hq⟩ := key o
      refine (congrArg R.obj ((congrArg _ (hq _)).trans
        (S.isEmbedding.injective.extend_apply _ _ _))).trans ?_
      refine (congrArg (fun p => R.obj (χ z p))
        (FurtherTheorems.GraphHQFT.edgeCentre_succAbove S.system a i).symm).trans
          ((hob a.1 a.2 i).trans ?_)
      exact congrArg (fun c => z.1 (Quot.mk _ (c, i))) ha
    · obtain ⟨a, ha, hq⟩ := key o
      exact (congrArg _ (hq _)).trans ((S.isEmbedding.injective.extend_apply _ _ _).trans
        ((h.state_faceCentre s a).trans (congrArg s.1 ha)))
  · obtain ⟨a, ha⟩ := not_forall.1 hs
    rw [← h.state_faceCentre] at ha
    refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ (h.tet a.1)) ?_) _
    exact (hcell s a.1).symm.trans (cellWeight_eq_zero S.system R ha)

end FurtherTheory.GraphHQFT.PlexusPresentation

end
