/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.ClosedValue
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Values.ClosedSystem

/-!
# The state sum of a filling without surface

## Main results

* `FurtherTheorems.GraphHQFT.ColouredCutGraph.value_eq_vector`: the state sum of a filling without
  surface is its vector.
* `FurtherTheorems.GraphHQFT.ColouredCutGraph.value_ofFilling`: it is the surgery formula.
-/

open Set Function CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CouponRows FieldTheoryResults.CutExterior FurtherProofs.HQFTComparison
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre HQFTExterior
open CenterInduction CategoryTheory.Semisimple CategoryTheory.PivotalCategoryB
open FieldTheoryResults.RimSystem (pathsDegree systemSumWith)
open DefectTQFT.SurgeryHQFT (PathDegree)
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.ColouredCutGraph

attribute [local instance] leftDualPairing summandPairing

section Corner

variable {X : Type v'} [TopologicalSpace X] [PathConnectedSpace X] {x : X} {k : Type w} [Field k]
  {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {P : Filling S φ}
  {η : ∀ q, Path ((ofFilling P).map q) x}
  (hη : ∀ v, (η ⟨(ofFilling P).graph.corner v, (ofFilling P).graph.corner_mem v⟩).Homotopic
    ((ofFilling P).colouring.cornerPath v))

include hη in
/-- The paths at the corners are the same. -/
theorem homotopic_rimPath (v : RimVertex P.graph) {q : P.bare.W} (hq : q = rimVertex P.graph v)
    (h : q ∈ P.graph.supportᶜ) (h' : q ∈ (ofFilling P).graph.supportᶜ) :
    (η ⟨q, h'⟩).Homotopic (rimPath P ⟨q, h⟩) := by
  subst hq
  rw [rimPath_vertex]
  have key : ∀ (q : ↥(ofFilling P).graph.supportᶜ) (v' : (ofFilling P).graph.Corner)
      (_ : q = ⟨(ofFilling P).graph.corner v', (ofFilling P).graph.corner_mem v'⟩)
      (p : Path ((ofFilling P).map q) x), (∀ t, p t = (ofFilling P).colouring.cornerPath v' t) →
      (η q).Homotopic p := by
    rintro _ v' rfl p hp
    rw [Path.ext (funext hp)]
    exact hη v'
  have trans : ∀ {a b c a' b' c' : X} {p : Path a b} {q : Path b c} {p' : Path a' b'}
      {q' : Path b' c'}, (∀ t, p t = p' t) → (∀ t, q t = q' t) → ∀ t,
        (p.trans q) t = (p'.trans q') t := fun h h' t => by
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    exacts [h _, h' _]
  refine key _ (CutGraph.uncutCorner P.graph v) (Subtype.ext (CutGraph.corner_uncut _ v).symm) _
    (trans (fun t => ?_) fun t => ?_)
  · exact congrArg P.map (Subtype.ext (CutGraph.isCarried_uncut P.graph v t).symm)
  · rcases v with ⟨c, b⟩ | ⟨a, b⟩
    exacts [rfl, rfl]

end Corner

section Vector

variable {X : Type v'} [TopologicalSpace X] [PathConnectedSpace X] {x : X} {k : Type w} [Field k]
  {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C} {hγ : γ.IsGFusion k}
  {R : Reps k γ} [IsIdempotentComplete C]
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  {dec : ∀ (a : G) (A : γ.GCentre),
    (Crossing.structure' hγ.anchor cr).grading.component a A → ColourSplit R a A}
  {P : Filling (Crossing.structure' hγ.anchor cr) φ} (hM : IsEmpty P.surface.M)
  {T : Type} [IsEmpty T] (f : T → C(stdSimplex ℝ (Fin 3), P.bare.W))
  (η : ∀ q, Path ((ofFilling P).map q) x)
  (hη : ∀ v, (η ⟨(ofFilling P).graph.corner v, (ofFilling P).graph.corner_mem v⟩).Homotopic
    ((ofFilling P).colouring.cornerPath v))
  (E : ExteriorSystem (graphRim hγ R dec P))

include hη in
/-- At the vertices of the triangles the gauge is one. -/
theorem closedGauge_vertex (z : ((ofFilling P).region f η).free E.exterior.place)
    {i : ((ofFilling P).region f η).Index} {l : Fin 3}
    (h : E.exterior.place z.1 = ((ofFilling P).region f η).face i (stdSimplex.vertex l)) :
    closedGauge f η E z = 1 := by
  obtain i | t := i
  · have h₀ : E.exterior.place z.1 = rimFace P.graph i (stdSimplex.vertex l) :=
      h.trans (cellFace_ofFilling P i _)
    obtain ⟨i', hi'⟩ := exists_graphRim_face_eq hγ R dec P i
    have h₁ := E.path_rim i' l (offPoint f η E z) (h₀.trans (DFunLike.congr_fun hi' _).symm)
    have h₂ := homotopic_rimPath hη _ (h₀.trans (rimFace_vertex P.graph i l)) (offPoint f η E z).2
      z.2
    exact (holonomy_congr φ _ ((Path.Homotopic.hcomp (.refl _) h₂).trans h₁.symm) (.refl _)
      (.refl _)).trans (holonomy_refl φ _ _)
  · exact isEmptyElim t

include hM hη in
/-- An exterior system is a system in the region of the filling. -/
theorem exists_value_eq [Nonempty R.Label] : ∃ S : ((ofFilling P).region f η).System φ, ∀ Ψ,
    S.value R Ψ = systemSumWith (holonomyDegree φ E.exterior.cob.charMap E.path) E.system R.gp R.gn
      R.labelsOfDegree (fun a b e => Finset.range (R.rank a b e)) R.weight
      (categoryDim k (R.S 1)) fun χ s =>
        Ψ (extend E.exterior.place χ fun _ => Classical.arbitrary R.Label)
          (extend E.exterior.place s fun _ => 0) := by
  classical
  obtain ⟨U, hU, hc, hf, hs⟩ :=
    exists_system hM f η E (holonomyDegree φ E.exterior.cob.charMap E.path)
  refine ⟨{
    Space := E.exterior.cob.W
    place := E.exterior.place
    isEmbedding := E.exterior.isClosedEmbedding.isEmbedding
    range_place := E.exterior.range_eq.trans (CutGraph.exterior_ofUncut P.graph).symm
    system := U
    isGlued := hU
    isLocalCycleAt := hc
    mem_freeFaces := hf
    degree := holonomyDegree φ E.exterior.cob.charMap E.path
    gauge := fun z => if h : z ∈ ((ofFilling P).region f η).free E.exterior.place then
      closedGauge f η E ⟨z, h⟩ else 1
    gauge_vertex := fun z i l h => by
      split_ifs with hz
      · exact closedGauge_vertex f η hη E ⟨z, hz⟩ h
      · rfl
    degree_free := fun {a b} p => by
      rw [dif_pos a.2, dif_pos b.2]
      exact degree_closed f η E p }, fun Ψ => hs _⟩

include hM hη in
/-- **The state sum of a filling without surface** is the vector of every exterior system. -/
theorem value_eq_vector [Nonempty R.Label] (hc : categoryDim k (R.S 1) ≠ 0)
    (m : (ofFilling P).CutSlits R) (c : E.mark.Col φ R) :
    (ofFilling P).value (fillingSplits dec P) m f η (fun _ _ => 1) = E.vector c := by
  classical
  obtain ⟨S, hS⟩ := exists_value_eq hM f η hη E
  have hw : ((ofFilling P).region f η).IsWeight R fun χ s =>
      1 * (ofFilling P).weight (fillingSplits dec P) m χ s := fun _ _ _ _ h h' =>
    congrArg (1 * ·) ((ofFilling P).isWeight_weight m f η h h')
  refine (Region.sum_eq_value (isRegular_ofFilling P hM f η) hγ hc S hw).trans ((hS _).trans ?_)
  refine congrArg (systemSumWith _ _ _ _ _ _ _ _) (funext₂ fun χ s => ?_)
  have : IsEmpty E.exterior.cob.base₁.M :=
    ⟨fun m => hM.false (E.exterior.toSurface.toDiffeomorph m)⟩
  refine (one_mul _).trans ((weight_ofFilling dec P m _ _).trans ((mul_one _).symm.trans
    (congrArg (_ * ·) (if_pos ⟨fun e => ?_, fun t => ?_⟩).symm)))
  · exact (this.false (E.mark.T.vertex e.1.1)).elim
  · exact (this.false (E.mark.T.vertex t.1.1)).elim

end Vector

variable {X : Type v'} [TopologicalSpace X] [PathConnectedSpace X] {x : X} {k : Type w} [Field k]
  {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] [IsIdempotentComplete C]
  [HasFiniteBiproducts C] [IsAlgClosed k]
  {γ : Grading G C} {hγ : γ.IsGFusion k} {R : Reps k γ} [Nonempty R.Label]
  {φ : FundamentalGroup.Concat X x ≃* G}
  (dec : ∀ (a : G) (A : γ.GCentre),
    (Crossing.structure' hγ.anchor fun g A =>
      Crossing.ofAnchor (hγ.anchor g) A).grading.component a A → ColourSplit R a A)
  {P : Filling (Crossing.structure' hγ.anchor fun g A => Crossing.ofAnchor (hγ.anchor g) A) φ}

/-- **The state sum of a filling without surface is the surgery formula.** -/
theorem value_ofFilling (hc : categoryDim k (R.S 1) ≠ 0) (hM : IsEmpty P.surface.M)
    {T : Type} [IsEmpty T] (f : T → C(stdSimplex ℝ (Fin 3), P.bare.W))
    {η : ∀ q, Path ((ofFilling P).map q) x}
    (hη : ∀ v, (η ⟨(ofFilling P).graph.corner v, (ofFilling P).graph.corner_mem v⟩).Homotopic
      ((ofFilling P).colouring.cornerPath v)) (m : (ofFilling P).CutSlits R)
    (Q : SurgeryPresentation P) (N : G → ℕ) (J : ∀ a, Fin (N a) → γ.GCentre)
    (hJ : ∀ a, (Crossing.structure' hγ.anchor fun g A =>
      Crossing.ofAnchor (hγ.anchor g) A).grading.IsRepresentativeSimples k a (J a)) :
    letI := Grading.GCentre.rightRigid γ
    letI := Grading.GCentre.pivotal γ
    (ofFilling P).value (fillingSplits dec P) m f η (fun _ _ => 1) =
      Q.value (categoryDim k (R.S 1)) N J fun a => (hJ a).mem := by
  classical
  obtain ⟨E⟩ := nonempty_exteriorSystem_graphRim hγ R dec P
  have : IsEmpty E.exterior.cob.base₁.M :=
    ⟨fun m => hM.false (E.exterior.toSurface.toDiffeomorph m)⟩
  let c : E.mark.Col φ R := ⟨fun e => (this.false (E.mark.T.vertex e.1.1)).elim,
    fun t => (this.false (E.mark.T.vertex t.1.1)).elim⟩
  exact (value_eq_vector hM f η hη E hc m c).trans (vector_eq_value hc E hM c Q N J hJ)

end FurtherTheorems.GraphHQFT.ColouredCutGraph

end
