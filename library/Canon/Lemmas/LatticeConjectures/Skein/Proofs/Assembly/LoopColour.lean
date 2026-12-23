/-
Loops of every simple colour and direction beside a state.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Assembly.RingColour
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Assembly.States
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Assembly.UnionIsotopy
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.System
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.Dimension
import Canon.Lemmas.LatticeConjectures.Skein.Transfer.Pairs

/-!
# Loops of every simple colour and direction beside a state

If an invariant sees a loop of the colour of a label, directed as the angle round its slab, as
the loop operator of the label, then it sees every loop of a simple colour so: a simple object
with either sign is isomorphic to the object of a label with the same dimension, and an invariant
sees the colour of a ring only up to isomorphism.

## Main results

* `LatticeConjectures.Skein.exists_signed_iso_label`: the label of a signed simple object.
* `LatticeConjectures.Skein.IsCellSystem.exists_loop_of_labelled`: the loops.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB FusionTheory RibbonGraphB RibbonSkein
  TensorCat Set
open scoped ContDiff Manifold

noncomputable section

namespace LatticeConjectures.Skein

universe u v w

variable {M D : Type u} [Fintype M] [DecidableEq M] [Fintype D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} {T : FusionTheory M} {B : T.Braiding}
  {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {θ : 𝟭 C ≅ 𝟭 C} {S : M → C}

/-- **The label of a signed simple object.** A simple object with either sign is isomorphic to
the object of a label, and the quantum dimension of the label is the dimension of the object. -/
theorem exists_signed_iso_label (hC : IsPremodular ℂ θ) (hS : B.IsCoordinatesOf θ S) (X : C)
    [Simple X] (d : Bool) :
    ∃ s, Nonempty (RibbonDiagramB.signedObj (X, d) ≅ RibbonDiagramB.signedObj (S s, true)) ∧
      ribbonScalarDim ℂ θ X = (T.qdim s : ℂ) := by
  obtain ⟨a, ⟨e⟩, ha⟩ := exists_ribbonScalarDim_eq_qdim hC hS X
  cases d
  · obtain ⟨σ⟩ := exists_splittings hC hS
    obtain ⟨ν⟩ := σ.exists_vacuum (Coordinates.nonempty_vacuum_iso hS)
    obtain ⟨j, -⟩ := ν.exists_pointDual a
    let ed : (Xᘁ : C) ≅ ((S a)ᘁ : C) :=
      { hom := e.invᘁ
        inv := e.homᘁ
        hom_inv_id := by rw [← comp_rightAdjointMate, e.hom_inv_id, rightAdjointMate_id]
        inv_hom_id := by rw [← comp_rightAdjointMate, e.inv_hom_id, rightAdjointMate_id] }
    exact ⟨T.dual a, ⟨ed ≪≫ j.symm⟩, by rw [ha, T.qdim_dual]⟩
  · exact ⟨a, ⟨e⟩, ha⟩

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : ThickGraph Γ} {P : Type*} {L : PlaquetteCurves Γ P}
  {b : {dir : E → D // Γ.IsBranching dir}}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E' H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  [IsManifold I ∞ Y] {o : Manifold.Orientation I Y} {ι : Type*}
  {tube : P → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {Ω : Set (ℝ × ℝ × ℝ)} {chart : ℝ × ℝ × ℝ → Y}
  {slab : P → ℝ × ℝ × ℝ → Y} {ball : ι → ℝ × ℝ × ℝ → Y}
  {st : ((x : E ⊕ V) → T.SiteBasis Γ x) → InManifold C spaceManifoldOrientation}

/-- **Loops of every simple colour and direction.** If every invariant of the region sees the
loops of the colours of labels, directed as the angle, beside the states as the loop operators,
then it sees the loops of all simple colours and both directions so, by a label of the same
dimension. -/
theorem IsCellSystem.exists_loop_of_labelled (hs : IsCellSystem o G tube Ω chart slab ball)
    (htube : ∀ p, IsSpaceChart spaceManifoldOrientation (tube p)
      {q ∈ slabDom | 1 < planarNorm q})
    (hC : IsPremodular ℂ θ) (hS : B.IsCoordinatesOf θ S)
    (hst : ∀ c, (∀ v, T.IsAdmissibleAt Γ b.1 c v) → (st c).support ⊆ G.core)
    (hlabel : ∀ f : InManifold C spaceManifoldOrientation → ℂ, IsRegionInvariant ℂ θ Ω f →
      ∀ c, (∀ v, T.IsAdmissibleAt Γ b.1 c v) → ∀ p s (R : InManifold C spaceManifoldOrientation),
        R.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) (tube p) (shapeFigure (slabRing (S s) true 2 0)) →
        f (unionGraph (st c) R) =
          ∑ c', L.loopOp T B b p s (EuclideanSpace.single c 1) c' • stateValue T b st f c')
    (f : InManifold C spaceManifoldOrientation → ℂ) (hf : IsRegionInvariant ℂ θ Ω f)
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) (hc : ∀ v, T.IsAdmissibleAt Γ b.1 c v) (p : P)
    (i : SimpleClass C) (d : Bool) (K : InManifold C spaceManifoldOrientation)
    (hK : K.figure =
      Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) (tube p) (shapeFigure (slabRing i.out d 2 0))) :
    ∃ s, ribbonScalarDim ℂ θ i.out = (T.qdim s : ℂ) ∧ f (unionGraph (st c) K) =
      ∑ c', L.loopOp T B b p s (EuclideanSpace.single c 1) c' • stateValue T b st f c' := by
  have := SimpleClass.simple_out i
  obtain ⟨s, ⟨e⟩, hdim⟩ := exists_signed_iso_label hC hS i.out d
  refine ⟨s, hdim, ?_⟩
  set N : Set (ℝ × ℝ × ℝ) := {q ∈ slabDom | 1 < planarNorm q}
  have hcirc : ∀ (X : C) (d : Bool), shapePoints (slabRing X d 2 0) ⊆ N := fun X d q hq => by
    rw [shapePoints_framedRing _ _ two_pos] at hq
    obtain ⟨h2, h0⟩ : planarNorm q = 2 ∧ q.2.2 = 0 := hq
    exact ⟨⟨by rw [h2]; norm_num, by rw [h0]; norm_num⟩, by rw [h2]; norm_num⟩
  have hout : ∀ q ∈ N, tube p q ∈ Ω ∧ tube p q ∉ G.core := fun q hq =>
    ⟨(hs.slab_annulus p q hq.1 hq.2).1, hs.tube_core p q hq.1 hq.2⟩
  let R : InManifold C spaceManifoldOrientation :=
    looseGraph (htube p) (isLoose_framedRing (S s) true two_pos 0 0) (hcirc _ _)
  have hR : R.figure =
      Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) (tube p) (shapeFigure (slabRing (S s) true 2 0)) :=
    figure_looseGraph _ _ _
  refine Eq.trans ?_ (hlabel f hf c hc p s R hR)
  have hsub : ∀ (K : InManifold C spaceManifoldOrientation) (X : C) (d : Bool),
      K.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) (tube p) (shapeFigure (slabRing X d 2 0)) →
      Disjoint K.support (st c).support := fun K X d hK => by
    rw [support_of_figure_eq hK, disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ h
    exact (hout q (hcirc X d hq)).2 (hst c hc h)
  have hcongr := (hf.comp_unionGraph (K := st c) (U := Ω \ (st c).support)
    ((hst c hc).trans hs.core_subset) sdiff_subset disjoint_sdiff_left).map_ring_congr hC.2
      (htube p) (fun q hq hw => ?_) e hK hR
  · simpa only [unionGraph_comm (hsub K _ _ hK), unionGraph_comm (hsub R _ _ hR)] using hcongr
  · have hqN : q ∈ N :=
      ⟨⟨by linarith [hq.2], by linarith [hw.1], by linarith [hw.2]⟩, by linarith [hq.1]⟩
    exact ⟨hqN, (hout q hqN).1, fun h => (hout q hqN).2 (hst c hc h)⟩

end LatticeConjectures.Skein
