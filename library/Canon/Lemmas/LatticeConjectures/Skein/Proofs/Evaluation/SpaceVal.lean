/-
The value of a ribbon graph of space.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.Straightened
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Moves
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedVal

/-!
# The value of a ribbon graph of space

In a ribbon category a ribbon graph of space has a value, that of any diagram that straightens
its figure. The value is unchanged by loose moves and by isotopy.

## Main definitions

* `LatticeConjectures.Skein.spaceVal`: the value of a ribbon graph of space.

## Main results

* `LatticeConjectures.Skein.spaceVal_eq`: every straightening diagram gives the value.
* `LatticeConjectures.Skein.spaceVal_eq_of_isLooseMove`: loose moves preserve the value.
-/

open CategoryTheory MonoidalCategory Set Function RibbonGraphB RibbonGraphB.Exists
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The data of a family carried along a map of space. -/
theorem exists_moveFamily (F : LooseFamily C) {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hG : ContDiff ℝ ∞ G)
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn G (shapePoints (F.shapeAt t)))
    (hdet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ shapePoints (F.shapeAt t),
      0 < det3 (fderiv ℝ G x (1, 0, 0)) (fderiv ℝ G x (0, 1, 0)) (fderiv ℝ G x (0, 0, 1))) :
    ∃ F' : LooseFamily C, ∀ t, F'.shapeAt t = (F.shapeAt t).move G :=
  ⟨{ graph := F.graph
     colouring := F.colouring
     strand := fun r p => G (F.strand r p)
     framing := fun r p => fderiv ℝ G (F.strand r p) (F.framing r p)
     plaque := fun c p => G (F.plaque c p)
     strand_contDiff := fun r => hG.comp (F.strand_contDiff r)
     framing_contDiff := fun r => ((hG.fderiv_right (m := ∞) (by simp)).comp
       (F.strand_contDiff r)).clm_apply (F.framing_contDiff r)
     plaque_contDiff := fun c => hG.comp (F.plaque_contDiff c)
     isLoose := fun t ht => isLoose_moveOn (F.isLoose t ht) hG (hinj t ht) (hdet t ht) },
    fun _ => rfl⟩

/-- A ribbon graph of space is the image of loose data. -/
theorem exists_shape_space (T : InManifold C spaceManifoldOrientation) :
    ∃ S : Shape C, S.IsLoose ∧
      T.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (shapeFigure S) := by
  obtain ⟨S, hS, -, hT⟩ := exists_shape_of_support_subset isSpaceChart_id (T := T)
    (by simp)
  exact ⟨S, hS, hT⟩

/-- The figures of the ends of a loose move of space are straightened by diagrams deformable
into each other. -/
theorem exists_isStraightened_of_isLooseMove {T T' : InManifold C spaceManifoldOrientation}
    {U : Set (ℝ × ℝ × ℝ)} (h : IsLooseMove U T T') :
    ∃ D D' : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      IsStraightened D T.figure ∧ IsStraightened D' T'.figure ∧ D.IsDeformableTo D' := by
  obtain ⟨ψ, N, F, hψ, hF, h0, h1⟩ := h
  obtain ⟨G, hG, hGψ⟩ := exists_contDiff_eventuallyEq hψ.isOpen (isCompact_stages F)
    (iUnion₂_subset fun t ht => (hF t ht).1) hψ.contMDiffOn.contDiffOn
  have hev : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ shapePoints (F.shapeAt t), G =ᶠ[𝓝 p] ψ := fun t ht p hp =>
    hGψ.filter_mono (nhds_le_nhdsSet (mem_biUnion ht hp))
  obtain ⟨F', hF'⟩ := exists_moveFamily F hG
    (fun t ht a ha b hb e => hψ.injOn ((hF t ht).1 ha) ((hF t ht).1 hb)
      ((hev t ht a ha).self_of_nhds.symm.trans (e.trans (hev t ht b hb).self_of_nhds)))
    fun t ht p hp => det3_fderiv_pos_of_preservesAt_space
      ((hψ.preservesAt p ((hF t ht).1 hp)).congr_of_eventuallyEq (hev t ht p hp).symm)
  have hfig : ∀ t ∈ Icc (0 : ℝ) 1,
      Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (shapeFigure (F'.shapeAt t)) =
        Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) ψ (shapeFigure (F.shapeAt t)) := fun t ht => by
    rw [hF' t]
    exact image_shapeFigure_move_eq (F.isLoose t ht) (fun p _ => mdifferentiableAt_id)
      (fun p _ => hG.differentiable (by simp) p) fun p hp => hev t ht p hp
  obtain ⟨D, D', hD, hD', hDD'⟩ := exists_isStraightened_family F'
  rw [hfig 0 (left_mem_Icc.2 zero_le_one), ← h0] at hD
  rw [hfig 1 (right_mem_Icc.2 zero_le_one), ← h1] at hD'
  exact ⟨D, D', hD, hD', hDD'⟩

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

open scoped Classical in
/-- **The value of a ribbon graph of space**: the value of a diagram that straightens its
figure, and zero if there is none. -/
def spaceVal (hθ : TensorCat.IsRibbon θ) (T : InManifold C spaceManifoldOrientation) :
    (Boundary.empty : Boundary C).evalObj ⟶ (Boundary.empty : Boundary C).evalObj :=
  if h : ∃ D, IsStraightened D T.figure then
    h.choose.presentedVal hθ Boundary.isCentred_empty Boundary.isCentred_empty
  else 0

/-- **Every diagram that straightens the figure gives the value.** -/
theorem spaceVal_eq (hθ : TensorCat.IsRibbon θ) {T : InManifold C spaceManifoldOrientation}
    {D : Diagram (Boundary.empty : Boundary C) Boundary.empty} (hD : IsStraightened D T.figure) :
    spaceVal hθ T = D.presentedVal hθ Boundary.isCentred_empty Boundary.isCentred_empty := by
  have h : ∃ D, IsStraightened D T.figure := ⟨D, hD⟩
  rw [spaceVal, dif_pos h]
  exact (h.choose_spec.isDeformableTo hD).presentedVal_eq hθ _ _

/-- The value of the image of loose data, by a straightening motion. -/
theorem spaceVal_eq_of_motion (hθ : TensorCat.IsRibbon θ)
    {T : InManifold C spaceManifoldOrientation} {S : Shape C} (hS : S.IsLoose)
    (hT : T.figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (shapeFigure S))
    {Θ : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΘ : IsSpaceMotion Θ)
    {D : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    (hD : D.shape = S.move (endMap Θ)) :
    spaceVal hθ T = D.presentedVal hθ Boundary.isCentred_empty Boundary.isCentred_empty :=
  spaceVal_eq hθ (hT ▸ hΘ.isStraightened hS hD)

/-- **Loose moves preserve the value.** -/
theorem spaceVal_eq_of_isLooseMove (hθ : TensorCat.IsRibbon θ)
    {T T' : InManifold C spaceManifoldOrientation} {U : Set (ℝ × ℝ × ℝ)}
    (h : IsLooseMove U T T') : spaceVal hθ T = spaceVal hθ T' := by
  obtain ⟨D, D', hD, hD', hDD'⟩ := exists_isStraightened_of_isLooseMove h
  rw [spaceVal_eq hθ hD, spaceVal_eq hθ hD']
  exact hDD'.presentedVal_eq hθ _ _

end LatticeConjectures.Skein
