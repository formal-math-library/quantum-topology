import Canon.Lemmas.LanglandsTheory.Hecke.OutputPart
import Canon.Lemmas.LanglandsTheory.LoopFamilies.ChainDimension

/-!
# Positions of steps along morphisms of chains

Along a morphism of chains over an isomorphism of algebras that takes two cuts to two cuts the
position of the step between them is kept, and a rational point of the Grassmannian of position `l`
has that position as the step from its start to its end.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `LanglandsTheory.LoopFamilies.hasStepPosition_of_image`,
  `LanglandsTheory.LoopFamilies.hasStepPosition_image`: positions along morphisms.
* `LanglandsTheory.LoopFamilies.hasStepPosition_of_hasPosition`: points of the Grassmannian.
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsStatement.FactorisationOperation
open LanglandsTheory.ChainMoves
open LanglandsTheory.Hecke (topNode le_topNode)
open SatakeTheory.PointFibre
open scoped MonObj PowerSeries LaurentSeries

namespace LanglandsTheory.LoopFamilies

section Points

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {A B : ChainPoint.{u, u + 1} X G}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}

/-- Constant points go to constant points. -/
theorem points_image (f : ChainPoint.Hom A B)
    (hA : ∀ i, A.points i = constantPoint x (A.algebra : Type u)) (i : Label B.operation) :
    B.points i = constantPoint x (B.algebra : Type u) := by
  rw [f.points_eq, hA, testHom_constantPoint]

/-- And come from constant points along an isomorphism of algebras onto all labels. -/
theorem points_of_image (f : ChainPoint.Hom A B) [IsIso f.map]
    (hl : Function.Surjective (labelMap f.operation))
    (hB : ∀ i, B.points i = constantPoint x (B.algebra : Type u)) (j : Label A.operation) :
    A.points j = constantPoint x (A.algebra : Type u) := by
  obtain ⟨i, rfl⟩ := hl j
  have h : A.points (labelMap f.operation i) = testHom (inv f.map) ≫ B.points i := by
    rw [f.points_eq, ← Category.assoc, ← PuncturedDiscData.testHom_comp, IsIso.hom_inv_id,
      PuncturedDiscData.testHom_id, Category.id_comp]
  rw [h, hB, testHom_constantPoint]

end Points

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ)
  {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)}
  {hA : ∀ i, A.points i = constantPoint x (A.algebra : Type u)}
  {hB : ∀ i, B.points i = constantPoint x (B.algebra : Type u)}
  {eA : A.algebra ≅ CommAlgCat.of k k} {eB : B.algebra ≅ CommAlgCat.of k k}
  {c c' : ChainNode A.operation} {d d' : ChainNode B.operation} {l : Λ →+ ℤ}
  (f : ChainPoint.Hom A B) {h : (colour A.operation).isHecke = true}
  {h' : (colour B.operation).isHecke = true}

/-- In the coordinates over the field an image move is the move. -/
theorem pointMap_image_ground {b : Disc A (topNode h) ⟶ hopfGroup k H}
    (e₀ : aroundAll c ∅ ≤ (aroundAll d ∅).lift f.operation)
    (hT : topNode h ≤ (topNode h').lift f.operation) :
    pointMap ((groundLaurentSeries eB).toAlgHom.comp (topCoordinates hB ht h').toAlgHom)
        (imageMap f hT ≫ b) =
      pointMap ((groundLaurentSeries eA).toAlgHom.comp (topCoordinates hA ht h).toAlgHom) b := by
  refine (pointMap_imageMap ht hA hB f hT e₀ eB.hom b).trans ?_
  rw [show f.map ≫ eB.hom = eA.hom from
    (cancel_epi eA.inv).1 (CommAlgCat.hom_ext (Subsingleton.elim _ _))]
  exact (pointMap_comp _ _ _).symm

variable {ht P}

/-- **A step has the position of its image.** -/
theorem hasStepPosition_of_image (hT : topNode h ≤ (topNode h').lift f.operation)
    (e₀ : aroundAll c ∅ ≤ (aroundAll d ∅).lift f.operation)
    (e₁ : aroundAll c' ∅ ≤ (aroundAll d' ∅).lift f.operation)
    (hB' : HasStepPosition ht P hB eB d d' l) : HasStepPosition ht P hA eA c c' l :=
  fun hh s hs s' hs' b hb => by
    obtain rfl : hh = h := rfl
    have hmem := hB' h' _ (imageSection_proj f (h := e₀) (s := s) (hs := hs)) _
      (imageSection_proj f (h := e₁) (s := s') (hs := hs')) _
      (isMove_image (hm₀ := le_topNode h' d ∅) (hm₁ := le_topNode h' d' ∅) f e₀ e₁ hT hb)
    rwa [pointMap_image_ground ht f e₀ hT] at hmem

/-- **The image of a step has its position** along an isomorphism of algebras. -/
theorem hasStepPosition_image [IsIso f.map] (hT : (topNode h').lift f.operation = topNode h)
    (e₀ : (aroundAll d ∅).lift f.operation = aroundAll c ∅)
    (e₁ : (aroundAll d' ∅).lift f.operation = aroundAll c' ∅)
    (hA' : HasStepPosition ht P hA eA c c' l) : HasStepPosition ht P hB eB d d' l :=
  fun hh σ hσ σ' hσ' β hβ => by
    obtain rfl : hh = h' := rfl
    obtain ⟨s, hs, rfl⟩ := exists_imageSection_eq f e₀ σ hσ
    obtain ⟨s', hs', rfl⟩ := exists_imageSection_eq f e₁ σ' hσ'
    obtain ⟨b, hb, -⟩ := existsUnique_isMove (le_topNode h c ∅) (le_topNode h c' ∅) hs hs'
    obtain rfl := hβ.unique (isMove_image f e₀.ge e₁.ge hT.ge hb)
    rw [pointMap_image_ground ht f e₀.ge hT.ge]
    exact hA' h s hs s' hs' b hb

variable [Algebra.FiniteType k H]

/-- **A rational point of the Grassmannian of position `l` has that position from its start to its
end.** -/
theorem hasStepPosition_of_hasPosition (G : RootedGrassmannianPoint k H X 0)
    (hG : ∀ i, G.point.chain.points i = constantPoint x (G.point.chain.algebra : Type u))
    (e : G.point.chain.algebra ≅ CommAlgCat.of k k) (hl : G.HasPosition P l) :
    HasStepPosition ht P hG e (ChainPoint.startNode G.isHecke)
      (ChainPoint.endNode G.isHecke) l := by
  intro h s hs s' hs' b hb
  let := cutUnique hG
  let N := (ChainPoint.endNode G.isHecke).offPoints Set.univ
  have hN : topNode h ≤ N :=
    ⟨subset_rfl, fun j _ _ => Set.mem_univ j, fun _ _ j _ _ => Set.mem_univ j⟩
  obtain ⟨a, ha, -⟩ := existsUnique_lift_act (G.point.chain.torsor _) s G.frame
    (hs.trans G.frame_proj.symm)
  have h' := (hb.restrict hN).act_left a
  have key : IsMove (UnitLocus.startNode_le_offPoints G)
      ((ChainPoint.endNode G.isHecke).around_le_offPoints Set.univ) G.frame_proj hs'
      ((discMap (UnitLocus.startNode_le_offPoints G) ≫ a)⁻¹ * (discMap hN ≫ b)) := by
    simp only [IsMove] at h' ⊢
    convert h' using 4
    exact ha.symm
  rw [hasPosition_iff_of_move P ht G e hG key, map_mul, map_inv] at hl
  obtain ⟨φ, hφ⟩ := exists_groundCoordinates_restrict ht G e hG
  have hc : pointMap (groundCoordinates ht G e hG).toAlgHom
      (discMap (UnitLocus.startNode_le_offPoints G) ≫ a) =
      ArcGroup.toLoopGroup k H k (testPointsEquiv φ a) := by
    rw [pointMap_toAlgHom]
    exact (congrArg (fun d => testPointsEquiv (groundCoordinates ht G e hG) (d ≫ a))
      (ChainPoint.functionsTestHom_congr rfl)).trans (testPointsEquiv_comp hφ a)
  have hid : discMap hN ≫ b = b := by
    rw [show discMap hN = 𝟙 (Disc G.point.chain N) from
      (ChainPoint.functionsTestHom_congr (g := 𝟙 (N.disc G.point.chain.points)) rfl).trans
        ((congrArg testHom (CategoryTheory.Functor.map_id _ _)).trans
          (PuncturedDiscData.testHom_id _))]
    exact Category.id_comp _
  rw [hc, hid] at hl
  have := P.arc_mul_mem_arcOrbit l (testPointsEquiv φ a) hl
  rw [← mul_assoc, mul_inv_cancel, one_mul] at this
  exact this

end LanglandsTheory.LoopFamilies

end
