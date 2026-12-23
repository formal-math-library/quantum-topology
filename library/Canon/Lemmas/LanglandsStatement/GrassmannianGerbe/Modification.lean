import Canon.Lemmas.LanglandsStatement.GrassmannianGerbe.LabelledPoint

/-!
# The modification of a point of the gerbe on the Grassmannian

The second bundle of a point of the gerbe, with its trivialisation off the points, is natural in
maps of points.  So is the point of the Grassmannian under the point of the gerbe.

## Main results

* `LanglandsStatement.RootedGrassmannianPoint.modification_hom`: the bundle is natural.
* `LanglandsStatement.RootedGrassmannianPoint.toGrassmannianPoint_eq_map`: so is the point.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat

namespace LanglandsStatement.RootedGrassmannianPoint

open FactorisationOperation

/-- A family of nodes, one over each operation with a Hecke output, lies below its lift along
an equality of operations. -/
theorem le_lift_of_eqToHom (N : ∀ (σ : FactorisationOperation.{u + 1}),
      (colour σ).isHecke = true → ChainNode σ)
    {ρ ρ' : FactorisationOperation.{u + 1}} (e : ρ = ρ') (f : ρ ⟶ ρ') (hf : f = eqToHom e)
    (h : (colour ρ).isHecke = true) (h' : (colour ρ').isHecke = true) :
    N ρ h ≤ (N ρ' h').lift f := by
  subst e
  obtain rfl : f = 𝟙 ρ := hf.trans (eqToHom_refl _ _)
  exact (ChainNode.lift_id _).ge

/-- Inverse images along two commuting squares of squares agree. -/
theorem pullback_pullback_eq {S : Scheme.{u}} {G U Y U' Y' V Z V' Z' : Over S} [GrpObj G]
    {j : U ⟶ Y} {j' : U' ⟶ Y'} {i : V ⟶ Z} {i' : V' ⟶ Z'} {c : TrivialisedTorsor.Class G j}
    {c' : TrivialisedTorsor.Class G j'} {f : Y' ⟶ Y} {g : U' ⟶ U} {w : g ≫ j = j' ≫ f}
    (hc : c' = c.pullback f g w) {a : Z ⟶ Y} {b : V ⟶ U} (wa : b ≫ j = i ≫ a) {a' : Z' ⟶ Y'}
    {b' : V' ⟶ U'} (wa' : b' ≫ j' = i' ≫ a') {m : Z' ⟶ Z} {n : V' ⟶ V}
    (wm : n ≫ i = i' ≫ m) (ha : a' ≫ f = m ≫ a) (hb : b' ≫ g = n ≫ b) :
    c'.pullback a' b' wa' = (c.pullback a b wa).pullback m n wm := by
  rw [hc, TrivialisedTorsor.Class.pullback_pullback, TrivialisedTorsor.Class.pullback_pullback]
  exact TrivialisedTorsor.Class.pullback_congr _ ha hb _

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {n : ℕ}
  {A B : RootedGrassmannianPoint k H X n}

/-- A map of points maps the disc off the points. -/
def pushOff (φ : A ⟶ B) :
    A.offNode.disc A.point.chain.points ⟶ B.offNode.disc B.point.chain.points :=
  ChainNode.discHom A.point.chain.disjoint
      (le_lift_of_eqToHom (fun _ h => (ChainPoint.endNode h).offPoints Set.univ) _ _ φ.operation_eq
        A.isHecke B.isHecke) ≫
    ChainPoint.liftDiscHom φ.hom.chain.operation φ.hom.chain.map φ.hom.chain.points_eq B.offNode

/-- The map of algebras of the map of discs off the points. -/
theorem pushOff_map (φ : A ⟶ B) : (pushOff φ).map = φ.hom.chain.map :=
  Category.id_comp _

/-- The map of the discs around the points. -/
abbrev pushOn (φ : A ⟶ B) : A.point.chain.discOn Set.univ ⟶ B.point.chain.discOn Set.univ :=
  ChainPoint.pushDiscHom φ.hom.chain (L := Set.univ) (L' := Set.univ) (Set.subset_univ _)

/-- The square of discs and punctured discs of a map of points. -/
theorem pushOff_comp (φ : A ⟶ B) :
    functionsTestHom X (pushOff φ) ≫ functionsTestHom X (ChainNode.discHom A.point.chain.disjoint
        ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ)) =
      functionsTestHom X (ChainNode.discHom B.point.chain.disjoint
        ((ChainPoint.endNode B.isHecke).around_le_offPoints Set.univ)) ≫
        functionsTestHom X (pushOn φ) :=
  (ChainPoint.functionsTestHom_comp _ _ (ChainNode.discHom A.point.chain.disjoint
      ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ) ≫ pushOff φ) rfl).trans
    (ChainPoint.functionsTestHom_comp _ _ _ ((Category.comp_id _).trans
      ((Category.id_comp _).trans (pushOff_map φ)).symm)).symm

/-- **The modification of a point is natural.** -/
theorem modification_hom (φ : A ⟶ B) :
    B.modification.toClass = A.modification.toClass.pullback
      (functionsTestHom X (pushOn φ)) (functionsTestHom X (pushOff φ)) (pushOff_comp φ) := by
  have hlast : A.lastNode ≤ B.lastNode.lift φ.hom.chain.operation :=
    le_lift_of_eqToHom (fun _ h => (ChainPoint.endNode h).around Set.univ) _ _ φ.operation_eq
      A.isHecke B.isHecke
  have hoff : A.offNode ≤ B.offNode.lift φ.hom.chain.operation :=
    le_lift_of_eqToHom (fun _ h => (ChainPoint.endNode h).offPoints Set.univ) _ _ φ.operation_eq
      A.isHecke B.isHecke
  have key : ∀ {nA nA' : ChainNode A.point.chain.operation}
      {nB nB' : ChainNode B.point.chain.operation} (h : nA ≤ nA') (h' : nB ≤ nB')
      (hn : nA ≤ nB.lift φ.hom.chain.operation) (hn' : nA' ≤ nB'.lift φ.hom.chain.operation),
      (B.point.chain.restrict h').hom ≫ (φ.hom.chain.torsor nB).hom ≫
          (A.point.chain.restrict hn).hom =
        ((φ.hom.chain.torsor nB').hom ≫ (A.point.chain.restrict hn').hom) ≫
          (A.point.chain.restrict h).hom := fun h h' hn hn' => by
    rw [← Category.assoc, φ.hom.chain.naturality h', Category.assoc, Category.assoc,
      A.point.chain.restrict_trans, A.point.chain.restrict_trans]
  let Q := ChainPoint.pushTorsor φ.hom.chain (L := Set.univ) (L' := Set.univ)
    (n := ChainPoint.endNode A.isHecke) (n' := ChainPoint.endNode B.isHecke) hlast
  let Qoff : SchemeTorsor.MapOver (functionsTestHom X (pushOff φ))
      (B.point.chain.torsor B.offNode) (A.point.chain.torsor A.offNode) :=
    (φ.hom.chain.torsor B.offNode).compOver (A.point.chain.restrict hoff)
      (ChainPoint.functionsTestHom_comp _ _ (pushOff φ) rfl)
  refine TrivialisedTorsor.toClass_eq_pullback (a := A.modification) (b := B.modification)
    (pushOff_comp φ) Q.hom Q.isPullback Q.act_hom ?_
  show (B.offFrame ≫ _) ≫ (φ.hom.chain.torsor B.lastNode).hom ≫
    (A.point.chain.restrict hlast).hom = _ ≫ A.offFrame ≫ _
  rw [Category.assoc, key ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ) _ hlast
    hoff, ← Category.assoc, ← Category.assoc (functionsTestHom X (pushOff φ))]
  refine congrArg (· ≫ _) (?_ : B.offFrame ≫ Qoff.hom = _)
  apply (A.point.chain.restrict A.startNode_le_offNode).isPullback.hom_ext
  · rw [Category.assoc, Category.assoc, offFrame, offFrame, IsPullback.lift_fst]
    refine (congrArg (_ ≫ ·) (key A.startNode_le_offNode B.startNode_le_offNode
      (start_le_lift A.isHecke B.isHecke A.not_precedes _) hoff).symm).trans ?_
    rw [IsPullback.lift_fst_assoc, Category.assoc]
    refine (congrArg (_ ≫ ·) φ.frame_eq).trans ?_
    refine (Category.assoc _ _ _).symm.trans (Eq.trans (congrArg (· ≫ A.frame) ?_)
      (Category.assoc _ _ _))
    exact (ChainPoint.functionsTestHom_comp _ _ (pushOn φ ≫ ChainNode.discHom
        B.point.chain.disjoint B.startNode_le_offNode) rfl).trans
      (ChainPoint.functionsTestHom_comp _ _ _ (((congrArg (𝟙 A.point.chain.algebra ≫ ·)
        (pushOff_map φ)).trans (Category.id_comp _)).trans
          (Category.comp_id _).symm)).symm
  · rw [Category.assoc, Category.assoc, Qoff.isPullback.w, offFrame, offFrame,
      IsPullback.lift_snd, IsPullback.lift_snd_assoc, Category.comp_id, Category.id_comp]

/-- An equality of operations keeps the labels. -/
theorem labelMap_eq {ρ ρ' : FactorisationOperation.{u + 1}} (e : ρ = ρ') {f : ρ ⟶ ρ'}
    (hf : f = eqToHom e) {i : Label ρ'} {j : Label ρ} (h : i.val = j.val) : labelMap f i = j := by
  subst e hf
  exact (labelMap_id i).trans (Fin.ext h)

/-- A map of points of the gerbe keeps the numbers of the points of the curve. -/
theorem points_labels (φ : A ⟶ B) (i : Fin (n + 1)) : B.point.chain.points (B.labels i) =
    testHom φ.hom.chain.map ≫ A.point.chain.points (A.labels i) :=
  (φ.hom.chain.points_eq _).trans
    (congrArg (fun l => _ ≫ A.point.chain.points l) (labelMap_eq _ φ.operation_eq rfl))

/-- **The point of the Grassmannian is natural in maps of points of the gerbe**: its points of the
curve and its trivialised bundle are the inverse images along the map of algebras. -/
theorem toGrassmannianPoint_eq_map (φ : A ⟶ B) :
    B.toGrassmannianPoint = A.toGrassmannianPoint.map φ.hom.chain.map := by
  rw [AdditionalLemmas.toGrassmannianPoint_eq A, AdditionalLemmas.toGrassmannianPoint_eq B]
  refine GrassmannianPoint.eq_map φ.hom.chain.map (points_labels φ)
    (pullback_pullback_eq (modification_hom φ) _ _ _ ?_ ?_)
  · exact (ChainPoint.tupleDiscMap_tupleHom φ.hom.chain _ _ _ _ rfl (points_labels φ)).symm
  · exact (ChainPoint.tupleDiscMap_tupleHom φ.hom.chain _ _ _ _ (pushOff_map φ)
      (points_labels φ)).symm

end LanglandsStatement.RootedGrassmannianPoint
