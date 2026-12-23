import Canon.Lemmas.LanglandsTheory.Grassmannian.BaseChange
import Canon.Lemmas.LanglandsTheory.Grassmannian.Roots
import Canon.Lemmas.LanglandsTheory.Grassmannian.RootSign
import Canon.Lemmas.LanglandsTheory.RootedMorphisms.Rigidity
import Canon.Lemmas.LanglandsTheory.Spherical.NodeMaps
import Canon.Lemmas.LanglandsTheory.Tori.PositionBaseChange
import Canon.Lemmas.LanglandsTheory.UnitLocus.Modification
import Canon.Lemmas.LanglandsTheory.UnitLocus.Nodes
import Canon.Lemmas.LanglandsStatement.GrassmannianGerbe.Modification
import Canon.Lemmas.LanglandsStatement.GrassmannianPoint.GerbeChain
import Canon.Lemmas.LanglandsStatement.GrassmannianPoint.TorsorClasses
import Canon.Lemmas.LanglandsStatement.TrivialGroupGrassmannian
import Canon.Lemmas.SatakeTheory.Existence.Spinor.NodeInjective

/-!
# Morphisms of points of the gerbe of roots over one point of the Grassmannian

The point of the Grassmannian under a point of the gerbe determines the chain and the trivialisation
of its first bundle, so two points of the gerbe over it differ by their roots.  Over a local algebra
in which every unit is a square they are isomorphic, and a morphism is unique up to sign: the fibres
are those of a `μ₂`-gerbe.

## Main results

* `LanglandsStatement.RootedGrassmannianPoint.exists_chainHom_of_eq_map`: the map of chains.
* `LanglandsStatement.RootedGrassmannianPoint.chain_eq_of_map_eq`: it is unique.
* `LanglandsStatement.RootedGrassmannianPoint.natCard_hom_over`: the two morphisms.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat CartesianMonoidalCategory
open scoped MonObj

namespace LanglandsStatement.RootedGrassmannianPoint

open FactorisationOperation LanglandsTheory
open AlgebraicGeometry.SchemeTorsor (MapOver)

section Torsors

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {Y U Y' U' : Over S} {j : U ⟶ Y} {j' : U' ⟶ Y'}

open TrivialisedTorsor in
/-- Classes with one inverse image under an equivalence of the bases. -/
theorem class_eq_pullback {Z W Z' W' : Over S} {p : W ⟶ Z} {p' : W' ⟶ Z'} (c : Class G j)
    (c' : Class G j')
    {t : Z ⟶ Y} {r : W ⟶ U} (w : r ≫ j = p ≫ t) {t' : Z' ⟶ Y'} {r' : W' ⟶ U'}
    (w' : r' ≫ j' = p' ≫ t') {m : Z' ⟶ Z} {m' : W' ⟶ W} (hm : m' ≫ p = p' ≫ m)
    (h : c'.pullback t' r' w' = (c.pullback t r w).pullback m m' hm)
    {s : Y' ⟶ Z'} {q : U' ⟶ W'} (hs : q ≫ p' = j' ≫ s) (hst : s ≫ t' = 𝟙 _) (hqr : q ≫ r' = 𝟙 _)
    {f : Y' ⟶ Y} {g : U' ⟶ U} (hf : (s ≫ m) ≫ t = f) (hg : (q ≫ m') ≫ r = g)
    (hfg : g ≫ j = j' ≫ f) : c' = c.pullback f g hfg := by
  subst hf hg
  have h₁ := congrArg (fun c => c.pullback s q hs) h
  simp only [Class.pullback_pullback] at h₁
  refine ((c'.pullback_id (by simp)).symm.trans
    (c'.pullback_congr hst.symm hqr.symm _)).trans (h₁.trans ?_)
  exact c.pullback_congr (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm _

end Torsors

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))}

section Discs

variable [IsProper X.hom]

/-- The map to the disc of a node is inverse to that from it. -/
theorem discOfTuple_tupleHom (A : ChainPoint.{u, u + 1} X (hopfGroup k H)) {I : Type} [Finite I]
    {l : I → Label A.operation} {s : Set I} {N : ChainNode A.operation}
    (h : Set.range l = N.support) (hs : l '' s = N.punctured) :
    functionsTestHom X (discOfTuple (x := A.points) h hs) ≫ functionsTestHom X (A.tupleHom h hs) =
      𝟙 _ := by
  refine (ChainPoint.functionsTestHom_comp _ _ (𝟙 (N.disc A.points))
    (Category.comp_id _)).trans ?_
  rw [functionsTestHom, CategoryTheory.Functor.map_id]
  exact PuncturedDiscData.testHom_id _

/-- The map of discs of nodes as one around the tuples. -/
theorem tupleDiscMap_tupleHom_eq {A' B' : ChainPoint.{u, u + 1} X (hopfGroup k H)}
    {f : A'.algebra ⟶ B'.algebra} {I : Type} [Finite I] {l : I → Label A'.operation}
    {l' : I → Label B'.operation} {s : Set I} {N : ChainNode A'.operation}
    {N' : ChainNode B'.operation} (hp : ∀ i, (B'.points ∘ l') i = testHom f ≫ (A'.points ∘ l) i)
    (hN : Set.range l = N.support) (hs : l '' s = N.punctured) (hN' : Set.range l' = N'.support)
    (hs' : l' '' s = N'.punctured) {d : N.disc A'.points ⟶ N'.disc B'.points} (hd : d.map = f) :
    (functionsTestHom X (discOfTuple (x := B'.points) hN' hs') ≫ tupleDiscMap f hp s) ≫
      functionsTestHom X (A'.tupleHom hN hs) = functionsTestHom X d :=
  (congrArg (· ≫ _) (ChainPoint.functionsTestHom_comp _ _ (tupleDiscHom f hp subset_rfl ≫
    discOfTuple hN' hs') rfl)).trans (ChainPoint.functionsTestHom_comp _ _ _
      ((Category.id_comp _).trans ((Category.comp_id _).trans hd.symm)))

/-- Maps from a torsor on a disc to an affine scheme are equal if they agree on a smaller disc with
more functions. -/
theorem eq_of_comp_restrict_eq {D D' : PuncturedDiscData X}
    {P : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
    {P' : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D'))}
    {f : D ⟶ D'} (hf : Function.Injective (PuncturedDiscData.functionsFunctor.map f).hom)
    (e : MapOver (functionsTestHom X f) P' P) {T : Over (Spec (CommRingCat.of k))} [IsAffine T.left]
    {m m' : P.tot ⟶ T} (h : e.hom ≫ m = e.hom ≫ m') : m = m' := by
  have hp : IsPullback e.hom.left P'.proj.left P.proj.left (functionsTestHom X f).left :=
    e.isPullback.map (Over.forget _)
  have : IsSchemeTheoreticallyDominant (functionsTestHom X f).left :=
    SatakeTheory.isSchemeTheoreticallyDominant_specMap hf
  have := P.flat
  have : IsSchemeTheoreticallyDominant e.hom.left := .of_isPullback hp.flip
  have : QuasiCompact e.hom.left := MorphismProperty.of_isPullback hp.flip inferInstance
  have : Mono e.hom.left.appTop := ConcreteCategory.mono_of_injective _ (e.hom.left.app_injective ⊤)
  refine Over.OverMorphism.ext (ext_of_isAffine ((cancel_mono e.hom.left.appTop).1 ?_))
  rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop]
  exact congrArg (fun q => q.left.appTop) h

end Discs

variable [Algebra.FiniteType k H] {n : ℕ}

section Chains

variable [IsProper X.hom] {A B : RootedGrassmannianPoint k H X n}

/-- The bundle of an inverse image. -/
theorem bundle_eq_of_eq_map {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {I : Type} [Finite I]
    {R S : CommAlgCat.{u} k} {P : GrassmannianPoint X G I R} {Q : GrassmannianPoint X G I S}
    {f : R ⟶ S} (h : Q = P.map f) (hp : ∀ i, Q.points i = testHom f ≫ P.points i) :
    Q.bundle = P.bundle.pullback (tupleDiscMap f hp ∅) (tupleDiscMap f hp Set.univ)
      (tupleDiscMap_puncture f hp) := by
  subst h
  rfl

/-- A map of the second bundles that keeps the trivialisations off the points is part of a map of
chains that keeps the trivialisations of the first bundles. -/
theorem exists_chainHom_of_modification (f : A.point.chain.algebra ⟶ B.point.chain.algebra)
    {o : A.point.chain.operation ⟶ B.point.chain.operation}
    (ho : o = eqToHom (A.operation_eq.trans B.operation_eq.symm))
    (hp : ∀ i, B.point.chain.points i = testHom f ≫ A.point.chain.points (labelMap o i))
    {d : A.lastNode.disc A.point.chain.points ⟶ B.lastNode.disc B.point.chain.points}
    (hd : d.map = f)
    {d' : A.offNode.disc A.point.chain.points ⟶ B.offNode.disc B.point.chain.points}
    (hd' : d'.map = f) (q : MapOver (functionsTestHom X d) (B.point.chain.torsor B.lastNode)
      (A.point.chain.torsor A.lastNode))
    (hq : B.modification.triv ≫ q.hom = functionsTestHom X d' ≫ A.modification.triv) :
    ∃ φ : ChainPoint.Hom A.point.chain B.point.chain, φ.map = f ∧ φ.operation = o ∧
      B.frame ≫ (ChainPoint.pushTorsor φ (L := Set.univ) (L' := Set.univ)
          (n := ChainPoint.startNode A.isHecke) (n' := ChainPoint.startNode B.isHecke)
          (start_le_lift A.isHecke B.isHecke A.not_precedes φ.operation)).hom =
        functionsTestHom X (ChainPoint.pushDiscHom φ (L := Set.univ) (L' := Set.univ)
          (Set.subset_univ _)) ≫ A.frame := by
  obtain ⟨e₀, e₁, e₂⟩ := lift_nodes_of_eqToHom (A.operation_eq.trans B.operation_eq.symm) ho
    A.isHecke B.isHecke
  let D {N : ChainNode A.point.chain.operation} {N' : ChainNode B.point.chain.operation}
      (h : N ≤ N'.lift o) := functionsTestHom X
    (ChainNode.discHom A.point.chain.disjoint h ≫ ChainPoint.liftDiscHom o f hp N')
  have hD {N : ChainNode A.point.chain.operation} {N' : ChainNode B.point.chain.operation}
      (h : N'.lift o = N) : D h.ge ≫ functionsTestHom X
        (ChainNode.discHom A.point.chain.disjoint h.le) =
          functionsTestHom X (ChainPoint.liftDiscHom o f hp N') :=
    ChainPoint.functionsTestHom_comp _ _ _ ((Category.id_comp _).trans (Category.id_comp _))
  have hs {N : ChainNode A.point.chain.operation} {N' : ChainNode B.point.chain.operation}
      (h : N'.lift o = N) {t : _ ⟶ (A.point.chain.torsor N).tot}
      (ht : t ≫ (A.point.chain.torsor N).proj = 𝟙 _) :
      (D h.ge ≫ t ≫ (A.point.chain.restrict h.le).hom) ≫ (A.point.chain.torsor _).proj =
        functionsTestHom X (ChainPoint.liftDiscHom o f hp N') := by
    rw [Category.assoc, Category.assoc, (A.point.chain.restrict h.le).isPullback.w,
      reassoc_of% ht, hD h]
  obtain ⟨θ₀, hθ₀⟩ := exists_mapOver_of_section B.frame B.frame_proj
    (D e₀.ge ≫ A.frame ≫ (A.point.chain.restrict e₀.le).hom)
    (f := functionsTestHom X (ChainPoint.liftDiscHom o f hp
      ((ChainPoint.startNode B.isHecke).around Set.univ))) (hs e₀ A.frame_proj)
  obtain ⟨θ, hθ⟩ := exists_mapOver_of_section B.offFrame (IsPullback.lift_snd _ _ _ _)
    (D e₂.ge ≫ A.offFrame ≫ (A.point.chain.restrict e₂.le).hom)
    (f := functionsTestHom X (ChainPoint.liftDiscHom o f hp B.offNode))
    (hs e₂ (IsPullback.lift_snd _ _ _ _))
  let θ₁ : MapOver (functionsTestHom X (ChainPoint.liftDiscHom o f hp B.lastNode))
      (B.point.chain.torsor B.lastNode) (A.point.chain.torsor (B.lastNode.lift o)) :=
    q.compOver (A.point.chain.restrict e₁.le)
      (ChainPoint.functionsTestHom_comp _ _ _ ((Category.id_comp _).trans hd))
  have hB₀ : B.offFrame ≫ (B.point.chain.restrict B.startNode_le_offNode).hom =
      functionsTestHom X (ChainNode.discHom B.point.chain.disjoint B.startNode_le_offNode) ≫
        B.frame := IsPullback.lift_fst _ _ _ _
  have hA₀ : A.offFrame ≫ (A.point.chain.restrict A.startNode_le_offNode).hom =
      functionsTestHom X (ChainNode.discHom A.point.chain.disjoint A.startNode_le_offNode) ≫
        A.frame := IsPullback.lift_fst _ _ _ _
  -- maps out of the bundle off the points agree if they do so on its trivialisation
  have hoff {N : ChainNode B.point.chain.operation} (h : N ≤ B.offNode)
      {N' : ChainNode A.point.chain.operation} (e : N.lift o = N') (h' : N' ≤ A.offNode)
      {t : _ ⟶ (A.point.chain.torsor N').tot}
      (θ' : MapOver (functionsTestHom X (ChainPoint.liftDiscHom o f hp N))
        (B.point.chain.torsor N) (A.point.chain.torsor (N.lift o)))
      (hA : A.offFrame ≫ (A.point.chain.restrict h').hom = t)
      (hB : B.offFrame ≫ (B.point.chain.restrict h).hom ≫ θ'.hom =
        D e₂.ge ≫ t ≫ (A.point.chain.restrict e.le).hom) :
      θ.hom ≫ (A.point.chain.restrict (ChainNode.lift_monotone o h)).hom =
        (B.point.chain.restrict h).hom ≫ θ'.hom := by
    refine congrArg MapOver.hom (mapOver_ext_of_section
      (m := θ.compOver (A.point.chain.restrict (ChainNode.lift_monotone o h)) rfl)
      (m' := (B.point.chain.restrict h).compOver θ' (functionsTestHom_lift_square h).symm)
      B.offFrame (IsPullback.lift_snd _ _ _ _) (Eq.trans ?_ hB.symm))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hθ).trans ?_)
    refine (Category.assoc _ _ _).trans (congrArg (D e₂.ge ≫ ·) ?_)
    rw [← hA, Category.assoc, Category.assoc]
    exact congrArg (A.offFrame ≫ ·) ((A.point.chain.restrict_trans _ _).trans
      (A.point.chain.restrict_trans _ _).symm)
  have b₀ : B.offFrame ≫ (B.point.chain.restrict B.startNode_le_offNode).hom ≫ θ₀.hom =
      D e₂.ge ≫ (functionsTestHom X (ChainNode.discHom A.point.chain.disjoint
        A.startNode_le_offNode) ≫ A.frame) ≫ (A.point.chain.restrict e₀.le).hom := by
    have hsq : functionsTestHom X (ChainNode.discHom B.point.chain.disjoint
        B.startNode_le_offNode) ≫ D e₀.ge = D e₂.ge ≫ functionsTestHom X
          (ChainNode.discHom A.point.chain.disjoint A.startNode_le_offNode) :=
      (ChainPoint.functionsTestHom_comp _ _ ((ChainNode.discHom A.point.chain.disjoint e₀.ge ≫
        ChainPoint.liftDiscHom o f hp _) ≫ ChainNode.discHom B.point.chain.disjoint
          B.startNode_le_offNode) rfl).trans (ChainPoint.functionsTestHom_comp _ _ _
            ((Category.id_comp _).trans (Category.comp_id _).symm)).symm
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ θ₀.hom) hB₀).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hθ₀).trans ?_)))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hsq).trans
      ((Category.assoc _ _ _).trans (congrArg (D e₂.ge ≫ ·) (Category.assoc _ _ _).symm)))
  have b₁ : B.offFrame ≫ (B.point.chain.restrict
      ((ChainPoint.endNode B.isHecke).around_le_offPoints Set.univ)).hom ≫ θ₁.hom =
      D e₂.ge ≫ (A.offFrame ≫ (A.point.chain.restrict
        ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ)).hom) ≫
          (A.point.chain.restrict e₁.le).hom := by
    have e : D e₂.ge = functionsTestHom X d' :=
      ChainPoint.functionsTestHom_congr ((Category.id_comp _).trans hd'.symm)
    have h : (B.modification.triv ≫ q.hom) ≫ (A.point.chain.restrict e₁.le).hom =
      (functionsTestHom X d' ≫ A.modification.triv) ≫ (A.point.chain.restrict e₁.le).hom :=
      congrArg (· ≫ _) hq
    rw [e]
    refine (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans ?_)
    exact h.trans (Category.assoc _ _ _)
  obtain ⟨φ, hφ, rfl, h₀, -⟩ := exists_chainHom_of_nodes (hp := hp) B.startNode_le_offNode
    ((ChainPoint.endNode B.isHecke).around_le_offPoints Set.univ)
    (UnitLocus.startNode_or_endNode_le B) (UnitLocus.offPoints_le_of_le B) θ₀ θ₁ θ
    (hoff _ e₀ _ θ₀ hA₀ b₀) (hoff _ e₁
      ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ) θ₁ rfl b₁)
  refine ⟨φ, hφ, rfl, ?_⟩
  have hD₀ : D e₀.ge = functionsTestHom X (ChainPoint.pushDiscHom φ (L := Set.univ)
      (L' := Set.univ) (Set.subset_univ _)) :=
    ChainPoint.functionsTestHom_congr ((Category.id_comp _).trans hφ.symm)
  have h₁ : B.frame ≫ (φ.torsor ((ChainPoint.startNode B.isHecke).around Set.univ)).hom =
      D e₀.ge ≫ A.frame ≫ (A.point.chain.restrict e₀.le).hom :=
    (ChainPoint.comp_restrict_self _ _).symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (B.frame ≫ ·) h₀).trans hθ₀))
  refine Eq.trans ?_ (congrArg (· ≫ A.frame) hD₀)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (D e₀.ge ≫ ·) ?_)
  exact (ChainPoint.comp_restrict _ _ _).trans (ChainPoint.comp_restrict_self _ _)

/-- Points of the gerbe over one point of the Grassmannian have one modification. -/
theorem modification_eq_of_eq_map {f : A.point.chain.algebra ⟶ B.point.chain.algebra}
    (h : B.toGrassmannianPoint = A.toGrassmannianPoint.map f)
    {d : A.lastNode.disc A.point.chain.points ⟶ B.lastNode.disc B.point.chain.points}
    (hd : d.map = f)
    {d' : A.offNode.disc A.point.chain.points ⟶ B.offNode.disc B.point.chain.points}
    (hd' : d'.map = f) (w) :
    B.modification.toClass =
      A.modification.toClass.pullback (functionsTestHom X d) (functionsTestHom X d') w := by
  rw [AdditionalLemmas.toGrassmannianPoint_eq, AdditionalLemmas.toGrassmannianPoint_eq] at h
  have hp := fun i => congrFun (congrArg GrassmannianPoint.points h) i
  exact class_eq_pullback A.modification.toClass B.modification.toClass _ _ _
    (bundle_eq_of_eq_map h hp)
    (discOfTuple_puncture B.point.chain.disjoint
      ((ChainPoint.endNode B.isHecke).around_le_offPoints Set.univ) B.labels.range_eq_univ
      (Set.image_empty _) B.labels.range_eq_univ (Set.image_univ.trans B.labels.range_eq_univ))
    (discOfTuple_tupleHom _ _ _) (discOfTuple_tupleHom _ _ _)
    (tupleDiscMap_tupleHom_eq hp _ _ _ _ hd) (tupleDiscMap_tupleHom_eq hp _ _ _ _ hd') w

/-- Points of the gerbe over one point of the Grassmannian have one chain. -/
theorem exists_chainHom_of_eq_map {f : A.point.chain.algebra ⟶ B.point.chain.algebra}
    (h : B.toGrassmannianPoint = A.toGrassmannianPoint.map f) :
    ∃ φ : ChainPoint.Hom A.point.chain B.point.chain, φ.map = f ∧
      φ.operation = eqToHom (A.operation_eq.trans B.operation_eq.symm) ∧
      B.frame ≫ (ChainPoint.pushTorsor φ (L := Set.univ) (L' := Set.univ)
          (n := ChainPoint.startNode A.isHecke) (n' := ChainPoint.startNode B.isHecke)
          (start_le_lift A.isHecke B.isHecke A.not_precedes φ.operation)).hom =
        functionsTestHom X (ChainPoint.pushDiscHom φ (L := Set.univ) (L' := Set.univ)
          (Set.subset_univ _)) ≫ A.frame := by
  have hp' i : B.point.chain.points (B.labels i) =
      testHom f ≫ A.point.chain.points (A.labels i) := by
    have h' := h
    rw [AdditionalLemmas.toGrassmannianPoint_eq, AdditionalLemmas.toGrassmannianPoint_eq] at h'
    exact congrFun (congrArg GrassmannianPoint.points h') i
  let o : A.point.chain.operation ⟶ B.point.chain.operation :=
    eqToHom (A.operation_eq.trans B.operation_eq.symm)
  have hp i : B.point.chain.points i = testHom f ≫ A.point.chain.points (labelMap o i) := by
    refine ((congrArg B.point.chain.points (B.labels.apply_symm_apply i)).symm.trans
      (hp' (B.labels.symm i))).trans (congrArg (fun j => _ ≫ A.point.chain.points j) ?_)
    exact (labelMap_eq (f := o) (i := i) (j := A.labels (B.labels.symm i)) _ rfl rfl).symm
  let d : A.lastNode.disc A.point.chain.points ⟶ B.lastNode.disc B.point.chain.points :=
    ChainNode.discHom A.point.chain.disjoint (le_lift_of_eqToHom
      (fun _ h => (ChainPoint.endNode h).around Set.univ) _ o rfl A.isHecke B.isHecke) ≫
        ChainPoint.liftDiscHom o f hp B.lastNode
  let d' : A.offNode.disc A.point.chain.points ⟶ B.offNode.disc B.point.chain.points :=
    ChainNode.discHom A.point.chain.disjoint (le_lift_of_eqToHom
      (fun _ h => (ChainPoint.endNode h).offPoints Set.univ) _ o rfl A.isHecke B.isHecke) ≫
        ChainPoint.liftDiscHom o f hp B.offNode
  have w : functionsTestHom X d' ≫ functionsTestHom X (ChainNode.discHom A.point.chain.disjoint
        ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ)) =
      functionsTestHom X (ChainNode.discHom B.point.chain.disjoint
        ((ChainPoint.endNode B.isHecke).around_le_offPoints Set.univ)) ≫ functionsTestHom X d :=
    (ChainPoint.functionsTestHom_comp _ _ (ChainNode.discHom A.point.chain.disjoint
      ((ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ) ≫ d') rfl).trans
        (ChainPoint.functionsTestHom_comp _ _ _ ((Category.comp_id _).trans
          (Category.id_comp _).symm)).symm
  obtain ⟨q, hq⟩ := TrivialisedTorsor.exists_mapOver_of_eq_pullback
    (modification_eq_of_eq_map h (Category.id_comp f) (d := d) (d' := d') (Category.id_comp f) w)
  obtain ⟨φ, hφ, ho, hf⟩ := exists_chainHom_of_modification f (o := o) rfl hp (d := d)
    (Category.id_comp f) (d' := d') (Category.id_comp f) q hq
  exact ⟨φ, hφ, ho, hf⟩

open LanglandsTheory.RootedMorphisms
  (IsRigid IsSigns signHom signHom_one exists_signs)

/-- In a local ring in which two is a unit the square roots of one are the signs. -/
theorem eq_one_or_eq_neg_one {R : Type u} [CommRing R] [IsLocalRing R] (h2 : IsUnit (2 : R)) {a : R}
    (h : a * a = 1) : a = 1 ∨ a = -1 := by
  have h₀ : (a + 1) * (1 - a) = 0 := by linear_combination -h
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add
    (show IsUnit ((a + 1) + (1 - a)) by convert h2 using 1; ring) with hu | hu
  · exact Or.inl (sub_eq_zero.1 (hu.mul_right_eq_zero.1 h₀)).symm
  · exact Or.inr (eq_neg_of_add_eq_zero_left (hu.mul_left_eq_zero.1 h₀))

/-- Over a local algebra a point has one automorphism besides the identity that is the identity on
the chain. -/
theorem eq_id_or_eq [CharZero k] [IsLocalRing B.point.chain.algebra]
    (hB : IsRigid B.point.chain) {σ χ : B ⟶ B}
    (hσ : σ.hom.chain = ChainPoint.Hom.id B.point.chain) (hne : σ ≠ 𝟙 B)
    (hχ : χ.hom.chain = ChainPoint.Hom.id B.point.chain) : χ = 𝟙 B ∨ χ = σ := by
  have := TrivialGroupChain.subsingleton_rootSet B
  have ⟨D⟩ := LanglandsTheory.Grassmannian.nonempty_rootSet B
  have h2 : IsUnit (2 : B.point.chain.algebra) :=
    map_ofNat (algebraMap k B.point.chain.algebra) 2 ▸ (IsUnit.mk0 (2 : k) two_ne_zero).map _
  have hs {φ : B ⟶ B} (hφ : φ.hom.chain = ChainPoint.Hom.id B.point.chain) :
      ∃ ε, ∃ hε : IsSigns B.point ε, signHom hε = φ.hom ∧ (ε = 1 ∨ ε = -1) := by
    obtain ⟨⟨ε, hε⟩, h⟩ := exists_signs hB hφ
    refine ⟨ε, hε, h, (eq_one_or_eq_neg_one h2 (hε.1 D)).imp (fun h => funext fun D' => ?_)
      fun h => funext fun D' => ?_⟩ <;> rw [Subsingleton.elim D' D, h] <;> rfl
  obtain ⟨ε, hε, h, rfl | rfl⟩ := hs hχ
  · exact Or.inl (RootedGrassmannianPoint.Hom.ext (h.symm.trans (signHom_one hε)))
  obtain ⟨ε', hε', h', rfl | rfl⟩ := hs hσ
  · exact (hne (RootedGrassmannianPoint.Hom.ext (h'.symm.trans (signHom_one hε')))).elim
  · exact Or.inr (RootedGrassmannianPoint.Hom.ext (h.symm.trans h'))

end Chains

section Curve

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {A B : RootedGrassmannianPoint k H X n}

/-- Morphisms over one map of algebras have one map of chains. -/
theorem chain_eq_of_map_eq (φ φ' : A ⟶ B) (hmap : φ.hom.chain.map = φ'.hom.chain.map) :
    φ.hom.chain = φ'.hom.chain := by
  obtain ⟨⟨c, r, hr, hsq, hmul⟩, ho, hf⟩ := φ
  obtain ⟨⟨c', r', hr', hsq', hmul'⟩, ho', hf'⟩ := φ'
  obtain ⟨o, g, hg, θ, hnat⟩ := c
  obtain ⟨o', g', hg', θ', hnat'⟩ := c'
  obtain rfl : g = g' := hmap
  obtain rfl : o = o' := ho.trans ho'.symm
  let N₀ := (ChainPoint.startNode B.isHecke).around Set.univ
  have h₁ := (ChainPoint.endNode B.isHecke).around_le_offPoints Set.univ
  have e₀ : θ N₀ = θ' N₀ := by
    refine mapOver_ext_of_section B.frame B.frame_proj ?_
    obtain ⟨e₀, -, -⟩ := lift_nodes_of_eqToHom (f := o) (A.operation_eq.trans B.operation_eq.symm)
      ho A.isHecke B.isHecke
    have h := congrArg (· ≫ (A.point.chain.restrict e₀.le).hom) (hf.trans hf'.symm)
    dsimp only [RootedGrassmannianPoint.startMap, ChainPoint.pushTorsor,
      SchemeTorsor.MapOver.compOver] at h
    simp only [Category.assoc, A.point.chain.restrict_trans] at h
    rwa [show (A.point.chain.restrict _).hom = 𝟙 _ from A.point.chain.restrict_refl _,
      Category.comp_id, Category.comp_id] at h
  have eup {m m' : ChainNode B.point.chain.operation} (hm : m ≤ m') (e : θ m = θ' m) :
      θ m' = θ' m' :=
    (A.point.chain.restrict (ChainNode.lift_monotone o hm)).hom_ext_of_comp
      ((hnat hm).symm.trans ((congrArg ((B.point.chain.restrict hm).hom ≫ ·)
        (congrArg MapOver.hom e)).trans (hnat' hm)))
  let _ : Algebra B.point.chain.algebra (PuncturedDiscData.functionsFunctor.obj
    (B.lastNode.disc B.point.chain.points)) :=
      DiscSections.baseAlgebra (B.lastNode.disc B.point.chain.points)
  let _ := (PuncturedDiscData.functionsFunctor.map
    (ChainNode.discHom B.point.chain.disjoint h₁)).hom.toRingHom.toAlgebra
  have : IsAffineHom (hopfGroup k H).hom := inferInstanceAs (IsAffineHom (Spec.map _))
  have := SchemeTorsor.isAffineHom_proj (A.point.chain.torsor (B.lastNode.lift o))
  have : IsAffine (A.point.chain.torsor (B.lastNode.lift o)).tot.left :=
    isAffine_of_isAffineHom (A.point.chain.torsor (B.lastNode.lift o)).proj.left
  have e₁ : θ B.lastNode = θ' B.lastNode := by
    refine MapOver.ext (eq_of_comp_restrict_eq
      (UnitLocus.isBandIdeal_node B.point.chain h₁ rfl rfl rfl).injective
      (B.point.chain.restrict h₁) ?_)
    rw [hnat h₁, hnat' h₁, eup B.startNode_le_offNode e₀]
  refine ChainPoint.Hom.ext' rfl rfl fun n => ?_
  have en : θ n = θ' n := (UnitLocus.startNode_or_endNode_le B n).elim (fun hn => eup hn e₀)
    fun hn => eup hn e₁
  exact (congrArg ((θ n).hom ≫ ·) (A.point.chain.restrict_refl _)).trans
    ((Category.comp_id _).trans (congrArg MapOver.hom en))

/-- **Two points of the gerbe over one point of the Grassmannian** have exactly two morphisms, over
a local algebra in which every unit is a square. -/
theorem natCard_hom_over [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) [IsLocalRing A.point.chain.algebra]
    [IsLocalRing B.point.chain.algebra]
    (hsq : ∀ c : B.point.chain.algebra, IsUnit c → IsSquare c)
    {f : A.point.chain.algebra ⟶ B.point.chain.algebra}
    (h : B.toGrassmannianPoint = A.toGrassmannianPoint.map f) :
    Nat.card {φ : A ⟶ B // φ.hom.chain.map = f} = 2 := by
  obtain ⟨c, rfl, ho, hf⟩ := exists_chainHom_of_eq_map h
  obtain ⟨φ₀, rfl⟩ := LanglandsTheory.Grassmannian.exists_hom_of_chainHom hH hsq c ho hf
  obtain ⟨σ, hσ, -, hne⟩ := LanglandsTheory.Grassmannian.exists_involution_ne_id B fun h =>
    two_ne_zero (α := k) ((algebraMap k B.point.chain.algebra).injective
      ((map_ofNat _ 2).trans (h.trans (map_zero _).symm)))
  let p := RootedGrassmannianPoint.toAlgebra k H X n
  have := (LanglandsTheory.Grassmannian.hasBaseChanges_point hH A).2 B φ₀
  have hu (φ : A ⟶ B) (hφ : φ.hom.chain.map = φ₀.hom.chain.map) :
      ∃! χ : B ⟶ B, χ.hom.chain = ChainPoint.Hom.id B.point.chain ∧ φ₀ ≫ χ = φ := by
    have hl : p.IsHomLift (p.map φ₀ ≫ 𝟙 _) φ := by
      rw [Category.comp_id, show p.map φ₀ = p.map φ from hφ.symm]
      exact IsHomLift.map p φ
    obtain ⟨χ, ⟨hχ, hc⟩, hu⟩ :=
      Functor.IsStronglyCocartesian.universal_property p (p.map φ₀) φ₀ (𝟙 _) _ rfl φ
    refine ⟨χ, ⟨chain_eq_of_map_eq χ (𝟙 B) ?_, hc⟩, fun χ' h' => hu χ' ⟨?_, h'.2⟩⟩
    · exact (@IsHomLift.eq_of_isHomLift _ _ _ _ p _ _ (𝟙 _) χ hχ).symm
    · rw [show 𝟙 (p.obj B) = p.map χ' from (congrArg ChainPoint.Hom.map h'.1).symm]
      exact IsHomLift.map p χ'
  have hσ' : (φ₀ ≫ σ).hom.chain.map = φ₀.hom.chain.map := by
    change φ₀.hom.chain.map ≫ σ.hom.chain.map = _
    rw [hσ]
    exact Category.comp_id _
  refine Nat.card_eq_two_iff.2 ⟨⟨φ₀, rfl⟩, ⟨φ₀ ≫ σ, hσ'⟩, fun e => ?_,
    Set.eq_univ_of_forall fun ⟨φ, hφ⟩ => ?_⟩
  · exact hne ((hu φ₀ rfl).unique ⟨hσ, (congrArg Subtype.val e).symm⟩ ⟨rfl, Category.comp_id _⟩)
  · obtain ⟨χ, ⟨hχ, rfl⟩, -⟩ := hu φ hφ
    rcases eq_id_or_eq (RootedMorphisms.isRigid_of_isReductive hH _) hσ hne hχ with rfl | rfl
    · exact Or.inl (Subtype.ext (Category.comp_id _))
    · exact Or.inr rfl

end Curve

end LanglandsStatement.RootedGrassmannianPoint

end
