import Canon.Lemmas.LanglandsTheory.Spherical.NodeMaps
import Canon.Lemmas.LanglandsTheory.Spherical.SectionMaps
import Canon.Lemmas.LanglandsTheory.Tori.PositionBaseChange
import Canon.Lemmas.LanglandsTheory.UnitLocus.CutOut
import Canon.Lemmas.LanglandsTheory.UnitLocus.Nodes

/-!
# Points of trivial modification over the same points have isomorphic chains

A chain with a trivialisation of its first bundle that extends over the points has sections at
the start, at the end and off the points that restrict to one another.  So two such chains are
related, over any map of algebras carrying the points to the points, by a morphism that takes the
trivialisation to the trivialisation: the unit locus is the space of tuples up to the roots.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main results

* `LanglandsTheory.UnitLocus.exists_chainHom_of_sectionExtends`: the morphism from sections.
* `LanglandsTheory.UnitLocus.exists_chainHom_of_isTrivialModification`: the morphism of chains.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  FactorisationOperation

namespace LanglandsTheory.UnitLocus

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

omit [Algebra.FiniteType k H] in
/-- An extending section still extends at equal nodes. -/
theorem SectionExtends.of_eq {A : ChainPoint.{u, w} X (hopfGroup k H)}
    {n₀ n₁ m n₀' n₁' m' : ChainNode A.operation} {h₀ : n₀ ≤ m} {h₁ : n₁ ≤ m}
    {σ : testScheme (PuncturedDiscData.functionsFunctor.obj (n₀.disc A.points)) ⟶
      (A.torsor n₀).tot}
    (hσ : SectionExtends A h₀ h₁ σ) (e₀ : n₀' = n₀) (e₁ : n₁' = n₁) (e : m' = m)
    (h₀' : n₀' ≤ m') (h₁' : n₁' ≤ m') :
    SectionExtends A h₀' h₁'
      (functionsTestHom X (ChainNode.discHom A.disjoint e₀.ge) ≫ σ ≫
        (A.restrict e₀.le).hom) := by
  subst e₀ e₁ e
  rw [show (A.restrict _).hom = 𝟙 _ from A.restrict_refl _, Category.comp_id,
    show functionsTestHom X (ChainNode.discHom A.disjoint _) = 𝟙 _ from
      (ChainPoint.functionsTestHom_congr (g := 𝟙 _) rfl).trans (by
        rw [functionsTestHom, CategoryTheory.Functor.map_id, PuncturedDiscData.testHom_id]),
    Category.id_comp]
  exact hσ

section Chains

variable {A B : ChainPoint.{u, w} X (hopfGroup k H)} {o : A.operation ⟶ B.operation}
  {g : A.algebra ⟶ B.algebra}
  {hp : ∀ i, B.points i = testHom g ≫ A.points (labelMap o i)}

omit [Algebra.FiniteType k H] in
/-- Maps of bundles that take compatible sections to compatible sections commute with
restriction. -/
theorem restrict_comm_of_sections {n m : ChainNode B.operation} (h : n ≤ m)
    {θn : SchemeTorsor.MapOver (functionsTestHom X (ChainPoint.liftDiscHom o g hp n))
      (B.torsor n) (A.torsor (n.lift o))}
    {θm : SchemeTorsor.MapOver (functionsTestHom X (ChainPoint.liftDiscHom o g hp m))
      (B.torsor m) (A.torsor (m.lift o))}
    {σB : testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc B.points)) ⟶
      (B.torsor n).tot}
    {τB : testScheme (PuncturedDiscData.functionsFunctor.obj (m.disc B.points)) ⟶
      (B.torsor m).tot}
    {σA : testScheme (PuncturedDiscData.functionsFunctor.obj ((n.lift o).disc A.points)) ⟶
      (A.torsor (n.lift o)).tot}
    {τA : testScheme (PuncturedDiscData.functionsFunctor.obj ((m.lift o).disc A.points)) ⟶
      (A.torsor (m.lift o)).tot}
    (hτ : τB ≫ (B.torsor m).proj = 𝟙 _)
    (hn : σB ≫ θn.hom = functionsTestHom X (ChainPoint.liftDiscHom o g hp n) ≫ σA)
    (hm : τB ≫ θm.hom = functionsTestHom X (ChainPoint.liftDiscHom o g hp m) ≫ τA)
    (hB : τB ≫ (B.restrict h).hom = functionsTestHom X (ChainNode.discHom B.disjoint h) ≫ σB)
    (hA : τA ≫ (A.restrict (ChainNode.lift_monotone o h)).hom =
      functionsTestHom X (ChainNode.discHom A.disjoint (ChainNode.lift_monotone o h)) ≫ σA) :
    θm.hom ≫ (A.restrict (ChainNode.lift_monotone o h)).hom = (B.restrict h).hom ≫ θn.hom := by
  have := mapOver_ext_of_section
    (m := θm.compOver (A.restrict (ChainNode.lift_monotone o h)) rfl)
    (m' := (B.restrict h).compOver θn (functionsTestHom_lift_square h).symm) τB hτ ?_
  · exact congrArg SchemeTorsor.MapOver.hom this
  change τB ≫ θm.hom ≫ _ = τB ≫ (B.restrict h).hom ≫ θn.hom
  rw [← Category.assoc, hm, Category.assoc, hA, ← Category.assoc,
    functionsTestHom_lift_square h, ← Category.assoc τB, hB, Category.assoc, Category.assoc, hn]

omit [Algebra.FiniteType k H] in
/-- **A morphism of chains from extending sections**: two sections that extend have a morphism of
chains taking the one to the other. -/
theorem exists_chainHom_of_sectionExtends {N₀ N₁ N : ChainNode B.operation} (h₀ : N₀ ≤ N)
    (h₁ : N₁ ≤ N) (hcover : ∀ n, N₀ ≤ n ∨ N₁ ≤ n) (hboth : ∀ n, N₀ ≤ n → N₁ ≤ n → N ≤ n)
    {σA : testScheme (PuncturedDiscData.functionsFunctor.obj ((N₀.lift o).disc A.points)) ⟶
      (A.torsor (N₀.lift o)).tot}
    {σB : testScheme (PuncturedDiscData.functionsFunctor.obj (N₀.disc B.points)) ⟶
      (B.torsor N₀).tot}
    (hσA : σA ≫ (A.torsor (N₀.lift o)).proj = 𝟙 _) (hσB : σB ≫ (B.torsor N₀).proj = 𝟙 _)
    (hA : SectionExtends A (ChainNode.lift_monotone o h₀) (ChainNode.lift_monotone o h₁) σA)
    (hB : SectionExtends B h₀ h₁ σB) :
    ∃ f : ChainPoint.Hom A B, f.map = g ∧ ∃ e : f.operation = o,
      σB ≫ (f.torsor N₀).hom ≫
          (A.restrict (congrArg (ChainNode.lift · N₀) e.symm).le).hom =
        functionsTestHom X (ChainPoint.liftDiscHom o g hp N₀) ≫ σA := by
  obtain ⟨sA, FA, hsA, ⟨hFA, hFA₀⟩, hFA₁⟩ := hA
  obtain ⟨sB, FB, hsB, ⟨hFB, hFB₀⟩, hFB₁⟩ := hB
  obtain ⟨θ₀, hθ₀⟩ := exists_mapOver_of_section σB hσB
    (functionsTestHom X (ChainPoint.liftDiscHom o g hp N₀) ≫ σA)
    (by rw [Category.assoc, hσA, Category.comp_id])
  obtain ⟨θ₁, hθ₁⟩ := exists_mapOver_of_section sB hsB
    (functionsTestHom X (ChainPoint.liftDiscHom o g hp N₁) ≫ sA)
    (by rw [Category.assoc, hsA, Category.comp_id])
  obtain ⟨θ, hθ⟩ := exists_mapOver_of_section FB hFB
    (functionsTestHom X (ChainPoint.liftDiscHom o g hp N) ≫ FA)
    (by rw [Category.assoc, hFA, Category.comp_id])
  obtain ⟨f, hf, e, e₀, -⟩ := exists_chainHom_of_nodes h₀ h₁ hcover hboth θ₀ θ₁ θ
    (restrict_comm_of_sections h₀ hFB hθ₀ hθ hFB₀ hFA₀)
    (restrict_comm_of_sections h₁ hFB hθ₁ hθ hFB₁ hFA₁)
  exact ⟨f, hf, e, (congrArg (σB ≫ ·) e₀).trans hθ₀⟩

end Chains

/-- **Two points of trivial modification over the same points have isomorphic chains**, by a
morphism over any map of algebras carrying the points to the points, that takes the
trivialisation to the trivialisation. -/
theorem exists_chainHom_of_isTrivialModification {n : ℕ} {A B : RootedGrassmannianPoint k H X n}
    (g : A.point.chain.algebra ⟶ B.point.chain.algebra)
    (hp : ∀ i, B.point.chain.points i = testHom g ≫ A.point.chain.points
      (labelMap (eqToHom (A.operation_eq.trans B.operation_eq.symm)) i))
    (hA : IsTrivialModification A) (hB : IsTrivialModification B) :
    ∃ f : ChainPoint.Hom A.point.chain B.point.chain,
      f.operation = eqToHom (A.operation_eq.trans B.operation_eq.symm) ∧ f.map = g ∧
      B.frame ≫ (ChainPoint.pushTorsor f (L := Set.univ) (L' := Set.univ)
          (n := ChainPoint.startNode A.isHecke) (n' := ChainPoint.startNode B.isHecke)
          (start_le_lift A.isHecke B.isHecke A.not_precedes f.operation)).hom =
        functionsTestHom X (ChainPoint.pushDiscHom f (L := Set.univ) (L' := Set.univ)
          (Set.subset_univ _)) ≫ A.frame := by
  let o := eqToHom (A.operation_eq.trans B.operation_eq.symm)
  obtain ⟨e₀, e₁, e⟩ := lift_nodes_of_eqToHom (f := o)
    (A.operation_eq.trans B.operation_eq.symm) rfl A.isHecke B.isHecke
  have h₀ := startNode_le_offPoints B
  have h₁ := (ChainPoint.endNode B.isHecke).around_le_offPoints
    (Set.univ : Set (Label B.point.chain.operation))
  have hσA : (functionsTestHom X (ChainNode.discHom A.point.chain.disjoint e₀.ge) ≫ A.frame ≫
      (A.point.chain.restrict e₀.le).hom) ≫ (A.point.chain.torsor _).proj = 𝟙 _ := by
    rw [Category.assoc, Category.assoc, (A.point.chain.restrict e₀.le).isPullback.w,
      ← Category.assoc A.frame, A.frame_proj, Category.id_comp]
    refine (ChainPoint.functionsTestHom_comp _ _ (𝟙 _) (Category.id_comp _)).trans ?_
    rw [functionsTestHom, CategoryTheory.Functor.map_id, PuncturedDiscData.testHom_id]
  obtain ⟨f, hf, eo, hf₀⟩ := exists_chainHom_of_sectionExtends (hp := hp) h₀ h₁
    (startNode_or_endNode_le B) (offPoints_le_of_le B) hσA B.frame_proj
    (SectionExtends.of_eq hA e₀ e₁ e _ _) hB
  refine ⟨f, eo, hf, ?_⟩
  have hs : (ChainPoint.startNode A.isHecke).around Set.univ ≤
      ((ChainPoint.startNode B.isHecke).around Set.univ).lift o := e₀.ge
  have h := congrArg (· ≫ (A.point.chain.restrict hs).hom) hf₀
  simp only [Category.assoc, A.point.chain.restrict_trans] at h
  refine h.trans ?_
  rw [show (A.point.chain.restrict _).hom = 𝟙 _ from A.point.chain.restrict_refl _,
    Category.comp_id, ← Category.assoc]
  exact congrArg (· ≫ A.frame) (ChainPoint.functionsTestHom_comp _ _ _
    ((Category.id_comp g).trans hf.symm))

end LanglandsTheory.UnitLocus

end
