import Canon.Lemmas.LanglandsTheory.SegalLocal.CutBundles

/-!
# Morphisms of chains on discs from maps at the cuts

A morphism of chains on discs over given maps of operations and algebras is determined by its map
at a node around all labels with all of them punctured, and maps at the cuts that agree with one
there extend to all nodes.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main definitions

* `LanglandsTheory.Hecke.topNode`: the node around all labels with all of them punctured.

## Main results

* `LanglandsTheory.Hecke.chainHom_ext_top`, `LanglandsTheory.Hecke.exists_chainHom_of_cuts`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open AlgebraicGeometry.SchemeTorsor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Hecke

section Nodes

variable {ρ : FactorisationOperation.{w}}

/-- The node around all labels with all of them punctured and no modification made. -/
@[reducible] def topNode (h : (FactorisationOperation.colour ρ).isHecke = true) : ChainNode ρ where
  support := Set.univ
  punctured := Set.univ
  inputs := ∅
  isHecke := h
  punctured_subset := subset_rfl
  inputs_subset := Set.empty_subset _
  mem_of_precedes _ _ _ hb := hb.elim

/-- A node around all labels restricts to it. -/
theorem le_topNode (h : (FactorisationOperation.colour ρ).isHecke = true) (n : ChainNode ρ)
    (J : Set (FactorisationOperation.Label ρ)) : aroundAll n J ≤ topNode h :=
  ⟨subset_rfl, fun j _ _ => Set.mem_univ j, fun _ _ j _ _ => Set.mem_univ j⟩

end Nodes

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A B : ChainPoint.{u, w} X (hopfGroup k H)}

omit [IsAlgClosed k] in
/-- Restriction commutes with the maps to the discs of lifted nodes. -/
theorem restrict_liftDiscHom (o : A.operation ⟶ B.operation) (φ : A.algebra ⟶ B.algebra)
    (hp : ∀ i, B.points i = testHom φ ≫ A.points (FactorisationOperation.labelMap o i))
    {n n' : ChainNode B.operation} (h : n ≤ n') :
    functionsTestHom X (ChainNode.discHom B.disjoint h) ≫
        functionsTestHom X (ChainPoint.liftDiscHom o φ hp n) =
      functionsTestHom X (ChainPoint.liftDiscHom o φ hp n') ≫
        functionsTestHom X (ChainNode.discHom A.disjoint (ChainNode.lift_monotone o h)) :=
  (ChainPoint.functionsTestHom_comp _ _
    (ChainPoint.liftDiscHom o φ hp n ≫ ChainNode.discHom B.disjoint h) rfl).trans
    (ChainPoint.functionsTestHom_comp _ _ _
      ((Category.id_comp φ).trans (Category.comp_id φ).symm)).symm

/-- Maps out of the bundle at a node around all labels are determined where all are punctured. -/
theorem mapOver_eq_of_topNode {n t : ChainNode B.operation}
    {J : Set (FactorisationOperation.Label B.operation)} (h : aroundAll n J ≤ t)
    (ht : aroundAll t Set.univ = t) {Y : Over (Spec (CommRingCat.of k))}
    {g : testScheme (PuncturedDiscData.functionsFunctor.obj ((aroundAll n J).disc B.points)) ⟶ Y}
    {P : SchemeTorsor (hopfGroup k H) Y} {m m' : MapOver g (B.torsor (aroundAll n J)) P}
    (he : (B.restrict h).hom ≫ m.hom = (B.restrict h).hom ≫ m'.hom) : m = m' := by
  obtain ⟨s, p, i, h₁, h₂, h₃, h₄⟩ := t
  obtain ⟨rfl, rfl⟩ : Set.univ = s ∧ Set.univ = p :=
    ⟨congrArg ChainNode.support ht, congrArg ChainNode.punctured ht⟩
  exact mapOver_eq_of_puncture _ rfl (B.restrict h) he

/-- **A morphism is determined at the node where all labels are punctured.** -/
theorem chainHom_ext_top (h' : (FactorisationOperation.colour B.operation).isHecke = true)
    {f g : ChainPoint.Hom A B} (ho : f.operation = g.operation) (hm : f.map = g.map)
    (ht : (f.torsor (topNode h')).hom ≫
      (A.restrict (n := (topNode h').lift g.operation) (n' := (topNode h').lift f.operation)
        (by rw [ho])).hom = (g.torsor (topNode h')).hom) : f = g := by
  obtain ⟨o, φ, hp, t, hn⟩ := f
  obtain ⟨o', φ', hp', t', hn'⟩ := g
  dsimp only at ho hm
  subst ho hm
  have h0 : (t (topNode h')).hom = (t' (topNode h')).hom :=
    (ChainPoint.comp_restrict_self _ _).symm.trans ht
  refine ChainPoint.Hom.ext' rfl rfl fun n => (ChainPoint.comp_restrict_self _ _).trans
    (congrArg MapOver.hom (MapOver.hom_ext_of_comp
      (A.restrict (ChainNode.lift_monotone o (cut_le n))) ?_))
  have hc : t (aroundAll n ∅) = t' (aroundAll n ∅) :=
    mapOver_eq_of_topNode (le_topNode h' n ∅) rfl (by
      rw [hn (le_topNode h' n ∅), hn' (le_topNode h' n ∅), h0])
  rw [← hn (cut_le n), ← hn' (cut_le n), hc]

/-- **Maps at the cuts that agree where all labels are punctured extend to a morphism.** -/
theorem exists_chainHom_of_cuts (h' : (FactorisationOperation.colour B.operation).isHecke = true)
    (o : A.operation ⟶ B.operation) (φ : A.algebra ⟶ B.algebra)
    (hp : ∀ i, B.points i = testHom φ ≫ A.points (FactorisationOperation.labelMap o i))
    (top : MapOver (functionsTestHom X (ChainPoint.liftDiscHom o φ hp (topNode h')))
      (B.torsor (topNode h')) (A.torsor ((topNode h').lift o)))
    (m : ∀ c, MapOver (functionsTestHom X (ChainPoint.liftDiscHom o φ hp (aroundAll c ∅)))
      (B.torsor (aroundAll c ∅)) (A.torsor ((aroundAll c ∅).lift o)))
    (hm : ∀ c, (B.restrict (le_topNode h' c ∅)).hom ≫ (m c).hom =
      top.hom ≫ (A.restrict (ChainNode.lift_monotone o (le_topNode h' c ∅))).hom) :
    ∃ f : ChainPoint.Hom A B, ∃ ho : f.operation = o, f.map = φ ∧
      (f.torsor (topNode h')).hom ≫
        (A.restrict (n := (topNode h').lift o) (n' := (topNode h').lift f.operation)
          (by rw [ho])).hom = top.hom := by
  -- the map at a node to which a cut restricts
  have key : ∀ (c n : ChainNode B.operation) (h : aroundAll c ∅ ≤ n),
      ∃ t : MapOver (functionsTestHom X (ChainPoint.liftDiscHom o φ hp n)) (B.torsor n)
        (A.torsor (n.lift o)),
        t.hom ≫ (A.restrict (ChainNode.lift_monotone o h)).hom = (B.restrict h).hom ≫ (m c).hom :=
    fun c n h => ⟨(A.restrict (ChainNode.lift_monotone o h)).lift
      ((B.restrict h).compOver (m c) (restrict_liftDiscHom o φ hp h)) _ rfl,
      MapOver.lift_hom_fst _ _ _ _⟩
  choose t ht using key
  have hnat : ∀ {n n' : ChainNode B.operation} (h : n ≤ n'),
      (B.restrict h).hom ≫ (t n n (cut_le n)).hom =
        (t n' n' (cut_le n')).hom ≫ (A.restrict (ChainNode.lift_monotone o h)).hom := by
    intro n n' h
    let M := aroundAll n' (changedLabels n n')
    have ha : aroundAll n ∅ ≤ M := aroundAll_empty_le n subset_rfl
    have hc : aroundAll n' ∅ ≤ M := aroundAll_mono n' (Set.empty_subset _)
    have hb : M ≤ n' := aroundAll_le fun j hj hn => mem_punctured_of_changed h hj hn
    -- at `M` the maps from both cuts agree, as they do where all labels are punctured
    have h₁ : (t n' M hc).hom ≫ (A.restrict (ChainNode.lift_monotone o ha)).hom =
        (B.restrict ha).hom ≫ (m n).hom := by
      refine congrArg MapOver.hom (mapOver_eq_of_topNode (le_topNode h' n' (changedLabels n n')) rfl
        (m := (t n' M hc).compOver (A.restrict (ChainNode.lift_monotone o ha))
          (restrict_liftDiscHom o φ hp ha).symm)
        (m' := (B.restrict ha).compOver (m n) rfl) ?_)
      show (B.restrict _).hom ≫ (t n' M hc).hom ≫ _ = (B.restrict _).hom ≫ (B.restrict ha).hom ≫ _
      have e : (B.restrict (le_topNode h' n' (changedLabels n n'))).hom ≫ (t n' M hc).hom =
          top.hom ≫ (A.restrict
            (ChainNode.lift_monotone o (le_topNode h' n' (changedLabels n n')))).hom := by
        refine hom_comp_eq_of_comp (A.restrict (ChainNode.lift_monotone o hc)) (B.restrict _) _
          (top.compOver (A.restrict _) rfl)
          (restrict_liftDiscHom o φ hp (le_topNode h' n' (changedLabels n n'))) ?_
        show _ = (top.hom ≫ _) ≫ _
        rw [ht, ← Category.assoc, B.restrict_trans, Category.assoc, A.restrict_trans]
        exact hm n'
      rw [← Category.assoc, e, ← Category.assoc, B.restrict_trans, Category.assoc,
        A.restrict_trans]
      exact (hm n).symm
    have h₂ : (B.restrict hb).hom ≫ (t n' M hc).hom =
        (t n' n' (cut_le n')).hom ≫ (A.restrict (ChainNode.lift_monotone o hb)).hom := by
      refine hom_comp_eq_of_comp (A.restrict (ChainNode.lift_monotone o hc)) (B.restrict hb) _
        ((t n' n' (cut_le n')).compOver (A.restrict _) rfl) (restrict_liftDiscHom o φ hp hb) ?_
      show _ = ((t n' n' (cut_le n')).hom ≫ _) ≫ _
      rw [ht, ← Category.assoc, B.restrict_trans, Category.assoc, A.restrict_trans]
      exact (ht n' n' (cut_le n')).symm
    refine hom_comp_eq_of_comp (A.restrict (ChainNode.lift_monotone o (cut_le n))) (B.restrict h)
      (t n n (cut_le n)) ((t n' n' (cut_le n')).compOver (A.restrict _) rfl)
      (restrict_liftDiscHom o φ hp h) ?_
    show _ = ((t n' n' (cut_le n')).hom ≫ _) ≫ _
    rw [ht, ← Category.assoc, B.restrict_trans, Category.assoc, A.restrict_trans,
      ← A.restrict_trans (ChainNode.lift_monotone o ha) (ChainNode.lift_monotone o hb),
      ← Category.assoc (t n' n' (cut_le n')).hom, ← h₂, Category.assoc, h₁, ← Category.assoc,
      B.restrict_trans]
  refine ⟨⟨o, φ, hp, fun n => t n n (cut_le n), hnat⟩, rfl, rfl, ?_⟩
  refine (ChainPoint.comp_restrict_self _ _).trans (congrArg MapOver.hom
    (MapOver.hom_ext_of_comp (A.restrict (ChainNode.lift_monotone o (cut_le (topNode h'))))
      ((ht _ _ _).trans ?_)))
  exact hm (topNode h')

end LanglandsTheory.Hecke
