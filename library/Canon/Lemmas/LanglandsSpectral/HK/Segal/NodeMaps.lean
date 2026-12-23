import Canon.Lemmas.LanglandsSpectral.HK.Segal.MorphismsFromCuts

/-!
# Maps of bundles at single nodes

A map of bundles at a node over a map of operations agrees with one at a node to which it
restricts when they commute with restriction.  Given morphisms to a part from two chains, the
second over an isomorphism of algebras, one map at the lift of each node of the part carries the
second morphism to the first; these agree with each other, and with those of a further part.

## Main definitions

* `LanglandsSpectral.NodeMap`, `LanglandsSpectral.Agree`
* `LanglandsSpectral.IsCarried`

## Main results

* `LanglandsSpectral.exists_isCarried`
* `LanglandsSpectral.IsCarried.comp`, `LanglandsSpectral.IsCarried.of_comp`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement
open AlgebraicGeometry.SchemeTorsor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsSpectral

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A B P E : GlobalChain.{u, w} X (hopfGroup k H)}
  {o : A.operation ⟶ B.operation} {φ : A.algebra ⟶ B.algebra}
  {hp : ∀ i, B.points i = testHom φ ≫ A.points (ModuleOperation.labelMap o i)}

/-- A map of the bundles at a node and at its lift. -/
abbrev NodeMap (o : A.operation ⟶ B.operation) (φ : A.algebra ⟶ B.algebra)
    (hp : ∀ i, B.points i = testHom φ ≫ A.points (ModuleOperation.labelMap o i))
    (n : GlobalNode B.operation) : Type u :=
  MapOver (GlobalChain.liftDomain o φ hp n) (B.torsor n) (A.torsor (n.lift o))

/-- Two maps at nodes commute with restriction. -/
def Agree {n n' : GlobalNode B.operation} (h : n ≤ n') (t : NodeMap o φ hp n)
    (t' : NodeMap o φ hp n') : Prop :=
  (B.restrict h).hom ≫ t.hom = t'.hom ≫ (A.restrict (GlobalNode.lift_monotone o h)).hom

omit [IsAlgClosed k] in
/-- Agreement is transitive. -/
theorem Agree.trans {n n' n'' : GlobalNode B.operation} {h : n ≤ n'} {h' : n' ≤ n''}
    {t : NodeMap o φ hp n} {t' : NodeMap o φ hp n'} {t'' : NodeMap o φ hp n''}
    (e : Agree h t t') (e' : Agree h' t' t'') : Agree (h.trans h') t t'' := by
  show (B.restrict (h.trans h')).hom ≫ t.hom = t''.hom ≫ _
  rw [← B.restrict_trans h h', Category.assoc, e, ← Category.assoc, e', Category.assoc,
    A.restrict_trans]

/-- Agreement with a map at a node further on passes back. -/
theorem Agree.of_trans {n n' n'' : GlobalNode B.operation} {h : n ≤ n'} {h' : n' ≤ n''}
    {t : NodeMap o φ hp n} {t' : NodeMap o φ hp n'} {t'' : NodeMap o φ hp n''}
    (e : Agree (h.trans h') t t'') (e' : Agree h' t' t'') : Agree h t t' := by
  refine congrArg MapOver.hom (mapOver_eq_of_restrictDomain B.points h' (B.restrict h')
    (m := (B.restrict h).compOver t (restrictDomain_liftDomain o φ hp h))
    (m' := t'.compOver (A.restrict (GlobalNode.lift_monotone o h)) rfl) ?_)
  show _ ≫ _ ≫ _ = _ ≫ _ ≫ _
  rw [← Category.assoc, B.restrict_trans, e, ← Category.assoc (B.restrict h').hom, e',
    Category.assoc, A.restrict_trans]

omit [IsAlgClosed k] in
/-- A map at a node gives one at every node to which it restricts. -/
theorem exists_agree {n n' : GlobalNode B.operation} (h : n ≤ n') (t : NodeMap o φ hp n) :
    ∃ t' : NodeMap o φ hp n', Agree h t t' :=
  ⟨(A.restrict (GlobalNode.lift_monotone o h)).lift
    ((B.restrict h).compOver t (restrictDomain_liftDomain o φ hp h))
    (GlobalChain.liftDomain o φ hp n') rfl,
    (MapOver.lift_hom_fst (A.restrict (GlobalNode.lift_monotone o h))
      ((B.restrict h).compOver t (restrictDomain_liftDomain o φ hp h))
      (GlobalChain.liftDomain o φ hp n') rfl).symm⟩

omit [IsAlgClosed k] in
/-- Where restriction keeps the punctured points, a map at the smaller node gives one at the
larger. -/
theorem exists_agree_of_subset {n n' : GlobalNode B.operation} (h : n ≤ n')
    (hs : n'.puncturedPoints B.points ⊆ n.puncturedPoints B.points) (t' : NodeMap o φ hp n') :
    ∃ t : NodeMap o φ hp n, Agree h t t' := by
  have hi := isIso_restrictDomain (x := B.points) h hs
  have hi' := isIso_restrict_hom (A := B) h hs
  refine ⟨(((B.restrict h).lift (MapOver.idMap (B.torsor n) rfl)
    (inv (GlobalNode.restrictDomain B.points h)) (IsIso.inv_hom_id _)).compOver
      (t'.compOver (A.restrict (GlobalNode.lift_monotone o h)) rfl) ?_), ?_⟩
  · rw [← restrictDomain_liftDomain o φ hp h, IsIso.inv_hom_id_assoc]
  · show (B.restrict h).hom ≫ _ ≫ t'.hom ≫ _ = _
    have e := MapOver.lift_hom_fst (B.restrict h) (MapOver.idMap (B.torsor n) rfl)
      (inv (GlobalNode.restrictDomain B.points h)) (IsIso.inv_hom_id _)
    rw [MapOver.idMap_hom] at e
    rw [IsIso.eq_inv_of_inv_hom_id e, IsIso.hom_inv_id_assoc]

section Carried

variable (u : A ⟶ P) (u' : B ⟶ P)

/-- A map at the lift of a node of a part carries one morphism to the part to the other. -/
def IsCarried (ho : o ≫ GlobalChain.Hom.operation u' = GlobalChain.Hom.operation u)
    (e : GlobalNode P.operation)
    (t : NodeMap o φ hp (e.lift (GlobalChain.Hom.operation u'))) : Prop :=
  (GlobalChain.Hom.torsor u' e).hom ≫ t.hom ≫
      (A.restrict (n := e.lift (GlobalChain.Hom.operation u))
        (by rw [← ho, GlobalNode.lift_comp])).hom = (GlobalChain.Hom.torsor u e).hom

variable {u u'} {ho : o ≫ GlobalChain.Hom.operation u' = GlobalChain.Hom.operation u}

omit [IsAlgClosed k] in
/-- One map carries it. -/
theorem exists_isCarried [IsIso (GlobalChain.Hom.map u')]
    (hm : φ ≫ GlobalChain.Hom.map u' = GlobalChain.Hom.map u) (e : GlobalNode P.operation) :
    ∃ t : NodeMap o φ hp (e.lift (GlobalChain.Hom.operation u')),
      IsCarried u u' ho e t := by
  have hi := isIso_liftDomain (GlobalChain.Hom.operation u') (GlobalChain.Hom.map u')
    (GlobalChain.Hom.points_eq u') e
  have hi' := isIso_torsor_hom u' e
  let r := A.restrict (n := (e.lift (GlobalChain.Hom.operation u')).lift o)
    (n' := e.lift (GlobalChain.Hom.operation u)) (by rw [← ho, GlobalNode.lift_comp])
  let v := (GlobalChain.Hom.torsor u' e).lift (MapOver.idMap (B.torsor _) rfl)
    (inv (GlobalChain.liftDomain (GlobalChain.Hom.operation u') (GlobalChain.Hom.map u')
      (GlobalChain.Hom.points_eq u') e)) (IsIso.inv_hom_id _)
  refine ⟨v.compOver ((GlobalChain.Hom.torsor u e).compOver r rfl) ?_, ?_⟩
  · rw [IsIso.inv_comp_eq]
    refine graphsComplement.hom_ext ?_
    simp only [GlobalNode.restrictDomain, GlobalChain.liftDomain, Category.assoc,
      GlobalNode.domainHom_ι, reassoc_of% GlobalNode.domainHom_ι]
    simp [testHom, ← hm]
  · have e' := MapOver.lift_hom_fst (GlobalChain.Hom.torsor u' e)
      (MapOver.idMap (B.torsor _) rfl) _ (IsIso.inv_hom_id _)
    rw [MapOver.idMap_hom] at e'
    show _ ≫ (v.hom ≫ (GlobalChain.Hom.torsor u e).hom ≫ r.hom) ≫ _ = _
    rw [show v.hom = inv (GlobalChain.Hom.torsor u' e).hom from IsIso.eq_inv_of_inv_hom_id e',
      Category.assoc, IsIso.hom_inv_id_assoc, Category.assoc, A.restrict_trans]
    exact GlobalChain.comp_restrict_self _ _

omit [IsAlgClosed k] in
/-- Only one does. -/
theorem IsCarried.unique [IsIso (GlobalChain.Hom.map u')] {e : GlobalNode P.operation}
    {t t' : NodeMap o φ hp (e.lift (GlobalChain.Hom.operation u'))}
    (h : IsCarried u u' ho e t) (h' : IsCarried u u' ho e t') : t = t' := by
  have := isIso_torsor_hom u' e
  have hle : (e.lift (GlobalChain.Hom.operation u')).lift o ≤
      e.lift (GlobalChain.Hom.operation u) := by rw [← ho, GlobalNode.lift_comp]
  have hle' : e.lift (GlobalChain.Hom.operation u) ≤
      (e.lift (GlobalChain.Hom.operation u')).lift o := by rw [← ho, GlobalNode.lift_comp]
  have key : ∀ s : NodeMap o φ hp (e.lift (GlobalChain.Hom.operation u')),
      IsCarried u u' ho e s → (GlobalChain.Hom.torsor u' e).hom ≫ s.hom =
        (GlobalChain.Hom.torsor u e).hom ≫ (A.restrict hle).hom := fun s hs => by
    rw [← hs, Category.assoc, Category.assoc, A.restrict_trans]
    exact congrArg (_ ≫ ·) (GlobalChain.comp_restrict_self _ _).symm
  exact MapOver.ext ((cancel_epi (GlobalChain.Hom.torsor u' e).hom).1
    ((key t h).trans (key t' h').symm))

omit [IsAlgClosed k] in
/-- The maps carried at two nodes agree. -/
theorem IsCarried.agree [IsIso (GlobalChain.Hom.map u')] {e e' : GlobalNode P.operation}
    (hle : e ≤ e') {t : NodeMap o φ hp (e.lift (GlobalChain.Hom.operation u'))}
    {t' : NodeMap o φ hp (e'.lift (GlobalChain.Hom.operation u'))}
    (h : IsCarried u u' ho e t) (h' : IsCarried u u' ho e' t') :
    Agree (GlobalNode.lift_monotone (GlobalChain.Hom.operation u') hle) t t' := by
  have := isIso_torsor_hom u' e'
  have hl : ∀ n : GlobalNode P.operation, (n.lift (GlobalChain.Hom.operation u')).lift o ≤
      n.lift (GlobalChain.Hom.operation u) := fun n => by rw [← ho, GlobalNode.lift_comp]
  have key : ∀ (n : GlobalNode P.operation)
      (s : NodeMap o φ hp (n.lift (GlobalChain.Hom.operation u'))),
      IsCarried u u' ho n s → (GlobalChain.Hom.torsor u' n).hom ≫ s.hom =
        (GlobalChain.Hom.torsor u n).hom ≫ (A.restrict (hl n)).hom := fun n s hs => by
    rw [← hs, Category.assoc, Category.assoc, A.restrict_trans]
    exact congrArg (_ ≫ ·) (GlobalChain.comp_restrict_self _ _).symm
  refine (cancel_epi (GlobalChain.Hom.torsor u' e').hom).1 ?_
  rw [← Category.assoc, ← GlobalChain.Hom.naturality u' hle, Category.assoc, key e t h,
    ← Category.assoc, GlobalChain.Hom.naturality u hle, ← Category.assoc, key e' t' h',
    Category.assoc, Category.assoc, A.restrict_trans, A.restrict_trans]

variable {p : P ⟶ E}
  {ho' : o ≫ GlobalChain.Hom.operation (u' ≫ p) = GlobalChain.Hom.operation (u ≫ p)}
  {e : GlobalNode E.operation}
  {t : NodeMap o φ hp ((e.lift (GlobalChain.Hom.operation p)).lift
    (GlobalChain.Hom.operation u'))}
  {t' : NodeMap o φ hp (e.lift (GlobalChain.Hom.operation (u' ≫ p)))}
  {hle : e.lift (GlobalChain.Hom.operation (u' ≫ p)) ≤
    (e.lift (GlobalChain.Hom.operation p)).lift (GlobalChain.Hom.operation u')}

omit [IsAlgClosed k] in
/-- What is carried to a part is carried to its parts. -/
theorem IsCarried.comp (h : IsCarried u u' ho (e.lift (GlobalChain.Hom.operation p)) t)
    (ha : Agree hle t' t) : IsCarried (u ≫ p) (u' ≫ p) ho' e t' := by
  show ((((GlobalChain.Hom.torsor p e).hom ≫
      (GlobalChain.Hom.torsor u' (e.lift (GlobalChain.Hom.operation p))).hom) ≫
        (B.restrict hle).hom) ≫ t'.hom ≫ _) =
    ((GlobalChain.Hom.torsor p e).hom ≫ (GlobalChain.Hom.torsor u _).hom) ≫ _
  rw [Category.assoc, ← Category.assoc (B.restrict hle).hom, ha, ← h]
  simp only [Category.assoc, A.restrict_trans]

omit [IsAlgClosed k] in
/-- What is carried to the parts of a part along an isomorphism of algebras is carried to it. -/
theorem IsCarried.of_comp [IsIso (GlobalChain.Hom.map u')] [IsIso (GlobalChain.Hom.map p)]
    (hm : φ ≫ GlobalChain.Hom.map u' = GlobalChain.Hom.map u)
    (h : IsCarried (u ≫ p) (u' ≫ p) ho' e t') (ha : Agree hle t' t) :
    IsCarried u u' ho (e.lift (GlobalChain.Hom.operation p)) t := by
  obtain ⟨s, hs⟩ := exists_isCarried (o := o) (φ := φ) (hp := hp) (ho := ho) hm
    (e.lift (GlobalChain.Hom.operation p))
  have : IsIso (GlobalChain.Hom.map (u' ≫ p)) := inferInstanceAs (IsIso
    (GlobalChain.Hom.map u' ≫ GlobalChain.Hom.map p))
  have hle' : (e.lift (GlobalChain.Hom.operation p)).lift (GlobalChain.Hom.operation u') ≤
      e.lift (GlobalChain.Hom.operation (u' ≫ p)) := (GlobalNode.lift_comp _ _ e).ge
  obtain ⟨s', hs'⟩ := exists_agree_of_subset (o := o) (φ := φ) (hp := hp) hle
    (by rw [show e.lift (GlobalChain.Hom.operation (u' ≫ p)) = _ from GlobalNode.lift_comp _ _ e]) s
  obtain rfl : t' = s' := h.unique (hs.comp hs')
  have := isIso_restrict_hom (A := A) (GlobalNode.lift_monotone o hle)
    (by rw [show e.lift (GlobalChain.Hom.operation (u' ≫ p)) = _ from GlobalNode.lift_comp _ _ e])
  obtain rfl : t = s := by
    refine MapOver.ext ((cancel_mono
      (A.restrict (GlobalNode.lift_monotone o hle)).hom).1 (ha.symm.trans hs'))
  exact hs

end Carried

end LanglandsSpectral

end
