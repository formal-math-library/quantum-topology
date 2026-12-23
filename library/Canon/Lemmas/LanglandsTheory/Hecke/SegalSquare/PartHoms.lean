import Canon.Lemmas.LanglandsTheory.Hecke.Segal.CrossGlue
import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.PartAgreement

/-!
# Morphisms of chains on the curve from compatible morphisms to parts

Let a chain map along isomorphisms of algebras to an outer part, to a part with the module as
output and to parts with colours as outputs, so that each of its cuts comes from one of the latter.
A morphism to it is determined by its composite to the outer part, and compatible morphisms to all
parts come from one.

## Main results

* `LanglandsTheory.SegalSquare.hom_eq_of_comp_eq`
* `LanglandsTheory.SegalSquare.exists_hom_to_parts`
-/

noncomputable section

universe u w v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.SegalSquare

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A B P Q E : GlobalChain.{u, w} X (hopfGroup k H)}

omit [IsAlgClosed k] in
/-- Equal morphisms send the bundle of a node to one bundle. -/
theorem torsor_hom_congr {f g : A ⟶ P} (e : f = g) (n : GlobalNode P.operation)
    {z : GlobalNode A.operation} (hz : z ≤ n.lift (GlobalChain.Hom.operation f))
    (hz' : z ≤ n.lift (GlobalChain.Hom.operation g)) :
    (GlobalChain.Hom.torsor f n).hom ≫ (A.restrict hz).hom =
      (GlobalChain.Hom.torsor g n).hom ≫ (A.restrict hz').hom := by
  subst e
  rfl

/-- **A morphism is determined by its composite to a part, if all labels are punctured at the lift
of the node of the part with all of them punctured.** -/
theorem hom_eq_of_comp_eq (u' : B ⟶ P) [IsIso (GlobalChain.Hom.map u')]
    (hu0 : ((wholeNode P.operation).lift (GlobalChain.Hom.operation u')).punctured = Set.univ)
    {h h' : A ⟶ B} (ho : GlobalChain.Hom.operation h = GlobalChain.Hom.operation h')
    (hm : GlobalChain.Hom.map h = GlobalChain.Hom.map h') (he : h ≫ u' = h' ≫ u') : h = h' := by
  refine globalHom_ext ho hm ?_
  let n := (wholeNode P.operation).lift (GlobalChain.Hom.operation u')
  have hn : wholeNode B.operation ≤ n := le_of_punctured_eq_univ _ hu0
  have hz : n.lift (GlobalChain.Hom.operation h') ≤ n.lift (GlobalChain.Hom.operation h) :=
    (congrArg n.lift ho).ge
  have := isIso_torsor_hom u' (wholeNode P.operation)
  have key : (GlobalChain.Hom.torsor h n).hom ≫ (A.restrict hz).hom =
      (GlobalChain.Hom.torsor h' n).hom := by
    have e := torsor_hom_congr he (wholeNode P.operation)
      (hz.trans (GlobalNode.lift_comp _ _ _).ge) (GlobalNode.lift_comp _ _ _).ge
    change (((GlobalChain.Hom.torsor u' _).hom ≫ (GlobalChain.Hom.torsor h n).hom) ≫ _) ≫ _ =
      (((GlobalChain.Hom.torsor u' _).hom ≫ (GlobalChain.Hom.torsor h' n).hom) ≫ _) ≫ _ at e
    simp only [Category.assoc, A.restrict_trans] at e
    exact ((cancel_epi (GlobalChain.Hom.torsor u' (wholeNode P.operation)).hom).1 e).trans
      (GlobalChain.comp_restrict_self _ _)
  have := mono_restrict A
    (GlobalNode.lift_monotone (GlobalChain.Hom.operation h') (le_wholeNode n))
    (GlobalNode.lift_monotone (GlobalChain.Hom.operation h') hn)
  refine (cancel_mono (A.restrict
    (GlobalNode.lift_monotone (GlobalChain.Hom.operation h') (le_wholeNode n))).hom).1 ?_
  rw [← GlobalChain.Hom.naturality h' (le_wholeNode n), ← key, Category.assoc, A.restrict_trans,
    ← Category.assoc (B.restrict (le_wholeNode n)).hom, GlobalChain.Hom.naturality h,
    Category.assoc, A.restrict_trans]

/-- A morphism has at a node any map that agrees with its map off all labels. -/
theorem torsor_eq_of_agree_top (h : A ⟶ B) (n : GlobalNode B.operation)
    (t : NodeMap (GlobalChain.Hom.operation h) (GlobalChain.Hom.map h)
      (GlobalChain.Hom.points_eq h) n)
    (ht : Agree (le_wholeNode n) t (GlobalChain.Hom.torsor h (wholeNode B.operation))) :
    GlobalChain.Hom.torsor h n = t :=
  mapOver_eq_of_restrictDomain B.points (le_wholeNode n) (B.restrict (le_wholeNode n))
    ((GlobalChain.Hom.naturality h (le_wholeNode n)).trans ht.symm)

/-- A morphism whose map off all labels carries one to a part composes to it. -/
theorem comp_eq_of_isCarried {h : A ⟶ B} {u' : B ⟶ P} {u : A ⟶ P}
    (ho : GlobalChain.Hom.operation h ≫ GlobalChain.Hom.operation u' =
      GlobalChain.Hom.operation u)
    (hm : GlobalChain.Hom.map h ≫ GlobalChain.Hom.map u' = GlobalChain.Hom.map u)
    (hc : IsCarried u u' ho (wholeNode P.operation)
      (hp := GlobalChain.Hom.points_eq h) (GlobalChain.Hom.torsor h _)) :
    h ≫ u' = u := by
  refine globalHom_ext ho hm ?_
  rw [← hc]
  show (((GlobalChain.Hom.torsor u' _).hom ≫ _) ≫ _) ≫ _ = _
  simp only [Category.assoc, A.restrict_trans]

omit [IsAlgClosed k] in
/-- Maps to a chain on discs equal at a node are equal at a node with the same restrictions. -/
theorem restriction_eq_of_node {B₁ : ColourChain.{u, w} X (hopfGroup k H)} {f g : CrossChain A B₁}
    {m n : ChainNode B₁.chain.operation} (h : m ≤ n) (h' : n ≤ m)
    (hm : m.support.Nonempty) (hn : n.support.Nonempty)
    (hl : ∀ i, g.operation.lift (B₁.node i) ≤ f.operation.lift (B₁.node i))
    (e : (f.restriction m).torsor.hom ≫ (A.restrict (hl m)).hom = (g.restriction m).torsor.hom) :
    (f.restriction n).torsor.hom ≫ (A.restrict (hl n)).hom = (g.restriction n).torsor.hom := by
  have hmn := g.operation.lift_mono (B₁.node_mono h) (B₁.node_support_nonempty hn)
  have := mono_restrict A hmn (g.operation.lift_mono (B₁.node_mono h')
    (B₁.node_support_nonempty hm))
  refine (cancel_mono (A.restrict hmn).hom).1 ?_
  rw [← g.naturality h hn, ← e, ← Category.assoc (B₁.chain.restrict h).hom, f.naturality h hn,
    Category.assoc, Category.assoc, A.restrict_trans, A.restrict_trans]

/-- A morphism composes to a map to discs as soon as it does so at one node with all labels
punctured. -/
theorem precomp_eq_of_restriction {B₀ : ColourChain.{u, w} X (hopfGroup k H)} (h : A ⟶ B)
    (v' : CrossChain B B₀) (v : CrossChain A B₀)
    (ho : v'.operation.precomp (GlobalChain.Hom.operation h) = v.operation)
    (hm : GlobalChain.Hom.map h ≫ v'.map = v.map) {e : ChainNode B₀.chain.operation}
    (he : e.punctured = Set.univ)
    (t : NodeMap (GlobalChain.Hom.operation h) (GlobalChain.Hom.map h)
      (GlobalChain.Hom.points_eq h) (v'.operation.lift (B₀.node e)))
    (ht : GlobalChain.Hom.torsor h (v'.operation.lift (B₀.node e)) = t)
    (hcd : ∀ hle, (v'.restriction e).torsor.hom ≫ t.hom =
      (v.restriction e).torsor.hom ≫ (A.restrict hle).hom) :
    v'.precomp h = v := by
  have hes : e.support = Set.univ := Set.univ_subset_iff.1 (he ▸ e.punctured_subset)
  refine Segal.crossChain_ext_puncNode e.isHecke ho hm (restriction_eq_of_node (m := e)
    (n := Segal.puncNode e.isHecke) (chainNode_le_of_punctured_eq_univ e hes rfl)
    (chainNode_le_of_punctured_eq_univ _ rfl he) (hes ▸ Segal.nonempty_univ B₀)
    (Segal.nonempty_univ B₀) (fun i => (congrArg (fun f => CrossMap.lift f (B₀.node i)) ho).ge) ?_)
  show (((v'.restriction e).torsor.hom ≫ (GlobalChain.Hom.torsor h _).hom) ≫ _) ≫ _ = _
  rw [ht, hcd ((v'.operation.lift_precomp (GlobalChain.Hom.operation h) (B₀.node e)).symm.trans
    (congrArg (fun f => CrossMap.lift f (B₀.node e)) ho)).le]
  simp only [Category.assoc, A.restrict_trans]
  exact GlobalChain.comp_restrict_self _ _

variable {ι : Type v} {B₀ E₀ : ι → ColourChain.{u, w} X (hopfGroup k H)}
  {u' : B ⟶ P} [IsIso (GlobalChain.Hom.map u')] {v' : B ⟶ Q} [IsIso (GlobalChain.Hom.map v')]
  {pE : P ⟶ E} {qE : Q ⟶ E} [IsIso (GlobalChain.Hom.map qE)]
  {vc' : ∀ b, CrossChain B (B₀ b)} [∀ b, IsIso (vc' b).map]
  {pc : ∀ b, CrossChain P (E₀ b)} {qc : ∀ b, B₀ b ⟶ E₀ b}
  [∀ b, IsIso (ChainPoint.Hom.map (ColourChain.Hom.chain (qc b)))]
  {nc : ∀ b, ChainNode (E₀ b).chain.operation}

/-- **Compatible morphisms to all parts come from a morphism.** -/
theorem exists_hom_to_parts
    (hq0 : ((wholeNode E.operation).lift (GlobalChain.Hom.operation qE)).punctured = Set.univ)
    (hnc : ∀ b, ((nc b).lift
      (ChainPoint.Hom.operation (ColourChain.Hom.chain (qc b)))).punctured = Set.univ)
    (sq' : u' ≫ pE = v' ≫ qE) (sqc' : ∀ b, (pc b).precomp u' = (vc' b).postcomp (qc b))
    (hcuts : ∀ c : GlobalNode B.operation, c.punctured = ∅ →
      (∃ d : GlobalNode Q.operation, c = d.lift (GlobalChain.Hom.operation v')) ∨
        ∃ b, ∃ m : ChainNode (B₀ b).chain.operation, m.support = Set.univ ∧ m.punctured = ∅ ∧
          c = (vc' b).operation.lift ((B₀ b).node m))
    (o : A.operation ⟶ B.operation) (φ : A.algebra ⟶ B.algebra)
    (hp : ∀ i, B.points i = testHom φ ≫ A.points (ModuleOperation.labelMap o i))
    {u : A ⟶ P} {v : A ⟶ Q} {vc : ∀ b, CrossChain A (B₀ b)}
    (hu : o ≫ GlobalChain.Hom.operation u' = GlobalChain.Hom.operation u)
    (hv : o ≫ GlobalChain.Hom.operation v' = GlobalChain.Hom.operation v)
    (hvc : ∀ b, (vc' b).operation.precomp o = (vc b).operation)
    (hmu : φ ≫ GlobalChain.Hom.map u' = GlobalChain.Hom.map u)
    (hmv : φ ≫ GlobalChain.Hom.map v' = GlobalChain.Hom.map v)
    (hmc : ∀ b, φ ≫ (vc' b).map = (vc b).map)
    (sq : u ≫ pE = v ≫ qE) (sqc : ∀ b, (pc b).precomp u = (vc b).postcomp (qc b)) :
    ∃ h : A ⟶ B, GlobalChain.Hom.operation h = o ∧ GlobalChain.Hom.map h = φ ∧ h ≫ u' = u ∧
      h ≫ v' = v ∧ ∀ b, (vc' b).precomp h = vc b := by
  obtain ⟨t₀, ht₀⟩ := exists_isCarried (o := o) (φ := φ) (hp := hp) (ho := hu) hmu
    (wholeNode P.operation)
  obtain ⟨top, htop₀⟩ := exists_agree (le_wholeNode _) t₀
  have htop : ∀ e t, IsCarried u u' hu e t → Agree (le_wholeNode _) t top :=
    fun e t ht => (ht.agree (le_wholeNode e) ht₀).trans htop₀
  have hq : ∀ c, c ≤ (wholeNode E.operation).lift (GlobalChain.Hom.operation qE) :=
    fun c => le_of_punctured_eq_univ c hq0
  choose td htd hcd using fun b =>
    exists_agree_punctured hmu htop (sqc b) (sqc' b) (hvc b) (nc b)
  obtain ⟨h, rfl, rfl, htor⟩ := exists_torsor_of_cuts o φ hp top fun c hc => by
    rcases hcuts c hc with ⟨d, rfl⟩ | ⟨b, m, hms, hm, rfl⟩
    · obtain ⟨t, -, ht⟩ := exists_agree_inner hmu htop (hv := hv) hmv sq sq'
        (wholeNode E.operation) (hq d)
      exact ⟨t, ht⟩
    · exact exists_agree_cut (vc b) (vc' b) (hmc b) hms hm (hnc b) (hvc b) (htd b) (hcd b)
  have htw : GlobalChain.Hom.torsor h (wholeNode B.operation) = top :=
    MapOver.ext ((GlobalChain.comp_restrict_self _ _).symm.trans htor)
  subst htw
  refine ⟨h, rfl, rfl, comp_eq_of_isCarried hu hmu ?_, comp_eq_of_isCarried hv hmv ?_,
    fun b => precomp_eq_of_restriction h _ _ (hvc b) (hmc b) (hnc b) (td b)
      (torsor_eq_of_agree_top h _ _ (htd b)) (hcd b)⟩
  · rw [torsor_eq_of_agree_top h _ _ htop₀]
    exact ht₀
  · obtain ⟨t, ht, ht'⟩ := exists_agree_inner hmu htop (hv := hv) hmv sq sq'
      (wholeNode E.operation) (hq (wholeNode Q.operation))
    rw [torsor_eq_of_agree_top h _ _ ht']
    exact ht

end LanglandsTheory.SegalSquare

end
