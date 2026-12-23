import Canon.Lemmas.LanglandsSpectral.HK.Segal.DiscLifts
import Canon.Lemmas.LanglandsSpectral.HK.Segal.DiscPiece
import Canon.Lemmas.LanglandsSpectral.HK.Segal.NodeMaps

/-!
# Maps of bundles at the cuts of the parts

Two chains map to an outer part and to another part, with the same images in a common part of
both.  The maps of bundles carried along the outer part then extend to the cuts of the other
part: along an identification on the whole curve for a part with the module as output, and by
gluing with the disc around the labels for a part with a colour as output.

## Main results

* `LanglandsSpectral.exists_agree_of_part`
* `LanglandsSpectral.exists_agree_of_colourPart`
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
  {A B P Q E : GlobalChain.{u, w} X (hopfGroup k H)}
  {o : A.operation ⟶ B.operation} {φ : A.algebra ⟶ B.algebra}
  {hp : ∀ i, B.points i = testHom φ ≫ A.points (ModuleOperation.labelMap o i)}

omit [IsAlgClosed k] in
/-- Agreement with a map further on passes to a node with the same bundle. -/
theorem Agree.pass {n n' n'' : GlobalNode B.operation} {h : n ≤ n'} {h' : n' ≤ n''}
    (hs : n' ≤ n) {t : NodeMap o φ hp n} {t' : NodeMap o φ hp n'} {t'' : NodeMap o φ hp n''}
    (e : Agree h t t') (e' : Agree (h.trans h') t t'') : Agree h' t' t'' := by
  have : Mono (A.restrict (GlobalNode.lift_monotone o h)).hom := by
    have hid : (A.restrict (GlobalNode.lift_monotone o h)).hom ≫
        (A.restrict (GlobalNode.lift_monotone o hs)).hom = 𝟙 _ :=
      (A.restrict_trans _ _).trans (A.restrict_refl _)
    exact (SplitMono.mk _ hid).mono
  refine (cancel_mono (A.restrict (GlobalNode.lift_monotone o h)).hom).1 ?_
  have e'' : (B.restrict (h.trans h')).hom ≫ t.hom =
      t''.hom ≫ (A.restrict (GlobalNode.lift_monotone o (h.trans h'))).hom := e'
  rw [← B.restrict_trans h h', Category.assoc, e] at e''
  rw [Category.assoc, e'', Category.assoc, A.restrict_trans]

variable {u : A ⟶ P} {u' : B ⟶ P} [IsIso (GlobalChain.Hom.map u')]
  {hu : o ≫ GlobalChain.Hom.operation u' = GlobalChain.Hom.operation u}
  (hmu : φ ≫ GlobalChain.Hom.map u' = GlobalChain.Hom.map u)
  {top : NodeMap o φ hp (wholeNode B.operation)}
  (htop : ∀ e t, IsCarried u u' hu e t → Agree (le_wholeNode _) t top)

omit [IsAlgClosed k] in
include hmu htop in
/-- The maps carried to a part of the outer part agree with that at the whole node. -/
theorem exists_agree_of_comp (pE : P ⟶ E) (e : GlobalNode E.operation) {w : A ⟶ E} {w' : B ⟶ E}
    (sw : u ≫ pE = w) (sw' : u' ≫ pE = w')
    (hw : o ≫ GlobalChain.Hom.operation w' = GlobalChain.Hom.operation w) :
    ∃ t, IsCarried w w' hw e t ∧ Agree (le_wholeNode _) t top := by
  subst sw sw'
  obtain ⟨s, hs⟩ := exists_isCarried (o := o) (φ := φ) (hp := hp) (ho := hu) hmu
    (e.lift (GlobalChain.Hom.operation pE))
  have heq : e.lift (GlobalChain.Hom.operation (u' ≫ pE)) =
      (e.lift (GlobalChain.Hom.operation pE)).lift (GlobalChain.Hom.operation u') :=
    GlobalNode.lift_comp _ _ e
  obtain ⟨t, ht⟩ := exists_agree_of_subset (o := o) (φ := φ) (hp := hp) heq.le (by rw [heq]) s
  exact ⟨t, hs.comp ht, ht.trans (htop _ _ hs)⟩

omit [IsAlgClosed k] in
include hmu htop in
/-- At a cut of a part with the module as output the carried map agrees with that at the whole
node. -/
theorem exists_agree_of_part {v : A ⟶ Q} {v' : B ⟶ Q} [IsIso (GlobalChain.Hom.map v')]
    {hv : o ≫ GlobalChain.Hom.operation v' = GlobalChain.Hom.operation v}
    (hmv : φ ≫ GlobalChain.Hom.map v' = GlobalChain.Hom.map v) {pE : P ⟶ E} {qE : Q ⟶ E}
    [IsIso (GlobalChain.Hom.map qE)] (sq : u ≫ pE = v ≫ qE) (sq' : u' ≫ pE = v' ≫ qE)
    (e : GlobalNode E.operation) {c : GlobalNode Q.operation}
    (hc : c ≤ e.lift (GlobalChain.Hom.operation qE)) :
    ∃ t, IsCarried v v' hv c t ∧ Agree (le_wholeNode _) t top := by
  have hw : o ≫ GlobalChain.Hom.operation (v' ≫ qE) = GlobalChain.Hom.operation (v ≫ qE) := by
    change o ≫ GlobalChain.Hom.operation v' ≫ GlobalChain.Hom.operation qE = _
    rw [← Category.assoc, hv]
    rfl
  obtain ⟨tw, htw, htw'⟩ := exists_agree_of_comp hmu htop pE e sq sq' hw
  have heq : e.lift (GlobalChain.Hom.operation (v' ≫ qE)) =
      (e.lift (GlobalChain.Hom.operation qE)).lift (GlobalChain.Hom.operation v') :=
    GlobalNode.lift_comp _ _ e
  obtain ⟨t₀, ht₀⟩ := exists_agree (o := o) (φ := φ) (hp := hp) heq.le tw
  have hq : IsCarried v v' hv _ t₀ := htw.of_comp hmv ht₀
  have hq' : Agree (le_wholeNode _) t₀ top := ht₀.pass heq.ge htw'
  obtain ⟨t, ht⟩ := exists_isCarried (o := o) (φ := φ) (hp := hp) (ho := hv) hmv c
  exact ⟨t, ht, (ht.agree hc hq).trans hq'⟩

variable {B₀ E₀ : ColourChain.{u, w} X (hopfGroup k H)}

omit [IsAlgClosed k] in
include hmu htop in
/-- The map carried along the outer part to a part with a colour as output agrees with that at
the whole node. -/
theorem exists_agree_of_crossComp (pE : CrossChain P E₀) (n : ChainNode E₀.chain.operation)
    {w : CrossChain A E₀} {w' : CrossChain B E₀} (sw : pE.precomp u = w)
    (sw' : pE.precomp u' = w')
    (hle : w.operation.lift (E₀.node n) ≥ (w'.operation.lift (E₀.node n)).lift o) :
    ∃ t : NodeMap o φ hp (w'.operation.lift (E₀.node n)),
      (w'.restriction n).torsor.hom ≫ t.hom = (w.restriction n).torsor.hom ≫
        (A.restrict hle).hom ∧ Agree (le_wholeNode _) t top := by
  subst sw sw'
  obtain ⟨s, hs⟩ := exists_isCarried (o := o) (φ := φ) (hp := hp) (ho := hu) hmu
    (pE.operation.lift (E₀.node n))
  have heq : (pE.precomp u').operation.lift (E₀.node n) =
      (pE.operation.lift (E₀.node n)).lift (GlobalChain.Hom.operation u') :=
    pE.operation.lift_precomp _ _
  obtain ⟨t, ht⟩ := exists_agree_of_subset (o := o) (φ := φ) (hp := hp) heq.le (by rw [heq]) s
  refine ⟨t, ?_, ht.trans (htop _ _ hs)⟩
  have hl : ((pE.operation.lift (E₀.node n)).lift (GlobalChain.Hom.operation u')).lift o ≤
      (pE.operation.lift (E₀.node n)).lift (GlobalChain.Hom.operation u) := by
    rw [← hu, GlobalNode.lift_comp]
  have key : (GlobalChain.Hom.torsor u' (pE.operation.lift (E₀.node n))).hom ≫ s.hom =
      (GlobalChain.Hom.torsor u (pE.operation.lift (E₀.node n))).hom ≫ (A.restrict hl).hom := by
    rw [← hs, Category.assoc, Category.assoc, A.restrict_trans]
    exact congrArg (_ ≫ ·) (GlobalChain.comp_restrict_self _ _).symm
  show (((pE.restriction n).torsor.hom ≫ (GlobalChain.Hom.torsor u' _).hom) ≫
      (B.restrict heq.le).hom) ≫ t.hom =
    (((pE.restriction n).torsor.hom ≫ (GlobalChain.Hom.torsor u _).hom) ≫ (A.restrict _).hom) ≫ _
  rw [Category.assoc, ht, Category.assoc, ← Category.assoc (GlobalChain.Hom.torsor u' _).hom,
    key]
  simp only [Category.assoc, A.restrict_trans]

/-- Two maps of a disc to parts of the curve given by the inclusion of the disc agree over a
change of test scheme. -/
theorem comp_restrictDomain_eq_of_isDiscToCurve {D : PuncturedDiscData X}
    {ψ : A.algebra ⟶ D.algebra} {ψ' : B.algebra ⟶ D.algebra} {n : GlobalNode A.operation}
    {n' : GlobalNode B.operation} (h : n'.lift o ≤ n)
    (h' : ∀ i, B.points i = testHom φ ≫ A.points (ModuleOperation.labelMap o i))
    (hψ : φ ≫ ψ' = ψ)
    {g : testScheme (PuncturedDiscData.functionsFunctor.obj D) ⟶ n.domain A.points}
    {g' : testScheme (PuncturedDiscData.functionsFunctor.obj D) ⟶ n'.domain B.points}
    (hg : IsDiscToCurve D ψ (g ≫ domainι A.points n))
    (hg' : IsDiscToCurve D ψ' (g' ≫ domainι B.points n')) :
    g ≫ GlobalNode.restrictDomain A.points h = g' ≫ GlobalChain.liftDomain o φ h' n' := by
  have e := hg'.comp_testHom φ
  rw [hψ] at e
  refine graphsComplement.hom_ext ?_
  rw [Category.assoc, Category.assoc, restrictDomain_domainι]
  refine (discToCurve_eq hg e).trans ?_
  rw [GlobalChain.liftDomain, GlobalNode.domainHom_ι, Category.assoc]

omit [IsAlgClosed k] in
/-- A map at a node is one from it to the lift of a node that restricts to it. -/
theorem exists_restrictMap {n n' : GlobalNode B.operation} (h : n ≤ n')
    (t : NodeMap o φ hp n') :
    ∃ a : MapOver (GlobalNode.restrictDomain B.points h ≫ GlobalChain.liftDomain o φ hp n)
      (B.torsor n') (A.torsor (n.lift o)),
      a.hom = t.hom ≫ (A.restrict (GlobalNode.lift_monotone o h)).hom :=
  ⟨t.compOver (A.restrict (GlobalNode.lift_monotone o h))
    (restrictDomain_liftDomain o φ hp h).symm, rfl⟩

/-- Maps off the labels of a part with a colour as output and on the disc glue. -/
theorem exists_glue_of_colourPart (v : CrossChain A B₀) (v' : CrossChain B B₀) [IsIso v'.map]
    (hmv : φ ≫ v'.map = v.map) {m e : ChainNode B₀.chain.operation} (hms : m.support = Set.univ)
    (hm : m.punctured = ∅) (he : e.punctured = Set.univ) (hme : m ≤ e) (hne : e.support.Nonempty)
    (hle : ∀ x, (v'.operation.lift x).lift o ≤ v.operation.lift x)
    (td : NodeMap o φ hp (v'.operation.lift (B₀.node e)))
    (hcd : (v'.restriction e).torsor.hom ≫ td.hom =
      (v.restriction e).torsor.hom ≫ (A.restrict (hle (B₀.node e))).hom) :
    ∃ t : NodeMap o φ hp (v'.operation.lift (B₀.node m)),
      Agree (v'.operation.lift_mono (B₀.node_mono hme) (B₀.node_support_nonempty hne)) t td ∧
      (v'.restriction m).torsor.hom ≫ t.hom =
        (v.restriction m).torsor.hom ≫ (A.restrict (hle (B₀.node m))).hom := by
  have hcle : v'.operation.lift (B₀.node m) ≤ v'.operation.lift (B₀.node e) :=
    v'.operation.lift_mono (B₀.node_mono hme) (B₀.node_support_nonempty hne)
  have hbase : (v.restriction m).base ≫ GlobalNode.restrictDomain A.points (hle (B₀.node m)) =
      (v'.restriction m).base ≫ GlobalChain.liftDomain o φ hp _ :=
    comp_restrictDomain_eq_of_isDiscToCurve (hle (B₀.node m)) _ hmv
      (v.restriction m).isDiscToCurve (v'.restriction m).isDiscToCurve
  obtain ⟨a₀, ha₀⟩ := exists_restrictMap hcle td
  obtain ⟨t, ht₁, ht₂⟩ := (hasGlueCharts_discPiece v' hms hm he hcle).exists_mapOver
    (isPullback_discPiece v' hms hm he hme hcle) (v'.restriction e).torsor
    (B₀.chain.restrict hme) (B.restrict hcle) (v'.restriction m).torsor
    (v'.naturality hme hne).symm (N₀ := A.torsor _)
    (f := GlobalChain.liftDomain o φ hp (v'.operation.lift (B₀.node m))) rfl rfl
    a₀ ((v.restriction m).torsor.compOver (A.restrict (hle (B₀.node m))) hbase) (by
      show _ ≫ a₀.hom = _ ≫ (v.restriction m).torsor.hom ≫ _
      rw [ha₀, ← Category.assoc, hcd, ← Category.assoc (B₀.chain.restrict hme).hom,
        v.naturality hme hne, Category.assoc, Category.assoc, A.restrict_trans,
        A.restrict_trans])
  exact ⟨t, ht₁.trans ha₀, ht₂⟩

include hmu htop in
/-- At a cut inside a part with a colour as output there is a map that agrees with that at the
whole node and carries the map to the disc. -/
theorem exists_agree_of_colourPart {v : CrossChain A B₀} {v' : CrossChain B B₀} [IsIso v'.map]
    (hv : v'.operation.precomp o = v.operation) (hmv : φ ≫ v'.map = v.map)
    {pE : CrossChain P E₀} {qE : B₀ ⟶ E₀}
    [IsIso (ChainPoint.Hom.map (ColourChain.Hom.chain qE))]
    (sq : pE.precomp u = v.postcomp qE) (sq' : pE.precomp u' = v'.postcomp qE)
    {m : ChainNode B₀.chain.operation} (n : ChainNode E₀.chain.operation)
    (hms : m.support = Set.univ) (hm : m.punctured = ∅)
    (he : (n.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain qE))).punctured = Set.univ)
    (hme : m ≤ n.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain qE))) :
    ∃ t : NodeMap o φ hp (v'.operation.lift (B₀.node m)),
      Agree (le_wholeNode _) t top ∧
      ∀ hle : (v'.operation.lift (B₀.node m)).lift o ≤ v.operation.lift (B₀.node m),
        (v'.restriction m).torsor.hom ≫ t.hom =
          (v.restriction m).torsor.hom ≫ (A.restrict hle).hom := by
  set eQ := n.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain qE))
  have hv' : ∀ x, (v'.operation.lift x).lift o = v.operation.lift x := fun x =>
    (v'.operation.lift_precomp o x).symm.trans (congrArg (fun f => CrossMap.lift f x) hv)
  have hw : ((v'.postcomp qE).operation.lift (E₀.node n)) = v'.operation.lift (B₀.node eQ) :=
    (v'.operation.lift_postcomp (ColourChain.Hom.operation qE) (E₀.node n)).trans
      (congrArg v'.operation.lift (ColourChain.node_lift qE n).symm)
  have hw₀ : ((v.postcomp qE).operation.lift (E₀.node n)) = v.operation.lift (B₀.node eQ) :=
    (v.operation.lift_postcomp (ColourChain.Hom.operation qE) (E₀.node n)).trans
      (congrArg v.operation.lift (ColourChain.node_lift qE n).symm)
  obtain ⟨tw, htw, htw'⟩ := exists_agree_of_crossComp (hp := hp) hmu htop pE n sq sq'
    (by rw [hw, hw₀, hv'])
  obtain ⟨td, htd⟩ := exists_agree (o := o) (φ := φ) (hp := hp) hw.le tw
  have htd' : Agree (le_wholeNode _) td top := htd.pass hw.ge htw'
  have hcd : (v'.restriction eQ).torsor.hom ≫ td.hom =
      (v.restriction eQ).torsor.hom ≫ (A.restrict (hv' _).le).hom := by
    have := isIso_chainTorsor_hom (ColourChain.Hom.chain qE) n
    have : Mono (A.restrict (GlobalNode.lift_monotone o hw.le)).hom := by
      have hid : (A.restrict (GlobalNode.lift_monotone o hw.le)).hom ≫
          (A.restrict (GlobalNode.lift_monotone o hw.ge)).hom = 𝟙 _ :=
        (A.restrict_trans _ _).trans (A.restrict_refl _)
      exact (SplitMono.mk _ hid).mono
    refine (cancel_mono (A.restrict (GlobalNode.lift_monotone o hw.le)).hom).1
      ((cancel_epi (ChainPoint.Hom.torsor (ColourChain.Hom.chain qE) n).hom).1 ?_)
    have htw₂ : (((ChainPoint.Hom.torsor (ColourChain.Hom.chain qE) n).hom ≫
        (v'.restriction eQ).torsor.hom) ≫ (B.restrict hw.le).hom) ≫ tw.hom =
      (((ChainPoint.Hom.torsor (ColourChain.Hom.chain qE) n).hom ≫
        (v.restriction eQ).torsor.hom) ≫ (A.restrict hw₀.le).hom) ≫ (A.restrict _).hom := htw
    rw [Category.assoc, htd, Category.assoc, Category.assoc, Category.assoc] at htw₂
    simp only [Category.assoc] at htw₂ ⊢
    rw [htw₂]
    simp only [A.restrict_trans]
  have hne : eQ.support.Nonempty :=
    Set.Nonempty.mono eQ.punctured_subset (he ▸ ⟨⟨0, Nat.succ_pos _⟩, Set.mem_univ _⟩)
  obtain ⟨t, ht₁, ht₂⟩ := exists_glue_of_colourPart v v' hmv hms hm he hme hne (fun x => (hv' x).le)
    td hcd
  exact ⟨t, ht₁.trans htd', fun _ => ht₂⟩

end LanglandsSpectral

end
