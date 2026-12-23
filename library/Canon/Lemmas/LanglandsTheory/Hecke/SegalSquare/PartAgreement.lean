import Canon.Lemmas.LanglandsTheory.Hecke.Segal.DiscRegion
import Canon.Lemmas.LanglandsSpectral.HK.Segal.CompositeNodes
import Canon.Lemmas.LanglandsSpectral.HK.Segal.DiscLifts
import Canon.Lemmas.LanglandsSpectral.HK.Segal.NodeMaps
import Canon.Lemmas.LanglandsStatement.Hecke.PartialGlue

/-!
# Maps of bundles that agree with one off all labels

Two chains on the curve map to parts, the second along isomorphisms of algebras, so that over a
common part the squares commute.  Fix a map of their bundles off all labels through which the
first part is carried.  Then the map carried along the second part agrees with it, both for a part
with the module as output and, at its cuts around all labels, for a part with a colour as output.

## Main results

* `LanglandsTheory.SegalSquare.exists_agree_inner`
* `LanglandsTheory.SegalSquare.exists_agree_punctured`
* `LanglandsTheory.SegalSquare.exists_agree_cut`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.SegalSquare

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A B P Q E : GlobalChain.{u, w} X (hopfGroup k H)}
  {o : A.operation ⟶ B.operation} {φ : A.algebra ⟶ B.algebra}
  {hp : ∀ i, B.points i = testHom φ ≫ A.points (ModuleOperation.labelMap o i)}
  {top : NodeMap o φ hp (wholeNode B.operation)}

omit [IsAlgClosed k] in
/-- Restriction between two nodes that restrict to each other is a monomorphism. -/
theorem mono_restrict (C : GlobalChain.{u, w} X (hopfGroup k H)) {n n' : GlobalNode C.operation}
    (h : n ≤ n') (h' : n' ≤ n) : Mono (C.restrict h).hom :=
  have hid : (C.restrict h).hom ≫ (C.restrict h').hom = 𝟙 _ :=
    (C.restrict_trans _ _).trans (C.restrict_refl _)
  (SplitMono.mk _ hid).mono

omit [IsAlgClosed k] in
/-- Agreement with the map off all labels passes to a node with the same restriction. -/
theorem agree_top_of_agree {n n' : GlobalNode B.operation} (h : n ≤ n') (h' : n' ≤ n)
    {t : NodeMap o φ hp n} {t' : NodeMap o φ hp n'} (e : Agree h t t')
    (ht : Agree (le_wholeNode n) t top) : Agree (le_wholeNode n') t' top := by
  have := mono_restrict A (GlobalNode.lift_monotone o h) (GlobalNode.lift_monotone o h')
  refine (cancel_mono (A.restrict (GlobalNode.lift_monotone o h)).hom).1 ?_
  rw [Category.assoc, ← e, ← Category.assoc, B.restrict_trans, Category.assoc, A.restrict_trans]
  exact ht

omit [IsAlgClosed k] in
/-- If what is carried to a part of a part agrees with the map off all labels, then so does what
is carried to the part there. -/
theorem agree_top_of_comp {v : A ⟶ Q} {v' : B ⟶ Q}
    {hv : o ≫ GlobalChain.Hom.operation v' = GlobalChain.Hom.operation v} {qE : Q ⟶ E}
    {w : A ⟶ E} {w' : B ⟶ E} [IsIso (GlobalChain.Hom.map w')]
    {hw : o ≫ GlobalChain.Hom.operation w' = GlobalChain.Hom.operation w}
    (sw : v ≫ qE = w) (sw' : v' ≫ qE = w') {e : GlobalNode E.operation}
    {s : NodeMap o φ hp (e.lift (GlobalChain.Hom.operation w'))} (hs : IsCarried w w' hw e s)
    (hs' : Agree (le_wholeNode _) s top)
    {t : NodeMap o φ hp ((e.lift (GlobalChain.Hom.operation qE)).lift
      (GlobalChain.Hom.operation v'))}
    (ht : IsCarried v v' hv (e.lift (GlobalChain.Hom.operation qE)) t) :
    Agree (le_wholeNode _) t top := by
  subst sw sw'
  have heq : e.lift (GlobalChain.Hom.operation (v' ≫ qE)) =
      (e.lift (GlobalChain.Hom.operation qE)).lift (GlobalChain.Hom.operation v') :=
    GlobalNode.lift_comp _ _ e
  obtain ⟨s', hs''⟩ := exists_agree_of_subset (o := o) (φ := φ) (hp := hp) heq.le (by rw [heq]) t
  obtain rfl : s = s' := hs.unique (ht.comp hs'')
  exact agree_top_of_agree heq.le heq.ge hs'' hs'

section Parts

variable {u : A ⟶ P} {u' : B ⟶ P} [IsIso (GlobalChain.Hom.map u')]
  {hu : o ≫ GlobalChain.Hom.operation u' = GlobalChain.Hom.operation u}
  (hmu : φ ≫ GlobalChain.Hom.map u' = GlobalChain.Hom.map u)
  (htop : ∀ e t, IsCarried u u' hu e t → Agree (le_wholeNode _) t top)

omit [IsAlgClosed k] in
include hmu htop in
/-- **At the nodes of a part with the module as output under one of the common part the map
carried along it agrees with that off all labels.** -/
theorem exists_agree_inner {v : A ⟶ Q} {v' : B ⟶ Q} [IsIso (GlobalChain.Hom.map v')]
    {hv : o ≫ GlobalChain.Hom.operation v' = GlobalChain.Hom.operation v}
    (hmv : φ ≫ GlobalChain.Hom.map v' = GlobalChain.Hom.map v) {pE : P ⟶ E} {qE : Q ⟶ E}
    [IsIso (GlobalChain.Hom.map qE)] (sq : u ≫ pE = v ≫ qE) (sq' : u' ≫ pE = v' ≫ qE)
    (e : GlobalNode E.operation) {c : GlobalNode Q.operation}
    (hc : c ≤ e.lift (GlobalChain.Hom.operation qE)) :
    ∃ t, IsCarried v v' hv c t ∧ Agree (le_wholeNode _) t top := by
  have : IsIso (GlobalChain.Hom.map (v' ≫ qE)) := inferInstanceAs
    (IsIso (GlobalChain.Hom.map v' ≫ GlobalChain.Hom.map qE))
  have heq : e.lift (GlobalChain.Hom.operation (u' ≫ pE)) =
      (e.lift (GlobalChain.Hom.operation pE)).lift (GlobalChain.Hom.operation u') :=
    GlobalNode.lift_comp _ _ e
  have hw : o ≫ GlobalChain.Hom.operation (u' ≫ pE) = GlobalChain.Hom.operation (u ≫ pE) :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ GlobalChain.Hom.operation pE) hu)
  have : IsIso (GlobalChain.Hom.map (u' ≫ pE)) := sq' ▸ ‹IsIso (GlobalChain.Hom.map (v' ≫ qE))›
  obtain ⟨tp, htp⟩ := exists_isCarried (o := o) (φ := φ) (hp := hp) (ho := hu) hmu
    (e.lift (GlobalChain.Hom.operation pE))
  obtain ⟨s, hs⟩ := exists_agree_of_subset (o := o) (φ := φ) (hp := hp) heq.le (by rw [heq]) tp
  obtain ⟨tq, htq⟩ := exists_isCarried (o := o) (φ := φ) (hp := hp) (ho := hv) hmv
    (e.lift (GlobalChain.Hom.operation qE))
  obtain ⟨t, ht⟩ := exists_isCarried (o := o) (φ := φ) (hp := hp) (ho := hv) hmv c
  exact ⟨t, ht, (ht.agree hc htq).trans (agree_top_of_comp sq.symm sq'.symm
    (htp.comp (ho' := hw) hs) (hs.trans (htop _ _ htp)) htq)⟩

variable {B₀ E₀ : ColourChain.{u, w} X (hopfGroup k H)}

omit [IsAlgClosed k] in
/-- Equal maps to a chain on discs send the bundle of a node to one bundle of the curve. -/
theorem restriction_hom_congr {f g : CrossChain A B₀} (e : f = g)
    (n : ChainNode B₀.chain.operation) {z : GlobalNode A.operation}
    (hz : z ≤ f.operation.lift (B₀.node n)) (hz' : z ≤ g.operation.lift (B₀.node n)) :
    (f.restriction n).torsor.hom ≫ (A.restrict hz).hom =
      (g.restriction n).torsor.hom ≫ (A.restrict hz').hom := by
  subst e
  rfl

omit [IsAlgClosed k] in
/-- The two ways from a common colour to the curve are one at a node of the inner part. -/
theorem torsor_of_square {C : GlobalChain.{u, w} X (hopfGroup k H)} {a : C ⟶ P}
    {v : CrossChain C B₀} {pE : CrossChain P E₀} {qE : B₀ ⟶ E₀}
    (sq : pE.precomp a = v.postcomp qE) (n : ChainNode E₀.chain.operation)
    (hz : v.operation.lift (B₀.node
        (n.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain qE)))) ≤
      (pE.operation.lift (E₀.node n)).lift (GlobalChain.Hom.operation a)) :
    (pE.restriction n).torsor.hom ≫
        (GlobalChain.Hom.torsor a (pE.operation.lift (E₀.node n))).hom ≫ (C.restrict hz).hom =
      (ChainPoint.Hom.torsor (ColourChain.Hom.chain qE) n).hom ≫
        (v.restriction (n.lift
          (ChainPoint.Hom.operation (ColourChain.Hom.chain qE)))).torsor.hom := by
  have h := restriction_hom_congr sq n
    (hz.trans (pE.operation.lift_precomp (GlobalChain.Hom.operation a) (E₀.node n)).ge)
    (((v.operation.lift_postcomp (ColourChain.Hom.operation qE) (E₀.node n)).trans
      (congrArg v.operation.lift (ColourChain.node_lift qE n).symm)).ge)
  dsimp only [CrossChain.precomp, CrossChain.postcomp, MapOver.comp, MapOver.compOver] at h
  simp only [Category.assoc, C.restrict_trans] at h
  exact h.trans (congrArg (_ ≫ ·) (GlobalChain.comp_restrict_self _ _))

omit [IsAlgClosed k] in
include hmu htop in
/-- **Where all labels of a common colour are punctured the map carried along the outer part
carries the maps to the inner part and agrees with that off all labels.** -/
theorem exists_agree_punctured {v : CrossChain A B₀} {v' : CrossChain B B₀}
    {pE : CrossChain P E₀} {qE : B₀ ⟶ E₀} [IsIso (ChainPoint.Hom.map (ColourChain.Hom.chain qE))]
    (sq : pE.precomp u = v.postcomp qE) (sq' : pE.precomp u' = v'.postcomp qE)
    (hv : v'.operation.precomp o = v.operation) (n : ChainNode E₀.chain.operation) :
    ∃ t : NodeMap o φ hp (v'.operation.lift (B₀.node
        (n.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain qE))))),
      Agree (le_wholeNode _) t top ∧
      ∀ hle, (v'.restriction (n.lift
            (ChainPoint.Hom.operation (ColourChain.Hom.chain qE)))).torsor.hom ≫ t.hom =
        (v.restriction (n.lift
            (ChainPoint.Hom.operation (ColourChain.Hom.chain qE)))).torsor.hom ≫
          (A.restrict hle).hom := by
  set eQ := n.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain qE))
  have hB : v'.operation.lift (B₀.node eQ) =
      (pE.operation.lift (E₀.node n)).lift (GlobalChain.Hom.operation u') :=
    ((v'.operation.lift_postcomp (ColourChain.Hom.operation qE) (E₀.node n)).trans
      (congrArg v'.operation.lift (ColourChain.node_lift qE n).symm)).symm.trans
      ((congrArg (fun f => CrossMap.lift f (E₀.node n))
        (congrArg CrossChain.operation sq').symm).trans
        (pE.operation.lift_precomp _ _))
  have hA : v.operation.lift (B₀.node eQ) =
      (pE.operation.lift (E₀.node n)).lift (GlobalChain.Hom.operation u) := by
    rw [← hv, v'.operation.lift_precomp, hB, ← GlobalNode.lift_comp, hu]
  obtain ⟨tp, htp⟩ := exists_isCarried (o := o) (φ := φ) (hp := hp) (ho := hu) hmu
    (pE.operation.lift (E₀.node n))
  obtain ⟨t, ht⟩ := exists_agree_of_subset (o := o) (φ := φ) (hp := hp) hB.le (by rw [hB]) tp
  refine ⟨t, ht.trans (htop _ _ htp), fun hle => ?_⟩
  have := isIso_chainTorsor_hom (ColourChain.Hom.chain qE) n
  refine (cancel_epi (ChainPoint.Hom.torsor (ColourChain.Hom.chain qE) n).hom).1 ?_
  rw [← Category.assoc, ← torsor_of_square sq' n hB.le,
    ← Category.assoc (ChainPoint.Hom.torsor _ _).hom,
    ← torsor_of_square sq n hA.le]
  simp only [Category.assoc]
  rw [ht, ← htp]
  simp only [Category.assoc, A.restrict_trans]

end Parts

variable {B₀ : ColourChain.{u, w} X (hopfGroup k H)}

omit [IsAlgClosed k] in
/-- A map at a node followed by restriction of the bundle on the other side. -/
theorem exists_lowered {n n' : GlobalNode B.operation} (h : n ≤ n') (t : NodeMap o φ hp n') :
    ∃ a : MapOver (GlobalNode.restrictDomain B.points h ≫ GlobalChain.liftDomain o φ hp n)
      (B.torsor n') (A.torsor (n.lift o)),
      a.hom = t.hom ≫ (A.restrict (GlobalNode.lift_monotone o h)).hom :=
  ⟨t.compOver (A.restrict (GlobalNode.lift_monotone o h))
    (restrictDomain_liftDomain o φ hp h).symm, rfl⟩

/-- The two ways from a disc to the curve of the first chain are one. -/
theorem base_restrictDomain_eq (v : CrossChain A B₀) (v' : CrossChain B B₀)
    (hmv : φ ≫ v'.map = v.map) (m : ChainNode B₀.chain.operation)
    (hle : (v'.operation.lift (B₀.node m)).lift o ≤ v.operation.lift (B₀.node m)) :
    (v.restriction m).base ≫ GlobalNode.restrictDomain A.points hle =
      (v'.restriction m).base ≫ GlobalChain.liftDomain o φ hp _ := by
  refine graphsComplement.hom_ext ?_
  have e := (v'.restriction m).isDiscToCurve.comp_testHom φ
  rw [hmv] at e
  rw [Category.assoc, Category.assoc, restrictDomain_domainι]
  refine (discToCurve_eq (v.restriction m).isDiscToCurve e).trans ?_
  rw [GlobalChain.liftDomain, GlobalNode.domainHom_ι, Category.assoc]

/-- **A map at a node with all labels punctured extends to the cuts around all labels under it**,
by gluing with the disc around them. -/
theorem exists_agree_cut (v : CrossChain A B₀) (v' : CrossChain B B₀) [IsIso v'.map]
    (hmv : φ ≫ v'.map = v.map) {m e : ChainNode B₀.chain.operation}
    (hms : m.support = Set.univ) (hm : m.punctured = ∅) (he : e.punctured = Set.univ)
    (hv : v'.operation.precomp o = v.operation)
    {td : NodeMap o φ hp (v'.operation.lift (B₀.node e))} (htd : Agree (le_wholeNode _) td top)
    (hcd : ∀ hle, (v'.restriction e).torsor.hom ≫ td.hom =
      (v.restriction e).torsor.hom ≫ (A.restrict hle).hom) :
    ∃ t : NodeMap o φ hp (v'.operation.lift (B₀.node m)), Agree (le_wholeNode _) t top := by
  have hes : e.support = Set.univ := Set.univ_subset_iff.1 (he ▸ e.punctured_subset)
  have hne : e.support.Nonempty := hes ▸ ⟨⟨0, Nat.succ_pos _⟩, Set.mem_univ _⟩
  have hme : m ≤ e := chainNode_le_of_punctured_eq_univ m hms he
  have hle : ∀ x, (v'.operation.lift x).lift o ≤ v.operation.lift x := fun x =>
    ((v'.operation.lift_precomp o x).symm.trans (congrArg (fun f => CrossMap.lift f x) hv)).le
  have hcle := v'.operation.lift_mono (B₀.node_mono hme) (B₀.node_support_nonempty hne)
  have hc := Segal.hasGlueCharts_restriction v' hms hm hcle he
  have hD := Segal.isPullback_restriction v' hms hm hme hcle hes
  obtain ⟨a₀, ha₀⟩ := exists_lowered hcle td
  obtain ⟨b₀, hb₀⟩ : ∃ b : MapOver ((v'.restriction m).base ≫
      GlobalChain.liftDomain o φ hp (v'.operation.lift (B₀.node m)))
      (B₀.chain.torsor m) (A.torsor ((v'.operation.lift (B₀.node m)).lift o)),
      b.hom = (v.restriction m).torsor.hom ≫ (A.restrict (hle (B₀.node m))).hom :=
    ⟨(v.restriction m).torsor.compOver (A.restrict (hle (B₀.node m)))
      (base_restrictDomain_eq v v' hmv m _), rfl⟩
  have hab : (v'.restriction e).torsor.hom ≫ a₀.hom = (B₀.chain.restrict hme).hom ≫ b₀.hom := by
    rw [ha₀, hb₀, ← Category.assoc, hcd (hle _), ← Category.assoc (B₀.chain.restrict hme).hom,
      v.naturality hme hne, Category.assoc, Category.assoc, A.restrict_trans, A.restrict_trans]
  obtain ⟨t, ht, -⟩ := hc.exists_mapOver hD (v'.restriction e).torsor
    (B₀.chain.restrict hme) (B.restrict hcle) (v'.restriction m).torsor
    (v'.naturality hme hne).symm rfl rfl a₀ b₀ hab
  exact ⟨t, Agree.trans (h := hcle) (ht.trans ha₀) htd⟩

end LanglandsTheory.SegalSquare

end
