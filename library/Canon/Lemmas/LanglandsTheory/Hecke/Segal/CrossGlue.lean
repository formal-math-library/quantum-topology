import Canon.Lemmas.LanglandsTheory.Hecke.Segal.ColourStep
import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.CutMorphisms
import Canon.Lemmas.LanglandsSpectral.HK.CrossRestriction

/-!
# A map to an inner part at a colour from maps on its discs

Let a chain on the curve map to an outer part, and at every node around all labels of an inner
part at a colour let the bundle of the part map on the disc to that of the node over it, as the
outer part does where all labels are punctured.  Then the chain maps to the inner part, compatibly
over the colour with its map to the outer part.

## Main results

* `LanglandsTheory.Segal.crossChain_ext_puncNode`
* `LanglandsTheory.Segal.exists_piece`: the map on one disc, from maps to a bundle on the whole curve.
* `LanglandsTheory.Segal.exists_crossChain_of_pieces`
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Segal

/-- Restrictions that agree after the first map make the two routes agree. -/
theorem comp_eq_comp_of_pieces {C : Type*} [Category C] {O O' M M' A L L' : C} {e : O ⟶ M}
    {e' : O ⟶ M'} {R : M' ⟶ M} {v : M ⟶ L} {v' : M' ⟶ L'} {p : O ⟶ O'} {q : O' ⟶ A} {s : A ⟶ L}
    {s' : A ⟶ L'} {S : L' ⟶ L} (he : e' ≫ R = e) (hv : e ≫ v = p ≫ q ≫ s)
    (hv' : e' ≫ v' = p ≫ q ≫ s') (hs : s' ≫ S = s) : e' ≫ R ≫ v = e' ≫ v' ≫ S := by
  rw [← Category.assoc, he, hv, ← Category.assoc e', hv', Category.assoc, Category.assoc, hs]

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]

section Nodes

variable {B : ColourChain.{u, w} X (hopfGroup k H)}

/-- The node around all labels with the punctures and inputs of a node. -/
@[reducible] def fullNode (n : ChainNode B.chain.operation) : ChainNode B.chain.operation :=
  { n with support := Set.univ, punctured_subset := Set.subset_univ _ }

omit [IsAlgClosed k] in
/-- It restricts to the node. -/
theorem fullNode_le (n : ChainNode B.chain.operation) : fullNode n ≤ n :=
  ⟨Set.subset_univ _, fun _ hj _ => hj, fun _ ha => absurd Iff.rfl ha⟩

omit [IsAlgClosed k] in
/-- It lies over the same node. -/
theorem lift_fullNode {A : ModuleOperation.{w}} (o : CrossMap A B.operation)
    (n : ChainNode B.chain.operation) : o.lift (B.node (fullNode n)) = o.lift (B.node n) :=
  GlobalNode.ext (lift_node_inputs B o rfl) (lift_node_punctured B o rfl)

omit [IsAlgClosed k] in
/-- A node with a label has a node of the curve under it. -/
theorem nonempty_univ (B : ColourChain.{u, w} X (hopfGroup k H)) :
    (Set.univ : Set (FactorisationOperation.Label B.chain.operation)).Nonempty :=
  ⟨⟨0, Nat.succ_pos _⟩, Set.mem_univ _⟩

end Nodes

section Ext

variable {A : GlobalChain.{u, w} X (hopfGroup k H)} {E₁ : ColourChain.{u, w} X (hopfGroup k H)}
  (hk : (FactorisationOperation.colour E₁.chain.operation).isHecke = true)

/-- **A map to a chain on discs is determined where all labels are punctured.** -/
theorem crossChain_ext_puncNode {f g : CrossChain A E₁} (ho : f.operation = g.operation)
    (hm : f.map = g.map)
    (ht : (f.restriction (puncNode hk)).torsor.hom ≫
      (A.restrict (n := g.operation.lift (E₁.node (puncNode hk)))
        (n' := f.operation.lift (E₁.node (puncNode hk))) (by rw [ho])).hom =
      (g.restriction (puncNode hk)).torsor.hom) : f = g := by
  have hb : ∀ n, (f.restriction n).base ≫ graphsComplementι _ =
      (g.restriction n).base ≫ graphsComplementι _ := fun n => by
    have h : IsDiscToCurve (n.disc E₁.chain.points) f.map
        ((g.restriction n).base ≫ graphsComplementι _) := by
      simpa only [hm] using (g.restriction n).isDiscToCurve
    exact discToCurve_eq (f.restriction n).isDiscToCurve h
  refine CrossChain.ext' ho hm hb fun n => ?_
  obtain ⟨o, φ, hp, t, hn⟩ := f
  obtain ⟨o', φ', hp', t', hn'⟩ := g
  dsimp only at ho hm hb ht ⊢
  subst ho hm
  have hbase : ∀ m, (t m).base = (t' m).base := fun m => graphsComplement.hom_ext (hb m)
  have h0 : (t (puncNode hk)).torsor.hom = (t' (puncNode hk)).torsor.hom :=
    (GlobalChain.comp_restrict_self _ _).symm.trans ht
  refine (GlobalChain.comp_restrict_self _ _).trans ?_
  rcases n.support.eq_empty_or_nonempty with hs | hne
  · have := CrossChain.isEmpty_disc E₁.chain.points n (Set.not_nonempty_iff_eq_empty.2 hs)
    exact hom_ext_of_isEmpty (E₁.chain.torsor n).proj _ _
  -- around all labels both are given where all of these are punctured
  have hU : ∀ m : ChainNode E₁.chain.operation, m.support = Set.univ →
      (t m).torsor.hom = (t' m).torsor.hom := by
    intro m hm
    obtain ⟨s, p, i, h₁, h₂, h₃, h₄⟩ := m
    dsimp only at hm
    subst hm
    let m : ChainNode E₁.chain.operation := ⟨Set.univ, p, i, h₁, h₂, h₃, h₄⟩
    have hle : aroundAll m p ≤ Hecke.topNode hk := Hecke.le_topNode hk m p
    let τ' : MapOver (t m).base (E₁.chain.torsor (aroundAll m p)) (A.torsor (o.lift (E₁.node m))) :=
      MapOver.mk (t' m).torsor.hom
        (ChainPoint.isPullback_of_eq (hbase m).symm (t' m).torsor.isPullback) (t' m).torsor.act_hom
    refine congrArg MapOver.hom (Hecke.mapOver_eq_of_topNode (m := (t m).torsor) (m' := τ') hle rfl
      ?_)
    show _ = _ ≫ (t' m).torsor.hom
    rw [hn (n := m) (n' := puncNode hk) hle (nonempty_univ E₁),
      hn' (n := m) (n' := puncNode hk) hle (nonempty_univ E₁), h0]
  have hle : fullNode n ≤ n := fullNode_le n
  have hl : o.lift (E₁.node n) ≤ o.lift (E₁.node (fullNode n)) := (lift_fullNode o n).ge
  have : IsIso (A.restrict (o.lift_mono (E₁.node_mono hle) (E₁.node_support_nonempty hne))).hom :=
    ⟨⟨(A.restrict hl).hom, (A.restrict_trans _ _).trans (A.restrict_refl _),
      (A.restrict_trans _ _).trans (A.restrict_refl _)⟩⟩
  refine (cancel_mono
    (A.restrict (o.lift_mono (E₁.node_mono hle) (E₁.node_support_nonempty hne))).hom).1 ?_
  rw [← hn hle hne, ← hn' hle hne, hU (fullNode n) rfl]

end Ext

variable {P C : GlobalChain.{u, w} X (hopfGroup k H)} {B₁ E₁ : ColourChain.{u, w} X (hopfGroup k H)}
  (pc : CrossChain P E₁) (qc : B₁ ⟶ E₁)
  (hk : (FactorisationOperation.colour E₁.chain.operation).isHecke = true)
  (hl : Function.Bijective
    (FactorisationOperation.labelMap (ChainPoint.Hom.operation (ColourChain.Hom.chain qc))))
  [IsIso (ChainPoint.Hom.map (ColourChain.Hom.chain qc))] (u : GlobalChain.Hom C P)
  (oc : CrossMap C.operation B₁.operation)

/-- A map on the disc of a node around all labels that is that to the outer part where all of
them are punctured. -/
def IsPieced {m : ChainNode B₁.chain.operation} (hs : m.support = Set.univ)
    (hle : oc.lift (B₁.node m) ≤ (outerNode pc (puncNode hk)).lift u.operation)
    {j : testScheme (PuncturedDiscData.functionsFunctor.obj (m.disc B₁.chain.points)) ⟶
      (oc.lift (B₁.node m)).domain C.points}
    (v : MapOver j (B₁.chain.torsor m) (C.torsor (oc.lift (B₁.node m)))) : Prop :=
  (overlapMap qc hk hl hs).hom ≫ v.hom = (pc.restriction (puncNode hk)).torsor.hom ≫
    (u.torsor (outerNode pc (puncNode hk))).hom ≫ (C.restrict hle).hom

omit [IsAlgClosed k] [IsIso (ChainPoint.Hom.map (ColourChain.Hom.chain qc))] in
/-- The bundle of the common colour maps on through restrictions. -/
theorem overlapMap_restrict {m m' : ChainNode B₁.chain.operation} (hs : m.support = Set.univ)
    (hs' : m'.support = Set.univ) (h : m ≤ m') :
    (overlapMap qc hk hl hs').hom ≫ (B₁.chain.restrict h).hom =
      (overlapMap qc hk hl hs).hom := by
  show (_ ≫ _) ≫ _ = _ ≫ _
  rw [Category.assoc, B₁.chain.restrict_trans]

/-- Maps out of the bundle of a node around all labels are given by those out of the bundle of
the common colour. -/
theorem eq_of_overlapMap {m : ChainNode B₁.chain.operation} (hs : m.support = Set.univ)
    {Y : Over (Spec (CommRingCat.of k))}
    {g : testScheme (PuncturedDiscData.functionsFunctor.obj (m.disc B₁.chain.points)) ⟶ Y}
    {M : SchemeTorsor (hopfGroup k H) Y} {a a' : MapOver g (B₁.chain.torsor m) M}
    (e : (overlapMap qc hk hl hs).hom ≫ a.hom = (overlapMap qc hk hl hs).hom ≫ a'.hom) :
    a = a' := by
  obtain ⟨s, p, i, h₁, h₂, h₃, h₄⟩ := m
  dsimp only at hs
  subst hs
  let m : ChainNode B₁.chain.operation := ⟨Set.univ, p, i, h₁, h₂, h₃, h₄⟩
  have := LanglandsSpectral.isIso_chainTorsor_hom (ColourChain.Hom.chain qc) (puncNode hk)
  have e' : (B₁.chain.restrict (le_puncNode_lift qc hk hl (m := m) rfl)).hom ≫ a.hom =
      (B₁.chain.restrict (le_puncNode_lift qc hk hl (m := m) rfl)).hom ≫ a'.hom :=
    (cancel_epi (ChainPoint.Hom.torsor (ColourChain.Hom.chain qc) (puncNode hk)).hom).1
      ((Category.assoc _ _ _).symm.trans (e.trans (Category.assoc _ _ _)))
  have hpl : (puncNode hk).lift (ChainPoint.Hom.operation (ColourChain.Hom.chain qc)) ≤
      Hecke.topNode h₁ := by
    have hi := image_labelMap_univ qc hl
    exact ⟨hi.ge, fun _ _ _ => Set.mem_univ _, fun _ _ _ _ _ => Set.mem_univ _⟩
  refine Hecke.mapOver_eq_of_topNode (n := m) (J := p)
    ((le_puncNode_lift qc hk hl (m := m) rfl).trans hpl) rfl ?_
  rw [← B₁.chain.restrict_trans (le_puncNode_lift qc hk hl (m := m) rfl) hpl, Category.assoc,
    Category.assoc, e']

variable [IsIso pc.map]
  (hop : pc.operation.precomp u.operation = oc.postcomp (ColourChain.Hom.operation qc))
  (hnear : ∀ (s : Set (FactorisationOperation.Label B₁.chain.operation)) j,
    s.Nonempty → FactorisationOperation.Near B₁.chain.operation s j)

include hl hop in
omit [IsAlgClosed k] [IsIso pc.map] in
/-- The points of the inner part come from those of the chain. -/
theorem points_eq_of_square
    (i : FactorisationOperation.Label (ColourOperation.toFactorisation.obj B₁.operation)) :
    B₁.chain.points (B₁.label i) =
      testHom (u.map ≫ colourAlgebraMap pc qc) ≫ C.points (oc.labelMap i) := by
  obtain ⟨i', rfl⟩ : ∃ i', i = FactorisationOperation.labelMap
      (ColourOperation.toFactorisation.map (ColourChain.Hom.operation qc)) i' := by
    obtain ⟨τ, b, e⟩ := B₁
    obtain ⟨τ', b', e'⟩ := E₁
    obtain ⟨o, q, he⟩ := qc
    obtain ⟨op, R, y, hy, tb, r, r₁, r₂⟩ := b
    obtain ⟨op', R', y', hy', tb', r', r₁', r₂'⟩ := b'
    dsimp only at e e' he hl ⊢
    subst e e'
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at he
    rw [← he]
    exact (hl.2 i).imp fun _ h => h.symm
  have key := congrArg (fun f : CrossMap C.operation E₁.operation => f.labelMap i') hop
  rw [CrossMap.labelMap_precomp, CrossMap.labelMap_postcomp] at key
  rw [ColourChain.label_map, colourAlgebraMap, PuncturedDiscData.testHom_comp,
    PuncturedDiscData.testHom_comp, Category.assoc, Category.assoc, ← key,
    ← GlobalChain.Hom.points_eq u, ← pc.points_eq,
    ChainPoint.Hom.points_eq (ColourChain.Hom.chain qc), LanglandsSpectral.testHom_inv_comp]

include hop in
omit [IsAlgClosed k] [IsIso pc.map] [IsIso (ChainPoint.Hom.map (ColourChain.Hom.chain qc))] in
/-- A node of the common colour has one lift through the chain and through the inner part. -/
theorem lift_lift_of_square (n : ChainNode E₁.chain.operation) :
    oc.lift (B₁.node (n.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain qc)))) =
      (outerNode pc n).lift u.operation := by
  rw [outerNode, ← CrossMap.lift_precomp, hop, CrossMap.lift_postcomp, ColourChain.node_lift]

include hop hl in
omit [IsAlgClosed k] [IsIso pc.map] [IsIso (ChainPoint.Hom.map (ColourChain.Hom.chain qc))] in
/-- A node around all labels lifts under the node with all labels of the colour punctured. -/
theorem lift_le_puncNode {m : ChainNode B₁.chain.operation} (hs : m.support = Set.univ) :
    oc.lift (B₁.node m) ≤ (outerNode pc (puncNode hk)).lift u.operation :=
  (oc.lift_mono (B₁.node_mono (le_puncNode_lift qc hk hl hs))
    (B₁.node_support_nonempty (by
      rw [show ((puncNode hk).lift (ChainPoint.Hom.operation
        (ColourChain.Hom.chain qc))).support = Set.univ from image_labelMap_univ qc hl]
      exact nonempty_univ B₁))).trans_eq (lift_lift_of_square pc qc u oc hop _)

omit [IsAlgClosed k] in
/-- A map out of the curve at a node is that through a lift on the disc. -/
theorem comp_lift_hom {G W A Y' Y Z D : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {e : W ⟶ D} {e' : W ⟶ A} {f : A ⟶ Y'} {g : Y' ⟶ Y} {q : Y ⟶ Z} {fA : A ⟶ Z} {fD : D ⟶ Z}
    {j : D ⟶ Y} {M : SchemeTorsor G W} {Q : SchemeTorsor G D} {P : SchemeTorsor G A}
    {N' : SchemeTorsor G Y'} {N : SchemeTorsor G Y} {N₀ : SchemeTorsor G Z}
    (ov : MapOver e M Q) (res : MapOver e' M P) (m : MapOver f P N') (r : MapOver g N' N)
    (toZ : MapOver q N N₀) (disc : MapOver fD Q N₀) (piece : MapOver fA P N₀)
    (hj : j ≫ q = fD) (hb : e ≫ j = e' ≫ f ≫ g) (hA : (f ≫ g) ≫ q = fA)
    (hab : res.hom ≫ piece.hom = ov.hom ≫ disc.hom)
    (hout : (m.compOver r rfl).compOver toZ hA = piece) :
    ov.hom ≫ (toZ.lift disc j hj).hom = res.hom ≫ m.hom ≫ r.hom := by
  have e₁ := MapOver.hom_ext_of_comp toZ
    (m := ov.compOver (toZ.lift disc j hj) hb) (m' := res.compOver (m.compOver r rfl) rfl)
    (((Category.assoc _ _ _).trans ((congrArg (ov.hom ≫ ·)
      (MapOver.lift_hom_fst toZ disc j hj)).trans hab.symm)).trans
        ((Category.assoc _ _ _).trans
          (congrArg (res.hom ≫ ·) (congrArg MapOver.hom hout :))).symm)
  have e₂ := congrArg MapOver.hom e₁
  exact e₂

include hop in
omit [IsAlgClosed k] [IsIso pc.map] in
/-- The disc of a node around all labels maps to the part of the curve of its lift. -/
theorem exists_disc_base (m : ChainNode B₁.chain.operation) :
    ∃ j : testScheme (PuncturedDiscData.functionsFunctor.obj (m.disc B₁.chain.points)) ⟶
        (oc.lift (B₁.node m)).domain C.points,
      j ≫ domainι C.points (oc.lift (B₁.node m)) =
        colourι pc qc hk hl m ≫ X ◁ testHom u.map := by
  have hpun : (oc.lift (B₁.node m)).punctured =
      ((outerNode pc (underNode qc hk m)).lift u.operation).punctured := by
    rw [← lift_lift_of_square pc qc u oc hop]
    exact lift_node_punctured B₁ oc (Set.image_preimage_eq _ hl.2).symm
  let jS : (outerNode pc (underNode qc hk m)).domain P.points ⟶
      (oc.lift (B₁.node m)).domain C.points :=
    GlobalNode.domainHom C.points (oc.lift (B₁.node m)) (outerNode pc (underNode qc hk m)) u.map
      fun q hq => by
        obtain ⟨i, hi, rfl⟩ := (GlobalNode.mem_puncturedPoints _).1 hq
        rw [hpun] at hi
        obtain ⟨i, hi, rfl⟩ := hi
        exact (GlobalNode.mem_puncturedPoints _).2 ⟨i, hi, u.points_eq i⟩
  exact ⟨discι pc qc hk hl m ≫ jS, by
    rw [Category.assoc, GlobalNode.domainHom_ι, colourι, Category.assoc]⟩

omit [IsIso pc.map] in
/-- Where all labels are punctured it is that through the outer part. -/
theorem overlap_base {m : ChainNode B₁.chain.operation} (hs : m.support = Set.univ)
    (hle : oc.lift (B₁.node m) ≤ (outerNode pc (puncNode hk)).lift u.operation)
    {j : testScheme (PuncturedDiscData.functionsFunctor.obj (m.disc B₁.chain.points)) ⟶
      (oc.lift (B₁.node m)).domain C.points}
    (hj : j ≫ domainι C.points (oc.lift (B₁.node m)) =
      colourι pc qc hk hl m ≫ X ◁ testHom u.map) :
    overlapι qc hk hl hs ≫ j = (pc.restriction (puncNode hk)).base ≫
      GlobalChain.liftDomain u.operation u.map u.points_eq (outerNode pc (puncNode hk)) ≫
        GlobalNode.restrictDomain C.points hle := by
  refine graphsComplement.hom_ext ?_
  simp only [Category.assoc]
  rw [restrictDomain_domainι, liftDomain_domainι, hj, colourι, Category.assoc,
    ← reassoc_of% (isPullback_colourPiece pc qc hk hl hs).w]
  rw [← Category.assoc (GlobalNode.restrictDomain P.points _), restrictDomain_domainι]

omit [IsAlgClosed k] [IsIso pc.map] [IsIso (ChainPoint.Hom.map (ColourChain.Hom.chain qc))] in
/-- The lift to the chain and its restriction lie over the product. -/
theorem liftDomain_restrict_base {m : ChainNode B₁.chain.operation}
    (hle : oc.lift (B₁.node m) ≤ (outerNode pc (puncNode hk)).lift u.operation) :
    (GlobalChain.liftDomain u.operation u.map u.points_eq (outerNode pc (puncNode hk)) ≫
      GlobalNode.restrictDomain C.points hle) ≫ domainι C.points (oc.lift (B₁.node m)) =
      domainι P.points (outerNode pc (puncNode hk)) ≫ X ◁ testHom u.map := by
  rw [Category.assoc, restrictDomain_domainι, liftDomain_domainι]

omit [IsAlgClosed k] in
/-- A composite of maps of bundles that keep those from a third is given where a map out of its
source is determined by them. -/
theorem compOver_eq {G W A Y' Y Z : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {bA : W ⟶ A} {f : A ⟶ Y'} {g : Y' ⟶ Y} {q : Y ⟶ Z} {fA : A ⟶ Z} {b' : W ⟶ Y'} {b : W ⟶ Y}
    {bZ : W ⟶ Z} {S : SchemeTorsor G W} {P : SchemeTorsor G A} {N' : SchemeTorsor G Y'}
    {N : SchemeTorsor G Y} {N₀ : SchemeTorsor G Z} (s : MapOver bA S P) (m : MapOver f P N')
    (r : MapOver g N' N) (toZ : MapOver q N N₀) (piece : MapOver fA P N₀) (t' : MapOver b' S N')
    (t : MapOver b S N) (z : MapOver bZ S N₀) (hb : (f ≫ g) ≫ q = fA)
    (huniq : ∀ a a' : MapOver fA P N₀, s.hom ≫ a.hom = s.hom ≫ a'.hom → a = a')
    (hm : IsCompatible s t' m) (hr : IsCompatible t' t r) (hc : IsCompatible t z toZ)
    (hp : s.hom ≫ piece.hom = z.hom) : (m.compOver r rfl).compOver toZ hb = piece := by
  refine huniq _ _ ?_
  show _ ≫ (_ ≫ _) ≫ _ = _
  rw [hp, Category.assoc, ← Category.assoc, hm.eq, ← Category.assoc, hr.eq, hc.eq]

include hop hl in
omit [IsIso pc.map] in
/-- A map on the disc to a bundle on the whole curve that agrees with that of the outer part gives
one to the chain, where the identifications from a third bundle fix these maps. -/
theorem exists_piece {m : ChainNode B₁.chain.operation} (hs : m.support = Set.univ)
    {Y₀ : Over (Spec (CommRingCat.of k))} {S : SchemeTorsor (hopfGroup k H) Y₀}
    {N₀ : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme C.algebra)}
    {bP : Y₀ ⟶ (outerNode pc (puncNode hk)).domain P.points}
    {b' : Y₀ ⟶ ((outerNode pc (puncNode hk)).lift u.operation).domain C.points}
    {b : Y₀ ⟶ (oc.lift (B₁.node m)).domain C.points} {bZ : Y₀ ⟶ X ⊗ testScheme C.algebra}
    {fA : (outerNode pc (puncNode hk)).domain P.points ⟶ X ⊗ testScheme C.algebra}
    {fD : testScheme (PuncturedDiscData.functionsFunctor.obj (m.disc B₁.chain.points)) ⟶
      X ⊗ testScheme C.algebra}
    (top : MapOver bP S (P.torsor (outerNode pc (puncNode hk))))
    (t' : MapOver b' S (C.torsor ((outerNode pc (puncNode hk)).lift u.operation)))
    (t : MapOver b S (C.torsor (oc.lift (B₁.node m)))) (z : MapOver bZ S N₀)
    (cm : MapOver (domainι C.points (oc.lift (B₁.node m))) (C.torsor (oc.lift (B₁.node m))) N₀)
    (piece : MapOver fA (P.torsor (outerNode pc (puncNode hk))) N₀)
    (disc : MapOver fD (B₁.chain.torsor m) N₀)
    (hA : fA = domainι P.points (outerNode pc (puncNode hk)) ≫ X ◁ testHom u.map)
    (hD : fD = colourι pc qc hk hl m ≫ X ◁ testHom u.map)
    (huniq : ∀ a a' : MapOver fA (P.torsor (outerNode pc (puncNode hk))) N₀,
      top.hom ≫ a.hom = top.hom ≫ a'.hom → a = a')
    (hm : IsCompatible top t' (u.torsor (outerNode pc (puncNode hk))))
    (hr : IsCompatible t' t (C.restrict (lift_le_puncNode pc qc hk hl u oc hop hs)))
    (hc : IsCompatible t z cm) (hp : top.hom ≫ piece.hom = z.hom)
    (hab : (pc.restriction (puncNode hk)).torsor.hom ≫ piece.hom =
      (overlapMap qc hk hl hs).hom ≫ disc.hom) :
    ∃ (j : testScheme (PuncturedDiscData.functionsFunctor.obj (m.disc B₁.chain.points)) ⟶
        (oc.lift (B₁.node m)).domain C.points)
      (v : MapOver j (B₁.chain.torsor m) (C.torsor (oc.lift (B₁.node m)))),
      j ≫ domainι C.points (oc.lift (B₁.node m)) = colourι pc qc hk hl m ≫ X ◁ testHom u.map ∧
        IsPieced pc qc hk hl u oc hs (lift_le_puncNode pc qc hk hl u oc hop hs) v := by
  subst hA hD
  obtain ⟨j, hj⟩ := exists_disc_base pc qc hk hl u oc hop m
  exact ⟨j, cm.lift disc j hj, hj, comp_lift_hom _ _ _ _ cm disc piece hj
    (overlap_base pc qc hk hl u oc hs _ hj) (liftDomain_restrict_base pc hk u oc _) hab
    (compOver_eq top _ _ cm piece t' t z _ huniq hm hr hc hp)⟩

variable (hL : ∀ (m : ChainNode B₁.chain.operation), m.support = Set.univ →
    oc.lift (B₁.node m) ≤ (outerNode pc (puncNode hk)).lift u.operation)
  (j : ∀ (m : ChainNode B₁.chain.operation), m.support = Set.univ →
    (testScheme (PuncturedDiscData.functionsFunctor.obj (m.disc B₁.chain.points)) ⟶
      (oc.lift (B₁.node m)).domain C.points))
  (v : ∀ (m : ChainNode B₁.chain.operation) (hs : m.support = Set.univ),
    MapOver (j m hs) (B₁.chain.torsor m) (C.torsor (oc.lift (B₁.node m))))
  (hj : ∀ (m : ChainNode B₁.chain.operation) (hs : m.support = Set.univ),
    j m hs ≫ domainι C.points (oc.lift (B₁.node m)) =
      colourι pc qc hk hl m ≫ X ◁ testHom u.map)
  (hv : ∀ (m : ChainNode B₁.chain.operation) (hs : m.support = Set.univ),
    IsPieced pc qc hk hl u oc hs (hL m hs) (v m hs))

include hj in
omit [IsIso pc.map] in
/-- The maps from the discs of nodes around all labels commute with restriction. -/
theorem pieces_base {m m' : ChainNode B₁.chain.operation} (hs : m.support = Set.univ)
    (hs' : m'.support = Set.univ) (h : m ≤ m')
    (hle : oc.lift (B₁.node m) ≤ oc.lift (B₁.node m')) :
    j m' hs' ≫ GlobalNode.restrictDomain C.points hle =
      functionsTestHom X (ChainNode.discHom B₁.chain.disjoint h) ≫ j m hs := by
  refine graphsComplement.hom_ext ?_
  rw [Category.assoc, Category.assoc, restrictDomain_domainι, hj m hs, hj m' hs',
    ← colourι_natural pc qc hk hl h, Category.assoc]

include hj hv in
omit [IsIso pc.map] in
/-- Around all labels the maps on the discs commute with restriction. -/
theorem pieces_natural {m m' : ChainNode B₁.chain.operation} (hs : m.support = Set.univ)
    (hs' : m'.support = Set.univ) (h : m ≤ m')
    (hle : oc.lift (B₁.node m) ≤ oc.lift (B₁.node m')) :
    (B₁.chain.restrict h).hom ≫ (v m hs).hom = (v m' hs').hom ≫ (C.restrict hle).hom := by
  have e := eq_of_overlapMap qc hk hl hs'
    (a := (B₁.chain.restrict h).compOver (v m hs) rfl)
    (a' := (v m' hs').compOver (C.restrict hle) (pieces_base pc qc hk hl u oc j hj hs hs' h hle))
    (comp_eq_comp_of_pieces (overlapMap_restrict qc hk hl hs hs' h) (hv m hs) (hv m' hs')
      (C.restrict_trans hle (hL m' hs')))
  have e' := congrArg MapOver.hom e
  exact e'

/-- The map of discs of a node to the part of the curve of its lift. -/
def pieceBase (n : ChainNode B₁.chain.operation) :
    testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc B₁.chain.points)) ⟶
      (oc.lift (B₁.node n)).domain C.points :=
  functionsTestHom X (ChainNode.discHom B₁.chain.disjoint (fullNode_le n)) ≫
    j (fullNode n) rfl ≫ GlobalNode.restrictDomain C.points (lift_fullNode oc n).ge

include hj in
omit [IsAlgClosed k] [IsIso pc.map] in
/-- It is given by the inclusion of the disc. -/
theorem isDiscToCurve_pieceBase (n : ChainNode B₁.chain.operation) :
    IsDiscToCurve (n.disc B₁.chain.points) (u.map ≫ colourAlgebraMap pc qc)
      (pieceBase oc j n ≫ domainι C.points (oc.lift (B₁.node n))) := by
  have h := ((isDiscToCurve_colourι pc qc hk hl (fullNode n)).comp_testHom
    u.map).functionsTestHom_comp (ChainNode.discHom B₁.chain.disjoint (fullNode_le n))
  rw [← hj (fullNode n) rfl] at h
  rw [pieceBase, Category.assoc, Category.assoc, restrictDomain_domainι]
  exact (Category.comp_id (u.map ≫ colourAlgebraMap pc qc)) ▸ h

/-- The map on the disc of a node through the node around all labels over it. -/
def pieceTorsor (n : ChainNode B₁.chain.operation) :
    MapOver (pieceBase oc j n) (B₁.chain.torsor n) (C.torsor (oc.lift (B₁.node n))) :=
  (B₁.chain.restrict (fullNode_le n)).compOver
    ((v (fullNode n) rfl).compOver (C.restrict (lift_fullNode oc n).ge) rfl)
    (by unfold pieceBase; rfl)

include hj hv in
omit [IsIso pc.map] in
/-- It commutes with restriction. -/
theorem pieceTorsor_natural {n n' : ChainNode B₁.chain.operation} (h : n ≤ n')
    (hU : fullNode n ≤ fullNode n') (hle : oc.lift (B₁.node n) ≤ oc.lift (B₁.node n')) :
    (B₁.chain.restrict h).hom ≫ (pieceTorsor oc j v n).hom =
      (pieceTorsor oc j v n').hom ≫ (C.restrict hle).hom := by
  have hLU : oc.lift (B₁.node (fullNode n)) ≤ oc.lift (B₁.node (fullNode n')) :=
    oc.lift_mono (B₁.node_mono hU) (B₁.node_support_nonempty (nonempty_univ B₁))
  show _ ≫ (_ ≫ _ ≫ _) = (_ ≫ _ ≫ _) ≫ _
  rw [← Category.assoc (B₁.chain.restrict h).hom, B₁.chain.restrict_trans,
    ← B₁.chain.restrict_trans hU (fullNode_le n'), Category.assoc,
    ← Category.assoc (B₁.chain.restrict hU).hom,
    pieces_natural pc qc hk hl u oc hL j v hj hv rfl rfl hU hLU]
  simp only [Category.assoc, C.restrict_trans]

include hop hnear hL j v hj hv in
omit [IsIso pc.map] in
/-- **Maps on the discs make a map to the inner part, compatible over the colour.** -/
theorem exists_crossChain_of_pieces :
    ∃ vc : CrossChain C B₁, vc.operation = oc ∧ vc.map = u.map ≫ colourAlgebraMap pc qc ∧
      CrossChain.precomp u pc = vc.postcomp qc := by
  let D : ∀ n, DiscRestriction (B₁.chain.torsor n) (C.torsor (oc.lift (B₁.node n)))
      (graphsComplementι _) (u.map ≫ colourAlgebraMap pc qc) := fun n =>
    ⟨pieceBase oc j n, isDiscToCurve_pieceBase pc qc hk hl u oc j hj n, pieceTorsor oc j v n⟩
  refine ⟨{ operation := oc, map := u.map ≫ colourAlgebraMap pc qc
            points_eq := points_eq_of_square pc qc hl u oc hop, restriction := D
            naturality := fun {n n'} h hn =>
              pieceTorsor_natural pc qc hk hl u oc hL j v hj hv h
                ⟨subset_rfl, fun i hi _ => h.2.1 i hi (hnear _ i hn), fun a ha i hi _ =>
                  h.2.2 a ha i hi (hnear _ i hn)⟩
                (oc.lift_mono (B₁.node_mono h) (B₁.node_support_nonempty hn)) }, rfl, rfl, ?_⟩
  refine crossChain_ext_puncNode hk hop ?_ ?_
  · show u.map ≫ pc.map = (u.map ≫ colourAlgebraMap pc qc) ≫ _
    rw [Category.assoc, colourAlgebraMap, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  · let pl := (puncNode hk).lift (ChainPoint.Hom.operation (ColourChain.Hom.chain qc))
    have hpl : fullNode pl ≤ pl := fullNode_le pl
    have hv' := hv (fullNode pl) rfl
    have hov : (overlapMap qc hk hl (m := fullNode pl) rfl).hom =
        (ChainPoint.Hom.torsor (ColourChain.Hom.chain qc) (puncNode hk)).hom ≫
          (B₁.chain.restrict hpl).hom := rfl
    unfold IsPieced at hv'
    rw [hov, Category.assoc] at hv'
    show ((_ ≫ _) ≫ _) ≫ _ = (_ ≫ (_ ≫ _ ≫ _)) ≫ _
    simp only [Category.assoc]
    rw [reassoc_of% hv']
    simp only [C.restrict_trans]

end LanglandsTheory.Segal

end
