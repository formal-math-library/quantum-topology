import Canon.Lemmas.LanglandsTheory.Hecke.Segal.PartBundles
import Canon.Lemmas.LanglandsSpectral.HK.Segal.DiscLifts
import Canon.Lemmas.LanglandsTheory.Hecke.Segal.DiscRegion
import Canon.Lemmas.LanglandsStatement.Hecke.GlueExists

/-!
# The discs of an inner part at a colour in the curve of the outer part

Let an outer chain on the curve and a chain on discs map to one chain on discs, the latter by a
map that keeps the labels, both along isomorphisms of algebras.  Then every disc of the second
maps to the curve of the first, and with the part off all its labels it has gluing charts in the
part of the curve of its node.

## Main results

* `LanglandsTheory.Segal.hasGlueCharts_colourPiece`, `isPullback_colourPiece`
* `LanglandsTheory.Segal.hasGlueCharts_colourCut`
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor
open BeilinsonDrinfeldGrassmannian (HasGlueCharts CanGlue isPullback_of_preimage)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Segal

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {P : GlobalChain.{u, w} X G} {B₁ E₁ : ColourChain.{u, w} X G} (pc : CrossChain P E₁)
  (qc : B₁ ⟶ E₁)
  (hk : (FactorisationOperation.colour E₁.chain.operation).isHecke = true)

/-- Successive restrictions of parts of the curve compose. -/
theorem restrictDomain_trans {ρ : ModuleOperation.{w}} {R : CommAlgCat.{u} k}
    (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) {n n' n'' : GlobalNode ρ} (h : n ≤ n')
    (h' : n' ≤ n'') : GlobalNode.restrictDomain x h' ≫ GlobalNode.restrictDomain x h =
      GlobalNode.restrictDomain x (h.trans h') := by
  refine graphsComplement.hom_ext ?_
  rw [Category.assoc, restrictDomain_domainι, restrictDomain_domainι, restrictDomain_domainι]

omit [IsSmoothProjectiveCurve X.hom] in
/-- A pullback square precomposed with an isomorphism is one. -/
theorem isPullback_isIso_comp {W P' X' Y' Z' : Over (Spec (CommRingCat.of k))} (δ : W ⟶ P')
    [IsIso δ] {a : P' ⟶ X'} {b : P' ⟶ Y'} {f : X' ⟶ Z'} {g : Y' ⟶ Z'}
    (h : IsPullback a b f g) : IsPullback (δ ≫ a) (δ ≫ b) f g :=
  h.of_iso (asIso δ).symm (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp)
    (by simp)

/-- The node around all labels of the common part with all of them punctured. -/
def puncNode : ChainNode E₁.chain.operation :=
  ⟨Set.univ, Set.univ, ∅, hk, subset_rfl, Set.empty_subset _, fun _ _ _ h => h.elim⟩

/-- The node around all labels of the common part with the punctures of one of the inner part. -/
def underNode (m : ChainNode B₁.chain.operation) : ChainNode E₁.chain.operation :=
  ⟨Set.univ, FactorisationOperation.labelMap (ChainPoint.Hom.operation (ColourChain.Hom.chain qc))
    ⁻¹' m.punctured, ∅, hk, Set.subset_univ _, Set.empty_subset _, fun _ _ _ h => h.elim⟩

/-- Every node so obtained restricts to the one with all punctured. -/
theorem underNode_le_puncNode (m : ChainNode B₁.chain.operation) :
    underNode qc hk m ≤ puncNode hk :=
  ⟨subset_rfl, fun _ _ _ => Set.mem_univ _, fun _ h => absurd Iff.rfl h⟩

/-- The node of the outer part under a node of the common one. -/
abbrev outerNode (n : ChainNode E₁.chain.operation) : GlobalNode P.operation :=
  pc.operation.lift (E₁.node n)

/-- Restriction to a node around all labels restricts in the outer part. -/
theorem outerNode_mono {n n' : ChainNode E₁.chain.operation} (h : n ≤ n')
    (hs : n'.support = Set.univ) : outerNode pc n ≤ outerNode pc n' :=
  pc.operation.lift_mono (E₁.node_mono h)
    (E₁.node_support_nonempty (hs ▸ ⟨⟨0, Nat.succ_pos _⟩, Set.mem_univ _⟩))

variable (hl : Function.Bijective
  (FactorisationOperation.labelMap (ChainPoint.Hom.operation (ColourChain.Hom.chain qc))))

include hl in
/-- Along a bijection of labels the whole lifts to the whole. -/
theorem image_labelMap_univ :
    FactorisationOperation.labelMap (ChainPoint.Hom.operation (ColourChain.Hom.chain qc)) ''
      Set.univ = Set.univ :=
  Set.eq_univ_of_forall fun j => (hl.2 j).imp fun _ h => ⟨Set.mem_univ _, h⟩

variable [IsIso (ChainPoint.Hom.map (ColourChain.Hom.chain qc))]

/-- The disc of a node of the inner part around all labels as one of the common part. -/
def underHom (m : ChainNode B₁.chain.operation) :
    (underNode qc hk m).disc E₁.chain.points ⟶ m.disc B₁.chain.points where
  map := inv (ChainPoint.Hom.map (ColourChain.Hom.chain qc))
  exists_eq q hq := by
    obtain ⟨j, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    obtain ⟨i, rfl⟩ := hl.2 j
    exact ⟨_, (ChainNode.mem_pointsAt _).2 ⟨i, Set.mem_univ _, rfl⟩,
      (congrArg (_ ≫ ·) (ChainPoint.Hom.points_eq (ColourChain.Hom.chain qc) i)).trans
        (testHom_inv_comp _ _)⟩
  mem_punctured p hq := by
    obtain ⟨i, hi, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact Or.inl ((ChainNode.mem_pointsAt _).2 ⟨_, hi,
      ((congrArg (_ ≫ ·) (ChainPoint.Hom.points_eq (ColourChain.Hom.chain qc) i)).trans
        (testHom_inv_comp _ _)).symm⟩)

/-- It is an isomorphism. -/
theorem isIso_underHom {m : ChainNode B₁.chain.operation} (hs : m.support = Set.univ) :
    IsIso (underHom qc hk hl m) := by
  refine ⟨⟨ChainPoint.Hom.map (ColourChain.Hom.chain qc), fun q hq => ?_, fun p hp => Or.inl ?_⟩,
    PuncturedDiscData.Hom.ext (IsIso.inv_hom_id _), PuncturedDiscData.Hom.ext (IsIso.hom_inv_id _)⟩
  · obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact ⟨_, (ChainNode.mem_pointsAt _).2 ⟨_, hs ▸ Set.mem_univ _, rfl⟩,
      (ChainPoint.Hom.points_eq (ColourChain.Hom.chain qc) i).symm⟩
  · obtain ⟨j, hj, rfl⟩ := (ChainNode.mem_pointsAt _).1 hp
    obtain ⟨i, rfl⟩ := hl.2 j
    exact (ChainNode.mem_pointsAt _).2
      ⟨i, hj, ChainPoint.Hom.points_eq (ColourChain.Hom.chain qc) i⟩

/-- Its map of schemes. -/
abbrev underDisc (m : ChainNode B₁.chain.operation) :
    testScheme (PuncturedDiscData.functionsFunctor.obj (m.disc B₁.chain.points)) ⟶
      testScheme (PuncturedDiscData.functionsFunctor.obj
        ((underNode qc hk m).disc E₁.chain.points)) :=
  functionsTestHom X (underHom qc hk hl m)

/-- It is an isomorphism. -/
theorem isIso_underDisc {m : ChainNode B₁.chain.operation} (hs : m.support = Set.univ) :
    IsIso (underDisc qc hk hl m) :=
  have := isIso_underHom qc hk hl hs
  inferInstanceAs (IsIso ((algSpec (CommRingCat.of k)).map
    ((PuncturedDiscData.functionsFunctor.map (underHom qc hk hl m)).op)))

/-- The disc of a node of the inner part in the part of the curve of the outer one. -/
def discι (m : ChainNode B₁.chain.operation) :
    testScheme (PuncturedDiscData.functionsFunctor.obj (m.disc B₁.chain.points)) ⟶
      (outerNode pc (underNode qc hk m)).domain P.points :=
  underDisc qc hk hl m ≫ (pc.restriction (underNode qc hk m)).base

/-- The disc of a node of the inner part in the product of the curve with the test scheme. -/
def colourι (m : ChainNode B₁.chain.operation) :
    testScheme (PuncturedDiscData.functionsFunctor.obj (m.disc B₁.chain.points)) ⟶
      X ⊗ testScheme P.algebra :=
  discι pc qc hk hl m ≫ domainι P.points _

/-- The map of algebras from the outer part to the inner one through the common part. -/
abbrev colourAlgebraMap : P.algebra ⟶ B₁.chain.algebra :=
  pc.map ≫ inv (ChainPoint.Hom.map (ColourChain.Hom.chain qc))

/-- It is given by the inclusion of the disc. -/
theorem isDiscToCurve_colourι (m : ChainNode B₁.chain.operation) :
    IsDiscToCurve (m.disc B₁.chain.points) (colourAlgebraMap pc qc)
      (colourι pc qc hk hl m) := by
  rw [colourι, discι, Category.assoc]
  exact (pc.restriction (underNode qc hk m)).isDiscToCurve.functionsTestHom_comp
    (underHom qc hk hl m)

variable [IsAlgClosed k]

/-- It commutes with restriction. -/
theorem colourι_natural {m m' : ChainNode B₁.chain.operation} (h : m ≤ m') :
    functionsTestHom X (ChainNode.discHom B₁.chain.disjoint h) ≫ colourι pc qc hk hl m =
      colourι pc qc hk hl m' := by
  refine discToCurve_eq ?_ (isDiscToCurve_colourι pc qc hk hl m')
  exact Category.comp_id (colourAlgebraMap pc qc) ▸
    (isDiscToCurve_colourι pc qc hk hl m).functionsTestHom_comp
      (ChainNode.discHom B₁.chain.disjoint h)

omit [IsAlgClosed k] [IsIso (ChainPoint.Hom.map (ColourChain.Hom.chain qc))] in
include hl in
/-- A node of the inner part around all labels restricts to the one with all punctured. -/
theorem le_puncNode_lift {m : ChainNode B₁.chain.operation} (hs : m.support = Set.univ) :
    m ≤ (puncNode hk).lift (ChainPoint.Hom.operation (ColourChain.Hom.chain qc)) :=
  chainNode_le_of_punctured_eq_univ m hs (image_labelMap_univ qc hl)

/-- The bundle of the common part with all labels punctured maps to that of the inner part. -/
def overlapMap {m : ChainNode B₁.chain.operation} (hs : m.support = Set.univ) :=
  (ChainPoint.Hom.torsor (ColourChain.Hom.chain qc) (puncNode hk)).comp
    (B₁.chain.restrict (le_puncNode_lift qc hk hl hs))

/-- The map of discs under it. -/
abbrev overlapι {m : ChainNode B₁.chain.operation} (hs : m.support = Set.univ) :
    testScheme (PuncturedDiscData.functionsFunctor.obj ((puncNode hk).disc E₁.chain.points)) ⟶
      testScheme (PuncturedDiscData.functionsFunctor.obj (m.disc B₁.chain.points)) :=
  functionsTestHom X (ChainPoint.liftDiscHom _ _
      (ChainPoint.Hom.points_eq (ColourChain.Hom.chain qc)) (puncNode hk)) ≫
    functionsTestHom X (ChainNode.discHom B₁.chain.disjoint (le_puncNode_lift qc hk hl hs))

omit [IsAlgClosed k] in
/-- It is restriction to the punctured disc. -/
theorem overlapι_underDisc {m : ChainNode B₁.chain.operation} (hs : m.support = Set.univ) :
    overlapι qc hk hl hs ≫ underDisc qc hk hl m = functionsTestHom X
      (ChainNode.discHom E₁.chain.disjoint (underNode_le_puncNode qc hk m)) := by
  rw [overlapι, Category.assoc,
    ChainPoint.functionsTestHom_comp (underHom qc hk hl m)
      (ChainNode.discHom B₁.chain.disjoint (le_puncNode_lift qc hk hl hs))
      (underHom qc hk hl m ≫ ChainNode.discHom B₁.chain.disjoint
        (le_puncNode_lift qc hk hl hs)) rfl]
  refine ChainPoint.functionsTestHom_comp _ _ _ ?_
  show (inv (ChainPoint.Hom.map (ColourChain.Hom.chain qc)) ≫ 𝟙 _) ≫
    ChainPoint.Hom.map (ColourChain.Hom.chain qc) = 𝟙 _
  rw [Category.comp_id, IsIso.inv_hom_id]

variable [IsIso pc.map]

/-- The part off all labels and the disc of a node have gluing charts in the part of the curve
of the node. -/
theorem hasGlueCharts_colourPiece {m : ChainNode B₁.chain.operation} (hs : m.support = Set.univ) :
    HasGlueCharts (GlobalNode.restrictDomain P.points
      (outerNode_mono pc (underNode_le_puncNode qc hk m) rfl)) (discι pc qc hk hl m) := by
  let n₀ : ChainNode E₁.chain.operation :=
    ⟨Set.univ, ∅, ∅, hk, Set.empty_subset _, Set.empty_subset _, fun _ _ _ h => h.elim⟩
  have h₀ : n₀ ≤ underNode qc hk m :=
    ⟨subset_rfl, fun _ h _ => h.elim, fun _ h => absurd Iff.rfl h⟩
  have h₁ := outerNode_mono pc h₀ rfl
  have h₂ := outerNode_mono pc (underNode_le_puncNode qc hk m) rfl
  have hc := hasGlueCharts_restriction pc (m := n₀) (e := puncNode hk) rfl rfl (h₁.trans h₂) rfl
  have : IsOpenImmersion (GlobalNode.restrictDomain P.points h₁).left := by
    obtain ⟨_, _, hg⟩ := exists_hasGlueCharts_restrictDomain P.points h₁
    exact hg.1
  have : IsOpenImmersion (𝟙 ((outerNode pc (puncNode hk)).domain P.points) : _ ⟶ _).left := by
    rw [Over.id_left]
    infer_instance
  have := isIso_underDisc qc hk hl hs
  have hU : IsPullback (𝟙 ((outerNode pc (puncNode hk)).domain P.points))
      (GlobalNode.restrictDomain P.points h₂) (GlobalNode.restrictDomain P.points (h₁.trans h₂))
      (GlobalNode.restrictDomain P.points h₁) :=
    isPullback_of_preimage ((Category.id_comp _).trans (restrictDomain_trans P.points h₁ h₂).symm)
      fun z _ _ => ⟨z, rfl⟩
  have hD : IsPullback
      (underDisc qc hk hl m ≫ functionsTestHom X (ChainNode.discHom E₁.chain.disjoint h₀))
      (discι pc qc hk hl m) (pc.restriction n₀).base (GlobalNode.restrictDomain P.points h₁) :=
    isPullback_isIso_comp (underDisc qc hk hl m) (isPullback_restriction pc (m := n₀) rfl rfl
      h₀ h₁ (show (underNode qc hk m).support = Set.univ from rfl)).flip
  refine hc.of_isPullback (c₀ := GlobalNode.restrictDomain P.points h₁)
    (pU := 𝟙 ((outerNode pc (puncNode hk)).domain P.points))
    (jU' := GlobalNode.restrictDomain P.points h₂)
    (pD := underDisc qc hk hl m ≫ functionsTestHom X (ChainNode.discHom E₁.chain.disjoint h₀))
    hU hD

omit [IsIso pc.map] in
/-- They meet in the punctured disc. -/
theorem isPullback_colourPiece {m : ChainNode B₁.chain.operation} (hs : m.support = Set.univ) :
    IsPullback (pc.restriction (puncNode hk)).base (overlapι qc hk hl hs)
      (GlobalNode.restrictDomain P.points (outerNode_mono pc (underNode_le_puncNode qc hk m) rfl))
      (discι pc qc hk hl m) := by
  let n₀ : ChainNode E₁.chain.operation :=
    ⟨Set.univ, ∅, ∅, hk, Set.empty_subset _, Set.empty_subset _, fun _ _ _ h => h.elim⟩
  have h₀ : n₀ ≤ underNode qc hk m :=
    ⟨subset_rfl, fun _ h _ => h.elim, fun _ h => absurd Iff.rfl h⟩
  have h₁ := outerNode_mono pc h₀ rfl
  have h₂ := outerNode_mono pc (underNode_le_puncNode qc hk m) rfl
  have hle := underNode_le_puncNode qc hk m
  have htot := isPullback_restriction pc (m := n₀) rfl rfl (h₀.trans hle) (h₁.trans h₂)
    (show (puncNode hk).support = Set.univ from rfl)
  have hr := isPullback_restriction pc (m := n₀) rfl rfl h₀ h₁
    (show (underNode qc hk m).support = Set.univ from rfl)
  have hn : (pc.restriction (puncNode hk)).base ≫ GlobalNode.restrictDomain P.points h₂ =
      functionsTestHom X (ChainNode.discHom E₁.chain.disjoint hle) ≫
        (pc.restriction (underNode qc hk m)).base := by
    refine graphsComplement.hom_ext ?_
    rw [Category.assoc, restrictDomain_domainι, Category.assoc]
    refine discToCurve_eq (pc.restriction (puncNode hk)).isDiscToCurve ?_
    have h := (pc.restriction (underNode qc hk m)).isDiscToCurve.functionsTestHom_comp
      (ChainNode.discHom E₁.chain.disjoint hle)
    rwa [show pc.map ≫ (ChainNode.discHom E₁.chain.disjoint hle).map = pc.map from
      Category.comp_id _] at h
  have hsq : IsPullback (pc.restriction (puncNode hk)).base
      (functionsTestHom X (ChainNode.discHom E₁.chain.disjoint hle))
      (GlobalNode.restrictDomain P.points h₂) (pc.restriction (underNode qc hk m)).base := by
    refine IsPullback.of_bot ?_ hn hr
    rw [restrictDomain_trans, ChainPoint.functionsTestHom_comp
      (ChainNode.discHom E₁.chain.disjoint h₀) (ChainNode.discHom E₁.chain.disjoint hle)
      (ChainNode.discHom E₁.chain.disjoint (h₀.trans hle)) (Category.id_comp _)]
    exact htot
  have := isIso_underDisc qc hk hl hs
  exact hsq.of_iso (Iso.refl _) (Iso.refl _) (asIso (underDisc qc hk hl m)).symm (Iso.refl _)
    (by simp) (by simp [← overlapι_underDisc qc hk hl hs]) (by simp) (by simp [discι])

/-- For a cut they have gluing charts in the whole product. -/
theorem hasGlueCharts_colourCut {m : ChainNode B₁.chain.operation} (hs : m.support = Set.univ)
    (hm : m.punctured = ∅) :
    HasGlueCharts (domainι P.points (outerNode pc (puncNode hk))) (colourι pc qc hk hl m) := by
  have : IsIso (domainι P.points (outerNode pc (underNode qc hk m))) :=
    GlobalNode.isIso_ι P.points (pc.lift_punctured_eq_empty
      (show (underNode qc hk m).punctured = ∅ by simp [underNode, hm]))
  refine (hasGlueCharts_colourPiece pc qc hk hl hs).of_isPullback
    (c₀ := inv (domainι P.points (outerNode pc (underNode qc hk m))))
    (pU := 𝟙 _) (pD := 𝟙 _) (IsPullback.of_horiz_isIso ⟨?_⟩) (IsPullback.of_horiz_isIso ⟨?_⟩)
  · rw [Category.id_comp, IsIso.eq_comp_inv, restrictDomain_domainι]
  · rw [Category.id_comp, IsIso.eq_comp_inv]
    rfl

omit [IsIso pc.map] in
/-- For a cut they meet in the punctured disc. -/
theorem isPullback_colourCut {m : ChainNode B₁.chain.operation} (hs : m.support = Set.univ)
    (hm : m.punctured = ∅) :
    IsPullback (pc.restriction (puncNode hk)).base (overlapι qc hk hl hs)
      (domainι P.points (outerNode pc (puncNode hk))) (colourι pc qc hk hl m) := by
  have : IsIso (domainι P.points (outerNode pc (underNode qc hk m))) :=
    GlobalNode.isIso_ι P.points (pc.lift_punctured_eq_empty
      (show (underNode qc hk m).punctured = ∅ by simp [underNode, hm]))
  exact (isPullback_colourPiece pc qc hk hl hs).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (asIso (domainι P.points (outerNode pc (underNode qc hk m)))) (by simp) (by simp)
    (by simp [restrictDomain_domainι]) (by simp [colourι])

end LanglandsTheory.Segal

end
