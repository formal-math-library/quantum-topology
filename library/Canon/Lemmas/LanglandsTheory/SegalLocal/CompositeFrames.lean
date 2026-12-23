import Canon.Lemmas.LanglandsTheory.SegalLocal.PartFrames
import Canon.Lemmas.LanglandsTheory.SegalLocal.LocalHoms

/-!
# Frames of two parts that meet over a common part

Let a part with all labels and a part on some labels have the same image in a common part.  The
frames of the first are its bundles.  Those of the second are its bundles put into the frame of
the first at the lift of the node of the common part off all its labels, glued through that node.
Then at a cut of the common part the two frames at its lifts agree.

## Main results

* `LanglandsTheory.exists_topLink`: the gluing through the common part.
* `LanglandsTheory.agreeOn_link`: the frames at the lifts of a cut of the common part agree.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open LanglandsStatement.FactorisationOperation
open AlgebraicGeometry.SchemeTorsor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

open Hecke (topNode le_topNode)

section Nodes

variable {ρ ρ' ρ'' : FactorisationOperation.{w}} (f : ρ ⟶ ρ')

variable {f}

/-- The cut of a node, punctured over no labels, restricts to it. -/
theorem cut_preimage_le {g : ρ'' ⟶ ρ} (n : ChainNode ρ) :
    aroundAll n (labelMap g ⁻¹' ∅) ≤ n :=
  ⟨Set.subset_univ _, fun _ hj => absurd hj (Set.notMem_empty _), fun _ ha => absurd Iff.rfl ha⟩

/-- A node around all labels restricts to the lift of the node off all labels of a part when it is
punctured exactly at the labels of that part and has its inputs. -/
theorem aroundAll_le_lift_top {g : ρ'' ⟶ ρ} (h : (colour ρ').isHecke = true) {Q : Set (Label ρ'')}
    (hQ : labelMap g ⁻¹' Q ⊆ Set.range (labelMap f)) (n : ChainNode ρ)
    (hn : changedLabels n ((topNode h).lift f) ⊆ labelMap g ⁻¹' Q) :
    aroundAll n (labelMap g ⁻¹' Q) ≤ (topNode h).lift f :=
  ⟨Set.subset_univ _,
    fun _ hj _ => (Set.image_univ (f := labelMap f)).ge (hQ hj),
    fun a ha _ hj _ => (Set.image_univ (f := labelMap f)).ge
      (hQ (hn ⟨a, ha, hj⟩))⟩

end Nodes

/-- Successive restrictions of punctured discs give that of their composite. -/
theorem functionsTestHom_seq {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] {D D' D'' : PuncturedDiscData X} (f : D ⟶ D') (g : D' ⟶ D'') :
    functionsTestHom X g ≫ functionsTestHom X f = functionsTestHom X (f ≫ g) :=
  ChainPoint.functionsTestHom_comp f g (f ≫ g) rfl

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ρ : FactorisationOperation.{w}} {R : CommAlgCat.{u} k} {x : Label ρ → (testScheme R ⟶ X)}
  {U Y V : ChainPoint.{u, w} X (hopfGroup k H)} {ou : ρ ⟶ U.operation} {ov : ρ ⟶ Y.operation}
  {φu : R ⟶ U.algebra} {φv : R ⟶ Y.algebra} [IsIso φu] [IsIso φv]
  {hpu : ∀ i, U.points i = testHom φu ≫ x (labelMap ou i)}
  {hpv : ∀ i, Y.points i = testHom φv ≫ x (labelMap ov i)}
  {Q : Set (Label ρ)} {hQ : Set.range (labelMap ou) = Q}
  {hQv : Set.range (labelMap ov) = Set.univ}
  {hU : (colour U.operation).isHecke = true} {hY : (colour Y.operation).isHecke = true}
  (pu : U ⟶ V) (py : Y ⟶ V) [IsIso (ChainPoint.Hom.map pu)]
  (hsqm : φu ≫ ChainPoint.Hom.map pu = φv ≫ ChainPoint.Hom.map py)
  (hV : (colour V.operation).isHecke = true)
  (hs : Function.Surjective (labelMap (ChainPoint.Hom.operation pu)))

include hs in
omit [IsIso φu] [IsIso (ChainPoint.Hom.map pu)] in
/-- The node of the part off all its labels and the lift of that of the common part restrict to
each other. -/
theorem topPart_equiv (hU : (colour U.operation).isHecke = true)
    (hQ : Set.range (labelMap ou) = Q) :
    aroundAll (topNode hU) (labelMap ou ⁻¹' Q) ≤
        (topNode hV).lift (ChainPoint.Hom.operation pu) ∧
      (topNode hV).lift (ChainPoint.Hom.operation pu) ≤
        aroundAll (topNode hU) (labelMap ou ⁻¹' Q) := by
  obtain ⟨h₁, h₂⟩ := topNode_equiv (ChainPoint.Hom.operation pu) hU hV hs
  have hpre : ∀ i, i ∈ labelMap ou ⁻¹' Q := fun i => hQ ▸ Set.mem_range_self i
  exact ⟨(show aroundAll (topNode hU) (labelMap ou ⁻¹' Q) ≤ topNode hU from
      le_topNode hU _ _).trans h₁,
    h₂.trans ⟨subset_rfl, fun j _ _ => hpre j, fun _ _ j _ _ => hpre j⟩⟩

variable [IsAlgClosed k] [Algebra.FinitePresentation k H]
  {T : SchemeTorsor (hopfGroup k H)
    (testScheme (PuncturedDiscData.functionsFunctor.obj (labelsDisc x Set.univ)))}
  {B₀ : Frame T Set.univ}
  (eY : MapOver (functionsTestHom X (innerHom x (labels_subset_refl Set.univ)))
    (partBundle ov φv hpv hQv (topNode hY) (labels_subset_refl Set.univ)) B₀.bundle)

include hsqm hs in
/-- **The second part is glued to a frame of the first through the common part.** -/
theorem exists_topLink (e : ChainNode Y.operation)
    (he : aroundAll e (labelMap ov ⁻¹' Q) ≤ (topNode hV).lift (ChainPoint.Hom.operation py)) :
    ∃ eU : MapOver (functionsTestHom X (innerHom x (labels_subset_refl Q)))
        (partBundle ou φu hpu hQ (topNode hU) (labels_subset_refl Q))
        (partFrame eY e (Set.subset_univ Q)).bundle,
      (ChainPoint.Hom.torsor pu (topNode hV)).hom ≫
          (U.restrict (topPart_equiv pu hV hs hU hQ).1).hom ≫ (topFrame eU).hom =
        (ChainPoint.Hom.torsor py (topNode hV)).hom ≫ (Y.restrict he).hom ≫
          (toFrame eY e (Set.subset_univ Q)).hom := by
  obtain ⟨le₁, le₂⟩ := topPart_equiv pu hV hs hU hQ
  have := LanglandsSpectral.isIso_liftDiscHom (ChainPoint.Hom.operation pu) (ChainPoint.Hom.map pu)
    (ChainPoint.Hom.points_eq pu) (topNode hV)
  have : IsIso (functionsTestHom X (ChainPoint.liftDiscHom (ChainPoint.Hom.operation pu)
      (ChainPoint.Hom.map pu) (ChainPoint.Hom.points_eq pu) (topNode hV))) :=
    inferInstanceAs (IsIso ((algSpec (CommRingCat.of k)).map
      ((PuncturedDiscData.functionsFunctor.map _).op)))
  have := isIso_discHom_of_le_of_le le₁ le₂
  have := isIso_partHom ou φu hpu hQ (topNode hU) (labels_subset_refl Q)
  let g := functionsTestHom X (ChainPoint.liftDiscHom (ChainPoint.Hom.operation pu)
      (ChainPoint.Hom.map pu) (ChainPoint.Hom.points_eq pu) (topNode hV)) ≫
    functionsTestHom X (ChainNode.discHom U.disjoint le₁) ≫
    functionsTestHom X (partHom ou φu hpu hQ (topNode hU) (labels_subset_refl Q))
  let q : MapOver g _ (partBundle ou φu hpu hQ (topNode hU) (labels_subset_refl Q)) :=
    (ChainPoint.Hom.torsor pu (topNode hV)).compOver
      ((U.restrict le₁).compOver (fromPart ou φu hpu hQ (topNode hU) (labels_subset_refl Q)) rfl) rfl
  obtain ⟨eU, heU⟩ := exists_mapOver_factor q
    ((ChainPoint.Hom.torsor py (topNode hV)).compOver
      ((Y.restrict he).compOver (toFrame eY e (Set.subset_univ Q)) rfl) rfl)
    (b := functionsTestHom X (innerHom x (labels_subset_refl Q))) (by
      simp only [g, Category.assoc]
      simp only [functionsTestHom_seq]
      refine ChainPoint.functionsTestHom_congr ?_
      show ((𝟙 R ≫ φu) ≫ 𝟙 _) ≫ ChainPoint.Hom.map pu =
        ((𝟙 R ≫ φv) ≫ 𝟙 _) ≫ ChainPoint.Hom.map py
      simpa using hsqm)
  refine ⟨eU, ?_⟩
  rw [topFrame_hom]
  refine Eq.trans ?_ heU
  show _ = (_ ≫ _ ≫ _) ≫ _
  simp only [Category.assoc]

include hsqm hs in
/-- **The frames of the two parts at the lifts of a cut of the common part agree.** -/
theorem agreeOn_link (e : ChainNode Y.operation)
    (he : aroundAll e (labelMap ov ⁻¹' Q) ≤ (topNode hV).lift (ChainPoint.Hom.operation py))
    (eU : MapOver (functionsTestHom X (innerHom x (labels_subset_refl Q)))
      (partBundle ou φu hpu hQ (topNode hU) (labels_subset_refl Q))
      (partFrame eY e (Set.subset_univ Q)).bundle)
    (heU : (ChainPoint.Hom.torsor pu (topNode hV)).hom ≫
        (U.restrict (topPart_equiv pu hV hs hU hQ).1).hom ≫ (topFrame eU).hom =
      (ChainPoint.Hom.torsor py (topNode hV)).hom ≫ (Y.restrict he).hom ≫
        (toFrame eY e (Set.subset_univ Q)).hom)
    (E : ChainNode V.operation)
    (hc : changedLabels ((aroundAll E ∅).lift (ChainPoint.Hom.operation py)) e ⊆
      labelMap ov ⁻¹' Q) :
    (partFrame eY ((aroundAll E ∅).lift (ChainPoint.Hom.operation py))
        (Set.empty_subset Set.univ)).AgreeOn ∅
      (partFrame eU ((aroundAll E ∅).lift (ChainPoint.Hom.operation pu))
        (Set.empty_subset Q)) := by
  obtain ⟨le₁, le₂⟩ := topPart_equiv pu hV hs hU hQ
  let y := (aroundAll E ∅).lift (ChainPoint.Hom.operation py)
  let z := (aroundAll E ∅).lift (ChainPoint.Hom.operation pu)
  obtain ⟨m₁, h₁, h₁'⟩ := exists_partFrame_restriction eY (m := y) (m' := e)
    (Set.empty_subset Q) (Set.empty_subset Set.univ) (Set.subset_univ Q)
    (aroundAll_preimage_le ov (Set.empty_subset Q) hc)
  have hz : aroundAll z (labelMap ou ⁻¹' ∅) ≤ z := cut_preimage_le z
  have hz' : z ≤ aroundAll z (labelMap ou ⁻¹' ∅) :=
    ⟨(Set.image_univ_of_surjective hs).ge, fun j hj => absurd hj (by rintro ⟨i, hi, -⟩; exact hi),
      fun _ ha => absurd Iff.rfl ha⟩
  have hy : aroundAll y (labelMap ov ⁻¹' ∅) ≤ y := cut_preimage_le y
  have := LanglandsSpectral.isIso_liftDiscHom (ChainPoint.Hom.operation pu) (ChainPoint.Hom.map pu)
    (ChainPoint.Hom.points_eq pu) (aroundAll E ∅)
  have : IsIso (functionsTestHom X (ChainPoint.liftDiscHom (ChainPoint.Hom.operation pu)
      (ChainPoint.Hom.map pu) (ChainPoint.Hom.points_eq pu) (aroundAll E ∅))) :=
    inferInstanceAs (IsIso ((algSpec (CommRingCat.of k)).map
      ((PuncturedDiscData.functionsFunctor.map _).op)))
  have := isIso_discHom_of_le_of_le hz hz'
  let g := functionsTestHom X (ChainPoint.liftDiscHom (ChainPoint.Hom.operation pu)
      (ChainPoint.Hom.map pu) (ChainPoint.Hom.points_eq pu) (aroundAll E ∅)) ≫
    functionsTestHom X (ChainNode.discHom U.disjoint hz)
  let q : MapOver g _ (U.torsor (aroundAll z (labelMap ou ⁻¹' ∅))) :=
    (ChainPoint.Hom.torsor pu (aroundAll E ∅)).compOver (U.restrict hz) rfl
  obtain ⟨t, ht⟩ := exists_mapOver_factor q
    ((ChainPoint.Hom.torsor py (aroundAll E ∅)).compOver
      ((Y.restrict hy).compOver (toFrame eY y (Set.empty_subset Set.univ)) rfl) rfl)
    (b := functionsTestHom X (frameHom (φ := φu) (hp := hpu) (hQ := hQ) z (Set.empty_subset Q)))
    (by
      simp only [g, Category.assoc]
      simp only [functionsTestHom_seq]
      refine ChainPoint.functionsTestHom_congr ?_
      show ((𝟙 R ≫ φu) ≫ 𝟙 _) ≫ ChainPoint.Hom.map pu =
        ((𝟙 R ≫ φv) ≫ 𝟙 _) ≫ ChainPoint.Hom.map py
      simpa using hsqm)
  change ((ChainPoint.Hom.torsor pu (aroundAll E ∅)).hom ≫ (U.restrict hz).hom) ≫ t.hom =
    (ChainPoint.Hom.torsor py (aroundAll E ∅)).hom ≫ (Y.restrict hy).hom ≫
      (toFrame eY y (Set.empty_subset Set.univ)).hom at ht
  rw [Category.assoc] at ht
  refine agreeOn_of_toFrame eU z (Set.empty_subset Q) _ m₁ t h₁ ?_
  have := LanglandsSpectral.isIso_chainTorsor_hom pu (topNode hV)
  have := isIso_restrict_of_le_of_le le₁ le₂
  refine (cancel_epi ((ChainPoint.Hom.torsor pu (topNode hV)).hom ≫ (U.restrict le₁).hom)).1 ?_
  have hE : aroundAll E ∅ ≤ topNode hV := le_topNode hV E ∅
  simp only [Category.assoc]
  rw [reassoc_of% heU, h₁', ← Category.assoc (Y.restrict he).hom, Y.restrict_trans,
    ← Category.assoc (U.restrict le₁).hom, U.restrict_trans,
    ← U.restrict_trans hz (ChainNode.lift_monotone (ChainPoint.Hom.operation pu) hE),
    ← Y.restrict_trans hy (ChainNode.lift_monotone (ChainPoint.Hom.operation py) hE)]
  simp only [Category.assoc]
  rw [← Category.assoc (ChainPoint.Hom.torsor pu (topNode hV)).hom,
    ← ChainPoint.Hom.naturality pu hE, Category.assoc, ht,
    ← Category.assoc (ChainPoint.Hom.torsor py (topNode hV)).hom,
    ← ChainPoint.Hom.naturality py hE, Category.assoc]

end LanglandsTheory

end
