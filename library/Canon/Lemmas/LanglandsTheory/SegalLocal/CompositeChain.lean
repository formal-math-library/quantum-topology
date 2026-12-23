import Canon.Lemmas.LanglandsTheory.SegalLocal.CompositeFrames
import Canon.Lemmas.LanglandsTheory.SegalLocal.CompositeCuts

/-!
# Chains glued from two parts along a common part

Let a part with all labels and a part on some of them have the same image in a common part, and
let their cuts meet in nodes of the common part.  Then the frames of the two parts form special
cuts, whose chain maps to both parts, with one morphism to the common part.

## Main results

* `LanglandsTheory.exists_chain_of_parts`: compatible chains over the parts glue.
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

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H]

section Into

variable {A U Y V : ChainPoint.{u, w} X (hopfGroup k H)}
  {hA : (colour A.operation).isHecke = true} {ou : A.operation ⟶ U.operation}
  {ov : A.operation ⟶ Y.operation} {φu : A.algebra ⟶ U.algebra} {φv : A.algebra ⟶ Y.algebra}
  [IsIso φu] [IsIso φv]
  {hpu : ∀ i, U.points i = testHom φu ≫ A.points (labelMap ou i)}
  {hpv : ∀ i, Y.points i = testHom φv ≫ A.points (labelMap ov i)}
  {Q : Set (Label A.operation)} {hQ : Set.range (labelMap ou) = Q}
  {hQv : Set.range (labelMap ov) = Set.univ}
  {hU : (colour U.operation).isHecke = true} {hY : (colour Y.operation).isHecke = true}
  {T : SchemeTorsor (hopfGroup k H)
    (testScheme (PuncturedDiscData.functionsFunctor.obj (labelsDisc A.points Set.univ)))}
  (eY : MapOver (functionsTestHom X (innerHom A.points (labels_subset_refl Set.univ)))
    (partBundle ov φv hpv hQv (topNode hY) (labels_subset_refl Set.univ))
    (Frame.top : Frame T Set.univ).bundle)
  (e : MapOver (functionsTestHom X (labelsHom A.points (subset_refl Set.univ))) T
    (A.torsor (topNode hA)))

omit [IsIso φu] in
/-- A chain with the frames of the part with all labels maps to it, by the given bundle off all
labels. -/
theorem exists_chainHom_after
    (hF : ∀ y : ChainNode Y.operation,
      ((chainFrame A hA ((aroundAll y ∅).lift ov) ∅).changeTop e).AgreeOn ∅
        (partFrame eY y (Set.empty_subset Set.univ))) :
    ∃ (cv : A ⟶ Y), ChainPoint.Hom.operation cv = ov ∧ ChainPoint.Hom.map cv = φv ∧
      ∀ (n : ChainNode A.operation)
        (hn : aroundAll n ∅ ≤ (topNode hY).lift (ChainPoint.Hom.operation cv)),
        (ChainPoint.Hom.torsor cv (topNode hY)).hom ≫ (A.restrict hn).hom =
          (Y.restrict (le_topNode hY (topNode hY) (labelMap ov ⁻¹' Set.univ))).hom ≫
            (topFrame eY).hom ≫ e.hom ≫ (A.restrict (le_topNode hA n ∅)).hom := by
  let τ : MapOver (functionsTestHom X (partHom ov φv hpv hQv (topNode hY)
      (subset_refl Set.univ))) (Y.torsor (topNode hY)) T :=
    (Y.restrict (le_topNode hY (topNode hY) (labelMap ov ⁻¹' Set.univ))).compOver (topFrame eY) (by
      rw [functionsTestHom_seq]
      refine ChainPoint.functionsTestHom_congr ?_
      show (𝟙 A.algebra ≫ φv) ≫ 𝟙 _ = φv
      simp)
  obtain ⟨cv, ho, hm, htop⟩ := exists_chainHom_of_frames (hA := hA) hY ov φv hpv hQv e τ fun c => by
    obtain ⟨m₁, h₁, h₂⟩ := exists_outer eY c (Set.empty_subset Set.univ)
    replace h₁ : m₁.hom = (partFrame eY c (Set.empty_subset Set.univ)).toBundle.hom :=
      (Category.id_comp _).symm.trans h₁
    refine ⟨partFrame eY c (Set.empty_subset Set.univ),
      (toFrame eY c (Set.empty_subset Set.univ)).compOver
        (MapOver.idMap _ (labelsHom_refl (x := A.points) subset_rfl)) (by
          rw [functionsTestHom_seq]
          refine ChainPoint.functionsTestHom_congr ?_
          show 𝟙 A.algebra ≫ 𝟙 A.algebra ≫ φv = φv
          simp), ?_, hF c⟩
    show _ ≫ _ ≫ 𝟙 _ = (_ ≫ _) ≫ _
    rw [Category.comp_id, Category.assoc, ← h₁, h₂, ← Category.assoc, Y.restrict_trans]
  refine ⟨cv, ho, hm, fun n hn => ?_⟩
  have hn' : aroundAll n ∅ ≤ (topNode hY).lift ov := by rw [← ho]; exact hn
  have hτ : τ.hom = (Y.restrict (le_topNode hY (topNode hY) (labelMap ov ⁻¹' Set.univ))).hom ≫
    (topFrame eY).hom := rfl
  have e₁ := congrArg (· ≫ (A.restrict hn').hom) htop
  simp only [Category.assoc, A.restrict_trans] at e₁
  refine e₁.trans ?_
  rw [hτ, Category.assoc]

variable (pu : U ⟶ V) (py : Y ⟶ V) [IsIso (ChainPoint.Hom.map pu)]
  (hsqm : φu ≫ ChainPoint.Hom.map pu = φv ≫ ChainPoint.Hom.map py)
  (hsq : ou ≫ ChainPoint.Hom.operation pu = ov ≫ ChainPoint.Hom.operation py)
  (hV : (colour V.operation).isHecke = true)
  (hs : Function.Surjective (labelMap (ChainPoint.Hom.operation pu)))
  (he : aroundAll ((topNode hV).lift (ChainPoint.Hom.operation py)) (labelMap ov ⁻¹' Q) ≤
    (topNode hV).lift (ChainPoint.Hom.operation py))
  (eU : MapOver (functionsTestHom X (innerHom A.points (labels_subset_refl Q)))
    (partBundle ou φu hpu hQ (topNode hU) (labels_subset_refl Q))
    (partFrame eY ((topNode hV).lift (ChainPoint.Hom.operation py)) (Set.subset_univ Q)).bundle)
  (heU : (ChainPoint.Hom.torsor pu (topNode hV)).hom ≫
      (U.restrict (topPart_equiv pu hV hs hU hQ).1).hom ≫ (topFrame eU).hom =
    (ChainPoint.Hom.torsor py (topNode hV)).hom ≫ (Y.restrict he).hom ≫
      (toFrame eY ((topNode hV).lift (ChainPoint.Hom.operation py)) (Set.subset_univ Q)).hom)

include hsqm hsq heU in
/-- Such a chain maps to the other part over the common one. -/
theorem exists_chainHom_over {cv : A ⟶ Y} (ho : ChainPoint.Hom.operation cv = ov)
    (hm : ChainPoint.Hom.map cv = φv)
    (htop : ∀ (n : ChainNode A.operation)
      (hn : aroundAll n ∅ ≤ (topNode hY).lift (ChainPoint.Hom.operation cv)),
      (ChainPoint.Hom.torsor cv (topNode hY)).hom ≫ (A.restrict hn).hom =
        (Y.restrict (le_topNode hY (topNode hY) (labelMap ov ⁻¹' Set.univ))).hom ≫
          (topFrame eY).hom ≫ e.hom ≫ (A.restrict (le_topNode hA n ∅)).hom)
    (hout : ∀ (z : ChainNode U.operation) (E : ChainNode V.operation),
      changedLabels (z.lift ou) ((E.lift (ChainPoint.Hom.operation py)).lift ov) ⊆ Q)
    (hF : ∀ z : ChainNode U.operation,
      ((chainFrame A hA (z.lift ou) ∅).changeTop e).AgreeOn ∅
        (partFrame eU z (Set.empty_subset Q))) :
    ∃ cu : A ⟶ U, ChainPoint.Hom.operation cu = ou ∧ ChainPoint.Hom.map cu = φu ∧
      cu ≫ pu = cv ≫ py := by
  have hgo : ou ≫ ChainPoint.Hom.operation pu = ChainPoint.Hom.operation (cv ≫ py) := by
    show _ = ChainPoint.Hom.operation cv ≫ ChainPoint.Hom.operation py
    rw [ho]
    exact hsq
  refine exists_chainHom_over_part pu (cv ≫ py) ou φu hpu hgo
    (by show _ = ChainPoint.Hom.map cv ≫ ChainPoint.Hom.map py; rw [hm]; exact hsqm)
    hU hV hs fun z => ?_
  obtain ⟨le₁, -⟩ := topPart_equiv pu hV hs hU hQ
  let y₀ := (topNode hV).lift (ChainPoint.Hom.operation py)
  obtain ⟨m₁, h₁, h₂⟩ := exists_outer eU z (Set.empty_subset Q)
  obtain ⟨mo, ho₁, ho₂⟩ := exists_outer eY y₀ (Set.subset_univ Q)
  replace ho₁ : mo.hom = (partFrame eY y₀ (Set.subset_univ Q)).toBundle.hom :=
    (Category.id_comp _).symm.trans ho₁
  obtain ⟨_, i, hi⟩ := (hF z).restricts
  change (partFrame eU z (Set.empty_subset Q)).toBundle.hom ≫ i.hom =
    e.hom ≫ (A.restrict (le_topNode hA (z.lift ou) ∅)).hom at hi
  have hn : aroundAll (z.lift ou) ∅ ≤ (aroundAll z ∅).lift ou :=
    ⟨Set.subset_univ _, fun _ hj => absurd hj (Set.notMem_empty _),
      fun _ ha => absurd Iff.rfl ha⟩
  have hzp : aroundAll z (labelMap ou ⁻¹' ∅) ≤ (topNode hV).lift (ChainPoint.Hom.operation pu) :=
    (le_topPart hQ hU z (Set.empty_subset Q)).trans le₁
  refine ⟨z.lift ou, hn, hzp, (toFrame eU z (Set.empty_subset Q)).compOver i (by
    rw [functionsTestHom_seq, functionsTestHom_seq]
    refine ChainPoint.functionsTestHom_congr ?_
    show 𝟙 A.algebra ≫ 𝟙 A.algebra ≫ φu = 𝟙 A.algebra ≫ φu
    simp), ?_⟩
  have hn' : aroundAll (z.lift ou) ∅ ≤
      (aroundAll y₀ (labelMap ov ⁻¹' Q)).lift (ChainPoint.Hom.operation cv) := by
    rw [ho]
    refine ⟨Set.subset_univ _, fun _ hj => absurd hj (Set.notMem_empty _),
      fun a ha j hj _ => ⟨(Set.range_eq_univ.1 hQv j).choose, ?_,
        (Set.range_eq_univ.1 hQv j).choose_spec⟩⟩
    show labelMap ov _ ∈ Q
    rw [(Set.range_eq_univ.1 hQv j).choose_spec]
    exact hout z (topNode hV) ⟨a, ha, hj⟩
  have key : (toFrame eY y₀ (Set.subset_univ Q)).hom ≫ m₁.hom ≫ i.hom =
      (ChainPoint.Hom.torsor cv (aroundAll y₀ (labelMap ov ⁻¹' Q))).hom ≫
        (A.restrict hn').hom := by
    let g := functionsTestHom X (ChainPoint.liftDiscHom (ChainPoint.Hom.operation cv)
      (ChainPoint.Hom.map cv) (ChainPoint.Hom.points_eq cv) (aroundAll y₀ (labelMap ov ⁻¹' Q))) ≫
        functionsTestHom X (ChainNode.discHom A.disjoint hn')
    let a : MapOver g (Y.torsor (aroundAll y₀ (labelMap ov ⁻¹' Q)))
        (A.torsor (aroundAll (z.lift ou) ∅)) :=
      ((toFrame eY y₀ (Set.subset_univ Q)).compOver m₁ rfl).compOver i (by
        simp only [g]
        rw [functionsTestHom_seq, functionsTestHom_seq, functionsTestHom_seq]
        refine ChainPoint.functionsTestHom_congr ?_
        show 𝟙 A.algebra ≫ 𝟙 A.algebra ≫ 𝟙 A.algebra ≫ φv =
          𝟙 A.algebra ≫ ChainPoint.Hom.map cv
        simp [hm])
    let b : MapOver g (Y.torsor (aroundAll y₀ (labelMap ov ⁻¹' Q)))
        (A.torsor (aroundAll (z.lift ou) ∅)) :=
      (ChainPoint.Hom.torsor cv (aroundAll y₀ (labelMap ov ⁻¹' Q))).compOver (A.restrict hn') rfl
    have hab : a = b := by
      refine Hecke.mapOver_eq_of_topNode (le_topNode hY y₀ (labelMap ov ⁻¹' Q)) rfl ?_
      have hl := le_topPart hQv hY y₀ (Set.subset_univ Q)
      have hl₀ := le_topNode hY (topNode hY) (labelMap ov ⁻¹' Set.univ)
      show (Y.restrict (le_topNode hY y₀ (labelMap ov ⁻¹' Q))).hom ≫
          ((toFrame eY y₀ (Set.subset_univ Q)).hom ≫ m₁.hom) ≫ i.hom =
        (Y.restrict (le_topNode hY y₀ (labelMap ov ⁻¹' Q))).hom ≫
          (ChainPoint.Hom.torsor cv (aroundAll y₀ (labelMap ov ⁻¹' Q))).hom ≫ (A.restrict hn').hom
      rw [← Category.assoc (Y.restrict _).hom
          (ChainPoint.Hom.torsor cv (aroundAll y₀ (labelMap ov ⁻¹' Q))).hom,
        ChainPoint.Hom.naturality cv (le_topNode hY y₀ (labelMap ov ⁻¹' Q)),
        Category.assoc (ChainPoint.Hom.torsor cv (topNode hY)).hom, A.restrict_trans,
        htop, ← hi, ← h₁, ← ho₁, ← Y.restrict_trans hl hl₀]
      simp only [Category.assoc]
      rw [reassoc_of% ho₂]
    exact (Category.assoc _ _ _).symm.trans (congrArg MapOver.hom hab)
  show _ ≫ _ ≫ (toFrame eU z (Set.empty_subset Q)).hom ≫ i.hom =
    (((ChainPoint.Hom.torsor py (topNode hV)).hom ≫ (ChainPoint.Hom.torsor cv y₀).hom) ≫ _) ≫ _
  rw [← U.restrict_trans (le_topPart hQ hU z (Set.empty_subset Q)) le₁, Category.assoc,
    ← Category.assoc (U.restrict (le_topPart hQ hU z (Set.empty_subset Q))).hom, ← h₂,
    Category.assoc, reassoc_of% heU, key, ← Category.assoc (Y.restrict he).hom,
    ChainPoint.Hom.naturality cv he]
  simp only [Category.assoc, A.restrict_trans]
  rfl

end Into

section Glue

variable {ρ : FactorisationOperation.{w}} {R : CommAlgCat.{u} k} {x : Label ρ → (testScheme R ⟶ X)}
  {U Y V : ChainPoint.{u, w} X (hopfGroup k H)} {ou : ρ ⟶ U.operation} {ov : ρ ⟶ Y.operation}
  {φu : R ⟶ U.algebra} {φv : R ⟶ Y.algebra} [IsIso φu] [IsIso φv]
  {hpu : ∀ i, U.points i = testHom φu ≫ x (labelMap ou i)}
  {hpv : ∀ i, Y.points i = testHom φv ≫ x (labelMap ov i)}
  {Q : Set (Label ρ)} {hQ : Set.range (labelMap ou) = Q}
  {hQv : Set.range (labelMap ov) = Set.univ}
  {hU : (colour U.operation).isHecke = true} {hY : (colour Y.operation).isHecke = true}
  {T : SchemeTorsor (hopfGroup k H)
    (testScheme (PuncturedDiscData.functionsFunctor.obj (labelsDisc x Set.univ)))}
  (eY : MapOver (functionsTestHom X (innerHom x (labels_subset_refl Set.univ)))
    (partBundle ov φv hpv hQv (topNode hY) (labels_subset_refl Set.univ))
    (Frame.top : Frame T Set.univ).bundle)
  (pu : U ⟶ V) (py : Y ⟶ V) [IsIso (ChainPoint.Hom.map pu)]
  (hsqm : φu ≫ ChainPoint.Hom.map pu = φv ≫ ChainPoint.Hom.map py)
  (hsq : ou ≫ ChainPoint.Hom.operation pu = ov ≫ ChainPoint.Hom.operation py)
  (hV : (colour V.operation).isHecke = true)
  (hs : Function.Surjective (labelMap (ChainPoint.Hom.operation pu)))
  (he : aroundAll ((topNode hV).lift (ChainPoint.Hom.operation py)) (labelMap ov ⁻¹' Q) ≤
    (topNode hV).lift (ChainPoint.Hom.operation py))
  (eU : MapOver (functionsTestHom X (innerHom x (labels_subset_refl Q)))
    (partBundle ou φu hpu hQ (topNode hU) (labels_subset_refl Q))
    (partFrame eY ((topNode hV).lift (ChainPoint.Hom.operation py)) (Set.subset_univ Q)).bundle)
  (heU : (ChainPoint.Hom.torsor pu (topNode hV)).hom ≫
      (U.restrict (topPart_equiv pu hV hs hU hQ).1).hom ≫ (topFrame eU).hom =
    (ChainPoint.Hom.torsor py (topNode hV)).hom ≫ (Y.restrict he).hom ≫
      (toFrame eY ((topNode hV).lift (ChainPoint.Hom.operation py)) (Set.subset_univ Q)).hom)

include hsqm hsq hs he eU heU in
/-- The frames of the two parts at their cuts form special cuts, when the cuts of the two parts
meet in nodes of the common part and cover every cut. -/
theorem exists_linkedCuts
    (nest : ∀ (y : ChainNode Y.operation) (z : ChainNode U.operation),
      ∃ E : ChainNode V.operation,
        changedLabels y (E.lift (ChainPoint.Hom.operation py)) ⊆
            labelMap ov ⁻¹' changedLabels (y.lift ov) (z.lift ou) ∧
          changedLabels (E.lift (ChainPoint.Hom.operation pu)) z ⊆
            labelMap ou ⁻¹' changedLabels (y.lift ov) (z.lift ou))
    (cover : ∀ (n : ChainNode ρ) i,
      (∃ y : ChainNode Y.operation, changedLabels n (y.lift ov) ⊆ offCluster i) ∨
        ∃ z : ChainNode U.operation, changedLabels n (z.lift ou) ⊆ offCluster i) :
    ∃ S : LocalCuts T,
      (∀ y : ChainNode Y.operation,
        S.IsFrameAt (y.lift ov) (partFrame eY y (Set.empty_subset Set.univ))) ∧
      ∀ z : ChainNode U.operation,
        S.IsFrameAt (z.lift ou) (partFrame eU z (Set.empty_subset Q)) := by
  have hrange : Set.range (labelMap (ChainPoint.Hom.operation py)) ⊆ labelMap ov ⁻¹' Q := by
    rintro _ ⟨l, rfl⟩
    refine hQ ▸ ⟨labelMap (ChainPoint.Hom.operation pu) l, ?_⟩
    rw [← labelMap_comp, ← labelMap_comp, hsq]
  have link : ∀ (y : ChainNode Y.operation) (z : ChainNode U.operation),
      (partFrame eY y (Set.empty_subset Set.univ)).AgreeOn (changedLabels (y.lift ov) (z.lift ou))
        (partFrame eU z (Set.empty_subset Q)) := by
    intro y z
    obtain ⟨E, h₁, h₂⟩ := nest y z
    refine (((agreeOn_partFrame eY y ((aroundAll E ∅).lift (ChainPoint.Hom.operation py))).mono
      (changedLabels_lift_mono h₁)).trans ?_).trans
      ((agreeOn_partFrame eU ((aroundAll E ∅).lift (ChainPoint.Hom.operation pu)) z).mono
        (changedLabels_lift_mono h₂))
    exact (agreeOn_link pu py hsqm hV hs eY _ he eU heU E
      ((changedLabels_lift_subset _ _).trans hrange)).mono (Set.empty_subset _)
  refine ⟨{
    Index := ChainNode Y.operation ⊕ ChainNode U.operation
    cut := Sum.elim (fun y => y.lift ov) fun z => z.lift ou
    frame := Sum.elim (fun y => partFrame eY y (Set.empty_subset Set.univ))
      fun z => partFrame eU z (Set.empty_subset Q)
    agree := ?_
    cover := fun n i => (cover n i).elim (fun ⟨y, hy⟩ => ⟨.inl y, hy⟩) fun ⟨z, hz⟩ => ⟨.inr z, hz⟩ },
    fun y s i h => ?_, fun z s i h => ?_⟩
  · rintro (y | z) (y' | z')
    · exact agreeOn_partFrame eY y y'
    · exact link y z'
    · exact (link y' z).symm.mono (LocalCuts.changedLabels_symm _ _)
    · exact agreeOn_partFrame eU z z'
  · exact (LocalCuts.agree _ (Sum.inl y : ChainNode Y.operation ⊕ ChainNode U.operation) s).mono h
  · exact (LocalCuts.agree _ (Sum.inr z : ChainNode Y.operation ⊕ ChainNode U.operation) s).mono h

omit [IsAlgClosed k] [Algebra.FinitePresentation k H] [IsIso (ChainPoint.Hom.map pu)] eY eU in
/-- The part with all labels gives a bundle off all labels. -/
theorem exists_topBundle :
    ∃ T : SchemeTorsor (hopfGroup k H)
        (testScheme (PuncturedDiscData.functionsFunctor.obj (labelsDisc x Set.univ))),
      Nonempty (MapOver (functionsTestHom X (innerHom x (labels_subset_refl Set.univ)))
        (partBundle ov φv hpv hQv (topNode hY) (labels_subset_refl Set.univ))
        (Frame.top : Frame T Set.univ).bundle) :=
  ⟨partBundle ov φv hpv hQv (topNode hY) (labels_subset_refl Set.univ),
    ⟨MapOver.idMap _ ((ChainPoint.functionsTestHom_congr
      (f := innerHom x (labels_subset_refl Set.univ)) (g := labelsHom x subset_rfl) rfl).trans
      (labelsHom_refl (x := x) subset_rfl))⟩⟩

omit eY eU in
include hsqm hsq hV hs in
/-- **Compatible chains over two parts glue** when the cuts of the parts meet in nodes of the
common part and cover every cut. -/
theorem exists_chain_of_parts (hpu : ∀ i, U.points i = testHom φu ≫ x (labelMap ou i))
    (hpv : ∀ i, Y.points i = testHom φv ≫ x (labelMap ov i))
    (hx : IsClusterDisjoint X (colour ρ) x) (hρ : (colour ρ).isHecke = true)
    (hU : (colour U.operation).isHecke = true) (hY : (colour Y.operation).isHecke = true)
    (hv : Function.Bijective (labelMap ov))
    (nest : ∀ (y : ChainNode Y.operation) (z : ChainNode U.operation),
      ∃ E : ChainNode V.operation,
        changedLabels y (E.lift (ChainPoint.Hom.operation py)) ⊆
            labelMap ov ⁻¹' changedLabels (y.lift ov) (z.lift ou) ∧
          changedLabels (E.lift (ChainPoint.Hom.operation pu)) z ⊆
            labelMap ou ⁻¹' changedLabels (y.lift ov) (z.lift ou))
    (hout : ∀ (z : ChainNode U.operation) (E : ChainNode V.operation),
      changedLabels (z.lift ou) ((E.lift (ChainPoint.Hom.operation py)).lift ov) ⊆
        Set.range (labelMap ou))
    (cover : ∀ (n : ChainNode ρ) i,
      (∃ y : ChainNode Y.operation, changedLabels n (y.lift ov) ⊆ offCluster i) ∨
        ∃ z : ChainNode U.operation, changedLabels n (z.lift ou) ⊆ offCluster i) :
    ∃ (P : ChainPoint.{u, w} X (hopfGroup k H)) (eP : P.operation = ρ) (eA : P.algebra = R)
      (cu : P ⟶ U) (cv : P ⟶ Y),
      ChainPoint.Hom.operation cu = eqToHom eP ≫ ou ∧
        ChainPoint.Hom.operation cv = eqToHom eP ≫ ov ∧
          ChainPoint.Hom.map cv = eqToHom eA ≫ φv ∧ cu ≫ pu = cv ≫ py := by
  have hQv : Set.range (labelMap ov) = Set.univ := Set.range_eq_univ.2 hv.2
  have hover : labelMap ov ⁻¹' Set.range (labelMap ou) ⊆
      Set.range (labelMap (ChainPoint.Hom.operation py)) := by
    rintro j ⟨i, hi⟩
    obtain ⟨l, rfl⟩ := hs i
    refine ⟨l, hv.1 ?_⟩
    rw [← hi, ← labelMap_comp, ← labelMap_comp, hsq]
  have he := aroundAll_le_lift_top (f := ChainPoint.Hom.operation py) (g := ov) hV hover
    ((topNode hV).lift (ChainPoint.Hom.operation py)) fun _ ⟨_, ha, _⟩ => absurd Iff.rfl ha
  obtain ⟨T, ⟨eY⟩⟩ := exists_topBundle (x := x) (ov := ov) (φv := φv) (hpv := hpv) (hQv := hQv)
    (hY := hY)
  obtain ⟨eU, heU⟩ := exists_topLink (hpu := hpu) (hQ := rfl) (hU := hU) pu py hsqm hV hs eY _ he
  obtain ⟨S, hSv, hSu⟩ := exists_linkedCuts eY pu py hsqm hsq hV hs he eU heU nest cover
  obtain ⟨cv, ho, hm, htop⟩ := exists_chainHom_after (A := S.chain hx) (hA := hρ) eY
    (S.chainTop hx hρ) fun y => (S.isFrameAt_chainFrame hx hρ _).agreeOn S hx (hSv y)
      fun _ ⟨_, ha, _⟩ => absurd Iff.rfl ha
  obtain ⟨cu, hou, -, hsqr⟩ := exists_chainHom_over (A := S.chain hx) eY (S.chainTop hx hρ)
    pu py hsqm hsq hV hs he eU heU ho hm htop hout fun z =>
      (S.isFrameAt_chainFrame hx hρ _).agreeOn S hx (hSu z) fun _ ⟨_, ha, _⟩ => absurd Iff.rfl ha
  exact ⟨S.chain hx, rfl, rfl, cu, cv, hou.trans (Category.id_comp ou).symm,
    ho.trans (Category.id_comp ov).symm, hm.trans (Category.id_comp φv).symm, hsqr⟩

end Glue

end LanglandsTheory

end
