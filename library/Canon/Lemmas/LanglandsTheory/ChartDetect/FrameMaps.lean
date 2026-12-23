import Canon.LanglandsStatement.SatakeFunctor.GrassmannianPoint.Gerbe
import Canon.Lemmas.LanglandsTheory.ChainMoves.Basic
import Canon.Lemmas.LanglandsTheory.Spherical.NodeMaps
import Canon.Lemmas.LanglandsTheory.Spherical.SectionMaps
import Canon.Lemmas.LanglandsTheory.Tori.PositionBaseChange
import Canon.Lemmas.LanglandsTheory.UnitLocus.CutOut
import Canon.Lemmas.LanglandsTheory.UnitLocus.Nodes

/-!
# Morphisms of chains that respect the trivialisations

A map between the bundles off the points of two points of the Grassmannian is fixed by taking one
trivialisation to the other.  So, when the end bundle of the first has a section, morphisms of
chains that respect the trivialisations exist exactly when the image of that section off the
points extends over the points.

## Main results

* `LanglandsTheory.FrameMaps.isFrameMap_nodePush`: morphisms respect the trivialisations off the
  points.
* `LanglandsTheory.FrameMaps.exists_chainHom_iff_sectionExtends`: the criterion.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  FactorisationOperation

namespace LanglandsTheory.FrameMaps

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {n : ℕ}
  (A B C : RootedGrassmannianPoint k H X n)

/-- The node of the trivialised bundle. -/
abbrev startAround : ChainNode A.point.chain.operation :=
  (ChainPoint.startNode A.isHecke).around Set.univ

/-- The node of the modified bundle. -/
abbrev endAround : ChainNode A.point.chain.operation :=
  (ChainPoint.endNode A.isHecke).around Set.univ

/-- The node off the points. -/
abbrev endOff : ChainNode A.point.chain.operation :=
  (ChainPoint.endNode A.isHecke).offPoints Set.univ

/-- The end restricts to the node off the points. -/
theorem endAround_le_endOff : endAround A ≤ endOff A :=
  (ChainPoint.endNode A.isHecke).around_le_offPoints Set.univ

/-- The trivialisation seen off the points. -/
abbrev frameOff : ChainMoves.Disc A.point.chain (endOff A) ⟶
    (A.point.chain.torsor (endOff A)).tot :=
  ChainMoves.sectionAt (UnitLocus.startNode_le_offPoints A) A.frame A.frame_proj

variable {A B C}

/-- A map of the bundles off the points takes the trivialisation to the trivialisation. -/
abbrev IsFrameMap {d : (endOff A).disc A.point.chain.points ⟶ (endOff B).disc B.point.chain.points}
    (θ : SchemeTorsor.MapOver (functionsTestHom X d) (B.point.chain.torsor (endOff B))
      (A.point.chain.torsor (endOff A))) : Prop :=
  frameOff B ≫ θ.hom = functionsTestHom X d ≫ frameOff A

/-- Every map of discs carries one such map. -/
theorem exists_isFrameMap
    (d : (endOff A).disc A.point.chain.points ⟶ (endOff B).disc B.point.chain.points) :
    ∃ θ : SchemeTorsor.MapOver (functionsTestHom X d) (B.point.chain.torsor (endOff B))
      (A.point.chain.torsor (endOff A)), IsFrameMap θ :=
  exists_mapOver_of_section _ (ChainMoves.sectionAt_proj _ _ _) _
    ((Category.assoc _ _ _).trans ((congrArg (functionsTestHom X d ≫ ·)
      (ChainMoves.sectionAt_proj _ _ _)).trans (Category.comp_id _)))

/-- Two such maps over one change of parameters agree. -/
theorem IsFrameMap.hom_eq
    {d d' : (endOff A).disc A.point.chain.points ⟶ (endOff B).disc B.point.chain.points}
    {θ : SchemeTorsor.MapOver (functionsTestHom X d) (B.point.chain.torsor (endOff B))
      (A.point.chain.torsor (endOff A))}
    {θ' : SchemeTorsor.MapOver (functionsTestHom X d') (B.point.chain.torsor (endOff B))
      (A.point.chain.torsor (endOff A))}
    (h : IsFrameMap θ) (h' : IsFrameMap θ') (e : d.map = d'.map) : θ.hom = θ'.hom := by
  obtain rfl : d = d' := PuncturedDiscData.Hom.ext e
  rw [mapOver_ext_of_section _ (ChainMoves.sectionAt_proj _ _ _) (h.trans h'.symm)]

/-- Such maps compose. -/
theorem IsFrameMap.comp
    {d : (endOff A).disc A.point.chain.points ⟶ (endOff B).disc B.point.chain.points}
    {d' : (endOff B).disc B.point.chain.points ⟶ (endOff C).disc C.point.chain.points}
    {θ : SchemeTorsor.MapOver (functionsTestHom X d) (B.point.chain.torsor (endOff B))
      (A.point.chain.torsor (endOff A))}
    {θ' : SchemeTorsor.MapOver (functionsTestHom X d') (C.point.chain.torsor (endOff C))
      (B.point.chain.torsor (endOff B))}
    (h : IsFrameMap θ) (h' : IsFrameMap θ') :
    IsFrameMap (d := d ≫ d')
      (θ'.compOver θ (ChainPoint.functionsTestHom_comp d d' (d ≫ d') rfl)) := by
  show frameOff C ≫ θ'.hom ≫ θ.hom = _
  rw [← Category.assoc, h', Category.assoc, h, ← Category.assoc,
    ChainPoint.functionsTestHom_comp d d' (d ≫ d') rfl]

/-- The lifts of the nodes along a morphism over the identity of the operation. -/
theorem le_lift (f : ChainPoint.Hom A.point.chain B.point.chain)
    (ho : f.operation = eqToHom (A.operation_eq.trans B.operation_eq.symm)) :
    startAround A ≤ (startAround B).lift f.operation ∧
      endAround A ≤ (endAround B).lift f.operation ∧ endOff A ≤ (endOff B).lift f.operation :=
  let h := lift_nodes_of_eqToHom (A.operation_eq.trans B.operation_eq.symm) ho A.isHecke B.isHecke
  ⟨h.1.ge, h.2.1.ge, h.2.2.ge⟩

/-- A morphism of chains takes the trivialisation to the trivialisation. -/
abbrev RespectsFrames (f : ChainPoint.Hom A.point.chain B.point.chain)
    (ho : f.operation = eqToHom (A.operation_eq.trans B.operation_eq.symm)) : Prop :=
  B.frame ≫ (UnitLocus.nodePush f (le_lift f ho).1).hom =
    functionsTestHom X (UnitLocus.nodeDiscHom f (le_lift f ho).1) ≫ A.frame

/-- A morphism that respects the trivialisations respects them off the points. -/
theorem isFrameMap_nodePush {f : ChainPoint.Hom A.point.chain B.point.chain}
    {ho : f.operation = eqToHom (A.operation_eq.trans B.operation_eq.symm)}
    (hf : RespectsFrames f ho) : IsFrameMap (UnitLocus.nodePush f (le_lift f ho).2.2) := by
  obtain ⟨hl₀, -, hl⟩ := le_lift f ho
  let hA := UnitLocus.startNode_le_offPoints A
  let hB := UnitLocus.startNode_le_offPoints B
  apply (A.point.chain.restrict hA).isPullback.hom_ext
  · rw [Category.assoc, ← UnitLocus.restrict_nodePush f hA hB hl₀ hl, ← Category.assoc,
      ChainMoves.sectionAt_restrict, Category.assoc, hf, Category.assoc,
      ChainMoves.sectionAt_restrict, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ A.frame) ?_
    rw [ChainPoint.functionsTestHom_comp (UnitLocus.nodeDiscHom f hl₀)
      (ChainNode.discHom B.point.chain.disjoint hB)
      (UnitLocus.nodeDiscHom f hl₀ ≫ ChainNode.discHom B.point.chain.disjoint hB) rfl]
    exact (ChainPoint.functionsTestHom_comp _ _ _
      ((Category.id_comp f.map).trans (Category.comp_id f.map).symm)).symm
  · rw [Category.assoc, (UnitLocus.nodePush f hl).isPullback.w, ← Category.assoc,
      ChainMoves.sectionAt_proj, Category.id_comp, Category.assoc, ChainMoves.sectionAt_proj,
      Category.comp_id]

/-- A map of discs that is the identity of parameters is the identity. -/
theorem functionsTestHom_eq_id {D : PuncturedDiscData X} (f : D ⟶ D) (h : f.map = 𝟙 _) :
    functionsTestHom X f = 𝟙 _ := by
  rw [ChainPoint.functionsTestHom_congr (g := 𝟙 D) h, functionsTestHom,
    CategoryTheory.Functor.map_id]
  exact PuncturedDiscData.testHom_id _

/-- **Morphisms that respect the trivialisations, from a section.**  Let the end bundle of `A`
have the section `s` and let `σ` be the section off the points of `B` that maps to it.  A morphism
of chains over `g` that respects the trivialisations exists exactly when `σ` extends. -/
theorem exists_chainHom_iff_sectionExtends (g : A.point.chain.algebra ⟶ B.point.chain.algebra)
    (hp : ∀ i, B.point.chain.points i = testHom g ≫ A.point.chain.points
      (labelMap (eqToHom (A.operation_eq.trans B.operation_eq.symm)) i))
    (s : ChainMoves.Disc A.point.chain (endAround A) ⟶ (A.point.chain.torsor (endAround A)).tot)
    (hs : s ≫ (A.point.chain.torsor (endAround A)).proj = 𝟙 _)
    (σ : ChainMoves.Disc B.point.chain (endOff B) ⟶ (B.point.chain.torsor (endOff B)).tot)
    (hσ : σ ≫ (B.point.chain.torsor (endOff B)).proj = 𝟙 _)
    (hσs : ∀ (d : (endOff A).disc A.point.chain.points ⟶ (endOff B).disc B.point.chain.points)
      (θ : SchemeTorsor.MapOver (functionsTestHom X d) (B.point.chain.torsor (endOff B))
        (A.point.chain.torsor (endOff A))), d.map = g → IsFrameMap θ →
      σ ≫ θ.hom =
        functionsTestHom X d ≫ ChainMoves.sectionAt (endAround_le_endOff A) s hs) :
    (∃ f : ChainPoint.Hom A.point.chain B.point.chain, f.map = g ∧
      ∃ ho : f.operation = eqToHom (A.operation_eq.trans B.operation_eq.symm),
        RespectsFrames f ho) ↔
      UnitLocus.SectionExtends B.point.chain (le_refl (endOff B)) (endAround_le_endOff B) σ := by
  let P := A.point.chain
  let Q := B.point.chain
  let hA₀ := UnitLocus.startNode_le_offPoints A
  let hB₀ := UnitLocus.startNode_le_offPoints B
  let hA₁ := endAround_le_endOff A
  let hB₁ := endAround_le_endOff B
  have hid : functionsTestHom X (ChainNode.discHom Q.disjoint (le_refl (endOff B))) = 𝟙 _ :=
    functionsTestHom_eq_id _ rfl
  constructor
  · rintro ⟨f, hg, ho, hf⟩
    obtain ⟨-, hl₁, hl⟩ := le_lift f ho
    let t := (UnitLocus.nodePush f hl₁).isPullback.lift
      (functionsTestHom X (UnitLocus.nodeDiscHom f hl₁) ≫ s) (𝟙 _)
      (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
    refine ⟨t, σ, IsPullback.lift_snd _ _ _ _, ⟨hσ, ?_⟩, ?_⟩
    · rw [Q.restrict_refl, Category.comp_id, hid, Category.id_comp]
    apply (UnitLocus.nodePush f hl₁).isPullback.hom_ext
    · rw [Category.assoc, UnitLocus.restrict_nodePush f hA₁ hB₁ hl₁ hl, ← Category.assoc,
        hσs _ _ hg (isFrameMap_nodePush hf), Category.assoc, ChainMoves.sectionAt_restrict,
        Category.assoc, IsPullback.lift_fst, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ s) ?_
      rw [ChainPoint.functionsTestHom_comp (UnitLocus.nodeDiscHom f hl₁)
        (ChainNode.discHom Q.disjoint hB₁)
        (UnitLocus.nodeDiscHom f hl₁ ≫ ChainNode.discHom Q.disjoint hB₁) rfl]
      exact ChainPoint.functionsTestHom_comp _ _ _
        ((Category.id_comp f.map).trans (Category.comp_id f.map).symm)
    · rw [Category.assoc, (Q.restrict hB₁).isPullback.w, ← Category.assoc, hσ, Category.id_comp,
        Category.assoc, IsPullback.lift_snd, Category.comp_id]
  · rintro ⟨t, F, ht, ⟨-, hF'⟩, hFt⟩
    rw [Q.restrict_refl, Category.comp_id, hid, Category.id_comp] at hF'
    subst hF'
    let o := eqToHom (A.operation_eq.trans B.operation_eq.symm)
    obtain ⟨e₀, e₁, e⟩ := lift_nodes_of_eqToHom (f := o)
      (A.operation_eq.trans B.operation_eq.symm) rfl A.isHecke B.isHecke
    let d₀ := ChainNode.discHom P.disjoint e₀.ge ≫ ChainPoint.liftDiscHom o g hp (startAround B)
    let d₁ := ChainNode.discHom P.disjoint e₁.ge ≫ ChainPoint.liftDiscHom o g hp (endAround B)
    let d := ChainNode.discHom P.disjoint e.ge ≫ ChainPoint.liftDiscHom o g hp (endOff B)
    obtain ⟨θ₀, hθ₀⟩ := exists_mapOver_of_section (P := P.torsor (startAround A)) B.frame
      B.frame_proj (functionsTestHom X d₀ ≫ A.frame)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) A.frame_proj).trans (Category.comp_id _)))
    obtain ⟨θ₁, hθ₁⟩ := exists_mapOver_of_section (P := P.torsor (endAround A)) t ht
      (functionsTestHom X d₁ ≫ s)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hs).trans (Category.comp_id _)))
    obtain ⟨θ, hθ⟩ := exists_isFrameMap (A := A) (B := B) d
    have hθs := hσs d θ (Category.id_comp g) hθ
    have hconv : ∀ {m : ChainNode P.operation} {m' : ChainNode Q.operation} (h : m'.lift o = m),
        functionsTestHom X (ChainNode.discHom P.disjoint h.ge ≫
            ChainPoint.liftDiscHom o g hp m') ≫
          functionsTestHom X (ChainNode.discHom P.disjoint h.le) =
        functionsTestHom X (ChainPoint.liftDiscHom o g hp m') := fun h => by
      refine ChainPoint.functionsTestHom_comp _ _ _ ?_
      change 𝟙 _ ≫ 𝟙 _ ≫ g = g
      simp
    have hsq : ∀ {mA₀ mA : ChainNode P.operation} {mB₀ mB : ChainNode Q.operation}
        (hA : mA₀ ≤ mA) (hB : mB₀ ≤ mB) (h₀ : mB₀.lift o = mA₀) (h : mB.lift o = mA),
        functionsTestHom X (ChainNode.discHom P.disjoint h.ge ≫
            ChainPoint.liftDiscHom o g hp mB) ≫
          functionsTestHom X (ChainNode.discHom P.disjoint hA) =
        functionsTestHom X (ChainNode.discHom Q.disjoint hB) ≫
          functionsTestHom X (ChainNode.discHom P.disjoint h₀.ge ≫
            ChainPoint.liftDiscHom o g hp mB₀) := fun hA hB h₀ h =>
      (ChainPoint.functionsTestHom_comp _ _ (ChainNode.discHom P.disjoint hA ≫
        ChainNode.discHom P.disjoint h.ge ≫ ChainPoint.liftDiscHom o g hp _) rfl).trans
        (ChainPoint.functionsTestHom_comp _ _ _ (by
          change (𝟙 _ ≫ g) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ g
          simp)).symm
    have hr₀ : (P.restrict e.le).hom ≫ (P.restrict (ChainNode.lift_monotone o hB₀)).hom =
        (P.restrict hA₀).hom ≫ (P.restrict e₀.le).hom := by
      rw [P.restrict_trans, P.restrict_trans]
    have hr₁ : (P.restrict e.le).hom ≫ (P.restrict (ChainNode.lift_monotone o hB₁)).hom =
        (P.restrict hA₁).hom ≫ (P.restrict e₁.le).hom := by
      rw [P.restrict_trans, P.restrict_trans]
    obtain ⟨f, hfg, hfo, hf₀, -⟩ := exists_chainHom_of_nodes (o := o) (g := g) (hp := hp) hB₀ hB₁
      (UnitLocus.startNode_or_endNode_le B) (UnitLocus.offPoints_le_of_le B)
      (θ₀.compOver (P.restrict e₀.le) (hconv e₀)) (θ₁.compOver (P.restrict e₁.le) (hconv e₁))
      (θ.compOver (P.restrict e.le) (hconv e))
      (congrArg SchemeTorsor.MapOver.hom (mapOver_ext_of_section
        (m := (θ.compOver (P.restrict e.le) (hconv e)).compOver
          (P.restrict (ChainNode.lift_monotone o hB₀)) rfl)
        (m' := (Q.restrict hB₀).compOver (θ₀.compOver (P.restrict e₀.le) (hconv e₀))
          (functionsTestHom_lift_square hB₀).symm)
        (frameOff B) (ChainMoves.sectionAt_proj _ _ _) (by
          show frameOff B ≫ (θ.hom ≫ _) ≫ _ = frameOff B ≫ (Q.restrict hB₀).hom ≫ θ₀.hom ≫ _
          rw [Category.assoc, hr₀, ← Category.assoc, hθ, Category.assoc, ← Category.assoc _ _
            (P.restrict e₀.le).hom, ChainMoves.sectionAt_restrict, ← Category.assoc (frameOff B),
            ChainMoves.sectionAt_restrict, Category.assoc (ChainMoves.discMap hB₀), ← Category.assoc
            B.frame, hθ₀]
          simp only [← Category.assoc]
          exact congrArg (fun z => (z ≫ A.frame) ≫ _) (hsq hA₀ hB₀ e₀ e))))
      (congrArg SchemeTorsor.MapOver.hom (mapOver_ext_of_section
        (m := (θ.compOver (P.restrict e.le) (hconv e)).compOver
          (P.restrict (ChainNode.lift_monotone o hB₁)) rfl)
        (m' := (Q.restrict hB₁).compOver (θ₁.compOver (P.restrict e₁.le) (hconv e₁))
          (functionsTestHom_lift_square hB₁).symm) F hσ (by
          show F ≫ (θ.hom ≫ _) ≫ _ = F ≫ (Q.restrict hB₁).hom ≫ θ₁.hom ≫ _
          rw [Category.assoc, hr₁, ← Category.assoc, hθs, Category.assoc, ← Category.assoc _ _
            (P.restrict e₁.le).hom, ChainMoves.sectionAt_restrict, ← Category.assoc F, hFt,
            Category.assoc (functionsTestHom X (ChainNode.discHom Q.disjoint hB₁)),
            ← Category.assoc t, hθ₁]
          simp only [← Category.assoc]
          exact congrArg (fun z => (z ≫ s) ≫ _) (hsq hA₁ hB₁ e₁ e))))
    refine ⟨f, hfg, hfo, ?_⟩
    have e' : (P.restrict (le_lift f hfo).1).hom =
        (P.restrict (congrArg (ChainNode.lift · (startAround B)) hfo.symm).le).hom ≫
          (P.restrict e₀.ge).hom := (P.restrict_trans _ _).symm
    show B.frame ≫ (f.torsor _).hom ≫ _ = _
    rw [e', ← Category.assoc (f.torsor _).hom, hf₀]
    show B.frame ≫ (θ₀.hom ≫ _) ≫ _ = _
    rw [Category.assoc, P.restrict_trans, P.restrict_refl, Category.comp_id, hθ₀]
    exact congrArg (· ≫ A.frame) (ChainPoint.functionsTestHom_congr
      ((Category.id_comp g).trans hfg.symm))

end LanglandsTheory.FrameMaps
