import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.ChangedChain
import Canon.Lemmas.LanglandsTheory.UnitLocus.ColourCuts

/-!
# Trivial modification passes from the curve to the disc

A chain read over another operation has trivial modification where its two cuts are read as one.
When the modification of a chain on the curve is trivial, every trivialisation on the disc of a
chain to which it maps extends over the points: the bundles at the two nodes agree, and the
trivialisation of the first gives one of the second.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main results

* `LanglandsTheory.UnitLocus.cutsAgree_changed`
* `LanglandsTheory.UnitLocus.isTrivialModification_of_hasTrivialModification`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsStatement.FactorisationOperation
open AlgebraicGeometry.SchemeTorsor (MapOver)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.UnitLocus

section Proper

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- **Cuts read as one agree** in the chain read over another operation. -/
theorem cutsAgree_changed {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    (A : GlobalChain.{u, w} X G) {s : HeckeActionOperad.{w}} {t : FactorisationOperad.{w}}
    {v : MarkedFin.{w} Unit} {h : s ⟶ ⟨t, v, A.operation.tgt.size⟩}
    (r : NodeReading A.operation h)
    {c₀ c₁ e : GlobalNode (⟨s, ⟨t, v, A.operation.tgt.size⟩, h⟩ : ModuleOperation.{w})}
    (h₀ : c₀ ≤ e) (h₁ : c₁ ≤ e) (hr : r.node c₁ ≤ r.node c₀) (hc₁ : c₁.punctured = ∅) :
    CutsAgree (changedGlobalChain A r) h₀ h₁ hc₁ := by
  have he : GlobalNode.restrictDomain A.points hr =
      cutsHom (ρ := ⟨s, ⟨t, v, A.operation.tgt.size⟩, h⟩) A.points c₀ hc₁ := by
    refine graphsComplement.hom_ext ?_
    unfold cutsHom
    exact (GlobalNode.domainHom_ι A.points (r.node c₁) (r.node c₀) _ _).trans
      (GlobalNode.domainHom_ι (ρ := ⟨s, ⟨t, v, A.operation.tgt.size⟩, h⟩) A.points c₁ c₀ _ _).symm
  unfold CutsAgree changedGlobalChain
  dsimp only
  unfold changedRestrict changedTorsor
  refine ⟨⟨(A.restrict hr).hom, GlobalChain.isPullback_of_eq he (A.restrict hr).isPullback,
    (A.restrict hr).act_hom⟩, ?_⟩
  dsimp only
  exact A.restrict_trans hr (r.node_mono h₀)

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

omit [Algebra.FiniteType k H] in
/-- **A section extends where the bundles agree.** -/
theorem sectionExtends_of_nodesAgree (A : ChainPoint.{u, w} X (hopfGroup k H))
    {n₀ n₁ m : ChainNode A.operation} {h₀ : n₀ ≤ m} {h₁ : n₁ ≤ m}
    {σ : testScheme (PuncturedDiscData.functionsFunctor.obj (n₀.disc A.points)) ⟶
      (A.torsor n₀).tot} (hσ : σ ≫ (A.torsor n₀).proj = 𝟙 _)
    {d : n₁.disc A.points ⟶ n₀.disc A.points} (hd : d.map = 𝟙 _)
    (d' : n₀.disc A.points ⟶ n₁.disc A.points) (hd' : d'.map = 𝟙 _)
    (h : NodesAgree A h₀ h₁ d) : SectionExtends A h₀ h₁ σ := by
  obtain ⟨t, ht⟩ := h
  have hh : ∀ {D D' D'' : PuncturedDiscData X} (a : D ⟶ D') (b : D' ⟶ D'') (c : D ⟶ D''),
      a.map ≫ b.map = c.map →
        functionsTestHom X b ≫ functionsTestHom X a = functionsTestHom X c :=
    fun a b c e => ChainPoint.functionsTestHom_comp a b c e
  let e₀ := functionsTestHom X (ChainNode.discHom A.disjoint h₀)
  obtain ⟨F, hF₀, hF⟩ : ∃ F, F ≫ (A.restrict h₀).hom = e₀ ≫ σ ∧
      F ≫ (A.torsor m).proj = 𝟙 _ :=
    ⟨(A.restrict h₀).isPullback.lift (e₀ ≫ σ) (𝟙 _)
      (by rw [Category.assoc, hσ, Category.comp_id, Category.id_comp]),
      (A.restrict h₀).isPullback.lift_fst _ _ _, (A.restrict h₀).isPullback.lift_snd _ _ _⟩
  refine ⟨functionsTestHom X d' ≫ σ ≫ t.hom, F, ?_, ⟨hF, hF₀⟩, ?_⟩
  · rw [Category.assoc, Category.assoc, t.isPullback.w, ← Category.assoc σ, hσ, Category.id_comp,
      hh d d' (𝟙 _) (by rw [hd, hd']; exact Category.id_comp _)]
    rw [functionsTestHom, CategoryTheory.Functor.map_id, PuncturedDiscData.testHom_id]
  · rw [← ht, ← Category.assoc F, hF₀, Category.assoc, ← Category.assoc _ (functionsTestHom X d'),
      hh d' (ChainNode.discHom A.disjoint h₁) (ChainNode.discHom A.disjoint h₀)
        (by rw [hd']; exact Category.id_comp _)]

end Proper

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

/-- **The modification on the disc is trivial when the one on the curve is.** -/
theorem isTrivialModification_of_hasTrivialModification {n : ℕ}
    {A : GlobalChain.{u, u + 1} X (hopfGroup k H)} (hA : HasTrivialModification A)
    {B : ColourChain.{u, u + 1} X (hopfGroup k H)} (v : CrossChain A B)
    (hB : (FactorisationOperation.colour B.chain.operation).isHecke = true)
    (h₀ : v.operation.lift (B.node ((ChainPoint.startNode hB).around Set.univ)) =
      (GlobalCut.start A.operation).1)
    (h₁ : v.operation.lift (B.node ((ChainPoint.endNode hB).around Set.univ)) =
      (endCut A.operation).1)
    (h₂ : v.operation.lift (B.node ((ChainPoint.startNode hB).offPoints Set.univ)) = wholeNode _)
    (C : RootedGrassmannianPoint k H X n) (f : ChainPoint.Hom B.chain C.point.chain)
    (eC : B.chain.operation = C.point.chain.operation) (hf : f.operation = eqToHom eC) :
    IsTrivialModification C := by
  let m₀ : ChainNode B.chain.operation := (ChainPoint.startNode hB).around Set.univ
  let m₁ : ChainNode B.chain.operation := (ChainPoint.endNode hB).around Set.univ
  let m : ChainNode B.chain.operation := (ChainPoint.startNode hB).offPoints Set.univ
  have le₀ : m₀ ≤ m := ChainNode.around_le_offPoints _ _
  have le₁ : m₁ ≤ m := ChainNode.AgreesOff.around_le fun _ _ _ _ _ => trivial
  have hle₀ : v.operation.lift (B.node m₀) ≤ v.operation.lift (B.node m) :=
    h₀ ▸ h₂ ▸ le_wholeNode _
  have hle₁ : v.operation.lift (B.node m₁) ≤ v.operation.lift (B.node m) :=
    h₁ ▸ h₂ ▸ le_wholeNode _
  have hc₁ : (v.operation.lift (B.node m₁)).punctured = ∅ := h₁ ▸ (endCut _).2
  have hcut : CutsAgree A hle₀ hle₁ hc₁ := by
    have conv : ∀ {a₀ a₁ au : GlobalNode A.operation} (_ : a₀ = (GlobalCut.start A.operation).1)
        (_ : a₁ = (endCut A.operation).1) (_ : au = wholeNode A.operation) (p₀ : a₀ ≤ au)
        (p₁ : a₁ ≤ au) (q₁ : a₁.punctured = ∅), CutsAgree A p₀ p₁ q₁ := by
      rintro _ _ _ rfl rfl rfl _ _ _
      exact hA
    exact conv h₀ h₁ h₂ hle₀ hle₁ hc₁
  obtain ⟨d, hd⟩ := exists_discHom B.chain.points (n₀ := m₀) (n₁ := m₁) rfl rfl
  have hn : NodesAgree B.chain le₀ le₁ d :=
    nodesAgree_of_cutsAgree v Set.univ_nonempty le₀ le₁ hle₀ hle₁ hc₁ d hd hcut
  obtain ⟨T, hT⟩ := exists_finset_nodesAgree B.chain (n₀ := m₀) (n₁ := m₁) (m := m) le₀ le₁
    rfl rfl rfl
  have hid : ∀ p : ChainNode B.chain.operation,
      p.lift (ChainPoint.Hom.id B.chain).operation = p := fun p => ChainNode.lift_id p
  have hz := (hT B.chain (ChainPoint.Hom.id B.chain) le₀ le₁ d hd (hid m₀).ge (hid m₁).ge
    (hid m).ge rfl rfl rfl (congrArg ChainNode.support (hid m₀)).symm.subset).1 hn
  obtain ⟨l₀, l₁, lm, lsub⟩ := le_lift_eqToHom eC hf hB C.isHecke
  obtain ⟨dC, hdC⟩ := exists_discHom C.point.chain.points
    (n₀ := (ChainPoint.startNode C.isHecke).around Set.univ)
    (n₁ := (ChainPoint.endNode C.isHecke).around Set.univ) rfl rfl
  obtain ⟨dC', hdC'⟩ := exists_discHom C.point.chain.points
    (n₀ := (ChainPoint.endNode C.isHecke).around Set.univ)
    (n₁ := (ChainPoint.startNode C.isHecke).around Set.univ) rfl rfl
  refine sectionExtends_of_nodesAgree C.point.chain C.frame_proj hdC dC' hdC' ?_
  refine (hT C.point.chain f (startNode_le_offPoints C)
    ((ChainPoint.endNode C.isHecke).around_le_offPoints Set.univ) dC hdC l₀ l₁
    (le_trans (show m ≤ (ChainPoint.endNode hB).offPoints Set.univ from
      ⟨subset_rfl, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩) lm)
    rfl rfl rfl lsub).2 fun z hz' => ?_
  rw [show z = 0 from hz z hz', map_zero]

end LanglandsTheory.UnitLocus

end
