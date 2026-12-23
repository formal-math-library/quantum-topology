import Canon.Lemmas.LanglandsTheory.Spherical.SectionMaps
import Canon.Lemmas.LanglandsTheory.UnitLocus.ActingCuts
import Canon.Lemmas.LanglandsTheory.UnitLocus.CutOut

/-!
# Trivial modification on the curve from a trivialisation on the disc

Let a chain on the curve over one acting colour map to a chain on discs over the identity of the
colour, and this to a point of the Grassmannian with trivial modification.  Then after the change
of algebras the identification of the two bundles on the curve extends over the points.

See more: Beauville–Laszlo, *Un lemme de descente*; Zhu, *An introduction to affine
Grassmannians and the geometric Satake equivalence*, Theorem 1.4.3.

## Main results

* `LanglandsTheory.UnitLocus.nodesAgree_of_sectionExtends`
* `LanglandsTheory.UnitLocus.hasTrivialModification_of_isTrivialModification`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
open LanglandsStatement.HeckeActionOperad HopfAlgebra LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.UnitLocus

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))}

/-- **Bundles agree when a section of one extends to the other.** -/
theorem nodesAgree_of_sectionExtends [IsProper X.hom] (A : ChainPoint.{u, w} X (hopfGroup k H))
    {n₀ n₁ m : ChainNode A.operation} (h₀ : n₀ ≤ m) (h₁ : n₁ ≤ m)
    {σ : testScheme (PuncturedDiscData.functionsFunctor.obj (n₀.disc A.points)) ⟶
      (A.torsor n₀).tot} (hσ : σ ≫ (A.torsor n₀).proj = 𝟙 _) (hext : SectionExtends A h₀ h₁ σ)
    (d : n₁.disc A.points ⟶ n₀.disc A.points) (hd : d.map = 𝟙 _) : NodesAgree A h₀ h₁ d := by
  obtain ⟨s, F, hs, ⟨hF, hF₀⟩, hF₁⟩ := hext
  obtain ⟨t, ht⟩ := exists_mapOver_of_section σ hσ (functionsTestHom X d ≫ s)
    (by rw [Category.assoc, hs, Category.comp_id])
  have hdd : functionsTestHom X (ChainNode.discHom A.disjoint h₀) ≫ functionsTestHom X d =
      functionsTestHom X (ChainNode.discHom A.disjoint h₁) :=
    ChainPoint.functionsTestHom_comp d (ChainNode.discHom A.disjoint h₀) _
      (show d.map ≫ 𝟙 _ = 𝟙 _ by rw [hd, Category.comp_id])
  refine ⟨t, ?_⟩
  have e : (A.restrict h₀).compOver t hdd = A.restrict h₁ :=
    mapOver_ext_of_section F hF (by
      show F ≫ (A.restrict h₀).hom ≫ t.hom = _
      rw [hF₁, ← Category.assoc, hF₀, Category.assoc, ht, ← Category.assoc, hdd])
  exact congrArg MapOver.hom e

/-- The bundles of a point of the Grassmannian with trivial modification agree. -/
theorem nodesAgree_of_isTrivialModification [IsProper X.hom] [Algebra.FiniteType k H] {n : ℕ}
    {C : RootedGrassmannianPoint k H X n} (hC : IsTrivialModification C)
    (d : ((ChainPoint.endNode C.isHecke).around Set.univ).disc C.point.chain.points ⟶
      ((ChainPoint.startNode C.isHecke).around Set.univ).disc C.point.chain.points)
    (hd : d.map = 𝟙 _) :
    NodesAgree C.point.chain (startNode_le_offPoints C)
      ((ChainPoint.endNode C.isHecke).around_le_offPoints Set.univ) d :=
  nodesAgree_of_sectionExtends C.point.chain (startNode_le_offPoints C)
    ((ChainPoint.endNode C.isHecke).around_le_offPoints Set.univ)
    (σ := C.frame) C.frame_proj hC d hd

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [Algebra.FiniteType k H]

/-- **The modification on the curve is trivial when the one on the disc is**: for a map to a chain
on discs whose nodes around all labels lie under the two cuts and the node off all labels, and a
map of that chain to a point of the Grassmannian with trivial modification, a change of algebras
through the algebra of this point has trivial modification. -/
theorem hasTrivialModification_of_isTrivialModification {n : ℕ}
    {A A' : GlobalChain.{u, u + 1} X (hopfGroup k H)} (g : A ⟶ A')
    (e : A.operation = A'.operation) (hg : GlobalChain.Hom.operation g = eqToHom e)
    {B : ColourChain.{u, u + 1} X (hopfGroup k H)} (v : CrossChain A B)
    (hB : (FactorisationOperation.colour B.chain.operation).isHecke = true)
    (h₀ : v.operation.lift (B.node ((ChainPoint.startNode hB).around Set.univ)) =
      (GlobalCut.start A.operation).1)
    (h₁ : v.operation.lift (B.node ((ChainPoint.endNode hB).around Set.univ)) =
      (endCut A.operation).1)
    (h₂ : v.operation.lift (B.node ((ChainPoint.startNode hB).offPoints Set.univ)) = wholeNode _)
    (C : RootedGrassmannianPoint k H X n) (f : ChainPoint.Hom B.chain C.point.chain)
    (eC : B.chain.operation = C.point.chain.operation) (hf : f.operation = eqToHom eC)
    (θ : C.point.chain.algebra ⟶ A'.algebra) (hθ : v.map ≫ f.map ≫ θ = GlobalChain.Hom.map g)
    (hC : IsTrivialModification C) : HasTrivialModification A' := by
  obtain ⟨τ, ⟨op, R, x, hx, tor, r, r₁, r₂⟩, eB⟩ := B
  dsimp only at eB eC
  subst eB
  let o' : CrossMap A'.operation τ := v.operation.precomp (eqToHom e.symm)
  let B' := CrossChain.restrictChain A' o' (𝟙 A'.algebra)
  let v' := CrossChain.toRestrict A' o' (𝟙 A'.algebra)
  have : IsIso v'.map := inferInstanceAs (IsIso (𝟙 A'.algebra))
  have ho : o'.precomp (GlobalChain.Hom.operation g) = v.operation := by
    rw [hg]
    show CategoryStruct.comp (obj := Operation HeckeActionOperad.toFinPtd.{u + 1}) _
        (CategoryStruct.comp (obj := Operation HeckeActionOperad.toFinPtd.{u + 1}) _
          v.operation) = _
    rw [← Category.assoc]
    refine (congrArg (CategoryStruct.comp (obj := Operation HeckeActionOperad.toFinPtd.{u + 1})
      · v.operation) (eqToHom_trans (C := ModuleOperation.{u + 1}) e e.symm)).trans ?_
    exact Category.id_comp _
  obtain ⟨p, ⟨hp₁, hp₂, -⟩, -⟩ := CrossChain.existsUnique_factor (C := B') (𝟙 τ) v
    (v'.precomp g) (f.map ≫ θ)
    ((Category.comp_id (obj := Operation HeckeActionOperad.toFinPtd.{u + 1}) v.operation).trans
      ho.symm)
    (hθ.trans (Category.comp_id _).symm)
  let q := ColourChain.Hom.chain p
  have hl : ∀ m : ChainNode (ColourOperation.toFactorisation.obj τ),
      ChainNode.lift (ChainPoint.Hom.operation q) m = m := fun m =>
    (ColourChain.node_lift p m).trans (by
      rw [hp₁]
      exact (congrArg (fun z => ChainNode.lift z m)
        (CategoryTheory.Functor.map_id ColourOperation.toFactorisation τ)).trans
          (ChainNode.lift_id m))
  let m₀ : ChainNode (ColourOperation.toFactorisation.obj τ) :=
    (ChainPoint.startNode hB).around Set.univ
  let m₁ : ChainNode (ColourOperation.toFactorisation.obj τ) :=
    (ChainPoint.endNode hB).around Set.univ
  let m : ChainNode (ColourOperation.toFactorisation.obj τ) :=
    (ChainPoint.startNode hB).offPoints Set.univ
  have le₀ : m₀ ≤ m := ChainNode.around_le_offPoints _ _
  have le₁ : m₁ ≤ m := ChainNode.AgreesOff.around_le fun _ _ _ _ _ => trivial
  obtain ⟨T, hT⟩ := exists_finset_nodesAgree
    (⟨_, R, x, hx, tor, r, r₁, r₂⟩ : ChainPoint.{u, u + 1} X (hopfGroup k H)) (n₀ := m₀)
    (n₁ := m₁) (m := m) le₀ le₁ rfl rfl rfl
  obtain ⟨l₀, l₁, lm, lsub⟩ := le_lift_eqToHom eC hf hB C.isHecke
  obtain ⟨dC, hdC⟩ := exists_discHom C.point.chain.points
    (n₀ := (ChainPoint.startNode C.isHecke).around Set.univ)
    (n₁ := (ChainPoint.endNode C.isHecke).around Set.univ) rfl rfl
  have hk := (hT C.point.chain f (startNode_le_offPoints C)
    ((ChainPoint.endNode C.isHecke).around_le_offPoints Set.univ) dC hdC l₀ l₁
    (le_trans (show m ≤ (ChainPoint.endNode hB).offPoints Set.univ from
      ⟨subset_rfl, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩) lm)
    rfl rfl rfl lsub).1
    (nodesAgree_of_isTrivialModification hC dC hdC)
  obtain ⟨d, hd⟩ := exists_discHom B'.chain.points (n₀ := m₀) (n₁ := m₁) rfl rfl
  have hn : NodesAgree B'.chain le₀ le₁ d := by
    refine (hT B'.chain q le₀ le₁ d hd (hl m₀).ge (hl m₁).ge (hl m).ge rfl rfl rfl
      (congrArg ChainNode.support (hl m₀)).symm.subset).2 fun z hz => ?_
    rw [hp₂]
    exact (congrArg θ.hom (hk z hz)).trans (map_zero _)
  have e₀ : v'.operation.lift (B'.node m₀) = (GlobalCut.start A'.operation).1 ∧
      v'.operation.lift (B'.node m₁) = (endCut A'.operation).1 ∧
      v'.operation.lift (B'.node m) = wholeNode A'.operation := by
    have : ∀ {ρ : ModuleOperation.{u + 1}} (e' : ρ = A.operation),
        (v.operation.precomp (eqToHom e')).lift m₀ = (GlobalCut.start ρ).1 ∧
          (v.operation.precomp (eqToHom e')).lift m₁ = (endCut ρ).1 ∧
          (v.operation.precomp (eqToHom e')).lift m = wholeNode ρ := fun e' => by
      subst e'
      simp only [eqToHom_refl, CrossMap.lift_precomp, GlobalNode.lift_id]
      exact ⟨h₀, h₁, h₂⟩
    exact this e.symm
  obtain ⟨c₀, c₁, cu⟩ := e₀
  have hle₀ : v'.operation.lift (B'.node m₀) ≤ v'.operation.lift (B'.node m) :=
    c₀ ▸ cu ▸ le_wholeNode _
  have hle₁ : v'.operation.lift (B'.node m₁) ≤ v'.operation.lift (B'.node m) :=
    c₁ ▸ cu ▸ le_wholeNode _
  have hc₁ : (v'.operation.lift (B'.node m₁)).punctured = ∅ := c₁ ▸ (endCut _).2
  have hcut : CutsAgree A' hle₀ hle₁ hc₁ :=
    (cutsAgree_iff_nodesAgree v' (m₀ := m₀) (m₁ := m₁) (e := m) rfl rfl rfl rfl Set.univ_nonempty
      le₀ le₁ hle₀ hle₁ hc₁ d hd).2 hn
  have conv : ∀ {a₀ a₁ au : GlobalNode A'.operation} (_ : a₀ = (GlobalCut.start A'.operation).1)
      (_ : a₁ = (endCut A'.operation).1) (_ : au = wholeNode A'.operation) (p₀ : a₀ ≤ au)
      (p₁ : a₁ ≤ au) (q₁ : a₁.punctured = ∅), CutsAgree A' p₀ p₁ q₁ →
        HasTrivialModification A' := by
    rintro _ _ _ rfl rfl rfl _ _ _ h
    exact h
  exact conv c₀ c₁ cu hle₀ hle₁ hc₁ hcut

end LanglandsTheory.UnitLocus

end
