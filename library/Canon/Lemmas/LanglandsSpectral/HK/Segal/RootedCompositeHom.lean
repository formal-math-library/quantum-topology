import Canon.Lemmas.LanglandsSpectral.HK.Segal.CompositeCover
import Canon.Lemmas.LanglandsSpectral.HK.Segal.RootedChainHom

/-!
# Morphisms into a chain with roots over a composite operation

A chain with roots over a composite of two operations receives exactly one morphism from
compatible morphisms to its outer part, to its inner part at the module and to its inner parts at
the Hecke colours that act in the outer part.

## Main results

* `LanglandsSpectral.rootedHom_eq_of_composite`
* `LanglandsSpectral.exists_rootedHom_of_composite`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry InfinityCat
open ClassicalLanglands LanglandsStatement LanglandsStatement.HeckeActionOperad

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsSpectral

variable {S T Z : HeckeActionOperad.{w}}

/-- The map of source positions of an identification of operations. -/
theorem eqToHom_moduleOp_pre {g g' : T ⟶ Z} (e : g = g') :
    (eqToHom (congrArg moduleOp e)).pre = 𝟙 T ∧ (eqToHom (congrArg moduleOp e)).post = 𝟙 Z := by
  subst e
  exact ⟨rfl, rfl⟩

/-- The outer part lies over the identity of the middle as a composite with it. -/
theorem outerToMiddle_eq (g : T ⟶ Z) :
    outerToMiddle g = eqToHom (congrArg moduleOp (Category.id_comp g).symm) ≫ toInner (𝟙 T) g := by
  obtain ⟨e₁, e₂⟩ := eqToHom_moduleOp_pre (Category.id_comp g).symm
  refine InfinityCat.Operation.Hom.ext ?_ ?_
  · exact ((congrArg (· ≫ 𝟙 T) e₁).trans (Category.comp_id _)).symm
  · exact ((congrArg (g ≫ ·) e₂).trans (Category.comp_id _)).symm

/-- The outer part lies over the identity of a colour as a composite with it. -/
theorem outerToColour_eq (g : T ⟶ Z) {b : Fin T.points.index.card} (hb : (g.act b).isSome) :
    outerToColour g hb = (toInnerColour (𝟙 T) g hb).precomp
      (eqToHom (congrArg moduleOp (Category.id_comp g).symm)) := by
  obtain ⟨e₁, e₂⟩ := eqToHom_moduleOp_pre (Category.id_comp g).symm
  refine InfinityCat.Operation.Hom.ext ?_ ?_
  · exact ((congrArg (· ≫ 𝟙 T) e₁).trans (Category.comp_id _)).symm
  · exact ((congrArg (g ≫ ·) e₂).trans (Category.comp_id _)).symm

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, w} L} (f : S ⟶ T) (g : T ⟶ Z)

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- Along a map to the identity of a colour some node has all labels punctured. -/
theorem exists_punctured_colourNode {B₁ C₁ : ColourChain.{u, w} X (hopfGroup k H)}
    (h : B₁ ⟶ C₁) {b : Fin T.points.index.card} (hk : (T.points.colour b).isHecke = true)
    (hB : B₁.operation = colourOp f b) (hC : C₁.operation = colourOp (𝟙 T) b)
    (hh : ColourChain.Hom.operation h = eqToHom hB ≫ innerToColour f b ≫ eqToHom hC.symm) :
    ∃ n : ChainNode C₁.chain.operation,
      (n.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain h))).punctured = Set.univ := by
  obtain ⟨τ, B, e⟩ := B₁
  obtain ⟨τ', C, e'⟩ := C₁
  obtain ⟨o, c, he⟩ := h
  obtain ⟨op, R, x, hx, t, r, r₁, r₂⟩ := B
  obtain ⟨op', R', x', hx', t', r', r₁', r₂'⟩ := C
  dsimp only at e e' he hB hC hh ⊢
  subst hB hC
  subst e e'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at he hh
  subst hh
  refine ⟨⟨Set.univ, Set.univ, ∅, hk, subset_rfl, Set.empty_subset _, fun _ _ _ h => h.elim⟩, ?_⟩
  rw [he]
  exact Set.eq_univ_of_forall fun i => ⟨i, Set.mem_univ _, rfl⟩

variable {A B P Q E : RootedGlobalChain.{u, w} L}
  {B₀ E₀ : {b // (g.act b).isSome ∧ (T.points.colour b).isHecke = true} →
    RootedColourChain.{u, w} k H X}
  {u' : B ⟶ P} [IsIso u'.chain.map] {v' : B ⟶ Q} [IsIso v'.chain.map]
  {vc' : ∀ b, RootedCrossChain χ B (B₀ b)} [∀ b, IsIso (vc' b).chain.map]
  (hB : B.chain.operation = moduleOp (f ≫ g)) (hP : P.chain.operation = moduleOp g)
  (hQ : Q.chain.operation = moduleOp f) (hB₀ : ∀ b, (B₀ b).operation = colourOp f b.1)
  (hu' : u'.chain.operation = eqToHom hB ≫ toOuter f g ≫ eqToHom hP.symm)
  (hv' : v'.chain.operation = eqToHom hB ≫ toInner f g ≫ eqToHom hQ.symm)
  (hvc' : ∀ b, (vc' b).chain.operation =
    ((toInnerColour f g b.2.1).precomp (eqToHom hB)).postcomp (eqToHom (hB₀ b).symm))
include hu' hv' hvc'

/-- **Morphisms into a chain with roots over a composite are determined by their composites to
the parts.** -/
theorem rootedHom_eq_of_composite (hχ : IsDetRatio χ) {h h' : A ⟶ B}
    (ho : h.chain.operation = h'.chain.operation) (hm : h.chain.map = h'.chain.map)
    (hu : h ≫ u' = h' ≫ u') (hv : h ≫ v' = h' ≫ v')
    (hvc : ∀ b, (vc' b).precomp h hχ = (vc' b).precomp h' hχ) : h = h' := by
  refine rootedHom_eq_of_parts hχ ?_ (isCutCover_composite f g hB hQ hB₀ hv' hvc') ho hm hu hv hvc
  have key : ∀ {ρ σ : ModuleOperation.{w}} (hρ : ρ = moduleOp (f ≫ g)) (hσ : σ = moduleOp g)
      (V : ρ ⟶ σ), V = eqToHom hρ ≫ toOuter f g ≫ eqToHom hσ.symm →
      ((wholeNode σ).lift V).punctured = Set.univ := by
    intro ρ σ hρ hσ V hV
    subst hρ hσ
    obtain rfl : V = toOuter f g := by simpa using hV
    exact toOuter_wholeNode_punctured f g
  exact key hB hP _ hu'

variable {pE : P ⟶ E} [IsIso pE.chain.map] {qE : Q ⟶ E} [IsIso qE.chain.map]
  {pc : ∀ b, RootedCrossChain χ P (E₀ b)} [∀ b, IsIso (pc b).chain.map] {qc : ∀ b, B₀ b ⟶ E₀ b}
  [∀ b, IsIso (ChainPoint.Hom.map (ColourChain.Hom.chain
    (RootedColourChain.Hom.colourChain (qc b))))]
  (hE : E.chain.operation = moduleOp (𝟙 T)) (hE₀ : ∀ b, (E₀ b).operation = colourOp (𝟙 T) b.1)
  (hpE : pE.chain.operation = eqToHom hP ≫ outerToMiddle g ≫ eqToHom hE.symm)
  (hqE : qE.chain.operation = eqToHom hQ ≫ innerToMiddle f ≫ eqToHom hE.symm)
  (hpc : ∀ b, (pc b).chain.operation =
    ((outerToColour g b.2.1).precomp (eqToHom hP)).postcomp (eqToHom (hE₀ b).symm))
  (hqc : ∀ b, (qc b).operation = eqToHom (hB₀ b) ≫ innerToColour f b.1 ≫ eqToHom (hE₀ b).symm)
include hpE hqE hpc hqc

omit hu' in
/-- **A chain with roots over a composite receives a morphism from compatible morphisms to its
parts.** -/
theorem exists_rootedHom_of_composite (hχ : IsDetRatio χ) (sq' : u' ≫ pE = v' ≫ qE)
    (sqc' : ∀ b, (pc b).precomp u' hχ = (vc' b).postcomp hχ (qc b))
    (o : A.chain.operation ⟶ B.chain.operation) (φ : A.chain.algebra ⟶ B.chain.algebra)
    (hp : ∀ i, B.chain.points i =
      testHom φ ≫ A.chain.points (ModuleOperation.labelMap o i))
    {u : A ⟶ P} {v : A ⟶ Q} {vc : ∀ b, RootedCrossChain χ A (B₀ b)}
    (hu : o ≫ u'.chain.operation = u.chain.operation)
    (hv : o ≫ v'.chain.operation = v.chain.operation)
    (hvc : ∀ b, (vc' b).chain.operation.precomp o = (vc b).chain.operation)
    (hmu : φ ≫ u'.chain.map = u.chain.map) (hmv : φ ≫ v'.chain.map = v.chain.map)
    (hmc : ∀ b, φ ≫ (vc' b).chain.map = (vc b).chain.map) (sq : u ≫ pE = v ≫ qE)
    (sqc : ∀ b, (pc b).precomp u hχ = (vc b).postcomp hχ (qc b)) :
    ∃ h : A ⟶ B, h.chain.operation = o ∧ h.chain.map = φ ∧ h ≫ u' = u ∧ h ≫ v' = v ∧
      ∀ b, (vc' b).precomp h hχ = vc b := by
  have hcov := isCutCover_composite f g hB hQ hB₀ hv' hvc'
  have hcov' : IsCutCover pE.chain fun b => (pc b).chain :=
    isCutCover_composite (𝟙 T) g (hP.trans (congrArg moduleOp (Category.id_comp g).symm)) hE hE₀
      (by rw [hpE, outerToMiddle_eq g]; simp) fun b => by
        rw [hpc b, outerToColour_eq g b.2.1]
        change _ = CategoryStruct.comp (obj := InfinityCat.Operation HeckeActionOperad.toFinPtd.{w})
          (CategoryStruct.comp (obj := InfinityCat.Operation HeckeActionOperad.toFinPtd.{w}) _ _) _
        rw [← eqToHom_trans hP (congrArg moduleOp (Category.id_comp g).symm)]
        exact congrArg (fun z => CrossMap.postcomp z _)
          (Category.assoc (obj := InfinityCat.Operation HeckeActionOperad.toFinPtd.{w}) _ _ _).symm
  have hq0 : ((wholeNode E.chain.operation).lift qE.chain.operation).punctured = Set.univ := by
    have key : ∀ {ρ σ : ModuleOperation.{w}} (hρ : ρ = moduleOp f) (hσ : σ = moduleOp (𝟙 T))
        (V : ρ ⟶ σ), V = eqToHom hρ ≫ innerToMiddle f ≫ eqToHom hσ.symm →
        ((wholeNode σ).lift V).punctured = Set.univ := by
      intro ρ σ hρ hσ V hV
      subst hρ hσ
      obtain rfl : V = innerToMiddle f := by simpa using hV
      exact innerToMiddle_wholeNode_punctured f
    exact key hQ hE _ hqE
  choose nc hnc using fun b =>
    exists_punctured_colourNode f (RootedColourChain.Hom.colourChain (qc b)) b.2.2 (hB₀ b) (hE₀ b)
      (hqc b)
  refine exists_rootedHom_of_squares hχ hq0 hnc sq' sqc' (fun c hc => ?_) hcov hcov' o φ hp hu hv
    hvc hmu hmv hmc sq sqc
  rcases hcov.cases ⟨c, hc⟩ with ⟨d, hd⟩ | ⟨b, D, -, hD⟩
  · exact Or.inl ⟨d.1, (congrArg Subtype.val hd).symm⟩
  let m : ChainNode (B₀ b).colourChain.chain.operation :=
    ⟨Set.univ, ∅, D.after.inputs, D.isHecke, Set.empty_subset _, D.after.inputs_subset,
      D.after.mem_of_precedes⟩
  have hle : m ≤ D.after :=
    ⟨Set.subset_univ _, fun j hj => hj.elim, fun a ha => absurd Iff.rfl ha⟩
  exact Or.inr ⟨b, m, rfl, rfl, (GlobalNode.eq_of_le
    ((vc' b).chain.operation.lift_mono ((B₀ b).colourChain.node_mono hle)
      ((B₀ b).colourChain.node_support_nonempty D.labels_nonempty))
    ((vc' b).chain.lift_punctured_eq_empty (n := D.after) rfl)).trans (congrArg Subtype.val hD)⟩

end LanglandsSpectral

end
