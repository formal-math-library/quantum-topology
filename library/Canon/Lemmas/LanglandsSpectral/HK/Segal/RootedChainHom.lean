import Canon.Lemmas.LanglandsSpectral.HK.Segal.ChainHom
import Canon.Lemmas.LanglandsSpectral.HK.Segal.RootedHomExists

/-!
# A chain with roots covered by parts receives one map from compatible maps to them

The essential uniqueness in the gluing of a chain with roots over a composite from chains with
roots over its factors: morphisms to it are the same as compatible maps to the outer part, to the
inner part with the module as output and to the parts with colours as outputs.

## Main results

* `LanglandsSpectral.rootedHom_eq_of_parts`
* `LanglandsSpectral.exists_rootedHom_of_squares`
-/

noncomputable section

universe u w v

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsSpectral

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, w} L} {A B P Q E : RootedGlobalChain.{u, w} L} {ι : Type v}
  {B₀ E₀ : ι → RootedColourChain.{u, w} k H X} {u' : B ⟶ P} [IsIso u'.chain.map]
  {v' : B ⟶ Q} [IsIso v'.chain.map] {vc' : ∀ b, RootedCrossChain χ B (B₀ b)}
  [∀ b, IsIso (vc' b).chain.map]

/-- **Morphisms into a covered chain with roots are determined by their composites to the
parts.** -/
theorem rootedHom_eq_of_parts (hχ : IsDetRatio χ)
    (hu0 : ((wholeNode P.chain.operation).lift u'.chain.operation).punctured = Set.univ)
    (hcov : IsCutCover v'.chain fun b => (vc' b).chain) {g g' : A ⟶ B}
    (ho : g.chain.operation = g'.chain.operation) (hm : g.chain.map = g'.chain.map)
    (hu : g ≫ u' = g' ≫ u') (hv : g ≫ v' = g' ≫ v')
    (hvc : ∀ b, (vc' b).precomp g hχ = (vc' b).precomp g' hχ) : g = g' := by
  have : IsIso (GlobalChain.Hom.map (show B.chain ⟶ P.chain from u'.chain)) := ‹_›
  exact rootedHom_eq_of_comp_eq hχ hcov (bijective_toRingHom_of_isIso _)
    (fun b => bijective_toRingHom_of_isIso _)
    (globalHom_eq_of_comp_eq (show B.chain ⟶ P.chain from u'.chain) hu0 ho hm
      (congrArg RootedGlobalChain.Hom.chain hu)) hv hvc

variable {pE : P ⟶ E} [IsIso pE.chain.map] {qE : Q ⟶ E} [IsIso qE.chain.map]
  {pc : ∀ b, RootedCrossChain χ P (E₀ b)} [∀ b, IsIso (pc b).chain.map] {qc : ∀ b, B₀ b ⟶ E₀ b}
  [∀ b, IsIso (ChainPoint.Hom.map (ColourChain.Hom.chain
    (RootedColourChain.Hom.colourChain (qc b))))]
  {nc : ∀ b, ChainNode (E₀ b).colourChain.chain.operation}

/-- **Compatible maps to the parts give a morphism of chains with roots.** -/
theorem exists_rootedHom_of_squares (hχ : IsDetRatio χ)
    (hq0 : ((wholeNode E.chain.operation).lift qE.chain.operation).punctured = Set.univ)
    (hnc : ∀ b, ((nc b).lift (ChainPoint.Hom.operation (ColourChain.Hom.chain
      (RootedColourChain.Hom.colourChain (qc b))))).punctured = Set.univ)
    (sq' : u' ≫ pE = v' ≫ qE)
    (sqc' : ∀ b, (pc b).precomp u' hχ = (vc' b).postcomp hχ (qc b))
    (hcuts : ∀ c : GlobalNode B.chain.operation, c.punctured = ∅ →
      (∃ d : GlobalNode Q.chain.operation, d.lift v'.chain.operation = c) ∨
        ∃ b, ∃ m : ChainNode (B₀ b).colourChain.chain.operation,
          m.support = Set.univ ∧ m.punctured = ∅ ∧
            (vc' b).chain.operation.lift ((B₀ b).colourChain.node m) = c)
    (hcov : IsCutCover v'.chain fun b => (vc' b).chain)
    (hcov' : IsCutCover pE.chain fun b => (pc b).chain)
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
    ∃ g : A ⟶ B, g.chain.operation = o ∧ g.chain.map = φ ∧ g ≫ u' = u ∧ g ≫ v' = v ∧
      ∀ b, (vc' b).precomp g hχ = vc b := by
  let cu : B.chain ⟶ P.chain := u'.chain
  let cv : B.chain ⟶ Q.chain := v'.chain
  let cp : P.chain ⟶ E.chain := pE.chain
  let cq : Q.chain ⟶ E.chain := qE.chain
  have : IsIso (GlobalChain.Hom.map cu) := ‹IsIso u'.chain.map›
  have : IsIso (GlobalChain.Hom.map cv) := ‹IsIso v'.chain.map›
  have : IsIso (GlobalChain.Hom.map cq) := ‹IsIso qE.chain.map›
  obtain ⟨h, hho, hhm, hhu, hhv, hhc⟩ := exists_hom_of_parts (u' := cu) (v' := cv) (pE := cp)
    (qE := cq) (vc' := fun b => (vc' b).chain) (pc := fun b => (pc b).chain)
    (qc := fun b => RootedColourChain.Hom.colourChain (qc b)) (u := (u.chain : A.chain ⟶ P.chain))
    (v := (v.chain : A.chain ⟶ Q.chain)) (vc := fun b => (vc b).chain) (nc := nc)
    hq0 hnc (congrArg RootedGlobalChain.Hom.chain sq')
    (fun b => congrArg RootedCrossChain.chain (sqc' b)) hcuts o φ hp hu hv hvc hmu hmv hmc
    (congrArg RootedGlobalChain.Hom.chain sq) fun b => congrArg RootedCrossChain.chain (sqc b)
  obtain ⟨g, rfl, hgv, hgc⟩ := exists_rootedHom_of_parts hχ hcov
    (bijective_toRingHom_of_isIso _) (fun b => bijective_toRingHom_of_isIso _) h v hhv vc hhc
  refine ⟨g, hho, hhm, rootedHom_eq_of_comp_eq hχ hcov' (bijective_toRingHom_of_isIso _)
    (fun b => bijective_toRingHom_of_isIso _) hhu ?_ fun b => ?_, hgv, hgc⟩
  · rw [Category.assoc, sq', ← Category.assoc, hgv, sq]
  · calc (pc b).precomp (g ≫ u') hχ = ((pc b).precomp u' hχ).precomp g hχ :=
          RootedCrossChain.precomp_comp hχ g u' (pc b)
      _ = ((vc' b).postcomp hχ (qc b)).precomp g hχ :=
          congrArg (fun z => RootedCrossChain.precomp g z hχ) (sqc' b)
      _ = ((vc' b).precomp g hχ).postcomp hχ (qc b) :=
          (RootedCrossChain.postcomp_precomp hχ g (vc' b) (qc b)).symm
      _ = (pc b).precomp u hχ := by rw [hgc b, sqc b]

end LanglandsSpectral

end
