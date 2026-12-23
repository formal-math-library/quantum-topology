import Canon.LanglandsStatement.CrossChain
import Canon.LanglandsStatement.SatakeFunctor.RootSet

/-!
# The steps on the curve over a run of steps on discs

Over a run of steps of a chain on discs lies a set of steps of the chain on the curve.  Its number
is additive in the run, and it stays the same along maps of chains on discs.

## Main results

* `LanglandsStatement.CrossChain.ncard_curveSteps_of_isSplit`
* `LanglandsStatement.CrossChain.curveSteps_postcomp`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands

namespace LanglandsStatement

/-- A run is made of the steps between its two nodes. -/
theorem RootSet.after_sdiff_before {ρ : FactorisationOperation.{w}} (D : RootSet ρ) :
    D.after.inputs \ D.before.inputs = D.carrier :=
  Set.union_sdiff_cancel_left fun _ h => h.1.1 h.2

/-- The inputs over those of a part of a part. -/
theorem CrossMap.inputsOver_postcomp {ρ : ModuleOperation.{w}} {τ τ' : ColourOperation.{w}}
    (f : CrossMap ρ τ) (h : τ ⟶ τ') (U : Set (Fin τ'.src.points.index.card)) :
    (f.postcomp h).inputsOver U = f.inputsOver
      (FactorisationOperation.inputsOver (ColourOperation.toFactorisation.map h) U) := by
  ext a
  constructor
  · rintro ⟨hk, x, hxU, hx, hxb⟩
    obtain ⟨a', ha', hax⟩ := Option.bind_eq_some_iff.1 hx
    have hb : a' ∈ FactorisationOperation.inputsBelow (ColourOperation.toFactorisation.map h) :=
      ⟨f.pre.points.hecke_of_meets ha' hk, x, trivial, hax, hxb⟩
    exact ⟨hk, a', ⟨hb.1, x, hxU, hax, hxb⟩, ha', (FactorisationOperation.inputsBelow_subset hb).2⟩
  · rintro ⟨hk, a', ⟨-, x, hxU, hax, hxb⟩, ha', -⟩
    exact ⟨hk, x, hxU, Option.bind_eq_some_iff.2 ⟨a', ha', hax⟩, hxb⟩

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

namespace ColourChain

variable {B B' : ColourChain.{u, w} X G}

/-- The steps of a run of a chain on discs, as inputs of its operation. -/
def runInputs (B : ColourChain.{u, w} X G) (D : RootSet B.chain.operation) :
    Set (Fin B.operation.src.points.index.card) :=
  (B.node D.after).inputs \ (B.node D.before).inputs

/-- The steps of a split run are those of its two parts. -/
theorem runInputs_of_isSplit {D₁ D₂ D₃ : RootSet B.chain.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) :
    B.runInputs D₁ ∪ B.runInputs D₂ = B.runInputs D₃ ∧
      Disjoint (B.runInputs D₁) (B.runInputs D₂) := by
  obtain ⟨τ, ⟨op, R, x, hx, t, r, r₁, r₂⟩, e⟩ := B
  dsimp only at e
  subst e
  change (D₁.after.inputs \ D₁.before.inputs) ∪ (D₂.after.inputs \ D₂.before.inputs) =
      D₃.after.inputs \ D₃.before.inputs ∧
    Disjoint (D₁.after.inputs \ D₁.before.inputs) (D₂.after.inputs \ D₂.before.inputs)
  rw [RootSet.after_sdiff_before, RootSet.after_sdiff_before, RootSet.after_sdiff_before]
  exact ⟨h.union_eq, h.disjoint⟩

/-- The steps of a run that is the inverse image of a run of a part are those over it. -/
theorem runInputs_of_isComap (h : B ⟶ B') {D : RootSet B.chain.operation}
    {D' : RootSet B'.chain.operation}
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D') :
    B.runInputs D = FactorisationOperation.inputsOver
      (ColourOperation.toFactorisation.map (ColourChain.Hom.operation h)) (B'.runInputs D') := by
  obtain ⟨o, c, he⟩ := h
  obtain ⟨τ, ⟨op, R, x, hx, t, r, r₁, r₂⟩, e⟩ := B
  obtain ⟨τ', ⟨op', R', x', hx', t', r', r₁', r₂'⟩, e'⟩ := B'
  dsimp only at e e' he
  subst e e'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at he
  change D.after.inputs \ D.before.inputs = FactorisationOperation.inputsOver
    (ColourOperation.toFactorisation.map o) (D'.after.inputs \ D'.before.inputs)
  rw [RootSet.after_sdiff_before, RootSet.after_sdiff_before, ← he]
  exact hD

end ColourChain

namespace CrossChain

variable {A : GlobalChain.{u, w} X G} {B B' : ColourChain.{u, w} X G}

/-- The steps on the curve over a run of steps on discs. -/
def curveSteps (f : CrossChain A B) (D : RootSet B.chain.operation) :
    Set (Fin A.operation.src.points.index.card) :=
  f.operation.inputsOver (B.runInputs D)

/-- **The number of steps on the curve is additive in the run.** -/
theorem ncard_curveSteps_of_isSplit (f : CrossChain A B) {D₁ D₂ D₃ : RootSet B.chain.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) :
    (f.curveSteps D₃).ncard = (f.curveSteps D₁).ncard + (f.curveSteps D₂).ncard := by
  obtain ⟨hu, hd⟩ := ColourChain.runInputs_of_isSplit h
  rw [← Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _), curveSteps, ← hu]
  · refine congrArg Set.ncard (Set.ext fun a => ?_)
    constructor
    · rintro ⟨hk, x, hx | hx, h⟩
      exacts [Or.inl ⟨hk, x, hx, h⟩, Or.inr ⟨hk, x, hx, h⟩]
    · rintro (⟨hk, x, hx, h⟩ | ⟨hk, x, hx, h⟩)
      exacts [⟨hk, x, Or.inl hx, h⟩, ⟨hk, x, Or.inr hx, h⟩]
  · refine Set.disjoint_left.2 ?_
    rintro a ⟨-, x, hx, ha, -⟩ ⟨-, y, hy, ha', -⟩
    exact Set.disjoint_left.1 hd hx (Option.some_injective _ (ha'.symm.trans ha) ▸ hy)

/-- **The steps on the curve stay the same along maps of chains on discs.** -/
theorem curveSteps_postcomp (f : CrossChain A B) (h : B ⟶ B') {D : RootSet B.chain.operation}
    {D' : RootSet B'.chain.operation}
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D') :
    (f.postcomp h).curveSteps D' = f.curveSteps D := by
  rw [curveSteps, curveSteps, ColourChain.runInputs_of_isComap h hD]
  exact f.operation.inputsOver_postcomp (ColourChain.Hom.operation h) _

end CrossChain

end LanglandsStatement

end
