import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.ColourPullback
import Canon.Lemmas.LanglandsTheory.HeckeSteps.KeptPositions

/-!
# Squares of operations at changed positions, by the kind of the output

A position that is not kept is no scalar, so nothing changed lies under a scalar output, and a
position under a colour output is a colour.  Hence the squares of operations at the changed
positions of steps are pullbacks of objects when those with the module as output are and those of
colours are for the chains with roots on discs.

## Main results

* `LanglandsTheory.Hecke.isObjectPullback_changedPosition`
-/

universe u

open CategoryTheory AlgebraicGeometry InfinityCat ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory.Hecke

/-- **A position under a scalar output is a scalar**, so it is kept by every operation. -/
theorem isKeptPosition_of_positionMap_eq_scalar {a b z : HeckeActionOperad.{u}} (h : a ⟶ b)
    {g : b ⟶ z} {d : Fin b.positions} {s : Fin z.scalars.card}
    (hd : positionMap toFinPtd.{u} g d = some (Fin.natAdd _ s.castSucc)) :
    HeckeSteps.IsKeptPosition h d := by
  have hd' : positionsMap g d = some (Fin.natAdd _ s.castSucc) := hd
  induction d using Fin.addCases with
  | left i =>
    rw [positionsMap, Fin.addCases_left] at hd'
    split at hd'
    · exact absurd (Fin.natAdd_injective _ _ (Option.some_injective _ hd'))
        (Fin.castSucc_lt_last s).ne'
    · obtain ⟨c, -, hc⟩ := Option.map_eq_some_iff.1 hd'
      have hv := congrArg Fin.val hc
      simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_castSucc] at hv
      exact absurd c.isLt (by omega)
  | right i =>
    induction i using Fin.lastCases with
    | last =>
      rw [positionsMap, Fin.addCases_right, MarkedPos.keepMap, Fin.lastCases_last,
        Option.map_some] at hd'
      exact absurd (Fin.natAdd_injective _ _ (Option.some_injective _ hd'))
        (Fin.castSucc_lt_last s).ne'
    | cast t => exact HeckeSteps.isKeptPosition_scalar h t

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- **The squares at changed positions are pullbacks of objects** when those with the module as
output are and those of colours are for chains with roots on discs. -/
theorem isObjectPullback_changedPosition
    (hcolour : ∀ {a b z : HeckeActionOperad.{u + 1}} (h : a ⟶ b) (g : b ⟶ z)
      (d : Fin b.points.index.card) (c : Fin z.points.index.card),
      g.points.index d = some c → ¬ HeckeSteps.IsKeptColour h d →
      (∀ d', g.points.index d' = some c → d' ≠ d → HeckeSteps.IsKeptColour h d') →
      ∀ (e : (⟨a, z, h ≫ g, c⟩ : ColourOperation.{u + 1}) ⟶ ⟨b, z, g, c⟩)
        (f : (⟨a, z, h ≫ g, c⟩ : ColourOperation.{u + 1}) ⟶ ⟨a, b, h, d⟩)
        (e' : (⟨a, b, h, d⟩ : ColourOperation.{u + 1}) ⟶ ⟨b, b, 𝟙 b, d⟩)
        (f' : (⟨b, z, g, c⟩ : ColourOperation.{u + 1}) ⟶ ⟨b, b, 𝟙 b, d⟩),
        e.pre = h → e.post = 𝟙 z → f.pre = 𝟙 a → f.post = g → e'.pre = h → e'.post = 𝟙 b →
          f'.pre = 𝟙 b → f'.post = g → IsObjectPullback (RootedChainPoint.toBase k H X)
            (ColourOperation.toFactorisation.map e) (ColourOperation.toFactorisation.map f)
            (ColourOperation.toFactorisation.map e') (ColourOperation.toFactorisation.map f'))
    (hmodule : ∀ {a b z : HeckeActionOperad.{u + 1}} (h : a ⟶ b) (g : b ⟶ z)
      (d : Fin (toFinPtd.obj b).card),
      positionMap toFinPtd g d = some (ModuleOperation.modulePosition z) →
      ¬ HeckeSteps.IsKeptPosition h d →
      (∀ d', positionMap toFinPtd g d' = some (ModuleOperation.modulePosition z) → d' ≠ d →
        HeckeSteps.IsKeptPosition h d') →
      ∀ (e : (⟨a, z, h ≫ g, ModuleOperation.modulePosition z⟩ : Operation toFinPtd.{u + 1}) ⟶
          ⟨b, z, g, ModuleOperation.modulePosition z⟩)
        (f : (⟨a, z, h ≫ g, ModuleOperation.modulePosition z⟩ : Operation toFinPtd.{u + 1}) ⟶
          ⟨a, b, h, d⟩)
        (e' : (⟨a, b, h, d⟩ : Operation toFinPtd.{u + 1}) ⟶ ⟨b, b, 𝟙 b, d⟩)
        (f' : (⟨b, z, g, ModuleOperation.modulePosition z⟩ : Operation toFinPtd.{u + 1}) ⟶
          ⟨b, b, 𝟙 b, d⟩),
        e.pre = h → e.post = 𝟙 z → f.pre = 𝟙 a → f.post = g → e'.pre = h → e'.post = 𝟙 b →
          f'.pre = 𝟙 b → f'.post = g → IsObjectPullback (HeckeChain.toBase χ hχ) e f e' f')
    {a b z : HeckeActionOperad.{u + 1}} (h : a ⟶ b) (g : b ⟶ z)
    (d : Fin (toFinPtd.obj b).card) (r : Fin (toFinPtd.obj z).card)
    (hd : positionMap toFinPtd g d = some r) (hk : ¬ HeckeSteps.IsKeptPosition h d)
    (hothers : ∀ d', positionMap toFinPtd g d' = some r → d' ≠ d →
      HeckeSteps.IsKeptPosition h d')
    (e : (⟨a, z, h ≫ g, r⟩ : Operation toFinPtd.{u + 1}) ⟶ ⟨b, z, g, r⟩)
    (f : (⟨a, z, h ≫ g, r⟩ : Operation toFinPtd.{u + 1}) ⟶ ⟨a, b, h, d⟩)
    (e' : (⟨a, b, h, d⟩ : Operation toFinPtd.{u + 1}) ⟶ ⟨b, b, 𝟙 b, d⟩)
    (f' : (⟨b, z, g, r⟩ : Operation toFinPtd.{u + 1}) ⟶ ⟨b, b, 𝟙 b, d⟩)
    (he₁ : e.pre = h) (he₂ : e.post = 𝟙 z) (hf₁ : f.pre = 𝟙 a) (hf₂ : f.post = g)
    (he₁' : e'.pre = h) (he₂' : e'.post = 𝟙 b) (hf₁' : f'.pre = 𝟙 b) (hf₂' : f'.post = g) :
    IsObjectPullback (HeckeChain.toBase χ hχ) e f e' f' := by
  change Fin z.positions at r
  induction r using Fin.addCases with
  | right i =>
    induction i using Fin.lastCases with
    | last => exact hmodule h g d hd hk hothers e f e' f' he₁ he₂ hf₁ hf₂ he₁' he₂' hf₁' hf₂'
    | cast s => exact absurd (isKeptPosition_of_positionMap_eq_scalar h hd) hk
  | left c =>
    obtain ⟨i, rfl, hi⟩ := (positionsMap_eq_castAdd g d c).1 hd
    have hsq : (f ≫ e' : (⟨a, z, h ≫ g, c⟩ : ColourOperation.{u + 1}).whole ⟶
        (⟨b, b, 𝟙 b, i⟩ : ColourOperation.{u + 1}).whole) = e ≫ f' := by
      refine Operation.Hom.ext ?_ ?_
      · change f.pre ≫ e'.pre = e.pre ≫ f'.pre
        rw [hf₁, he₁', he₁, hf₁', Category.id_comp, Category.comp_id]
      · change e'.post ≫ f.post = f'.post ≫ e.post
        rw [he₂', hf₂, hf₂', he₂, Category.id_comp, Category.comp_id]
    exact isObjectPullback_of_colours χ hχ (x := ⟨a, z, h ≫ g, c⟩) (y := ⟨b, z, g, c⟩)
      (u' := ⟨a, b, h, i⟩) (v' := ⟨b, b, 𝟙 b, i⟩) e f e' f' hsq
      (hcolour h g i c hi (fun hc => hk ((HeckeSteps.isKeptPosition_castAdd h i).2 hc))
        (fun j hj hne => (HeckeSteps.isKeptPosition_castAdd h j).1 (hothers _
          ((positionsMap_eq_castAdd g _ c).2 ⟨j, rfl, hj⟩)
          fun he => hne (Fin.castAdd_injective _ _ he)))
        e f e' f' he₁ he₂ hf₁ hf₂ he₁' he₂' hf₁' hf₂')

end LanglandsTheory.Hecke

end
