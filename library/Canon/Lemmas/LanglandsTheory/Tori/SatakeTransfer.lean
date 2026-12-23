import Canon.LanglandsStatement.LanglandsFunctor
import Canon.Lemmas.LanglandsTheory.Tori.FamilyMapTransfer

/-!
# Moving an intertwining equivalence between Satake functors

An equivalence from a family over the operators and the scalars to the source of a Satake functor
that keeps colours up to equivalence moves to every Satake map that is naturally equivalent to a
twist of representations followed by that functor: such maps differ by a twist
(Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5).

## Main results

* `LanglandsTheory.exists_satakeFamilyEquivalence_of_twist`: the moved equivalence, strict on
  scalars.
-/

universe u

open CategoryTheory SSet Simplicial Limits AlgebraicGeometry DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsStatement LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {BG : Prestack k} {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} (hχ : IsDetRatio χ)
  {S S' : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {B : SSet.{u + 1}} {qB : B ⟶ nerve HeckeActionOperad.{u + 1}} {scalarsB : B ⟶ scalarFamily k}
  {coloursB : B ⟶ representationFamily X BG}

/-- The structure of the automorphic family over the scalars of the operators. -/
abbrev automorphicScalarBase : (globalAutomorphicFamily χ hχ : SSet.{u + 1}) ⟶
    pullback (scalarFamily.proj k) (nerveMap HeckeActionOperad.scalarPart.{u + 1}) :=
  pullback.lift (globalAutomorphicFamily.keepScalars χ hχ) (globalAutomorphicFamily.proj χ hχ) rfl

/-- Its image in the operators is the projection. -/
theorem automorphicScalarBase_snd :
    automorphicScalarBase hχ ≫ pullback.snd (scalarFamily.proj k) _ =
      globalAutomorphicFamily.proj χ hχ :=
  pullback.lift_snd _ _ _

/-- It restricts to colours as the family does. -/
theorem automorphicScalarBase_algebraPart :
    automorphicScalarBase hχ ≫ pullback.snd (scalarFamily.proj k) _ ≫
        nerveMap HeckeActionOperad.algebraPart =
      globalAutomorphicFamily.keepColours χ hχ ≫ automorphicFamily.proj k H X :=
  ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (automorphicScalarBase_snd hχ))).trans
    (globalAutomorphicFamily.keepColours_proj χ hχ).symm

/-- **An equivalence onto the source of `S` that keeps scalars, and colours up to equivalence,
moves to every map equivalent to a twist `t` followed by `S`**, given an automorphism of its
domain twisting the colours by `t`. -/
theorem exists_satakeFamilyEquivalence_of_twist [InnerFibration (automorphicFamily.proj k H X)]
    (hR : InfinityCat.IsIsofibration (representationFamily.proj X BG))
    [Quasicategory (pullback (scalarFamily.proj k)
      (nerveMap HeckeActionOperad.scalarPart.{u + 1}) : SSet.{u + 1})]
    [InnerFibration (pullback.snd (scalarFamily.proj k)
      (nerveMap HeckeActionOperad.scalarPart.{u + 1}))]
    (hr : InfinityCat.IsIsofibration (pullback.lift (automorphicScalarBase hχ)
      (globalAutomorphicFamily.keepColours χ hχ) (automorphicScalarBase_algebraPart hχ)))
    (hS : S ≫ automorphicFamily.proj k H X = representationFamily.proj X BG)
    {t : representationFamily X BG ⟶ representationFamily X BG}
    (ht : IsEquivalenceOver (representationFamily.proj X BG) (representationFamily.proj X BG) t)
    (hS' : AreNaturallyEquivalentOver (automorphicFamily.proj k H X) S' (t ≫ S))
    {hB : scalarsB ≫ scalarFamily.proj k = qB ≫ nerveMap HeckeActionOperad.scalarPart}
    [InnerFibration (pullback.lift scalarsB qB hB)] [InnerFibration qB]
    {Ψ : B ⟶ satakeFamily hχ S}
    (hΨ : IsEquivalenceOver (pullback.lift scalarsB qB hB)
      (pullback.fst _ _ ≫ automorphicScalarBase hχ) Ψ)
    (hΨc : AreNaturallyEquivalentOver (representationFamily.proj X BG)
      (Ψ ≫ pullback.snd _ _) coloursB)
    {Θ : B ⟶ B} (hΘ : IsEquivalenceOver (pullback.lift scalarsB qB hB)
      (pullback.lift scalarsB qB hB) Θ)
    (hΘc : AreNaturallyEquivalentOver (representationFamily.proj X BG)
      (Θ ≫ coloursB) (coloursB ≫ t))
    [InnerFibration (satakeFamily.proj hχ S')]
    [InnerFibration (globalAutomorphicFamily.proj χ hχ)] :
    ∃ Ψ' : B ⟶ satakeFamily hχ S',
      IsEquivalenceOver qB (satakeFamily.proj hχ S') Ψ' ∧
      Ψ' ≫ pullback.fst _ _ ≫ globalAutomorphicFamily.keepScalars χ hχ = scalarsB ∧
      AreNaturallyEquivalentOver (representationFamily.proj X BG)
        (Ψ' ≫ pullback.snd _ _) coloursB ∧
      AreNaturallyEquivalentOver (globalAutomorphicFamily.proj χ hχ)
        (Ψ' ≫ pullback.fst _ _) (Θ ≫ Ψ ≫ pullback.fst _ _) := by
  obtain ⟨Ψ', h, hc, hfst⟩ := exists_equivalenceOnto_twistedSource hR
    (automorphicScalarBase_algebraPart hχ) hr hS ht hS' hΨ hΨc hΘ hΘc
  have e₁ := automorphicScalarBase_snd hχ
  have e₂ : automorphicScalarBase hχ ≫ pullback.fst (scalarFamily.proj k) _ =
      globalAutomorphicFamily.keepScalars χ hχ := pullback.lift_fst _ _ _
  let m := pullback.snd (scalarFamily.proj k) (nerveMap HeckeActionOperad.scalarPart.{u + 1})
  have e₃ : pullback.lift scalarsB qB hB ≫ m = qB := pullback.lift_snd _ _ _
  have e₄ : (pullback.fst (globalAutomorphicFamily.keepColours χ hχ) S' ≫
      automorphicScalarBase hχ) ≫ m = satakeFamily.proj hχ S' :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) e₁)
  have : InnerFibration (pullback.lift scalarsB qB hB ≫ m) := e₃.symm ▸ inferInstance
  have : InnerFibration ((pullback.fst (globalAutomorphicFamily.keepColours χ hχ) S' ≫
      automorphicScalarBase hχ) ≫ m) := e₄.symm ▸ inferInstance
  refine ⟨Ψ', e₃ ▸ e₄ ▸ isEquivalenceOver_compBase (m := m) h, ?_, hc, ?_⟩
  · have := congrArg (· ≫ pullback.fst (scalarFamily.proj k)
      (nerveMap HeckeActionOperad.scalarPart.{u + 1})) h.1
    simp only [Category.assoc, e₂] at this
    exact this.trans (pullback.lift_fst _ _ _)
  · simpa using areNaturallyEquivalentOver_comp_base (r := globalAutomorphicFamily.proj χ hχ)
      (m := m) (𝟙 _) ((Category.id_comp _).trans e₁.symm) hfst

end LanglandsTheory

end
