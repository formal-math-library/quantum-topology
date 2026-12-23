import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.TransportCalculus
import Canon.Lemmas.LanglandsSpectral.HK.HeckeOutputs

/-!
# Transports between operations with a scalar output

Over an operation with a scalar output the chains are the algebras alone, so over every algebra
their groupoid is contractible. Transport between two such operations is therefore an equivalence
and its map of de Rham prestacks is universally left adjointable.

## Main results

* `LanglandsTheory.Hecke.existsUnique_scalarHom`: the groupoid is contractible.
* `LanglandsTheory.Hecke.isUniversallyLeftAdjointable_scalarTransport`.
-/

universe u

open CategoryTheory AlgebraicGeometry SSet Simplicial Opposite DerivedGeometry InfinityCat
open ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory.Hecke

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  {hχ : IsDetRatio χ}

/-- A chain over an operation with a scalar output is that output with the algebra. -/
theorem exists_eq_scalarPoint (c : HeckeChain χ hχ) (s : ScalarOperation.{u + 1})
    (h : ((HeckeChain.toBase χ hχ).obj c).1 = s.whole) :
    ∃ x : ScalarPoint k, c = .right (.inr x) := by
  rcases c with A | B | x
  · exact ((isEmpty_scalar_to_module s A.chain.operation).false (eqToHom h.symm)).elim
  · exact ((isEmpty_scalar_to_colour s B.operation).false (eqToHom h.symm)).elim
  · exact ⟨x, rfl⟩

/-- Between chains with scalar outputs there is one morphism over every map of operations and
algebras. -/
theorem existsUnique_scalarHom (x y : ScalarPoint k)
    (w : (HeckeChain.toBase χ hχ).obj (.right (.inr x)) ⟶
      (HeckeChain.toBase χ hχ).obj (.right (.inr y))) :
    ∃! m : (.right (.inr x) : HeckeChain χ hχ) ⟶ .right (.inr y),
      (HeckeChain.toBase χ hχ).map m = w := by
  refine ⟨Collage.inclRight.map ((CategoryTheory.Sum.inr_ _ _).map (w : x ⟶ y)), rfl, ?_⟩
  intro m hm
  change (Sum.inr x : PartChain k H X) ⟶ Sum.inr y at m
  cases m with
  | inr _ _ m =>
    subst hm
    rfl

variable
  (hlift : ∀ (a : HeckeChain χ hχ) {d : HeckeOperationWithAlgebra k}
    (f : (HeckeChain.toBase χ hχ).obj a ⟶ d),
    ∃ (b : HeckeChain χ hχ) (φ : a ⟶ b), (HeckeChain.toBase χ hχ).IsHomLift f φ)
  (hfac : ∀ {a b c : HeckeChain χ hχ} (φ : a ⟶ b) (g : a ⟶ c)
    (w : (HeckeChain.toBase χ hχ).obj b ⟶ (HeckeChain.toBase χ hχ).obj c),
    (HeckeChain.toBase χ hχ).map φ ≫ w = (HeckeChain.toBase χ hχ).map g →
      ∃! χ' : b ⟶ c, (HeckeChain.toBase χ hχ).map χ' = w ∧ φ ≫ χ' = g)

include hlift hfac

/-- Over each algebra the chains with a given scalar output form a contractible groupoid. -/
theorem nonempty_unique_scalarFibre (s : ScalarOperation.{u + 1}) (R : CommAlgCat.{u} k)
    (a b : (operationFibre (HeckeChain.toBase χ hχ) hlift hfac s.whole).p.Fiber R) :
    Nonempty (Unique (a ⟶ b)) := by
  let p := HeckeChain.toBase χ hχ
  obtain ⟨⟨c, hc⟩, hcR⟩ := a
  obtain ⟨⟨c', hc'⟩, hcR'⟩ := b
  obtain ⟨x, rfl⟩ := exists_eq_scalarPoint c s hc
  obtain ⟨y, rfl⟩ := exists_eq_scalarPoint c' s hc'
  have e₁ : (p.obj (.right (.inr x))).1 = (p.obj (.right (.inr y))).1 := hc.trans hc'.symm
  have e₂ : (p.obj (.right (.inr x))).2 = (p.obj (.right (.inr y))).2 := hcR.trans hcR'.symm
  obtain ⟨m, hm, hu⟩ := existsUnique_scalarHom (χ := χ) (hχ := hχ) x y
    (Prod.mkHom (eqToHom e₁) (eqToHom e₂))
  let A : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber s.whole := ⟨_, hc⟩
  let B : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber s.whole := ⟨_, hc'⟩
  let μ : A ⟶ B :=
    ⟨m, IsHomLift.of_fac' _ _ _ hc hc' ((congrArg Prod.fst hm).trans (by simp; rfl))⟩
  refine ⟨⟨⟨⟨μ, IsHomLift.of_fac' _ _ _ hcR hcR' ((congrArg Prod.snd hm).trans (by simp; rfl))⟩⟩,
    fun g => Subtype.ext (Subtype.ext (hu _ (Prod.ext ?_ ?_)))⟩⟩
  · exact fiber_map_fst p g.1
  · have := g.2
    exact (IsHomLift.fac' (operationFibre p hlift hfac s.whole).p (𝟙 R) g.1).trans
      (by simp; rfl)

/-- **Transport between operations with scalar outputs is an equivalence over every algebra.** -/
theorem isEquivalence_fiber_scalarTransport {s t : ScalarOperation.{u + 1}}
    (f : s.whole ⟶ t.whole) (R : CommAlgCat.{u} k) :
    (Functor.Fiber.inducedFunctor (ClassicalPrestack.fiberInclusion_comp_eq
      (operationTransport (HeckeChain.toBase χ hχ) hlift hfac f) R)).IsEquivalence :=
  isEquivalence_fiber_of_unique _ R ⟨⟨⟨.right (.inr (s, R)), rfl⟩, rfl⟩⟩
    (nonempty_unique_scalarFibre hlift hfac s R) (nonempty_unique_scalarFibre hlift hfac t R)

/-- **Transport between operations with scalar outputs is universally left adjointable.** -/
theorem isUniversallyLeftAdjointable_scalarTransport [CharZero k]
    [InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)]
    {s t : ScalarOperation.{u + 1}} (f : s.whole ⟶ t.whole) :
    Prestack.IsUniversallyLeftAdjointable
      (ClassicalPrestack.deRhamMap (operationTransport (HeckeChain.toBase χ hχ) hlift hfac f)) :=
  isUniversallyLeftAdjointable_of_isPointwiseEquivalence
    (ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap _
      fun R _ => isEquivalence_fiber_scalarTransport hlift hfac f R)

end LanglandsTheory.Hecke

end
