import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.MiddlePoints
import Canon.Lemmas.LanglandsTheory.Kashiwara.OfEquations
import Canon.Lemmas.LanglandsTheory.UnitLocus.ActingCuts

/-!
# The chains with trivial modification are cut out over the Hecke map

In the prestack in groupoids of chains over the Hecke map those with trivial modification and
those that avoid them are cut-out loci.

See more: Gaitsgory's outline for GL(2), the unit of the spherical category.

## Main definitions

* `LanglandsTheory.trivialLocus`: the chains with trivial modification.

## Main results

* `LanglandsTheory.cutOut_trivialLocus`: they are cut out.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory DerivedGeometry InfinityCat
  ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}

section Proper

variable [IsProper X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) (n : ℕ)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

/-- The chains over the Hecke map with trivial modification. -/
def trivialLocus : Set (chainPrestack χ hχ hG (actedOperation.{u} n)).obj :=
  {a | ∀ A : RootedGlobalChain.{u, u + 1} L, a.1 = .left A →
    UnitLocus.HasTrivialModification A.chain}

omit [Algebra.FiniteType k H] in
/-- An operation with the module as output is determined by its operation. -/
theorem operation_eq_of_toOperationObj {ρ σ : ModuleOperation.{u + 1}}
    (e : ρ.toOperationObj = σ.toOperationObj) : ρ = σ := by
  obtain ⟨s, t, h⟩ := ρ
  obtain ⟨s', t', h'⟩ := σ
  cases e
  rfl

/-- The chains over the Hecke map are chains on the curve over it. -/
theorem exists_eq_left_of_acted (a : (chainPrestack χ hχ hG (actedOperation.{u} n)).obj) :
    ∃ A : RootedGlobalChain.{u, u + 1} L, a.1 = .left A ∧
      A.chain.operation = UnitLocus.actingOperation n := by
  obtain ⟨A | P, h⟩ := a
  · exact ⟨A, rfl, operation_eq_of_toOperationObj h⟩
  · have key : ∀ o : Operation HeckeActionOperad.toFinPtd.{u + 1},
        o = actedOperation.{u} n → (o.root : ℕ) =
          o.tgt.points.index.card + o.tgt.scalars.card := by
      rintro o rfl
      rfl
    have e := key _ h
    exfalso
    rcases P with B | ⟨s, R⟩
    · have hlt : (B.operation.root : ℕ) < B.operation.tgt.points.index.card :=
        B.operation.root.isLt
      change (B.operation.root : ℕ) =
        B.operation.tgt.points.index.card + B.operation.tgt.scalars.card at e
      omega
    · have hlt : (s.root : ℕ) < s.tgt.scalars.card := s.root.isLt
      change s.tgt.points.index.card + (s.root : ℕ) =
        s.tgt.points.index.card + s.tgt.scalars.card at e
      omega

omit [Algebra.FiniteType k H] in
/-- A map of chains over one operation is over its identity. -/
theorem operation_eq_eqToHom {A B : RootedGlobalChain.{u, u + 1} L} (g : A ⟶ B)
    {σ : ModuleOperation.{u + 1}} (hA : A.chain.operation = σ) (hB : B.chain.operation = σ)
    (hg : (g.chain.operation : A.chain.operation.toOperationObj ⟶ B.chain.operation.toOperationObj) =
      eqToHom (congrArg ModuleOperation.toOperationObj (hA.trans hB.symm))) :
    g.chain.operation = eqToHom (hA.trans hB.symm) :=
  hg.trans (eqToHom_map ModuleOperation.toOperation.{u + 1} (hA.trans hB.symm)).symm

end Proper

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L)
  (hχ : IsDetRatio χ) (n : ℕ) (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

/-- **The chains with trivial modification and those avoiding them are cut out.** -/
theorem cutOut_trivialLocus :
    Kashiwara.CutOut (chainPrestack χ hχ hG (actedOperation.{u} n))
      (trivialLocus χ hχ n hG) (Kashiwara.avoiding _ (trivialLocus χ hχ n hG)) := by
  refine Kashiwara.cutOut_avoiding fun a => ?_
  obtain ⟨A, hAl, hA⟩ := exists_eq_left_of_acted χ hχ n hG a
  obtain ⟨a, ha⟩ := a
  subst hAl
  obtain ⟨T, hT⟩ := UnitLocus.exists_finset_hasTrivialModification A.chain hA
  refine ⟨T, fun b φ => ?_⟩
  obtain ⟨B, hBl, hB⟩ := exists_eq_left_of_acted χ hχ n hG b
  obtain ⟨b, hb⟩ := b
  subst hBl
  refine Iff.trans ⟨fun h => h B rfl, fun h C hC => ?_⟩
    (hT B.chain φ.1.chain hB (operation_eq_eqToHom φ.1 hA hB
      ((fiber_map_fst (HeckeChain.toBase χ hχ) φ).trans rfl)))
  cases hC
  exact h

end LanglandsTheory

end
