/-
Bimodules and functors of blocks along equalities of labels.
-/
import Canon.Lemmas.FloerLinks.Webster.Isotopy.MoveDiagrams
import Canon.Lemmas.FloerLinks.Webster.Moves.ExchangeBimodules

/-!
# Renaming the blocks of bimodules and of functors

Two descriptions of one block, by equal labels and equal multisets of black strands, are
identified by transport.

## Main definitions

* `FloerLinks.Webster.castBlock`: the identification of the derived categories of equal blocks.

## Main results

* `FloerLinks.Webster.evalCastIso`: renaming rows of labels, block by block.
* `FloerLinks.Webster.isDerivedTensor_castBimodule`: derived tensoring with a renamed bimodule.
-/

universe u v

open CategoryTheory

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l l' : ℕ} {ls ls₁ : Fin l → I → ℕ} {ν ν₁ : Multiset I} {ls' ls₁' : Fin l' → I → ℕ}
  {ν' ν₁' : Multiset I}

variable (C Q D) in
/-- The identification of the derived categories of two descriptions of one block. -/
def castBlock (h : ls = ls₁) (hν : ν = ν₁) :
    ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls₁ ν₁ := by
  subst h hν
  exact 𝟭 _

/-- Derived tensoring with a renamed bimodule is the renamed derived tensor product. -/
theorem isDerivedTensor_castBimodule (h : ls = ls₁) (hν : ν = ν₁) (h' : ls' = ls₁')
    (hν' : ν' = ν₁')
    {G : RightGradedModuleCat.GradedBimodule (grading C Q D ls ν) (grading C Q D ls' ν') ℤ}
    {K : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}
    (hK : IsDerivedTensor G K) :
    ∃ K₁, IsDerivedTensor (castBimodule h hν h' hν' G) K₁ ∧
      Nonempty (castBlock C Q D h hν ⋙ K₁ ≅ K ⋙ castBlock C Q D h' hν') := by
  subst h hν h' hν'
  exact ⟨K, hK, ⟨K.leftUnitor ≪≫ K.rightUnitor.symm⟩⟩

/-- The left identification followed by a further one is the composite one. -/
def castBlockComp {ls₂ : Fin l → I → ℕ} {ν₂ : Multiset I} (h : ls = ls₁) (hν : ν = ν₁)
    (h₁ : ls₁ = ls₂) (hν₁ : ν₁ = ν₂) :
    castBlock C Q D h hν ⋙ castBlock C Q D h₁ hν₁ ≅
      castBlock C Q D (h.trans h₁) (hν.trans hν₁) := by
  subst h hν h₁ hν₁
  exact Functor.leftUnitor _

/-- An identification along reflexive equalities is the identity. -/
def castBlockReflIso (h : ls = ls) (hν : ν = ν) : castBlock C Q D h hν ≅ 𝟭 _ := Iso.refl _

/-- Renaming a row of labels, read in one block. -/
def evalCastIso (h : ls = ls₁) (ν : Multiset I) :
    castFunctor (C := C) (Q := Q) (D := D) h ⋙ Pi.eval _ ν ≅
      Pi.eval _ ν ⋙ castBlock C Q D h rfl := by
  subst h
  exact Iso.refl _

/-- Projections to equal blocks agree up to the identification. -/
def evalEqIso (hν : ν = ν₁) :
    (Pi.eval _ ν : Cat C Q D ls ⥤ _) ⋙ castBlock C Q D rfl hν ≅ Pi.eval _ ν₁ := by
  subst hν
  exact Functor.rightUnitor _

/-- The shifts commute with the identifications. -/
def shiftCastIso (h : ls = ls₁) (hν : ν = ν₁) (a t : ℤ) :
    shift C Q D ls ν a t ⋙ castBlock C Q D h hν ≅
      castBlock C Q D h hν ⋙ shift C Q D ls₁ ν₁ a t := by
  subst h hν
  exact Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm

end FloerLinks.Webster

end
