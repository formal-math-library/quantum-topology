import Canon.Lemmas.FSymbol.Equivalence
import Canon.Lemmas.FusionMat.Monoidal
import Canon.Lemmas.FusionMat.Realization
import Canon.Lemmas.Links3.Proofs.Category.FusionBases
import Canon.Other.Proofs.Lemmas.Category.FusionBases.Standard

/-!
# The category of a system of 6j-symbols

Some proofs use the monoidal category `Canon.FusionSymbols.Cat S` of a system `S` of
multiplicity-free 6j-symbols. Its objects are finite families of labels. The official model of this
category is `FusionMat.Obj k L`, with the monoidal structure `FusionMat.monoidalCategory` given by
the fusion rules and the 6j-symbols. Its objects may also have zero summands. For finitely many
labels the two are equivalent as linear monoidal categories, and the equivalence preserves the
labels of the simple objects.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published3.Links.FusionMatrices

variable {k : Type v} [Field k] {L : Type u} [Fintype L] (S : Canon.FusionSymbols k L)

/-- The bases of the fusion spaces of the simple objects of the category of 6j-symbols. -/
noncomputable abbrev bases : SplittingBases k S.Cat (fun x y z => z ∈ S.fusion x y) S.unit :=
  FusionBases.official (Canon.FusionBases.standard S)

/-- The F-symbols of the bases are the given 6j-symbols. -/
theorem fSymbol_bases : (bases S).toRealization.fSymbol = S.F := by
  funext x y z w p q
  exact (FusionBases.fSymbol_official _ x y z w p q).trans
    (Canon.FusionBases.symbol_standard S x y z w p q)

/-- Every object is a direct sum of simple ones. -/
theorem generates_bases : (bases S).toRealization.Generates := fun Y => by
  obtain ⟨n, idx, b, ⟨hb⟩, rfl⟩ :=
    (Canon.FusionBases.standard S).isSplittingFamily.exists_fin_bicone Y
  exact ⟨n, idx, b.ι, b.π, fun i => Limits.bicone_ι_π_self b i,
    fun i j h => Limits.bicone_ι_π_ne b h, Limits.IsBilimit.total hb⟩

variable [DecidableEq L]

/-- The fusion rules and the 6j-symbols satisfy the laws of the official model. -/
theorem coherent : FusionMat.Coherent (fun x y z => z ∈ S.fusion x y) S.F
    (bases S).toRealization.fSymbolInv S.unit := by
  rw [← fSymbol_bases S]
  exact ⟨(bases S).fSymbol_supported, (bases S).fSymbol_pentagon, (bases S).fSymbol_isInverse,
    (bases S).fSymbol_normalized (bases S).isUnital, (bases S).isUnital.fusion_left,
    (bases S).isUnital.fusion_right⟩

variable {S} {N : L → L → L → Prop} [∀ s t u, Decidable (N s t u)]
  {F G : L → L → L → L → L → L → k} {e : L}

/-- **The category of a system of 6j-symbols** is the official matrix model with the same unit, the
same fusion rules and the same F-symbols. -/
theorem exists_equivalence (h : FusionMat.Coherent N F G e)
    (hN : ∀ s t u, N s t u ↔ u ∈ S.fusion s t) (hF : F = S.F) (he : e = S.unit) :
    letI := FusionMat.monoidalCategory N F G e h
    ∃ (Φ : S.Cat ⥤ FusionMat.Obj k L) (_ : Φ.Monoidal) (_ : Φ.Additive),
      Φ.Linear k ∧ Φ.IsEquivalence ∧
        ∀ s, Nonempty (Φ.obj ((bases S).X s) ≅ FusionMat.unitObj s) := by
  obtain rfl : N = fun s t u => u ∈ S.fusion s t :=
    funext fun s => funext fun t => funext fun u => propext (hN s t u)
  subst he
  let _ := FusionMat.monoidalCategory _ F G S.unit h
  have := FusionMat.monoidalPreadditiveB _ _ _ _ h
  have := FusionMat.monoidalLinear _ _ _ _ h
  have : Limits.HasFiniteBiproducts (FusionMat.Obj k L) := FusionMat.hasFiniteBiproducts
  have : Limits.HasFiniteBiproducts S.Cat := Abelian.hasFiniteBiproducts
  exact FSymbol.exists_monoidal_equivalence (bases S).toRealization (FusionMat.realization h)
    ((fSymbol_bases S).trans (hF.symm.trans (FusionMat.realization_fSymbol h).symm))
    (bases S).isUnital (FusionMat.realization_isUnital h) (generates_bases S)
    (FusionMat.realization_generates h)

end Published3.Links.FusionMatrices
