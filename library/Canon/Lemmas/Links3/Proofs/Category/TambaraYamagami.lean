import Canon.Lemmas.Links3.Proofs.Category.FusionMatrices
import Canon.Lemmas.TambaraYamagami.Model
import Canon.Other.Proofs.Category.TambaraYamagami.Category

/-!
# Tambara–Yamagami categories

Some proofs have their own version `Canon.TambaraYamagami D` of the Tambara–Yamagami category of a
datum `D = (A, χ, τ)`, as the category of a system of 6j-symbols. The data are the official ones,
except that the group `A` is not required to be abelian: it is so as soon as it has a datum. The
official category `TambaraYamagami.TY` is the matrix model with the same fusion rules and the same
F-symbols, so the two are equivalent as linear monoidal categories.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published3.Links.TambaraYamagami

variable {k : Type v} [Field k]

/-- A group that is not abelian has no datum. -/
theorem isEmpty_datum {A : Type u} [Group A] [Fintype A] (h : ∃ a b : A, a * b ≠ b * a) :
    IsEmpty (Canon.TambaraYamagamiDatum k A) :=
  ⟨fun D => h.elim fun a ⟨b, hab⟩ => hab (D.mul_comm a b)⟩

variable {A : Type u} [CommGroup A] [Fintype A]

/-- **The data of Tambara–Yamagami categories.** On an abelian group the data of the proofs are the
official ones, with the same bicharacter and the same scalar. -/
def datumEquiv : Canon.TambaraYamagamiDatum k A ≃ TambaraYamagami.Datum k A where
  toFun D :=
    { χ := D.chi
      symm := D.chi_symm
      nondegenerate a h := D.chi_nondegenerate (by ext b; simp [h])
      τ := D.tau
      tau_sq := D.tau_sq }
  invFun d :=
    { chi := d.χ
      chi_symm := d.symm
      chi_nondegenerate := d.injective
      tau := d.τ
      tau_sq := d.tau_sq }
  left_inv _ := rfl
  right_inv _ := rfl

variable (D : Canon.TambaraYamagamiDatum k A)

/-- The fusion rules agree. -/
theorem fusion_iff (s t u : Option A) :
    TambaraYamagami.fusion s t u ↔ u ∈ D.fusionSymbols.fusion s t := by
  rcases s with _ | s <;> rcases t with _ | t <;> rcases u with _ | u <;>
    simp [TambaraYamagami.fusion, Canon.TambaraYamagamiDatum.fusionSymbols,
      Canon.TambaraYamagamiDatum.fusion]

variable [DecidableEq A]

/-- The F-symbols agree. -/
theorem fSymbol_eq : TambaraYamagami.fSymbol (fun a b => D.chi a b) D.tau = D.fusionSymbols.F := by
  funext x y z w p q
  rcases x with _ | x <;> rcases y with _ | y <;> rcases z with _ | z <;>
    rcases w with _ | w <;> rcases p with _ | p <;> rcases q with _ | q <;>
    simp [TambaraYamagami.fSymbol, Canon.TambaraYamagamiDatum.fusionSymbols,
      Canon.TambaraYamagamiDatum.symbols]
  exact if_congr (by tauto) rfl rfl

/-- **The Tambara–Yamagami category** of a datum in the sense of the proofs is equivalent to the
official one, as a linear monoidal category, and the equivalence preserves the simple objects `a`
and `m`. -/
theorem exists_equivalence :
    ∃ (Φ : Canon.TambaraYamagami D ⥤ (TambaraYamagami.TY (datumEquiv D)).1) (_ : Φ.Monoidal)
      (_ : Φ.Additive), Φ.Linear k ∧ Φ.IsEquivalence ∧
        (∀ a, Nonempty (Φ.obj (Canon.TambaraYamagami.invertibleObj D a) ≅
          (TambaraYamagami.realization (datumEquiv D)).X (some a))) ∧
        Nonempty (Φ.obj (Canon.TambaraYamagami.nonInvertibleObj D) ≅
          (TambaraYamagami.realization (datumEquiv D)).X none) := by
  obtain ⟨Φ, h1, h2, h3, h4, h5⟩ := FusionMatrices.exists_equivalence (S := D.fusionSymbols)
    (datumEquiv D).coherent (fusion_iff D) (fSymbol_eq D) rfl
  exact ⟨Φ, h1, h2, h3, h4, fun a => h5 (some a), h5 none⟩

/-- **The Tambara–Yamagami fusion category** of the proofs is equivalent to the official one, as a
linear monoidal category. -/
theorem exists_equivalence_fusionCat :
    ∃ (Φ : (Canon.TambaraYamagami.fusionCat D).carrier ⥤ (TambaraYamagami.TY (datumEquiv D)).1)
      (_ : Φ.Monoidal) (_ : Φ.Additive), Φ.Linear k ∧ Φ.IsEquivalence :=
  let ⟨Φ, h1, h2, h3, h4, _⟩ := exists_equivalence D
  ⟨Φ, h1, h2, h3, h4⟩

end Published3.Links.TambaraYamagami
