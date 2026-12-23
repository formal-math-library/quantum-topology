/-
Negative crossings where positive crossings are equivalences.
-/
import Canon.FoamCategories.Webster.Braiding
import Canon.Lemmas.FloerLinks.Webster.Slices
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Negative crossings as inverses

Where the functor of a positive crossing is an equivalence, functors of negative crossings exist,
each is an inverse of each functor of the positive one, and is left adjoint to it as well as
right adjoint. This holds in particular when derived tensoring with the bimodule of the crossing
is an equivalence on every block.

## Main results

* `KhovanovStudies.WebsterCrossingAdjoint.isNegativeCrossing_inv`: the inverse is a negative
  crossing.
* `KhovanovStudies.WebsterCrossingAdjoint.nonempty_adjunction_symm`: the two adjoints agree.
* `KhovanovStudies.WebsterCrossingAdjoint.exists_isNegativeCrossing_of_blocks`: existence from the
  blocks.
-/

universe u v

open CategoryTheory

noncomputable section

namespace KhovanovStudies.WebsterCrossingAdjoint

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} {C : CartanDatum I} {D : ℕ} [NeZero D] [Fintype I] [DecidableEq I]
  {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  [Fact (IsParameterPolynomials C Q)] {l : ℕ} {lam : Fin l → I → ℕ} {i : Fin (l - 1)}
  {Φ : Cat C Q D lam ⥤ Cat C Q D (lam ∘ ⇑(crossingPerm i)⁻¹)}
  {Ψ : Cat C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ⥤ Cat C Q D lam}

/-- An inverse of a positive crossing is the functor of a negative crossing. -/
theorem isNegativeCrossing_inv (hΦ : IsPositiveCrossing C D Q lam i Φ) [Φ.IsEquivalence] :
    IsNegativeCrossing C D Q lam i Φ.inv :=
  ⟨Φ, hΦ, ⟨Φ.asEquivalence.toAdjunction⟩⟩

/-- A negative crossing is right adjoint to every functor of the positive crossing. -/
theorem nonempty_adjunction (hΦ : IsPositiveCrossing C D Q lam i Φ)
    (hΨ : IsNegativeCrossing C D Q lam i Ψ) : Nonempty (Φ ⊣ Ψ) := by
  obtain ⟨Φ', hΦ', ⟨a⟩⟩ := hΨ
  obtain ⟨e⟩ := FloerLinks.Webster.nonempty_iso_of_isPositiveCrossing hΦ' hΦ
  exact ⟨a.ofNatIsoLeft e⟩

/-- It is then isomorphic to the inverse. -/
theorem nonempty_iso_inv (hΦ : IsPositiveCrossing C D Q lam i Φ) [Φ.IsEquivalence]
    (hΨ : IsNegativeCrossing C D Q lam i Ψ) : Nonempty (Ψ ≅ Φ.inv) :=
  let ⟨a⟩ := nonempty_adjunction hΦ hΨ
  ⟨a.rightAdjointUniq Φ.asEquivalence.toAdjunction⟩

/-- **Where a positive crossing is an equivalence, so is a negative one, and it is left adjoint
to the positive crossing as well.** -/
theorem nonempty_adjunction_symm (hΦ : IsPositiveCrossing C D Q lam i Φ) [Φ.IsEquivalence]
    (hΨ : IsNegativeCrossing C D Q lam i Ψ) : Ψ.IsEquivalence ∧ Nonempty (Ψ ⊣ Φ) := by
  obtain ⟨e⟩ := nonempty_iso_inv hΦ hΨ
  exact ⟨Functor.isEquivalence_of_iso e.symm,
    ⟨Φ.asEquivalence.symm.toAdjunction.ofNatIsoLeft e.symm⟩⟩

/-- **The two crossings undo each other, in both orders.** -/
theorem nonempty_comp_iso_id (hΦ : IsPositiveCrossing C D Q lam i Φ) [Φ.IsEquivalence]
    (hΨ : IsNegativeCrossing C D Q lam i Ψ) :
    Nonempty (Φ ⋙ Ψ ≅ 𝟭 _) ∧ Nonempty (Ψ ⋙ Φ ≅ 𝟭 _) := by
  obtain ⟨e⟩ := nonempty_iso_inv hΦ hΨ
  exact ⟨⟨Functor.isoWhiskerLeft Φ e ≪≫ Φ.asEquivalence.unitIso.symm⟩,
    ⟨Functor.isoWhiskerRight e Φ ≪≫ Φ.asEquivalence.counitIso⟩⟩

/-- **Functors of both crossings exist and are equivalences** when derived tensoring with the
bimodule of the crossing is an equivalence on every block. -/
theorem exists_isNegativeCrossing_of_blocks
    (h : ∀ ν, ∃ K, IsDerivedTensor (crossingBimodule C D Q lam i ν) K ∧ K.IsEquivalence) :
    ∃ Φ Ψ, IsPositiveCrossing C D Q lam i Φ ∧ IsNegativeCrossing C D Q lam i Ψ ∧
      Φ.IsEquivalence ∧ Ψ.IsEquivalence := by
  choose K hK hE using h
  have : ∀ ν, (K ν).IsEquivalence := hE
  have hΦ : IsPositiveCrossing C D Q lam i (Functor.pi K) :=
    fun ν => ⟨K ν, hK ν, ⟨Iso.refl _⟩⟩
  exact ⟨_, _, hΦ, isNegativeCrossing_inv hΦ, inferInstance, inferInstance⟩

end KhovanovStudies.WebsterCrossingAdjoint

end
