/-
A 2-functor out of the categorified quantum group of gl_m has exactly one decategorification.
-/
import Canon.Lemmas.FurtherTheory.Foamation.Decategorification

/-!
# Foamations and decategorifications

* `FoamCat.isFoamation_iff_isFoamationTwoFunctor`: the two forms of the definition of a foamation
  agree.
* `FoamCat.existsUnique_isDecategorification`: the words in `E_i` and `F_i` span `U̇_q(gl_m)`, and a
  decategorification is fixed on them.
-/

universe w v u u'

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup

noncomputable section

namespace FoamCat

attribute [local instance] Shifted.formalSumsHomShift

variable {k : Type u} [CommRing k] {m : ℕ}

/-- **A foamation is the same as a foamation 2-functor.** -/
theorem isFoamation_iff_isFoamationTwoFunctor {n : ℕ}
    {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)} :
    IsFoamation n Φ ↔ FurtherTheory.Foamation.IsFoamationTwoFunctor n Φ :=
  ⟨fun ⟨h, o, i⟩ => ⟨h, o, i⟩, fun ⟨h, o, i⟩ => ⟨h, o, i⟩⟩

/-- **The decategorification of a 2-functor exists and is unique**, if the 2-functor is additive and
keeps the shifts of identities. -/
theorem existsUnique_isDecategorification {B : Type u'} [Bicategory.{w, v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
    {Φ : Pseudofunctor (CategorifiedGl k m) (FormalSums (Shifted B))}
    (hadd : ∀ a b, (Φ.mapFunctor a b).Additive)
    (hshift : ∀ (a : CategorifiedGl k m) (t : ℤ),
      Nonempty (Φ.map ((𝟙 a : a ⟶ a)⟦t⟧) ≅ (𝟙 (Φ.obj a) : Φ.obj a ⟶ Φ.obj a)⟦t⟧)) :
    ∃! γ, IsDecategorification Φ γ := by
  obtain ⟨γ, hγ⟩ := FurtherTheory.Foamation.exists_isDecategorification hadd hshift
  refine ⟨γ, hγ, fun γ' h => funext fun lam => funext fun mu =>
    FurtherTheory.Foamation.linearMap_ext_word fun w hw => ?_⟩
  have hs := FurtherTheory.Foamation.wtDiv_word w lam mu hw
  have e := (h.map_divWord _ lam mu hs 0).trans (hγ.map_divWord _ lam mu hs 0).symm
  rwa [neg_zero, LaurentPolynomial.T_zero, one_smul] at e

end FoamCat
