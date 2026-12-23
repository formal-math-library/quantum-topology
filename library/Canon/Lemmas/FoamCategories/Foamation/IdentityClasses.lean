/-
The decategorification of the identity 2-functor of the categorified quantum group of gl_m.
-/
import Canon.Lemmas.FoamCategories.Foamation.AdditiveClasses
import Canon.Lemmas.FoamCategories.Foamation.UniqueDecategorification
import Canon.Lemmas.FoamCategories.Invariance.GlExtremal
import Canon.Lemmas.KacMoody.Gamma.Finiteness

/-!
# The decategorification of the identity

Khovanov and Lauda send the product of divided powers `E_s 1_λ` of the integral form `AU̇` to the
class of the 1-morphism `E_s 1_λ` in the split Grothendieck group `K₀(U̇)`. Over a field this group
is free over `ℤ[q, q⁻¹]`, so that the homomorphism `γ` can be read over `ℚ(q)`. There it is the
decategorification of the identity 2-functor, with `q` and `q⁻¹` exchanged.

## Main results

* `FoamCat.free_weightClass_hom`: `K₀(U̇)` is free over `ℤ[q, q⁻¹]`.
* `FoamCat.exists_isDecategorification_id_iff`: the comparison.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup
open FurtherTheory.Foamation

noncomputable section

namespace FoamCat

attribute [local instance] shiftAlgebra Shifted.formalSumsHomShift

variable (k : Type u) [Field k] {m : ℕ}

/-- Over a field the split Grothendieck groups of the categorified quantum group of `gl_m` are free
over `ℤ[q, q⁻¹]`. -/
theorem free_weightClass_hom (lam mu : Fin m → ℤ) :
    Module.Free (LaurentPolynomial ℤ) (weightClass k lam ⟶ weightClass k mu) :=
  U.free_laurent_hom_of_symm (glCartan m) (fun i j => (ReductiveDatum.gl m).coroot_root i j)
    (fun i => glQ_self k i) (glQ_isWeightedHomogeneous k) (glQ_eq_rename_swap k)
    (isUnit_coeff_glQ k) _ _

variable {k} in
/-- Extending scalars to `ℚ(q)` loses no classes. -/
theorem eq_of_ofIntegral_eq {lam mu : Fin m → ℤ} {x y : weightClass k lam ⟶ weightClass k mu}
    (h : (K0Rat.ofIntegral x : K0Rat (glWeight k lam) (glWeight k mu)) = K0Rat.ofIntegral y) :
    x = y := by
  have := free_weightClass_hom k lam mu
  have hf := Module.Flat.rTensor_preserves_injective_linearMap
    (M := weightClass k lam ⟶ weightClass k mu)
    (Algebra.linearMap (LaurentPolynomial ℤ) (RatFunc ℚ)) Supplements.shiftAlgebra_injective
  refine (TensorProduct.lid (LaurentPolynomial ℤ)
    (weightClass k lam ⟶ weightClass k mu)).symm.injective (hf ?_)
  rw [TensorProduct.lid_symm_apply, TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul,
    LinearMap.rTensor_tmul, Algebra.linearMap_apply, map_one]
  exact h

/-- **The homomorphism `γ` of Khovanov and Lauda** for `gl_m` is the decategorification of the
identity 2-functor. Over a field there are linear maps `δ` from the integral form `AU̇` to the split
Grothendieck groups `K₀(U̇)` which respect identities and products and take the product of divided
powers `E_s 1_λ` to the class of the 1-morphism `E_s 1_λ`, as in their Proposition 3.27. The maps
over `ℚ(q)` that extend them are the decategorification of the identity, once `q` and `q⁻¹` are
exchanged. -/
theorem exists_isDecategorification_id_iff (m : ℕ) :
    ∃ δ : ∀ lam mu : Fin m → ℤ, GlIntegralHom lam mu →ₗ[LaurentPolynomial ℤ]
        (weightClass k lam ⟶ weightClass k mu),
      ((∀ lam, δ lam lam (AUdot.one _ _ _ lam) = 𝟙 _) ∧
        (∀ lam mu nu (x : GlIntegralHom mu nu) (y : GlIntegralHom lam mu),
          δ lam nu (AUdot.comp _ _ _ lam mu nu x y) = δ lam mu y ≫ δ mu nu x) ∧
        ∀ s lam mu (hs : lam + Udot.wtDiv (glRoot m) s = mu),
          δ lam mu (AUdot.divWord _ _ _ s lam mu hs) = glDivClass k s lam mu hs) ∧
      ∀ γ : ∀ lam mu : Fin m → ℤ, GlUdotHom lam mu →ₗ[RatFunc ℚ]
          K0Rat (glWeight k lam) (glWeight k mu),
        IsDecategorification (Pseudofunctor.id (CategorifiedGl k m)) γ ↔
          ∀ lam mu (x : GlIntegralHom lam mu),
            γ lam mu (Udot.bar _ _ _ lam mu x.1) = K0Rat.ofIntegral (δ lam mu x) := by
  obtain ⟨γ₀, h₀, huniq⟩ := existsUnique_isDecategorification
    (Φ := Pseudofunctor.id (CategorifiedGl k m)) (fun _ _ => ⟨rfl⟩) fun _ _ => ⟨Iso.refl _⟩
  have hbar (lam mu : Fin m → ℤ) (x : GlIntegralHom lam mu) :
      ∃ y : weightClass k lam ⟶ weightClass k mu,
        (K0Rat.ofIntegral y : K0Rat (glWeight k lam) (glWeight k mu)) =
          γ₀ lam mu (Udot.bar _ _ _ lam mu x.1) :=
    h₀.map_integral lam mu ⟨_, AUdot.bar_val_mem _ _ _ lam mu x⟩
  choose δ hδ using hbar
  have hdiv (s lam mu) (hs : lam + Udot.wtDiv (glRoot m) s = mu) :
      γ₀ lam mu (AUdot.divWord _ _ _ s lam mu hs : GlIntegralHom lam mu).1 =
        K0Rat.ofIntegral (glDivClass k s lam mu hs) := by
    have e := h₀.map_divWord s lam mu hs 0
    rw [neg_zero, LaurentPolynomial.T_zero, one_smul] at e
    refine e.trans (congrArg K0Rat.ofIntegral ((of_glDivWord k s lam mu hs 0).trans ?_))
    rw [LaurentPolynomial.T_zero, one_smul]
  refine ⟨fun lam mu =>
    { toFun := δ lam mu
      map_add' := fun x y => eq_of_ofIntegral_eq ?_
      map_smul' := fun p x => eq_of_ofIntegral_eq ?_ },
    ⟨fun lam => eq_of_ofIntegral_eq ?_, fun lam mu nu x y => eq_of_ofIntegral_eq ?_,
      fun s lam mu hs => eq_of_ofIntegral_eq ?_⟩, fun γ => ⟨?_, fun h => ?_⟩⟩
  · refine (hδ lam mu (x + y)).trans (Eq.trans ?_ (TensorProduct.tmul_add _ _ _).symm)
    refine ((congrArg (γ₀ lam mu) (map_add (Udot.bar _ _ _ lam mu) x.1 y.1)).trans
      (map_add (γ₀ lam mu) _ _)).trans ?_
    exact congrArg₂ (· + ·) (hδ lam mu x).symm (hδ lam mu y).symm
  · refine (hδ lam mu (p • x)).trans (Eq.trans ?_ (laurentEval_inv_smul_ofIntegral p _))
    refine Eq.trans (congrArg (γ₀ lam mu) ?_) ((map_smul (γ₀ lam mu) _ _).trans
      (congrArg (_ • ·) (hδ lam mu x).symm))
    exact (map_smulₛₗ (Udot.bar _ _ _ lam mu) _ _).trans
      (congrArg (· • _) (ratFuncBar_laurentEval_inv p))
  · refine (hδ lam lam _).trans ((congrArg (γ₀ lam lam) (AUdot.bar_val_one _ _ _ lam)).trans ?_)
    exact h₀.map_one lam
  · refine (hδ lam nu _).trans
      ((congrArg (γ₀ lam nu) (AUdot.bar_val_comp _ _ _ lam mu nu x y)).trans ?_)
    refine (h₀.map_comp lam mu nu ⟨_, AUdot.bar_val_mem _ _ _ mu nu x⟩
      ⟨_, AUdot.bar_val_mem _ _ _ lam mu y⟩).trans ?_
    refine Eq.trans ?_ (comp_ofIntegral _ _)
    exact congrArg₂ (fun u v => K0Rat.comp _ _ _ u v) (hδ lam mu y).symm (hδ mu nu x).symm
  · exact (hδ lam mu _).trans
      ((congrArg (γ₀ lam mu) (AUdot.bar_val_divWord _ _ _ s lam mu hs)).trans (hdiv s lam mu hs))
  · intro hγ lam mu x
    rw [huniq γ hγ]
    exact (hδ lam mu x).symm
  · have e : γ = γ₀ := funext fun lam => funext fun mu => linearMap_ext_word fun w hw => by
      have hs := wtDiv_word w lam mu hw
      have e₁ := AUdot.bar_val_divWord (glCartan m) (glRoot m) (ReductiveDatum.gl m).coroot
        (w.map fun l => (l.1, l.2, 1)) lam mu hs
      exact (congrArg (γ lam mu) e₁).symm.trans
        (((h lam mu _).trans (hδ lam mu _)).trans (congrArg (γ₀ lam mu) e₁))
    exact e ▸ h₀

end FoamCat
