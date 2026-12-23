import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.ExteriorProduct
import Canon.Lemmas.LanglandsSpectral.LS.Closed.NeighbourhoodPreimage
import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.SquareZero
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Generators of square zero kernels after a change of base

Let `p : N ⟶ Y` have a section `δ` such that over an affine open of `Y` the functions on `N` are
free on `1` and a function of square zero vanishing on `δ`. After any change of base the inverse
image of this function generates, freely over every open, the functions vanishing on the section.

## Main results

* `LanglandsSpectral.bijective_squareZero_of_basis`.
* `LanglandsSpectral.exists_generator_of_isPullback`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite

namespace LanglandsSpectral

/-- **A ring with a retraction onto another whose kernel is free of rank one is free on `1` and
the basis element.** -/
theorem bijective_squareZero_of_basis {A C M : Type u} [CommRing A] [CommRing C] [AddCommGroup M]
    [Module A M] (i : A →+* C) (δ : C →+* A) (hi : ∀ a, δ (i a) = a) (θ : M →+ C)
    (hinj : Function.Injective θ) (h0 : ∀ m, δ (θ m) = 0) (hs : ∀ x, δ x = 0 → ∃ m, θ m = x)
    (hsmul : ∀ a m, θ (a • m) = i a * θ m) (b : Module.Basis Unit A M) :
    Function.Bijective fun z : A × A => i z.1 + i z.2 * θ (b ()) := by
  have hδ : ∀ z : A × A, δ (i z.1 + i z.2 * θ (b ())) = z.1 := fun z => by simp [hi, h0]
  refine ⟨fun z z' h => ?_, fun x => ?_⟩
  · have h₁ : z.1 = z'.1 := (hδ z).symm.trans ((congrArg δ h).trans (hδ z'))
    dsimp only at h
    rw [h₁, add_right_inj, ← hsmul, ← hsmul] at h
    exact Prod.ext h₁ (by simpa using congrArg (fun m => b.repr m ()) (hinj h))
  · obtain ⟨m, hm⟩ := hs (x - i (δ x)) (by rw [map_sub, hi, sub_self])
    have hb : b.repr m () • b () = m := by simpa using b.sum_repr m
    refine ⟨(δ x, b.repr m ()), ?_⟩
    dsimp only
    rw [← hsmul, hb, hm, add_sub_cancel]

/-- **A free generator of a square zero kernel over an affine open gives one after any change of
base, over every open.** -/
theorem exists_generator_of_isPullback {N N' Y Y' : Scheme.{u}} {π' : N' ⟶ N} {p' : N' ⟶ Y'}
    {p : N ⟶ Y} {π : Y' ⟶ Y} (H : IsPullback π' p' p π) {δ : Y ⟶ N} {δ' : Y' ⟶ N'}
    (hδ : δ' ≫ p' = 𝟙 Y') (hδπ : δ' ≫ π' = π ≫ δ) {U : Y.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen (p ⁻¹ᵁ U)) (h₀ : U ≤ δ ⁻¹ᵁ p ⁻¹ᵁ U) {g₀ : Γ(N, p ⁻¹ᵁ U)}
    (hsq : g₀ * g₀ = 0) (hg₀ : δ.appLE _ U h₀ g₀ = 0)
    (hb : Function.Bijective fun z : Γ(Y, U) × Γ(Y, U) =>
      p.appLE U _ le_rfl z.1 + p.appLE U _ le_rfl z.2 * g₀) :
    ∃ g : Γ(N', p' ⁻¹ᵁ π ⁻¹ᵁ U), ∀ (W : Y'.Opens) (hW : W ≤ π ⁻¹ᵁ U)
      (h : W ≤ δ' ⁻¹ᵁ p' ⁻¹ᵁ W),
      Function.Injective (fun a => p'.appLE W _ le_rfl a *
        N'.presheaf.map (homOfLE (p'.preimage_mono hW)).op g) ∧
      ∀ x, δ'.appLE _ W h x = 0 ↔ ∃ a, p'.appLE W _ le_rfl a *
        N'.presheaf.map (homOfLE (p'.preimage_mono hW)).op g = x := by
  have hle : ∀ {W : Y'.Opens}, W ≤ π ⁻¹ᵁ U → p' ⁻¹ᵁ W ≤ π' ⁻¹ᵁ p ⁻¹ᵁ U := fun {W} hW => by
    rw [← Scheme.Hom.comp_preimage, H.w, Scheme.Hom.comp_preimage]
    exact p'.preimage_mono hW
  refine ⟨π'.appLE _ _ (hle le_rfl) g₀, fun W hW h => ?_⟩
  have hres : ∀ {W : Y'.Opens} (hW : W ≤ π ⁻¹ᵁ U),
      N'.presheaf.map (homOfLE (p'.preimage_mono hW)).op (π'.appLE _ _ (hle le_rfl) g₀) =
        π'.appLE _ _ (hle hW) g₀ := fun {W} hW => by
    rw [← CategoryTheory.comp_apply, Scheme.Hom.appLE_map]
  have hbij := Scheme.bijective_squareZero_of_affine p' (π'.appLE _ _ (hle le_rfl) g₀)
    (fun W hWa hW => by
      have HD : ∀ (D : N'.Opens) (_ : D = π' ⁻¹ᵁ (p ⁻¹ᵁ U) ⊓ p' ⁻¹ᵁ W) (i₁ : D ≤ p' ⁻¹ᵁ W)
          (i₂ : D ≤ π' ⁻¹ᵁ (p ⁻¹ᵁ U)), IsPushout (π.appLE U W hW) (p.appLE U _ le_rfl)
            (p'.appLE W D i₁) (π'.appLE _ D i₂) := by
        rintro D rfl _ _
        exact (Scheme.Modules.isPushout_inf_preimage_of_isPullback H hV hWa hU le_rfl hW).flip
      rw [hres hW, Scheme.Hom.app_eq_appLE]
      exact CommRingCat.bijective_squareZero_of_isPushout
        (HD _ (inf_eq_right.2 (hle hW)).symm le_rfl (hle hW)) g₀ hsq hb) hW
  rw [Scheme.Hom.app_eq_appLE, hres hW] at hbij
  have hdiag : ∀ a, δ'.appLE _ W h (p'.appLE W _ le_rfl a * π'.appLE _ _ (hle hW) g₀) = 0 :=
    fun a => by
    have h' : W ≤ (δ' ≫ π') ⁻¹ᵁ (p ⁻¹ᵁ U) := fun _ hz => hle hW (h hz)
    have e : δ'.appLE _ W h (π'.appLE _ _ (hle hW) g₀) = π.appLE U W hW (δ.appLE _ U h₀ g₀) :=
      (appLE_appLE_of_eq rfl (hle hW) h h' g₀).trans
        (appLE_appLE_of_eq hδπ.symm h₀ hW h' g₀).symm
    rw [map_mul, e, hg₀, map_zero, mul_zero]
  rw [hres hW]
  refine ⟨fun a a' ha => congrArg Prod.snd (hbij.1 (a₁ := ((0 : Γ(Y', W)), a))
    (a₂ := ((0 : Γ(Y', W)), a')) (by simpa using ha)), fun x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨⟨a, b⟩, rfl⟩ := hbij.2 x
    dsimp only at hx ⊢
    have ha : a = 0 := by
      rw [map_add, hdiag, add_zero, appLE_appLE_section hδ] at hx
      exact hx
    exact ⟨b, by simp [ha]⟩
  · rintro ⟨a, rfl⟩
    exact hdiag a

end LanglandsSpectral

end
