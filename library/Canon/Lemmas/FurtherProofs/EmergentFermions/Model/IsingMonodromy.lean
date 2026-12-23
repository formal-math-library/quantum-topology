/-
An Ising category with crossings and a given double braiding.
-/
import Canon.Lemmas.ModularExtension.Sixteen.Std
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Ising
import Canon.Lemmas.StatementNotions.Supercohomology.Closed

/-!
# An Ising category with crossings and a given double braiding

The braiding of the square of an object carries the action on the second factor to that on the
first. So the maps from the unit to the square are invariant when the braiding of the square has
values at the unit and at the fermion that differ by the imaginary unit. This holds in one of the
standard Ising categories, where the double braiding at the unit is `exp (- π i / 4)`.

## Main results

* `FurtherProofs.EmergentFermions.comp_actTwice_of_braiding`: the maps from the unit.
* `FurtherProofs.EmergentFermions.exists_lineCrossing_monodromy`: the Ising category.
-/

universe v u

open CategoryTheory MonoidalCategory Limits StatementNotions Supercocycle Supersimplex TensorCat

namespace FurtherProofs.EmergentFermions

section Square

variable {M : Type u} [Category.{v} M] [MonoidalCategory M] [BraidedCategory M] {X L : M}

/-- The braiding of the square carries the action on the second factor to that on the first. -/
theorem actSecond_braiding (t : X ⊗ L ⟶ X) :
    actSecond X t ≫ (β_ X X).hom = (β_ X X).hom ▷ L ≫ actFirst t X := by
  rw [actSecond, actFirst, Category.assoc, BraidedCategory.braiding_naturality_right,
    BraidedCategory.braiding_tensor_right_hom]
  simp

variable [Preadditive M] [Linear ℂ M] [MonoidalPreadditive M] [MonoidalLinear ℂ M]

/-- The maps from the unit to the square are invariant if the two values of the braiding of the
square differ by the imaginary unit. -/
theorem comp_actTwice_of_braiding {d : L ⊗ L ≅ 𝟙_ M} {t : X ⊗ L ⟶ X}
    (ht : t ▷ L ≫ t = Complex.I • (α_ X L L).hom ≫ X ◁ d.hom ≫ (ρ_ X).hom) {r : ℂ} (h0 : r ≠ 0)
    (f : 𝟙_ M ⟶ X ⊗ X) (hr : f ≫ (β_ X X).hom = r • f)
    (hr' : ∀ g : L ⟶ X ⊗ X, g ≫ (β_ X X).hom = (Complex.I * r) • g) :
    f ≫ actTwice d (actSecond X t) (actFirst t X) = f := by
  have h1 : f ▷ L ≫ actFirst t X = Complex.I • f ▷ L ≫ actSecond X t := by
    have h := hr' ((λ_ L).inv ≫ f ▷ L ≫ actSecond X t)
    rw [Category.assoc, Category.assoc, actSecond_braiding, ← comp_whiskerRight_assoc, hr] at h
    rw [← cancel_epi (λ_ L).inv]
    refine smul_right_injective _ h0 ?_
    simpa [smul_smul, mul_comm] using h
  have h2 : f ▷ L ≫ actSecond X t = (-Complex.I) • f ▷ L ≫ actFirst t X := by
    rw [h1, smul_smul]
    simp
  have key (A : (X ⊗ X) ⊗ L ⟶ X ⊗ X) : f ≫ actTwice d A (actFirst t X) =
      (ρ_ _).inv ≫ 𝟙_ M ◁ d.inv ≫ (α_ _ _ _).inv ≫ (f ▷ L ≫ A) ▷ L ≫ actFirst t X := by
    rw [actTwice, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, comp_whiskerRight_assoc]
  have h3 : actTwice d (actFirst t X) (actFirst t X) = Complex.I • 𝟙 _ := by
    rw [actTwice, actFirst_actFirst ht]
    simp
  have h4 := key (actFirst t X)
  rw [h3] at h4
  rw [key, h2]
  simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, ← h4]
  simp [smul_smul]

end Square

section Realization

open FSymbol Sixteen

theorem isingR_sigma_unit_sq {ξ : ℂ} (hξ : ξ ^ 8 = -1) :
    isingR ξ none none (some 1) ^ 2 = -ξ ^ 6 := by
  change ((ξ - ξ ^ 5) / ((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = _
  rw [div_pow, ← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat,
    div_eq_iff two_ne_zero]
  linear_combination ξ ^ 2 * hξ

theorem isingR_sigma_unit_ne_zero {ξ : ℂ} (hξ : ξ ^ 8 = -1) :
    isingR ξ none none (some 1) ≠ 0 := fun h => by
  have h1 := isingR_sigma_unit_sq hξ
  rw [h] at h1
  have : ξ = 0 := by simpa using h1
  simp [this] at hξ

/-- The two values of the braiding of the square differ by the imaginary unit. -/
theorem isingR_sigma_fermion {ξ : ℂ} (hξ : ξ ^ 4 = Complex.I) :
    isingR ξ none none isingFermion = Complex.I * isingR ξ none none (some 1) := by
  change (ξ + ξ ^ 5) / ((Real.sqrt 2 : ℝ) : ℂ) = Complex.I * ((ξ - ξ ^ 5) / _)
  rw [← mul_div_assoc]
  congr 1
  linear_combination (ξ + Complex.I * ξ) * hξ + ξ * Complex.I_sq

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]

/-- A tensor product with one channel is the object of the channel. -/
def channelIso {S : Type*} [Fintype S] {N : S → S → S → Prop} (R : Realization ℂ M N) {s t u : S}
    (h : ∀ x, N s t x ↔ x = u) : R.X s ⊗ R.X t ≅ R.X u where
  hom := R.w s t u
  inv := R.v s t u
  hom_inv_id := by
    rw [← R.sum_w_v s t, Finset.sum_eq_single u fun x _ hx => by
      rw [R.w_eq_zero _ _ _ fun hN => hx ((h x).1 hN), zero_comp]]
    exact fun hu => (hu (Finset.mem_univ u)).elim
  inv_hom_id := R.v_w s t u ((h u).2 rfl)

variable [BraidedCategory M] [IsFusion ℂ M]
  (R : Realization ℂ M (TambaraYamagami.fusion (A := Multiplicative (ZMod 2)))) (hg : R.Generates)
  (ε : 𝟙_ M ≅ R.X (some 1)) {ξ : ℂ} (hξ : ξ ^ 4 = Complex.I) (hR : R.rSymbol = isingR ξ)

include hg ε hξ hR

/-- The Ising category with the parameter `ξ`, where `ξ ^ 4` is the imaginary unit, has crossings
with the lines of its fermion. -/
theorem exists_lineCrossing_of_realization : ∃ F : FermionLines M, Nonempty (LineCrossing F) ∧
    F.HasCharge 1 (R.X none) ∧
    (∀ f : 𝟙_ M ⟶ R.X none ⊗ R.X none, f ≫ (β_ _ _).hom ≫ (β_ _ _).hom = (-ξ ^ 6) • f) ∧
      ∀ X : M, Simple X → (∃ a, Nonempty (X ≅ F.line a)) ∨ Nonempty (X ≅ R.X none) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := M)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := M)
  have hS (s) : Simple (R.X s) := R.simple hg s
  have hne {s t} (h : s ≠ t) : IsEmpty (R.X s ≅ R.X t) := ⟨fun e =>
    id_nonzero (R.X s) (by rw [← e.hom_inv_id, R.hom_eq_zero s t h e.hom, zero_comp])⟩
  have h8 : ξ ^ 8 = -1 := by
    linear_combination (ξ ^ 4 + Complex.I) * hξ + Complex.I_sq
  let ψ := R.X isingFermion
  let σ := R.X none
  have hβ {u} (g : R.X u ⟶ σ ⊗ σ) : g ≫ (β_ σ σ).hom = isingR ξ none none u • g := by
    rw [R.eq_coeff_smul_v g, Linear.smul_comp, R.v_braiding, hR, smul_comm]
  have h1 := isingR_sigma_unit_sq h8
  have h3 := isingR_sigma_fermion hξ
  have h0 := isingR_sigma_unit_ne_zero h8
  have hr (f : 𝟙_ M ⟶ σ ⊗ σ) : f ≫ (β_ σ σ).hom = isingR ξ none none (some 1) • f := by
    rw [← cancel_epi ε.inv, ← Category.assoc, hβ, Linear.comp_smul]
  let d : ψ ⊗ ψ ≅ 𝟙_ M := channelIso R (fun x => fusion_isingFermion x) ≪≫ ε.symm
  obtain ⟨t, ht⟩ := exists_scaled_action (hS none) d (channelIso R fun x => Iff.rfl)
  have hall (Y : M) (hY : Simple Y) :
      Nonempty (Y ≅ 𝟙_ M) ∨ Nonempty (Y ≅ ψ) ∨ Nonempty (Y ≅ σ) := by
    obtain ⟨s, ⟨e⟩⟩ := R.exists_iso_of_simple hg Y
    obtain _ | a := s
    · exact .inr (.inr ⟨e.symm⟩)
    obtain rfl | rfl := isingLabel_cases a
    · exact .inl ⟨e.symm ≪≫ ε.symm⟩
    · exact .inr (.inl ⟨e.symm⟩)
  have hψ : (β_ ψ ψ).hom = (-1 : ℂ) • 𝟙 (ψ ⊗ ψ) := R.braiding_self_eq_smul fun u hu => by
    rw [hR, (fusion_isingFermion u).1 hu, isingR_fermion]
  have hσψ : (β_ σ ψ).hom ≫ (β_ ψ σ).hom = (-1 : ℂ) • 𝟙 (σ ⊗ ψ) :=
    R.braiding_comp_braiding_eq_smul fun u hu => by
      obtain rfl : u = none := hu
      rw [hR, mul_comm, isingR_fermion_sigma h8]
  have hne₁ {s} (h : s ≠ some 1) : IsEmpty (R.X s ≅ 𝟙_ M) := ⟨fun e => (hne h).elim (e ≪≫ ε)⟩
  obtain ⟨F, hF, hσ, hF'⟩ := exists_lineCrossing_of_invariant (Simple.of_iso ε) (hS isingFermion)
    (hS none) (hne₁ isingFermion_ne) (hne₁ nofun) (hne nofun) hall d hψ hσψ t ht fun f =>
      comp_actTwice_of_braiding ht h0 f (hr f) fun g => h3 ▸ hβ g
  exact ⟨F, hF, hσ, fun f => by rw [← Category.assoc, hr, hr, smul_smul, ← sq, h1], hF'⟩

end Realization

/-- There is a braided fusion category with a fermion, crossings with its lines and one more
simple object, of charge one, whose square has the double braiding `exp (- π i / 4)` at the
unit. -/
theorem exists_lineCrossing_monodromy :
    ∃ (M : Type 1) (_ : Category.{0} M) (_ : Preadditive M) (_ : Linear ℂ M)
      (_ : MonoidalCategory M) (_ : BraidedCategory M) (F : FermionLines M),
      Nonempty (LineCrossing F) ∧ TensorCat.IsFusion ℂ M ∧
        ∃ σ : M, Simple σ ∧ F.HasCharge 1 σ ∧
          (∀ f : 𝟙_ M ⟶ σ ⊗ σ, f ≫ (β_ σ σ).hom ≫ (β_ σ σ).hom = (root (-1) : ℂ) • f) ∧
          ∀ X : M, Simple X →
            (∃ a, Nonempty (X ≅ F.line a)) ∨ Nonempty (X ≅ σ) := by
  let ξ : ℂ := Complex.exp (Real.pi * Complex.I / 8)
  have hξ : ξ ^ 4 = Complex.I := by
    refine (Complex.exp_nat_mul _ 4).symm.trans ((congrArg Complex.exp ?_).trans
      Complex.exp_pi_div_two_mul_I)
    push_cast
    ring
  have h8 : ξ ^ 8 = -1 := by
    linear_combination (ξ ^ 4 + Complex.I) * hξ + Complex.I_sq
  have h6 : -ξ ^ 6 = (root (-1) : ℂ) := by
    have h : (eighthRoot : ℂ) = ξ ^ 2 := by
      refine (congrArg Complex.exp ?_).trans (Complex.exp_nat_mul _ 2)
      push_cast
      ring
    have h' : root (-1) = eighthRoot⁻¹ := by
      simpa using (eighthRoot_zpow (-1)).symm
    rw [h', Units.val_inv_eq_inv_val, h]
    exact eq_inv_of_mul_eq_one_left (by linear_combination -h8)
  let h := Sixteen.isingExtensionData h8
  have hg := Sixteen.Model.realization_generates h
  obtain ⟨F, hF, hσ, hf, hall⟩ := exists_lineCrossing_of_realization (Sixteen.Model.realization h)
    hg (Iso.refl _) hξ (Sixteen.Model.realization_rSymbol h)
  exact ⟨_, _, _, _, _, _, F, hF, inferInstance, _,
    (Sixteen.Model.realization h).simple hg none, hσ, h6 ▸ hf, hall⟩

end FurtherProofs.EmergentFermions
