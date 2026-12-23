/-
Refinable gradings of graded vector spaces.
-/
import Canon.Lemmas.FurtherTheory.SpinRefinable.Refinable
import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.Lemmas.TensorCat.VecG.FusionSupport
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.Lemmas.TensorCat.VecG.PushforwardBraided

/-!
# Refinable gradings of graded vector spaces

Let `A` be a finite abelian group with an abelian 3-cocycle `ζ`, and grade the `A`-graded vector
spaces by the images of their degrees under a homomorphism `φ` to `G`.

* `FurtherTheory.exists_isSpinRefinable_vecG_iff`: this grading is refinable with spin character
  `c` exactly when the pairing of `ζ` has no radical, `c` squares to the unit, characters separate
  `G`, and every character `χ` is the pairing with some `g` of trivial degree and twist `χ c`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open groupCohomology groupCohomology.mulAbelianCocycles₃
open ReshetikhinTuraev (RealisesCharacter IsSpinRefinable)

namespace FurtherTheory

universe w v u

variable {k : Type u} [Field k] {A : Type v} [CommGroup A] [Finite A]
  (ζ : mulAbelianCocycles₃ A kˣ) {G : Type w} [CommGroup G] (φ : A →* G)

/-- A class of graded vector spaces realises a character exactly when its pairing with every
degree is that character. -/
theorem realisesCharacter_simpleClassEquiv_iff {γ : FusionGrading k G (VecG k (toCocycle ζ))}
    (hγ : γ.deg = fun a => φ ((VecG.simpleClassEquiv k (toCocycle ζ)).symm a)) (χ : G →* kˣ)
    (g : A) :
    RealisesCharacter k γ χ (VecG.simpleClassEquiv k (toCocycle ζ) g) ↔
      ∀ h : A, ζ.1.2 g h * ζ.1.2 h g = χ (φ h) := by
  have e := fun x => (VecG.nonempty_out_simpleClassEquiv_iso k (toCocycle ζ) x).some
  have hdeg : ∀ h, γ.deg (VecG.simpleClassEquiv k (toCocycle ζ) h) = φ h := fun h =>
    (congrFun hγ _).trans (congrArg φ (Equiv.symm_apply_apply _ h))
  have hiso : ∀ {X X' Y Y' : VecG k (toCocycle ζ)} (_ : X ≅ X') (_ : Y ≅ Y') {s : k},
      (β_ X Y).hom ≫ (β_ Y X).hom = s • 𝟙 (X ⊗ Y) →
        (β_ X' Y').hom ≫ (β_ Y' X').hom = s • 𝟙 (X' ⊗ Y') := by
    intro X X' Y Y' e f s h
    calc (β_ X' Y').hom ≫ (β_ Y' X').hom
        = (e.inv ⊗ₘ f.inv) ≫ ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (e.hom ⊗ₘ f.hom) := by
          rw [Category.assoc, ← BraidedCategory.braiding_naturality,
            ← BraidedCategory.braiding_naturality_assoc]
          simp
      _ = s • 𝟙 (X' ⊗ Y') := by
          rw [h, Linear.smul_comp, Category.id_comp, Linear.comp_smul]
          simp
  constructor
  · rintro ⟨-, hb⟩ h
    have h1 := hb (VecG.simpleClassEquiv k (toCocycle ζ) h)
    rw [hdeg] at h1
    exact Units.ext (VecG.pairing_eq_of_double_braiding_eq_smul (ζ := ζ)
      (VecG.single k _ g) (VecG.single k _ h) (hiso (e g) (e h) h1) PUnit.unit PUnit.unit)
  · intro H
    refine ⟨?_, fun b => ?_⟩
    · obtain ⟨e₁⟩ := VecG.nonempty_single_tensor_single_iso (k := k) (ω := toCocycle ζ) g g⁻¹
      obtain ⟨e₂⟩ := VecG.nonempty_single_tensor_single_iso (k := k) (ω := toCocycle ζ) g⁻¹ g
      rw [mul_inv_cancel] at e₁
      rw [inv_mul_cancel] at e₂
      exact (IsInvertible.of_tensorIso (X := VecG.single k _ g) e₁ e₂).of_iso (e g).symm
    obtain ⟨h, rfl⟩ := (VecG.simpleClassEquiv k (toCocycle ζ)).surjective b
    rw [hdeg, ← H h]
    exact hiso (e g).symm (e h).symm (VecG.double_braiding_single (ζ := ζ) g h)

/-- Graded vector spaces, graded by the images of the degrees, are refinable with spin character
`c` exactly when the pairing of the cocycle has no radical, `c` squares to the unit, characters
separate the group, and every character `χ` is the pairing with some element of trivial degree and
twist `χ c`. -/
theorem exists_isSpinRefinable_vecG_iff (c : G) :
    (∃ γ : FusionGrading k G (VecG k (toCocycle ζ)),
      γ.deg = (fun a => φ ((VecG.simpleClassEquiv k (toCocycle ζ)).symm a)) ∧
        IsSpinRefinable k (VecG.twist ζ) γ c) ↔
    (∀ g, (∀ h, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1) ∧
      (c * c = 1 ∧ ∀ g : G, (∀ χ : G →* kˣ, χ g = 1) → g = 1) ∧
      ∀ χ : G →* kˣ, ∃ g : A, φ g = 1 ∧ (∀ h, ζ.1.2 g h * ζ.1.2 h g = χ (φ h)) ∧
        ζ.1.2 g g = χ c := by
  constructor
  · rintro ⟨γ, hγ, hC, hc, hχ⟩
    refine ⟨(VecG.isModular_twist_iff ζ).1 hC, hc, fun χ => ?_⟩
    obtain ⟨a, ha, hdeg, htw⟩ := hχ χ
    obtain ⟨g, rfl⟩ := (VecG.simpleClassEquiv k (toCocycle ζ)).surjective a
    rw [VecG.twistScalar_twist_out] at htw
    exact ⟨g,
      (congrArg φ (Equiv.symm_apply_apply _ g)).symm.trans ((congrFun hγ _).symm.trans hdeg),
      (realisesCharacter_simpleClassEquiv_iff ζ φ hγ χ g).1 ha, Units.ext htw⟩
  · rintro ⟨hC, hc, hχ⟩
    let γ : FusionGrading k G (VecG k (toCocycle ζ)) :=
      { deg := fun a => φ ((VecG.simpleClassEquiv k (toCocycle ζ)).symm a)
        deg_eq_mul := fun X Y Z _ _ _ => by
          rintro ⟨r⟩
          rw [← map_mul]
          congr 1
          by_contra h
          have hiso : ∀ (W : VecG k (toCocycle ζ)) [Simple W], Nonempty (W ≅ VecG.single k
              (toCocycle ζ) ((VecG.simpleClassEquiv k (toCocycle ζ)).symm (SimpleClass.mk W))) :=
            fun W _ => (SimpleClass.mk_eq_mk_iff _ _).1
              ((VecG.simpleClassEquiv k (toCocycle ζ)).apply_symm_apply (SimpleClass.mk W)).symm
          have h0 := VecG.eq_zero_of_iso_single_of_ne (hiso Z).some (hiso X).some (hiso Y).some h
            r.i
          exact id_nonzero Z (by rw [← r.retract, h0, zero_comp]) }
    refine ⟨γ, rfl, (VecG.isModular_twist_iff ζ).2 hC, hc, fun χ => ?_⟩
    obtain ⟨g, hdeg, hg, htw⟩ := hχ χ
    refine ⟨VecG.simpleClassEquiv k (toCocycle ζ) g,
      (realisesCharacter_simpleClassEquiv_iff ζ φ rfl χ g).2 hg, ?_, ?_⟩
    · change φ ((VecG.simpleClassEquiv k (toCocycle ζ)).symm _) = 1
      rw [Equiv.symm_apply_apply, hdeg]
    · rw [VecG.twistScalar_twist_out, htw]

end FurtherTheory
