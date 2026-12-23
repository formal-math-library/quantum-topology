/-
Fusion categories whose module categories have integral weights.
-/
import Canon.Lemmas.FurtherProofs.StrongFrobenius.GradedWeight

/-!
# Fusion categories whose module categories have integral weights

A fusion category `C` has integral weights when `FPdim(C)² / w` is an algebraic integer for the
weight `w` of every simple object of a semisimple module category over `C`, seen from itself
(`HasIntegralWeights`). As the weight is the square of the normalised Frobenius–Perron dimension,
this is the strong Frobenius property of Etingof, Nikshych and Ostrik.

* `isIntegral_div_card_mul_moduleWeight`: for a faithful grading of `C` by a finite group `G`, if
  the component of degree `1` has integral weights, then `FPdim(C)² / (|G| w)` is an algebraic
  integer.
* `HasIntegralWeights.of_grading`: in particular `C` has integral weights.
-/

namespace FurtherProofs.StrongFrobenius

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction Module TensorCat

universe w v u

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- A fusion category `C` has **integral weights** when, for each simple object `m` of a semisimple
module category over `C` with finitely many classes of simple objects, the square of the
Frobenius–Perron dimension of `C` divided by the weight of `m` is an algebraic integer. -/
def HasIntegralWeights : Prop :=
  ∀ (M : Type u) [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
    [ActionLinear k C M] [IsLocallyFinite k M] [IsSemisimple M] [Finite (SimpleClass M)] (m : M),
    Simple m → _root_.IsIntegral ℤ (FPdimCat k C ^ 2 / moduleWeight k C m m)

variable {C}

/-- Let `C` be a fusion category with a faithful grading by a finite group `G` whose component of
degree `1` has integral weights. Then `FPdim(C)² / (|G| w)` is an algebraic integer for the weight
`w` of a simple object of a semisimple module category over `C`. -/
theorem isIntegral_div_card_mul_moduleWeight {G : Type} [Group G] [Finite G] (γ : Grading G C)
    (hγ : γ.IsFaithful) [IsFusion k (γ.component 1).FullSubcategory]
    (h : HasIntegralWeights k (γ.component 1).FullSubcategory)
    {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
    [ActionLinear k C M] [IsLocallyFinite k M] [IsSemisimple M] [Finite (SimpleClass M)] (m : M)
    [Simple m] :
    _root_.IsIntegral ℤ (FPdimCat k C ^ 2 / (Nat.card G * moduleWeight k C m m)) := by
  have hss : IsSemisimple (RestrictAlong (γ.component 1).ι M) := inferInstanceAs (IsSemisimple M)
  have hfin : Finite (SimpleClass (RestrictAlong (γ.component 1).ι M)) :=
    inferInstanceAs (Finite (SimpleClass M))
  have hm : @Simple (RestrictAlong (γ.component 1).ι M) _ _ m := inferInstanceAs (Simple m)
  obtain ⟨s, ⟨t, ht⟩, hw⟩ := exists_dvd_card_moduleWeight_eq k γ hγ m
  have h1 := h (RestrictAlong (γ.component 1).ι M) m hm
  have hG : (Nat.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hs : (s : ℝ) ≠ 0 := by
    rintro h0
    exact hG (by rw [ht]; push_cast; rw [h0, zero_mul])
  have h2 : FPdimCat k C ^ 2 / (Nat.card G * moduleWeight k C m m) =
      t * (FPdimCat k (γ.component 1).FullSubcategory ^ 2 / moduleWeight k
        (γ.component 1).FullSubcategory (M := RestrictAlong (γ.component 1).ι M) m m) := by
    rw [← Grading.card_mul_FPdimCat_component_one k γ hγ, hw, ht]
    rw [ht] at hG
    push_cast at hG ⊢
    field_simp
  rw [h2]
  exact (isIntegral_natCast t).mul h1

/-- A fusion category with a faithful grading by a finite group has integral weights if the
component of degree `1` has. -/
theorem HasIntegralWeights.of_grading {G : Type} [Group G] [Finite G] (γ : Grading G C)
    (hγ : γ.IsFaithful) [IsFusion k (γ.component 1).FullSubcategory]
    (h : HasIntegralWeights k (γ.component 1).FullSubcategory) : HasIntegralWeights k C := by
  intro M _ _ _ _ _ _ _ _ m hm
  have h1 := isIntegral_div_card_mul_moduleWeight k γ hγ h m
  have hG : (Nat.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h2 : FPdimCat k C ^ 2 / moduleWeight k C m m =
      Nat.card G * (FPdimCat k C ^ 2 / (Nat.card G * moduleWeight k C m m)) := by
    field_simp
  rw [h2]
  exact (isIntegral_natCast _).mul h1

end FurtherProofs.StrongFrobenius
