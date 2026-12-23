/-
Tensor powers of a homogeneous object in the twist of a graded category by a 3-cocycle.
-/
import Canon.Lemmas.KazhdanWenzl.PowerCalculus
import Canon.Lemmas.TensorCat.TwistHomogeneous

/-!
# Tensor powers in a twist by a 3-cocycle

Let `C` be a `k`-linear monoidal category graded by a group `G`, let `ω` be a 3-cocycle on `G`
with values in `kˣ`, and let `X` be a homogeneous object of degree `g`. The twist of `C` by `ω`
has the objects, morphisms and tensor product of `C`, so the left-normed tensor powers of `X`
and their endomorphism algebras are the same in both categories. This file compares the
constructions on them that involve the associativity and unit isomorphisms.

* `KazhdanWenzl.lpow_mem`: the `m`-th tensor power of `X` is homogeneous of degree `g ^ m`.
* `KazhdanWenzl.lastTwo_twist`: an endomorphism of `X ⊗ X` placed on the last two factors of
  `(Y ⊗ X) ⊗ X` is the same endomorphism in the twist.
* `KazhdanWenzl.succScalar`, `KazhdanWenzl.lpowSuccIso_twist_hom`,
  `KazhdanWenzl.lpowSuccIso_twist_inv`: the isomorphism `lpow X (m + 1) ≅ X ⊗ lpow X m` of the
  twist is that of `C` multiplied by `(ω 1 1 g)⁻¹ * (ω g 1 1)⁻¹ * ∏ j < m, ω g (g ^ j) g`.
* `KazhdanWenzl.lpowSuccIso_twist_conj`, `KazhdanWenzl.shiftL_twist`: hence tensoring a morphism
  between powers with `X` on the left, read between left-normed powers, changes by a scalar in
  the twist.
* `KazhdanWenzl.shiftL_twist_zero`: for `ν : 𝟙 ⟶ lpow X n` the scalar is the inverse of
  `∏ j < n, ω g (g ^ j) g`.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory TensorCat groupCohomology

universe w' w v u

variable {k : Type w'} [CommRing k] {G : Type w} [Group G] [DecidableEq G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  (γ : Grading G C) (ω : G → G → G → kˣ) (hω : IsMulCocycle₃B ω)

omit [DecidableEq G] [MonoidalPreadditive C] [MonoidalLinear k C] [Linear k C] in
/-- The `m`-th tensor power of a homogeneous object of degree `g` is homogeneous of degree
`g ^ m`. -/
theorem lpow_mem {X : C} {g : G} (hX : γ.component g X) (m : ℕ) :
    γ.component (g ^ m) (lpow X m) := by
  induction m with
  | zero =>
    rw [pow_zero]
    exact γ.unit_mem
  | succ m ih =>
    rw [pow_succ]
    exact γ.tensor_mem ih hX

/-- For a homogeneous object `X`, an endomorphism of `X ⊗ X` placed on the last two factors of
`(Y ⊗ X) ⊗ X` by the associativity isomorphism of the twist is the endomorphism placed there by
the associativity isomorphism of `C`. -/
theorem lastTwo_twist {X : C} {g : G} (hX : γ.component g X) (e : X ⊗ X ⟶ X ⊗ X) (Y : C) :
    @lastTwo C _ (γ.twistMonoidal ω hω) X e Y = lastTwo e Y := by
  have h1 : γ.scale₃ (fun a b c => (ω a b c : k)) Y X X ≫ lastTwo e Y =
      lastTwo e Y ≫ γ.scale₃ (fun a b c => (ω a b c : k)) Y X X := by
    rw [Grading.scale₃_of_mem_of_mem γ _ Y hX hX]
    exact lastTwo_comm e _
  have h2 : γ.scale₃ (fun a b c => (ω a b c : k)) Y X X ≫
      γ.scale₃ (fun a b c => (((ω a b c)⁻¹ : kˣ) : k)) Y X X = 𝟙 _ := by
    have h := (γ.twistAssociator ω Y X X).hom_inv_id
    change (γ.scale₃ (fun a b c => (ω a b c : k)) Y X X ≫ (α_ Y X X).hom) ≫ (α_ Y X X).inv ≫
      γ.scale₃ (fun a b c => (((ω a b c)⁻¹ : kˣ) : k)) Y X X = 𝟙 _ at h
    rwa [Category.assoc, Iso.hom_inv_id_assoc] at h
  change (γ.scale₃ (fun a b c => (ω a b c : k)) Y X X ≫ (α_ Y X X).hom) ≫ Y ◁ e ≫
    (α_ Y X X).inv ≫ γ.scale₃ (fun a b c => (((ω a b c)⁻¹ : kˣ) : k)) Y X X = lastTwo e Y
  calc (γ.scale₃ (fun a b c => (ω a b c : k)) Y X X ≫ (α_ Y X X).hom) ≫ Y ◁ e ≫
        (α_ Y X X).inv ≫ γ.scale₃ (fun a b c => (((ω a b c)⁻¹ : kˣ) : k)) Y X X
      = (γ.scale₃ (fun a b c => (ω a b c : k)) Y X X ≫ lastTwo e Y) ≫
          γ.scale₃ (fun a b c => (((ω a b c)⁻¹ : kˣ) : k)) Y X X := by
        simp only [lastTwo, Category.assoc]
    _ = lastTwo e Y := by
        rw [h1, Category.assoc, h2, Category.comp_id]

/-- The scalar by which the twist by `ω` multiplies the isomorphism
`lpow X (m + 1) ≅ X ⊗ lpow X m` for an object `X` of degree `g`. For a normalized cocycle the
first two factors are `1`. -/
def succScalar (g : G) (m : ℕ) : kˣ :=
  (ω 1 1 g)⁻¹ * (ω g 1 1)⁻¹ * ∏ j ∈ Finset.range m, ω g (g ^ j) g

omit [DecidableEq G] in
theorem succScalar_zero (g : G) : succScalar ω g 0 = (ω 1 1 g)⁻¹ * (ω g 1 1)⁻¹ := by
  rw [succScalar, Finset.prod_range_zero, mul_one]

omit [DecidableEq G] in
theorem succScalar_succ (g : G) (m : ℕ) :
    succScalar ω g (m + 1) = succScalar ω g m * ω g (g ^ m) g := by
  rw [succScalar, succScalar, Finset.prod_range_succ, ← mul_assoc]

omit [DecidableEq G] in
/-- The quotient of the scalars of levels `0` and `n` is the inverse of the product of the
values `ω g (g ^ j) g` for `j < n`. -/
theorem succScalar_zero_mul_inv (g : G) (n : ℕ) :
    succScalar ω g 0 * (succScalar ω g n)⁻¹ = (∏ j ∈ Finset.range n, ω g (g ^ j) g)⁻¹ := by
  rw [succScalar_zero, succScalar, mul_inv, mul_inv_cancel_left]

/-- For a homogeneous object `X` of degree `g`, the isomorphism `lpow X (m + 1) ≅ X ⊗ lpow X m`
of the twist is that of `C` multiplied by `succScalar ω g m`. -/
theorem lpowSuccIso_twist_hom {X : C} {g : G} (hX : γ.component g X) (m : ℕ) :
    (@lpowSuccIso C _ (γ.twistMonoidal ω hω) X m).hom =
      (succScalar ω g m : k) • (lpowSuccIso X m).hom := by
  induction m with
  | zero =>
    have key : (γ.twistLeftUnitor ω X).hom ≫ (γ.twistRightUnitor ω X).inv =
        (succScalar ω g 0 : k) • ((λ_ X).hom ≫ (ρ_ X).inv) := by
      rw [Grading.twistLeftUnitor_hom_of_mem γ ω hX, Grading.twistRightUnitor_inv_of_mem γ ω hX,
        Linear.smul_comp, Linear.comp_smul, smul_smul, succScalar_zero, Units.val_mul]
    exact key
  | succ m ih =>
    have key : ((succScalar ω g m : k) • (lpowSuccIso X m).hom) ▷ X ≫
        (γ.twistAssociator ω X (lpow X m) X).hom =
          (succScalar ω g (m + 1) : k) • ((lpowSuccIso X m).hom ▷ X ≫ (α_ X (lpow X m) X).hom) := by
      rw [Grading.twistAssociator_hom_of_mem γ ω hX (lpow_mem γ hX m) hX,
        MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, smul_smul,
        succScalar_succ, Units.val_mul]
    exact (congrArg (fun f : lpow X (m + 1) ⟶ X ⊗ lpow X m =>
      f ▷ X ≫ (γ.twistAssociator ω X (lpow X m) X).hom) ih).trans key

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [DecidableEq G]
  [Group G] in
/-- If the first of two isomorphisms is a unit scalar multiple of the second, then its inverse
is the inverse scalar multiple of the inverse of the second. -/
theorem inv_eq_smul_of_hom_eq_smul {A B : C} (e' e : A ≅ B) (c : kˣ)
    (h : e'.hom = (c : k) • e.hom) : e'.inv = ((c⁻¹ : kˣ) : k) • e.inv := by
  rw [← cancel_epi e'.hom, Iso.hom_inv_id, h, Linear.smul_comp, Linear.comp_smul, smul_smul,
    Iso.hom_inv_id, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]

/-- For a homogeneous object `X` of degree `g`, the inverse of the isomorphism
`lpow X (m + 1) ≅ X ⊗ lpow X m` of the twist is that of `C` multiplied by
`(succScalar ω g m)⁻¹`. -/
theorem lpowSuccIso_twist_inv {X : C} {g : G} (hX : γ.component g X) (m : ℕ) :
    (@lpowSuccIso C _ (γ.twistMonoidal ω hω) X m).inv =
      (((succScalar ω g m)⁻¹ : kˣ) : k) • (lpowSuccIso X m).inv :=
  inv_eq_smul_of_hom_eq_smul (@lpowSuccIso C _ (γ.twistMonoidal ω hω) X m) (lpowSuccIso X m) _
    (lpowSuccIso_twist_hom γ ω hω hX m)

/-- For a homogeneous object `X` of degree `g` and a morphism `f : lpow X a ⟶ lpow X b`, the
morphism `lpow X (a + 1) ⟶ lpow X (b + 1)` that is `X ◁ f` between the isomorphisms
`lpowSuccIso` is multiplied in the twist by `succScalar ω g a * (succScalar ω g b)⁻¹`. -/
theorem lpowSuccIso_twist_conj {X : C} {g : G} (hX : γ.component g X) {a b : ℕ}
    (f : lpow X a ⟶ lpow X b) :
    (@lpowSuccIso C _ (γ.twistMonoidal ω hω) X a).hom ≫ X ◁ f ≫
        (@lpowSuccIso C _ (γ.twistMonoidal ω hω) X b).inv =
      ((succScalar ω g a * (succScalar ω g b)⁻¹ : kˣ) : k) •
        ((lpowSuccIso X a).hom ≫ X ◁ f ≫ (lpowSuccIso X b).inv) := by
  have key : ((succScalar ω g a : k) • (lpowSuccIso X a).hom) ≫ X ◁ f ≫
      ((((succScalar ω g b)⁻¹ : kˣ) : k) • (lpowSuccIso X b).inv) =
        ((succScalar ω g a * (succScalar ω g b)⁻¹ : kˣ) : k) •
          ((lpowSuccIso X a).hom ≫ X ◁ f ≫ (lpowSuccIso X b).inv) := by
    rw [Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, smul_smul, ← Units.val_mul]
  rw [lpowSuccIso_twist_hom γ ω hω hX a, lpowSuccIso_twist_inv γ ω hω hX b]
  exact key

/-- For a homogeneous object `X` of degree `g` and a morphism `f : lpow X a ⟶ lpow X b`, adding
a factor on the left is multiplied in the twist by
`succScalar ω g a * (succScalar ω g b)⁻¹`. -/
theorem shiftL_twist {X : C} {g : G} (hX : γ.component g X) {a b : ℕ}
    (f : lpow X a ⟶ lpow X b) :
    @shiftL C _ (γ.twistMonoidal ω hω) X a b f =
      ((succScalar ω g a * (succScalar ω g b)⁻¹ : kˣ) : k) • shiftL f := by
  rw [shiftL_eq f, ← lpowSuccIso_twist_conj γ ω hω hX f]
  exact @shiftL_eq C _ (γ.twistMonoidal ω hω) X a b f

/-- For a homogeneous object `X` of degree `g` and a morphism `ν : 𝟙 ⟶ lpow X n`, adding a
factor on the left is multiplied in the twist by the inverse of the product of the values
`ω g (g ^ j) g` for `j < n`. -/
theorem shiftL_twist_zero {X : C} {g : G} (hX : γ.component g X) (n : ℕ)
    (ν : 𝟙_ C ⟶ lpow X n) :
    @shiftL C _ (γ.twistMonoidal ω hω) X 0 n ν =
      (((∏ j ∈ Finset.range n, ω g (g ^ j) g)⁻¹ : kˣ) : k) • shiftL (b := 0) (b' := n) ν := by
  have h := shiftL_twist γ ω hω hX (a := 0) (b := n) ν
  rwa [succScalar_zero_mul_inv] at h

end KazhdanWenzl
