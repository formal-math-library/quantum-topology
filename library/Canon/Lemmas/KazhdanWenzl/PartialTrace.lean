/-
Partial traces over the last tensor factor.
-/
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Canon.Lemmas.KazhdanWenzl.TensorPower

/-!
# Partial traces over the last tensor factor

Let `C` be a `k`-linear monoidal category, `X` and `D` objects, and `η : 𝟙 ⟶ X ⊗ D`,
`ε : X ⊗ D ⟶ 𝟙` morphisms. For every object `Y` they give a linear map
`KazhdanWenzl.partialTrace k η ε Y : End (Y ⊗ X) →ₗ[k] End Y`: an endomorphism `f` of `Y ⊗ X`
goes to the composite `Y ⟶ Y ⊗ (X ⊗ D) ⟶ (Y ⊗ X) ⊗ D ⟶ (Y ⊗ X) ⊗ D ⟶ Y ⊗ (X ⊗ D) ⟶ Y` of `η`,
of `f ⊗ 𝟙` and of `ε`. No relation between `η` and `ε` is needed for the formal properties:

* `KazhdanWenzl.partialTrace_whiskerRight_comp`, `KazhdanWenzl.partialTrace_comp_whiskerRight`,
  `KazhdanWenzl.partialTrace_mul`: the partial trace is linear over `End Y` on both sides, for
  the inclusion `KazhdanWenzl.whiskerRightAlgHom k Y X : End Y →ₐ[k] End (Y ⊗ X)`, `a ↦ a ⊗ 𝟙`;
* `KazhdanWenzl.partialTrace_whiskerLeft`, `KazhdanWenzl.partialTrace_id`,
  `KazhdanWenzl.partialTrace_one`: the partial trace of `𝟙 ⊗ g` is the endomorphism
  `η ≫ (g ⊗ 𝟙) ≫ ε` of the unit object, transported to `Y`;
* `KazhdanWenzl.partialTrace_associator_conj`, `KazhdanWenzl.partialTrace_lastTwo`: the partial
  trace of `𝟙_Y ⊗ g`, for an endomorphism `g` of `Z ⊗ X`, is `𝟙_Y ⊗` the partial trace of `g`;
  in particular the partial trace of an endomorphism of `X ⊗ X` placed on the last two factors
  of `(Y ⊗ X) ⊗ X` (`KazhdanWenzl.lastTwo`).

When `η` is the coevaluation of a duality of `X` with `D` as right dual, and `ε` the evaluation
of a duality of `X` with `D` as left dual, the partial trace of `r ≫ i`, for `r : Y ⊗ X ⟶ S`
and `i : S ⟶ Y ⊗ X`, is the composite of the mates `Y ⟶ S ⊗ D` of `r` and `S ⊗ D ⟶ Y` of `i`
(`KazhdanWenzl.partialTrace_comp_eq`). Hence it is not zero when `Y` is simple, `r ≠ 0`, every
morphism `S ⟶ Y ⊗ X` is a multiple of `i`, and `S ⊗ D` is a direct sum of finitely many simple
objects (`KazhdanWenzl.partialTrace_comp_ne_zero`).
-/

namespace KazhdanWenzl

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section Def

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

variable {X D : C} (η : 𝟙_ C ⟶ X ⊗ D) (ε : X ⊗ D ⟶ 𝟙_ C)

/-- The partial trace over the last tensor factor, for morphisms `η : 𝟙 ⟶ X ⊗ D` and
`ε : X ⊗ D ⟶ 𝟙`: an endomorphism `f` of `Y ⊗ X` goes to the endomorphism of `Y` obtained by
closing the strand `X` of `f` with `η` and `ε`. -/
def partialTrace (Y : C) : End (Y ⊗ X) →ₗ[k] End Y where
  toFun f := (ρ_ Y).inv ≫ Y ◁ η ≫ (α_ Y X D).inv ≫ (f : Y ⊗ X ⟶ Y ⊗ X) ▷ D ≫ (α_ Y X D).hom ≫
    Y ◁ ε ≫ (ρ_ Y).hom
  map_add' f g := by
    have h : ((f + g : End (Y ⊗ X)) : Y ⊗ X ⟶ Y ⊗ X) ▷ D =
        (f : Y ⊗ X ⟶ Y ⊗ X) ▷ D + (g : Y ⊗ X ⟶ Y ⊗ X) ▷ D :=
      MonoidalPreadditive.add_whiskerRight _ _
    change (ρ_ Y).inv ≫ Y ◁ η ≫ (α_ Y X D).inv ≫
        ((f + g : End (Y ⊗ X)) : Y ⊗ X ⟶ Y ⊗ X) ▷ D ≫ _ =
      ((ρ_ Y).inv ≫ Y ◁ η ≫ (α_ Y X D).inv ≫ (f : Y ⊗ X ⟶ Y ⊗ X) ▷ D ≫ _ : Y ⟶ Y) +
        ((ρ_ Y).inv ≫ Y ◁ η ≫ (α_ Y X D).inv ≫ (g : Y ⊗ X ⟶ Y ⊗ X) ▷ D ≫ _ : Y ⟶ Y)
    rw [h]
    simp only [Preadditive.add_comp, Preadditive.comp_add]
  map_smul' c f := by
    have h : ((c • f : End (Y ⊗ X)) : Y ⊗ X ⟶ Y ⊗ X) ▷ D = c • (f : Y ⊗ X ⟶ Y ⊗ X) ▷ D :=
      MonoidalLinear.smul_whiskerRight _ _ _
    change (ρ_ Y).inv ≫ Y ◁ η ≫ (α_ Y X D).inv ≫
        ((c • f : End (Y ⊗ X)) : Y ⊗ X ⟶ Y ⊗ X) ▷ D ≫ _ =
      c • ((ρ_ Y).inv ≫ Y ◁ η ≫ (α_ Y X D).inv ≫ (f : Y ⊗ X ⟶ Y ⊗ X) ▷ D ≫ _ : Y ⟶ Y)
    rw [h]
    simp only [Linear.smul_comp, Linear.comp_smul]

/-- The partial trace, written out. -/
theorem partialTrace_apply (Y : C) (f : Y ⊗ X ⟶ Y ⊗ X) :
    partialTrace k η ε Y f =
      (ρ_ Y).inv ≫ Y ◁ η ≫ (α_ Y X D).inv ≫ f ▷ D ≫ (α_ Y X D).hom ≫ Y ◁ ε ≫ (ρ_ Y).hom :=
  rfl

/-- The partial trace is linear over the endomorphisms of `Y` acting before. -/
theorem partialTrace_whiskerRight_comp (Y : C) (a : Y ⟶ Y) (f : Y ⊗ X ⟶ Y ⊗ X) :
    partialTrace k η ε Y (a ▷ X ≫ f) = a ≫ partialTrace k η ε Y f := by
  rw [partialTrace_apply, partialTrace_apply]
  calc (ρ_ Y).inv ≫ Y ◁ η ≫ (α_ Y X D).inv ≫ (a ▷ X ≫ f) ▷ D ≫ (α_ Y X D).hom ≫ Y ◁ ε ≫
        (ρ_ Y).hom
      = 𝟙 _ ⊗≫ (Y ◁ η ≫ a ▷ (X ⊗ D)) ⊗≫ f ▷ D ⊗≫ Y ◁ ε ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (a ▷ 𝟙_ C ≫ Y ◁ η) ⊗≫ f ▷ D ⊗≫ Y ◁ ε ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = a ≫ (ρ_ Y).inv ≫ Y ◁ η ≫ (α_ Y X D).inv ≫ f ▷ D ≫ (α_ Y X D).hom ≫ Y ◁ ε ≫
        (ρ_ Y).hom := by monoidal

/-- The partial trace is linear over the endomorphisms of `Y` acting after. -/
theorem partialTrace_comp_whiskerRight (Y : C) (f : Y ⊗ X ⟶ Y ⊗ X) (c : Y ⟶ Y) :
    partialTrace k η ε Y (f ≫ c ▷ X) = partialTrace k η ε Y f ≫ c := by
  rw [partialTrace_apply, partialTrace_apply]
  calc (ρ_ Y).inv ≫ Y ◁ η ≫ (α_ Y X D).inv ≫ (f ≫ c ▷ X) ▷ D ≫ (α_ Y X D).hom ≫ Y ◁ ε ≫
        (ρ_ Y).hom
      = 𝟙 _ ⊗≫ Y ◁ η ⊗≫ f ▷ D ⊗≫ (c ▷ (X ⊗ D) ≫ Y ◁ ε) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ Y ◁ η ⊗≫ f ▷ D ⊗≫ (Y ◁ ε ≫ c ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = ((ρ_ Y).inv ≫ Y ◁ η ≫ (α_ Y X D).inv ≫ f ▷ D ≫ (α_ Y X D).hom ≫ Y ◁ ε ≫
        (ρ_ Y).hom) ≫ c := by monoidal

/-- The partial trace is a map of bimodules over the endomorphism ring of `Y`:
`E (ι x * w * ι y) = x * E w * y` for the inclusion `ι = whiskerRightAlgHom k Y X`. -/
theorem partialTrace_mul (Y : C) (x y : End Y) (w : End (Y ⊗ X)) :
    partialTrace k η ε Y (whiskerRightAlgHom k Y X x * w * whiskerRightAlgHom k Y X y) =
      x * partialTrace k η ε Y w * y := by
  change partialTrace k η ε Y ((y : Y ⟶ Y) ▷ X ≫ (w : Y ⊗ X ⟶ Y ⊗ X) ≫ (x : Y ⟶ Y) ▷ X) =
    (y : Y ⟶ Y) ≫ partialTrace k η ε Y w ≫ (x : Y ⟶ Y)
  rw [partialTrace_whiskerRight_comp, partialTrace_comp_whiskerRight]

/-- The partial trace of `𝟙 ⊗ g`, for an endomorphism `g` of `X`, is the endomorphism
`η ≫ (g ⊗ 𝟙) ≫ ε` of the unit object, transported to `Y`. -/
theorem partialTrace_whiskerLeft (Y : C) (g : X ⟶ X) :
    partialTrace k η ε Y (Y ◁ g) = (ρ_ Y).inv ≫ Y ◁ (η ≫ g ▷ D ≫ ε) ≫ (ρ_ Y).hom := by
  rw [partialTrace_apply]
  monoidal

/-- If `η ≫ (g ⊗ 𝟙) ≫ ε` is the scalar `t`, the partial trace of `𝟙 ⊗ g` is the scalar `t`. -/
theorem partialTrace_whiskerLeft_of_eq_smul (Y : C) (g : X ⟶ X) {t : k}
    (h : η ≫ g ▷ D ≫ ε = t • 𝟙 (𝟙_ C)) : partialTrace k η ε Y (Y ◁ g) = t • 𝟙 Y := by
  rw [partialTrace_whiskerLeft, h, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul, whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]

/-- If `η ≫ ε` is the scalar `d`, the partial trace of the identity is the scalar `d`. -/
theorem partialTrace_id (Y : C) {d : k} (h : η ≫ ε = d • 𝟙 (𝟙_ C)) :
    partialTrace k η ε Y (𝟙 (Y ⊗ X)) = d • 𝟙 Y := by
  have h' : η ≫ (𝟙 X) ▷ D ≫ ε = d • 𝟙 (𝟙_ C) := by rw [id_whiskerRight, Category.id_comp, h]
  have := partialTrace_whiskerLeft_of_eq_smul k η ε Y (𝟙 X) h'
  rwa [whiskerLeft_id] at this

/-- If `η ≫ ε` is the scalar `d`, the partial trace of the unit of the endomorphism ring of
`Y ⊗ X` is `d` times the unit of the endomorphism ring of `Y`. -/
theorem partialTrace_one (Y : C) {d : k} (h : η ≫ ε = d • 𝟙 (𝟙_ C)) :
    partialTrace k η ε Y (1 : End (Y ⊗ X)) = d • (1 : End Y) :=
  partialTrace_id k η ε Y h

/-- The partial trace of `𝟙_Y ⊗ g`, for an endomorphism `g` of `Z ⊗ X`, carried to
`(Y ⊗ Z) ⊗ X` by the associator, is `𝟙_Y ⊗` the partial trace of `g`. -/
theorem partialTrace_associator_conj (Y Z : C) (g : Z ⊗ X ⟶ Z ⊗ X) :
    partialTrace k η ε (Y ⊗ Z) ((α_ Y Z X).hom ≫ Y ◁ g ≫ (α_ Y Z X).inv) =
      Y ◁ partialTrace k η ε Z g := by
  rw [partialTrace_apply, partialTrace_apply]
  monoidal

/-- The partial trace of an endomorphism `g` of `X ⊗ X` placed on the last two factors of
`(Y ⊗ X) ⊗ X` is `𝟙_Y ⊗` the partial trace of `g`. -/
theorem partialTrace_lastTwo (Y : C) (g : X ⊗ X ⟶ X ⊗ X) :
    partialTrace k η ε (Y ⊗ X) (lastTwo g Y) = Y ◁ partialTrace k η ε X g :=
  partialTrace_associator_conj k η ε Y X g

/-- If the partial trace of an endomorphism `g` of `X ⊗ X` is the scalar `t`, so is the partial
trace of `g` placed on the last two factors of `(Y ⊗ X) ⊗ X`. -/
theorem partialTrace_lastTwo_of_eq_smul (Y : C) (g : X ⊗ X ⟶ X ⊗ X) {t : k}
    (h : partialTrace k η ε X g = t • 𝟙 X) :
    partialTrace k η ε (Y ⊗ X) (lastTwo g Y) = t • (1 : End (Y ⊗ X)) := by
  rw [partialTrace_lastTwo, h, MonoidalLinear.whiskerLeft_smul, whiskerLeft_id]
  rfl

end Def

section Mates

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (X D : C) [ExactPairing X D] [ExactPairing D X]

/-- For a duality with `D` as right dual of `X` and a duality with `D` as left dual of `X`,
the partial trace of `r ≫ i` is the composite of the mate `Y ⟶ S ⊗ D` of `r : Y ⊗ X ⟶ S` and
the mate `S ⊗ D ⟶ Y` of `i : S ⟶ Y ⊗ X`. -/
theorem partialTrace_comp_eq {Y S : C} (r : Y ⊗ X ⟶ S) (i : S ⟶ Y ⊗ X) :
    partialTrace k (η_ X D) (ε_ D X) Y (r ≫ i) =
      tensorRightHomEquiv Y X D S r ≫ (tensorRightHomEquiv S D X Y).symm i := by
  rw [partialTrace_apply]
  simp only [tensorRightHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, comp_whiskerRight,
    Category.assoc]

end Mates

section MateLemmas

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

omit [Linear k C] [MonoidalLinear k C] in
/-- The mate of a non-zero morphism `A ⊗ Y ⟶ Z` is not zero. -/
theorem tensorRightHomEquiv_ne_zero {A Y Y' Z : C} [ExactPairing Y Y'] {r : A ⊗ Y ⟶ Z}
    (hr : r ≠ 0) : tensorRightHomEquiv A Y Y' Z r ≠ 0 := by
  intro h
  apply hr
  apply (tensorRightHomEquiv A Y Y' Z).injective
  rw [h]
  simp [tensorRightHomEquiv]

/-- The mate `A ⊗ Y ⟶ Z` of a multiple of `f : A ⟶ Z ⊗ Y'` is the multiple of the mate. -/
theorem tensorRightHomEquiv_symm_smul {A Y Y' Z : C} [ExactPairing Y Y'] (c : k)
    (f : A ⟶ Z ⊗ Y') :
    (tensorRightHomEquiv A Y Y' Z).symm (c • f) = c • (tensorRightHomEquiv A Y Y' Z).symm f := by
  simp [tensorRightHomEquiv, MonoidalLinear.smul_whiskerRight]

end MateLemmas


section Retraction

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasKernels C]

/-- A non-zero morphism from a simple object to a direct sum of finitely many simple objects
has a retraction: one of its components is not zero, hence invertible. -/
theorem exists_retraction_of_bicone {Y Z : C} [Simple Y]
    (hZ : ∃ (n : ℕ) (T : Fin n → C) (b : Bicone T),
      (∀ j, Simple (T j)) ∧ Nonempty b.IsBilimit ∧ Nonempty (Z ≅ b.pt))
    {u : Y ⟶ Z} (hu : u ≠ 0) : ∃ p : Z ⟶ Y, u ≫ p = 𝟙 Y := by
  obtain ⟨n, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := hZ
  obtain ⟨j, hj⟩ : ∃ j, u ≫ e.hom ≫ b.π j ≠ 0 := by
    by_contra hne
    have hne : ∀ j, u ≫ e.hom ≫ b.π j = 0 := fun j => by_contra fun hj => hne ⟨j, hj⟩
    apply hu
    have h0 : u ≫ e.hom = 0 := hb.isLimit.hom_ext fun ⟨j⟩ => by simpa using hne j
    rw [← cancel_mono e.hom, h0, zero_comp]
  have := hT j
  have := isIso_of_hom_simple hj
  exact ⟨e.hom ≫ b.π j ≫ inv (u ≫ e.hom ≫ b.π j), by
    rw [← Category.assoc, ← Category.assoc, Category.assoc u, IsIso.hom_inv_id]⟩

end Retraction

section NeZero

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [HasKernels C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (X D : C) [ExactPairing X D] [ExactPairing D X]

/-- **The partial trace of a rank-one endomorphism is not zero.** Let `D` be a right dual and
a left dual of `X`, let `Y` be a simple object, `r : Y ⊗ X ⟶ S` a non-zero morphism and
`i : S ⟶ Y ⊗ X` a morphism of which every morphism `S ⟶ Y ⊗ X` is a multiple, and suppose that
`S ⊗ D` is a direct sum of finitely many simple objects. Then the partial trace of `r ≫ i`,
an endomorphism of `Y`, is not zero. -/
theorem partialTrace_comp_ne_zero {Y S : C} [Simple Y]
    (hSD : ∃ (n : ℕ) (T : Fin n → C) (b : Bicone T),
      (∀ j, Simple (T j)) ∧ Nonempty b.IsBilimit ∧ Nonempty (S ⊗ D ≅ b.pt))
    (r : Y ⊗ X ⟶ S) (i : S ⟶ Y ⊗ X) (hr : r ≠ 0) (hi : ∀ i' : S ⟶ Y ⊗ X, ∃ c : k, i' = c • i) :
    partialTrace k (η_ X D) (ε_ D X) Y (r ≫ i) ≠ 0 := by
  obtain ⟨p, hp⟩ := exists_retraction_of_bicone hSD (tensorRightHomEquiv_ne_zero (Y' := D) hr)
  obtain ⟨c, hc⟩ := hi (tensorRightHomEquiv S D X Y p)
  have hp' : p = c • (tensorRightHomEquiv S D X Y).symm i := by
    rw [← tensorRightHomEquiv_symm_smul, ← hc, Equiv.symm_apply_apply]
  intro h0
  rw [partialTrace_comp_eq] at h0
  apply id_nonzero Y
  rw [← hp, hp', Linear.comp_smul, h0, smul_zero]

end NeZero

end KazhdanWenzl
