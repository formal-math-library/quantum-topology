/-
Graded 2-functors are those that extend to the 2-morphisms of all degrees.
-/
import Canon.FoamCategories.Foamation
import Mathlib.CategoryTheory.Shift.ShiftedHom

/-!
# Graded 2-functors and 2-morphisms of all degrees

A 2-morphism of degree `t` from `f` to `g` is a 2-morphism from `f` to `g{t}`. Khovanov and Lauda
say that a linear 2-functor respects the grading when it extends to the 2-morphisms of all degrees,
and `IsGradedTwoFunctor` asks that it commutes with the shifts. The two are the same.

## Main results

* `FurtherTheory.Foamation.exists_commShift_of_shiftedHom`: a functor that extends to the morphisms
  of all degrees commutes with the shifts.
* `FurtherTheory.Foamation.isGradedTwoFunctor_iff_exists_allDegrees`: the characterisation of graded
  2-functors.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory FoamCat

namespace FurtherTheory.Foamation

section Shift

variable {C D A : Type*} [Category* C] [Category* D] [AddGroup A] [HasShift C A] [HasShift D A]

/-- A morphism that has an inverse of the opposite degree is an isomorphism. -/
theorem isIso_of_comp_eq_mk₀ {X Y : D} {a b : A} (h : b + a = 0) (h' : a + b = 0)
    {α : ShiftedHom X Y a} {β : ShiftedHom Y X b} (hα : α.comp β h = .mk₀ 0 rfl (𝟙 X))
    (hβ : β.comp α h' = .mk₀ 0 rfl (𝟙 Y)) : IsIso α := by
  have h₁ : α ≫ β⟦a⟧' ≫ (shiftFunctorAdd' D b a 0 h).inv.app X ≫
      (shiftFunctorZero D A).hom.app X = 𝟙 X := by
    have := congrArg (· ≫ (shiftFunctorZero D A).hom.app X) hα
    simpa [ShiftedHom.comp, ShiftedHom.mk₀, shiftFunctorZero'] using this
  have h₂ : β ≫ α⟦b⟧' ≫ (shiftFunctorAdd' D a b 0 h').inv.app Y ≫
      (shiftFunctorZero D A).hom.app Y = 𝟙 Y := by
    have := congrArg (· ≫ (shiftFunctorZero D A).hom.app Y) hβ
    simpa [ShiftedHom.comp, ShiftedHom.mk₀, shiftFunctorZero'] using this
  have : IsSplitMono α := ⟨⟨_, h₁⟩⟩
  have : IsSplitEpi (α⟦b⟧' ≫ (shiftFunctorAdd' D a b 0 h').inv.app Y ≫
      (shiftFunctorZero D A).hom.app Y) := ⟨⟨_, h₂⟩⟩
  have : IsIso (α⟦b⟧' ≫ (shiftFunctorAdd' D a b 0 h').inv.app Y ≫
      (shiftFunctorZero D A).hom.app Y) := isIso_of_mono_of_isSplitEpi _
  have : IsIso ((shiftFunctor D b).map α) := IsIso.of_isIso_comp_right _
    ((shiftFunctorAdd' D a b 0 h').inv.app Y ≫ (shiftFunctorZero D A).hom.app Y)
  exact isIso_of_reflects_iso α (shiftFunctor D b)

/-- **A functor that extends to the morphisms of all degrees commutes with the shifts**: let `Ψ`
extend `F` to the morphisms `X ⟶ Y{a}` and respect composition. Then `Ψ` is the action of `F` on
these morphisms for a commutation of `F` with the shifts. -/
theorem exists_commShift_of_shiftedHom (F : C ⥤ D)
    (Ψ : ∀ {X Y : C} (a : A), ShiftedHom X Y a → ShiftedHom (F.obj X) (F.obj Y) a)
    (h₀ : ∀ {X Y : C} (f : X ⟶ Y), Ψ 0 (.mk₀ 0 rfl f) = .mk₀ 0 rfl (F.map f))
    (hc : ∀ {X Y Z : C} {a b c : A} (f : ShiftedHom X Y a) (g : ShiftedHom Y Z b) (h : b + a = c),
      Ψ c (f.comp g h) = (Ψ a f).comp (Ψ b g) h) :
    ∃ _ : F.CommShift A, ∀ {X Y : C} (a : A) (f : ShiftedHom X Y a), Ψ a f = f.map F := by
  let e (a : A) (X : C) : F.obj (X⟦a⟧) ⟶ (F.obj X)⟦a⟧ := Ψ a (𝟙 (X⟦a⟧) : ShiftedHom (X⟦a⟧) X a)
  have he {X Y : C} {a : A} (f : X ⟶ Y⟦a⟧) : Ψ a (f : ShiftedHom X Y a) = F.map f ≫ e a Y := by
    have := hc (.mk₀ 0 rfl f) (𝟙 (Y⟦a⟧) : ShiftedHom (Y⟦a⟧) Y a) (add_zero a)
    rw [ShiftedHom.mk₀_comp, h₀, ShiftedHom.mk₀_comp] at this
    simpa using this
  have hn {X Y : C} (a : A) (f : X ⟶ Y) :
      F.map ((shiftFunctor C a).map f) ≫ e a Y = e a X ≫ (F.map f)⟦a⟧' := by
    have := hc (𝟙 (X⟦a⟧) : ShiftedHom (X⟦a⟧) X a) (.mk₀ 0 rfl f) (zero_add a)
    rw [ShiftedHom.comp_mk₀, h₀, ShiftedHom.comp_mk₀, Category.id_comp, he] at this
    exact this
  have hi (a : A) (X : C) : IsIso (e a X) := by
    let v : ShiftedHom X (X⟦a⟧) (-a) := (shiftFunctorCompIsoId C a (-a) (by simp)).inv.app X
    refine isIso_of_comp_eq_mk₀ (α := e a X) (β := Ψ (-a) v) (by simp) (by simp) ?_ ?_
    · rw [← hc, ← F.map_id, ← h₀]
      have hv : v⟦a⟧' = (shiftFunctorCompIsoId C (-a) a (neg_add_cancel a)).inv.app (X⟦a⟧) :=
        shift_shiftFunctorCompIsoId_add_neg_cancel_inv_app a X
      rw [ShiftedHom.comp, hv]
      simp [ShiftedHom.mk₀, shiftFunctorZero', shiftFunctorCompIsoId]
    · rw [← hc, ← F.map_id, ← h₀]
      congr 1
      simp [ShiftedHom.comp, ShiftedHom.mk₀, v, shiftFunctorZero', shiftFunctorCompIsoId]
  refine ⟨{ commShiftIso a := NatIso.ofComponents (fun X => @asIso _ _ _ _ (e a X) (hi a X))
              fun f => hn a f
            commShiftIso_zero := ?_
            commShiftIso_add a b := ?_ }, fun a f => he f⟩
  · ext X
    have h : (ShiftedHom.mk₀ 0 rfl ((shiftFunctorZero C A).hom.app X) : ShiftedHom _ X (0 : A)) =
        𝟙 (X⟦(0 : A)⟧) := by simp [ShiftedHom.mk₀, shiftFunctorZero']
    show Ψ 0 (𝟙 (X⟦(0 : A)⟧) : ShiftedHom _ X (0 : A)) = _
    rw [← h, h₀]
    simp [ShiftedHom.mk₀, shiftFunctorZero']
  · ext X
    have h : ShiftedHom.comp (X := X⟦a + b⟧) (Y := X⟦a⟧) ((shiftFunctorAdd C a b).hom.app X)
        (𝟙 (X⟦a⟧) : ShiftedHom (X⟦a⟧) X a) rfl = 𝟙 (X⟦a + b⟧) := by
      simp [ShiftedHom.comp, shiftFunctorAdd'_eq_shiftFunctorAdd]
    show Ψ (a + b) (𝟙 (X⟦a + b⟧) : ShiftedHom _ X (a + b)) = _
    rw [← h, hc, he, Functor.CommShift.isoAdd_hom_app, ShiftedHom.comp, Category.assoc,
      shiftFunctorAdd'_eq_shiftFunctorAdd]
    rfl

end Shift

attribute [local instance] Shifted.formalSumsHomShift

/-- Composition with a 2-morphism of formal sums of webs is linear, entry by entry. -/
theorem comp_apply_linear {k : Type u} [CommRing k] {n : ℕ} {a b : NFoam k n} {F G H : a ⟶ b}
    {r : k} {η θ ψ : F ⟶ G} (h : ∀ p q, (ψ p q).1 = r • (η p q).1 + (θ p q).1) (e : G ⟶ H)
    (p : F.ι) (q : H.ι) :
    ((ψ ≫ e) p q).1 = r • ((η ≫ e) p q).1 + ((θ ≫ e) p q).1 := by
  have hc (η : F ⟶ G) : ((η ≫ e) p q).1 = ∑ i, (η p i).1 ≫ (e i q).1 :=
    (congrArg Subtype.val (Mat_.comp_apply η e p q)).trans (AddSubgroup.val_finsetSum ..)
  simp only [hc, h, Preadditive.add_comp, Linear.smul_comp, Finset.sum_add_distrib, Finset.smul_sum]

/-- **Graded 2-functors are those that extend to the 2-morphisms of all degrees.** A 2-morphism of
degree `t` from `F` to `G` is one from `F` to `G{t}`. An additive linear 2-functor `Φ` commutes with
the shifts, compatibly with composition, exactly when there is an action `Ψ` on the 2-morphisms of
all degrees that is `Φ` in degree zero, is linear and respects vertical composition and the
composition with 1-morphisms on either side. -/
theorem isGradedTwoFunctor_iff_exists_allDegrees {k : Type u} [CommRing k] {n m : ℕ}
    {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)} : IsGradedTwoFunctor Φ ↔
      (∀ {x y : CategorifiedGl k m} {F G : x ⟶ y} (r : k) (η θ ψ : F ⟶ G),
        (∀ p q, (ψ p q).1 = r • (η p q).1 + (θ p q).1) →
          ∀ p q, (Φ.map₂ ψ p q).1 = r • (Φ.map₂ η p q).1 + (Φ.map₂ θ p q).1) ∧
      (∀ a b : CategorifiedGl k m, (Φ.mapFunctor a b).Additive) ∧
      ∃ Ψ : ∀ {a b : CategorifiedGl k m} {F G : a ⟶ b} (t : ℤ),
          ShiftedHom F G t → ShiftedHom (Φ.map F) (Φ.map G) t,
        (∀ {a b : CategorifiedGl k m} {F G : a ⟶ b} (η : F ⟶ G),
          Ψ 0 (.mk₀ 0 rfl η) = .mk₀ 0 rfl (Φ.map₂ η)) ∧
        (∀ {a b : CategorifiedGl k m} {F G : a ⟶ b} (t : ℤ) (r : k) (η θ ψ : ShiftedHom F G t),
          (∀ p q, (ψ p q).1 = r • (η p q).1 + (θ p q).1) →
            ∀ p q, (Ψ t ψ p q).1 = r • (Ψ t η p q).1 + (Ψ t θ p q).1) ∧
        (∀ {a b : CategorifiedGl k m} {F G H : a ⟶ b} {s t u : ℤ} (η : ShiftedHom F G s)
          (θ : ShiftedHom G H t) (h : t + s = u), Ψ u (η.comp θ h) = (Ψ s η).comp (Ψ t θ) h) ∧
        (∀ {a b d : CategorifiedGl k m} {F F' : a ⟶ b} (G : b ⟶ d) (t : ℤ) (η : ShiftedHom F F' t),
          Ψ t (η ▷ G ≫ eqToHom (shift_comp F' G t)) ≫ ((Φ.mapComp F' G).hom)⟦t⟧' =
            (Φ.mapComp F G).hom ≫ Ψ t η ▷ Φ.map G ≫
              eqToHom (shift_comp (Φ.map F') (Φ.map G) t)) ∧
        ∀ {a b d : CategorifiedGl k m} (F : a ⟶ b) {G G' : b ⟶ d} (t : ℤ) (η : ShiftedHom G G' t),
          Ψ t (F ◁ η ≫ eqToHom (comp_shift F G' t)) ≫ ((Φ.mapComp F G').hom)⟦t⟧' =
            (Φ.mapComp F G).hom ≫ Φ.map F ◁ Ψ t η ≫
              eqToHom (comp_shift (Φ.map F) (Φ.map G') t) := by
  constructor
  · rintro ⟨hl, ha, c, h₁, h₂⟩
    let e {a b : CategorifiedGl k m} (t : ℤ) (G : a ⟶ b) : Φ.map (G⟦t⟧) ⟶ (Φ.map G)⟦t⟧ :=
      ((c a b).commShiftIso t).hom.app G
    have h₁' {a b d : CategorifiedGl k m} (F : a ⟶ b) (G : b ⟶ d) (t : ℤ) :
        Φ.map₂ (eqToHom (shift_comp F G t)) ≫ e t (F ≫ G) ≫ ((Φ.mapComp F G).hom)⟦t⟧' =
          (Φ.mapComp (F⟦t⟧) G).hom ≫ e t F ▷ Φ.map G ≫
            eqToHom (shift_comp (Φ.map F) (Φ.map G) t) := h₁ a b d F G t
    have h₂' {a b d : CategorifiedGl k m} (F : a ⟶ b) (G : b ⟶ d) (t : ℤ) :
        Φ.map₂ (eqToHom (comp_shift F G t)) ≫ e t (F ≫ G) ≫ ((Φ.mapComp F G).hom)⟦t⟧' =
          (Φ.mapComp F (G⟦t⟧)).hom ≫ Φ.map F ◁ e t G ≫
            eqToHom (comp_shift (Φ.map F) (Φ.map G) t) := h₂ a b d F G t
    refine ⟨hl, ha, fun t η => Φ.map₂ η ≫ e t _, fun {a b F G} η => ?_,
      fun {a b F G} t r η θ ψ h => comp_apply_linear (hl r η θ ψ h) (e t G),
      fun {a b F G H s t u} η θ h => ?_, fun {a b d F F'} G t η => ?_,
      fun {a b d} F {G G'} t η => ?_⟩
    · let := c a b
      exact ShiftedHom.map_mk₀ 0 rfl η (Φ.mapFunctor a b)
    · let := c a b
      exact ShiftedHom.map_comp η θ h (Φ.mapFunctor a b)
    · simp only [PrelaxFunctor.map₂_comp, Category.assoc, h₁', Φ.map₂_whisker_right,
        comp_whiskerRight, Iso.inv_hom_id_assoc]
    · simp only [PrelaxFunctor.map₂_comp, Category.assoc, h₂', Φ.map₂_whisker_left,
        whiskerLeft_comp, Iso.inv_hom_id_assoc]
  · rintro ⟨hl, ha, Ψ, h₀, -, hc, h₁, h₂⟩
    choose c hΨ using fun a b : CategorifiedGl k m =>
      exists_commShift_of_shiftedHom (Φ.mapFunctor a b) (fun t => Ψ t) h₀ hc
    let e {a b : CategorifiedGl k m} (t : ℤ) (G : a ⟶ b) : Φ.map (G⟦t⟧) ⟶ (Φ.map G)⟦t⟧ :=
      ((c a b).commShiftIso t).hom.app G
    have hΨ' {a b : CategorifiedGl k m} {F G : a ⟶ b} (t : ℤ) (η : F ⟶ G⟦t⟧) :
        Ψ t (η : ShiftedHom F G t) = Φ.map₂ η ≫ e t G := hΨ a b t η
    have he {a b : CategorifiedGl k m} (F : a ⟶ b) (t : ℤ) :
        Ψ t (𝟙 (F⟦t⟧) : ShiftedHom (F⟦t⟧) F t) = e t F := by
      rw [hΨ', PrelaxFunctor.map₂_id, Category.id_comp]
    refine ⟨hl, ha, c, fun a b d F G t => ?_, fun a b d F G t => ?_⟩
    · have h := h₁ G t (𝟙 (F⟦t⟧) : ShiftedHom (F⟦t⟧) F t)
      rw [he, id_whiskerRight, Category.id_comp, hΨ', Category.assoc] at h
      exact h
    · have h := h₂ F t (𝟙 (G⟦t⟧) : ShiftedHom (G⟦t⟧) G t)
      rw [he, whiskerLeft_id, Category.id_comp, hΨ', Category.assoc] at h
      exact h

end FurtherTheory.Foamation
