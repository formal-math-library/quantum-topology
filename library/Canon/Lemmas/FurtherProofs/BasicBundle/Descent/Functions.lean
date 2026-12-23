/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.Invariant

/-!
# Descent of functions

A function on an open set of a scheme has a value at each point with values in a scheme. Along a
flat surjection locally of finite presentation, the functions on an open set are the functions on
its preimage whose values agree at any two points over one point of the base.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.value`: the value of a function at a point.

## Main results

* `AlgebraicGeometry.Scheme.existsUnique_app_eq`: **descent of functions.**
-/

universe u

open CategoryTheory Limits TopologicalSpace

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {S T T' X Z : Scheme.{u}}

/-- The value of a function on `U` at a point with values in `T`. -/
abbrev Hom.value (x : T ⟶ X) {U : X.Opens} (h : ⊤ ≤ x ⁻¹ᵁ U) : Γ(X, U) →+* Γ(T, ⊤) :=
  (x.appLE U ⊤ h).hom

/-- Equal points have the same values. -/
theorem value_congr {x y : T ⟶ X} (e : x = y) {U : X.Opens} (hx : ⊤ ≤ x ⁻¹ᵁ U)
    (hy : ⊤ ≤ y ⁻¹ᵁ U) (f : Γ(X, U)) : x.value hx f = y.value hy f := by
  subst e
  rfl

/-- A point in the preimage of an open set has its image in the open set. -/
theorem top_le_comp {m : Z ⟶ S} {x : T ⟶ Z} {U : S.Opens} (h : ⊤ ≤ x ⁻¹ᵁ m ⁻¹ᵁ U) :
    ⊤ ≤ (x ≫ m) ⁻¹ᵁ U :=
  h

/-- A point that factors through a point in an open set lies in the open set. -/
theorem top_le_of_comp {x : T ⟶ X} {U : X.Opens} (h : ⊤ ≤ x ⁻¹ᵁ U) (g : T' ⟶ T) :
    ⊤ ≤ (g ≫ x) ⁻¹ᵁ U :=
  fun _ _ => h trivial

/-- The values of a function are natural. -/
theorem appTop_value (g : T' ⟶ T) (x : T ⟶ X) {U : X.Opens} (h : ⊤ ≤ x ⁻¹ᵁ U) (f : Γ(X, U)) :
    g.appTop (x.value h f) = (g ≫ x).value (top_le_of_comp h g) f := by
  have := Scheme.Hom.appLE_comp_appLE g x U ⊤ ⊤ h le_top
  rw [show g.appLE ⊤ ⊤ le_top = g.appTop from (Scheme.Hom.app_eq_appLE g).symm] at this
  exact ConcreteCategory.congr_hom this f

/-- The values of the inverse image of a function. -/
theorem value_app (m : Z ⟶ S) (x : T ⟶ Z) {U : S.Opens} (h : ⊤ ≤ x ⁻¹ᵁ m ⁻¹ᵁ U) (r : Γ(S, U)) :
    x.value h (m.app U r) = (x ≫ m).value (top_le_comp h) r := by
  have := Scheme.Hom.appLE_comp_appLE x m U (m ⁻¹ᵁ U) ⊤ le_rfl h
  rw [show m.appLE U (m ⁻¹ᵁ U) le_rfl = m.app U from (Scheme.Hom.app_eq_appLE m).symm] at this
  exact ConcreteCategory.congr_hom this r

/-- The values of the inverse image of a function, on a smaller open set. -/
theorem value_appLE (m : Z ⟶ S) (x : T ⟶ Z) {U : S.Opens} {V : Z.Opens} (i : V ≤ m ⁻¹ᵁ U)
    (h : ⊤ ≤ x ⁻¹ᵁ V) (r : Γ(S, U)) : x.value h (m.appLE U V i r) =
      (x ≫ m).value (top_le_comp (h.trans (x.preimage_mono i))) r :=
  ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE x m U V ⊤ i h) r

/-- The values of a restricted function. -/
theorem value_map (x : T ⟶ X) {U V : X.Opens} (i : V ≤ U) (h : ⊤ ≤ x ⁻¹ᵁ V) (f : Γ(X, U)) :
    x.value h (X.presheaf.map (homOfLE i).op f) =
      x.value (h.trans (x.preimage_mono i)) f :=
  ConcreteCategory.congr_hom (x.map_appLE h (homOfLE i).op) f

/-- The values of a function on an open subscheme. -/
theorem value_topIso_inv {U : X.Opens} (x : T ⟶ U.toScheme) (f : Γ(X, U)) :
    x.appTop (U.topIso.inv f) = (x ≫ U.ι).value (U := U)
      (by rw [Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self]; exact le_rfl) f := by
  have hι : U.topIso.inv = U.ι.appLE U ⊤ (by simp) := by
    simp only [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    rfl
  rw [hι]
  exact appTop_value x U.ι _ f

/-- A point in an open set is a point of the open subscheme. -/
theorem exists_comp_ι {x : T ⟶ X} {U : X.Opens} (h : ⊤ ≤ x ⁻¹ᵁ U) :
    ∃ x' : T ⟶ U.toScheme, x' ≫ U.ι = x :=
  ⟨IsOpenImmersion.lift U.ι x (by
    rw [Opens.range_ι]
    rintro _ ⟨t, rfl⟩
    exact h trivial), IsOpenImmersion.lift_fac _ _ _⟩

/-- A function is a unit if its inverse image along an effective epimorphism is one. -/
theorem isUnit_of_isUnit_appTop (m : Z ⟶ S) [EffectiveEpi m] {a : Γ(S, ⊤)}
    (h : IsUnit (m.appTop a)) : IsUnit a := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨b, hb⟩ := exists_appTop_eq_of_effectiveEpi m v⁻¹.val fun g g' hg => by
    have h1 : Units.map g.appTop.hom.toMonoidHom v = Units.map g'.appTop.hom.toMonoidHom v := by
      refine Units.ext ((congrArg g.appTop hv).trans (Eq.trans ?_ (congrArg g'.appTop hv).symm))
      rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, hg, Scheme.Hom.comp_appTop,
        ConcreteCategory.comp_apply]
    exact congrArg (fun u : _ˣ => u⁻¹.val) h1
  refine .of_mul_eq_one b (appTop_injective_of_effectiveEpi m ?_)
  rw [map_mul, hb, ← hv, v.mul_inv, map_one]

/-- **Functions descend**: a function on the preimage of an open set whose values at any two points
over one point of the base agree comes from exactly one function on the open set. -/
theorem existsUnique_app_eq (m : Z ⟶ S) [Flat m] [Surjective m] [LocallyOfFinitePresentation m]
    {U : S.Opens} {a : Γ(Z, m ⁻¹ᵁ U)}
    (h : ∀ {T : Scheme.{u}} (x y : T ⟶ Z) (_ : x ≫ m = y ≫ m) (hx : ⊤ ≤ x ⁻¹ᵁ m ⁻¹ᵁ U)
      (hy : ⊤ ≤ y ⁻¹ᵁ m ⁻¹ᵁ U), x.value hx a = y.value hy a) :
    ∃! r : Γ(S, U), m.app U r = a := by
  have : Flat (m ∣_ U) := MorphismProperty.of_isPullback (isPullback_morphismRestrict m U).flip ‹_›
  have : Surjective (m ∣_ U) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict m U).flip ‹_›
  have : LocallyOfFinitePresentation (m ∣_ U) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict m U).flip ‹_›
  have htop : (m ∣_ U).appTop = U.topIso.hom ≫ m.app U ≫ (m ⁻¹ᵁ U).topIso.inv := by
    rw [Scheme.Hom.app_eq_appLE, ← Scheme.Hom.resLE_app_top, Scheme.Hom.resLE_eq_morphismRestrict]
  have hm (s : Γ(S, U)) : (m ∣_ U).appTop (U.topIso.inv s) = (m ⁻¹ᵁ U).topIso.inv (m.app U s) := by
    simp only [htop, ConcreteCategory.comp_apply, Iso.inv_hom_id_apply]
  obtain ⟨r, hr⟩ := exists_appTop_eq_of_effectiveEpi (m ∣_ U) ((m ⁻¹ᵁ U).topIso.inv a)
    fun g g' hg => by
      rw [value_topIso_inv, value_topIso_inv]
      exact h _ _ (by simpa using congrArg (· ≫ U.ι) hg) _ _
  have hinv := (ConcreteCategory.bijective_of_isIso (m ⁻¹ᵁ U).topIso.inv).1
  refine ⟨U.topIso.hom r, hinv ?_, fun s hs => ?_⟩
  · simp only
    rw [← hm, Iso.hom_inv_id_apply, hr]
  · have := appTop_injective_of_effectiveEpi (m ∣_ U) ((hm s).trans ((congrArg _ hs).trans hr.symm))
    rw [← this, Iso.inv_hom_id_apply]

/-- A function is determined by its inverse image. -/
theorem app_injective (m : Z ⟶ S) [Flat m] [Surjective m] [LocallyOfFinitePresentation m]
    (U : S.Opens) : Function.Injective (m.app U) := fun r s h =>
  (existsUnique_app_eq m (a := m.app U s) fun x y hxy hx hy => by
    rw [value_app, value_app, value_congr hxy _ (top_le_comp hy)]).unique h rfl

end AlgebraicGeometry.Scheme
