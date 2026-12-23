/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.CutBijective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import Mathlib.CategoryTheory.Triangulated.TriangleShift

/-!
# Bijectivity of the restriction of classes to a cut

Let `0 → A → G → C → 0` and `0 → K → G' → C' → 0` be short exact, as localisations at a cut are,
with classes `η ∈ Ext¹(A, G)` and `η' ∈ Ext¹(K, G')` commuting up to sign with the classes of `A`
with values in `K`. If `C` has no classes in `G'`, the connecting class of `A` carries the classes
`Extⁿ(A, K)` bijectively to `Extⁿ⁺¹(C, K)`, and the cut class `η` followed by `G → C` composes
bijectively from the classes of `C` with values in `C'`, then composing with the cut class of `K`
is bijective in every degree.

## Main results

* `LanglandsSatake.bijective_comp_cut_ext`
-/

universe w v u

open CategoryTheory Category Limits Pretriangulated Abelian

noncomputable section

namespace LanglandsSatake

variable {M : Type u} [Category.{v} M] [Abelian M] [HasExt.{w} M] {S S' : ShortComplex M}

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The statement for any triangulated category in whose morphisms the classes lie. -/
private theorem bijective_comp_cut_of_hom (F : M ⥤ C)
    (e : ∀ {X Y : M} {n : ℕ}, Ext X Y n ≃+ ShiftedHom (F.obj X) (F.obj Y) (n : ℤ))
    (hc : ∀ {X Y Z : M} {a b c : ℕ} (x : Ext X Y a) (y : Ext Y Z b) (h : a + b = c),
      e (x.comp y h) = (e x).comp (e y) (by omega))
    (h₀ : ∀ {X Y : M} (f : X ⟶ Y),
      e (Ext.mk₀ f) = ShiftedHom.mk₀ ((0 : ℕ) : ℤ) (by simp) (F.map f))
    {δ : F.obj S.X₃ ⟶ (F.obj S.X₁)⟦(1 : ℤ)⟧} {δ' : F.obj S'.X₃ ⟶ (F.obj S'.X₁)⟦(1 : ℤ)⟧}
    (hS : Triangle.mk (F.map S.f) (F.map S.g) δ ∈ distTriang C)
    (hS' : Triangle.mk (F.map S'.f) (F.map S'.g) δ' ∈ distTriang C)
    (θ : Ext S.X₃ S.X₁ 1) (hθ : e θ = δ) (η : Ext S.X₁ S.X₂ 1)
    (η' : Ext S'.X₁ S'.X₂ 1) (c : ℕ → ℤˣ)
    (hη : ∀ (n : ℕ) (x : Ext S.X₁ S'.X₁ n), ∃ g : Ext S.X₂ S'.X₂ n,
      (Ext.mk₀ S.f).comp g (zero_add n) = x.comp (Ext.mk₀ S'.f) (add_zero n) ∧
        x.comp η' rfl = c n • η.comp g (add_comm 1 n))
    (hΓ : ∀ n, Subsingleton (Ext S.X₃ S'.X₂ n))
    (hres : ∀ n, Function.Bijective fun x : Ext S.X₁ S'.X₁ n => θ.comp x (add_comm 1 n))
    (hcut : ∀ n, Function.Bijective fun f : Ext S.X₃ S'.X₃ n =>
      (η.comp (Ext.mk₀ S.g) (add_zero 1)).comp f (add_comm 1 n))
    (n : ℕ) : Function.Bijective fun x : Ext S.X₁ S'.X₁ n =>
      x.comp (η'.comp (Ext.mk₀ S'.g) (add_zero 1)) rfl := by
  let s : ℤˣ := (n : ℤ).negOnePow
  let a : ∀ X : C, X⟦((n + 1 : ℕ) : ℤ)⟧ ≅ (X⟦(n : ℤ)⟧)⟦(1 : ℤ)⟧ := fun X =>
    (shiftFunctorAdd' C (n : ℤ) 1 ((n + 1 : ℕ) : ℤ) (by omega)).app X
  let η₁ : (F.obj S'.X₁)⟦(n : ℤ)⟧ ⟶ ((F.obj S'.X₂)⟦(n : ℤ)⟧)⟦(1 : ℤ)⟧ :=
    (e η')⟦(n : ℤ)⟧' ≫ (shiftFunctorComm C 1 (n : ℤ)).hom.app _
  let u₁ : (F.obj S'.X₁)⟦(n : ℤ)⟧ ⟶ (F.obj S'.X₂)⟦(n : ℤ)⟧ := (s : ℤ) • (F.map S'.f)⟦(n : ℤ)⟧'
  let p₁ : (F.obj S'.X₂)⟦(n : ℤ)⟧ ⟶ (F.obj S'.X₃)⟦(n : ℤ)⟧ := (s : ℤ) • (F.map S'.g)⟦(n : ℤ)⟧'
  have hcomm : ∀ x : Ext S.X₁ S'.X₁ n, e x ≫ η₁ = e (x.comp η' rfl) ≫ (a _).hom := by
    intro x
    simp only [η₁, a, hc, ShiftedHom.comp,
      shiftFunctorComm_eq C 1 (n : ℤ) ((n + 1 : ℕ) : ℤ) (by omega),
      Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc, Iso.app_hom]
    rfl
  have hleft : ∀ {X Y Z : M} (x : Ext X Y 1) (f : Ext Y Z n),
      e (x.comp f (add_comm 1 n)) ≫ (a _).hom = e x ≫ (e f)⟦(1 : ℤ)⟧' := fun x f => by
    simp [a, hc, ShiftedHom.comp]
  have hη₁ : ∀ x : F.obj S.X₁ ⟶ (F.obj S'.X₁)⟦(n : ℤ)⟧,
      ∃ g : F.obj S.X₂ ⟶ (F.obj S'.X₂)⟦(n : ℤ)⟧,
      F.map S.f ≫ g = x ≫ u₁ ∧ x ≫ η₁ = (c n * s) • (e η ≫ g⟦(1 : ℤ)⟧' ) := fun y => by
    obtain ⟨x, rfl⟩ : ∃ x : Ext S.X₁ S'.X₁ n, e x = y := e.surjective y
    obtain ⟨g, hg, hg'⟩ := hη n x
    have hg₀ := congrArg e hg
    simp only [hc, h₀, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀] at hg₀
    refine ⟨(s : ℤ) • e g, ?_, ?_⟩
    · rw [Preadditive.comp_zsmul, Preadditive.comp_zsmul]
      exact congrArg ((s : ℤ) • ·) hg₀
    · have hsmul : e ((c n : ℤ) • η.comp g (add_comm 1 n)) =
          (c n : ℤ) • e (η.comp g (add_comm 1 n)) := map_zsmul e _ _
      rw [hcomm x, hg', Units.smul_def, Units.smul_def, hsmul, Preadditive.zsmul_comp,
        hleft, Functor.map_zsmul, Preadditive.comp_zsmul, smul_smul, Units.val_mul, mul_assoc,
        ← Units.val_mul, Int.units_mul_self, Units.val_one, mul_one]
  have hb : Function.Bijective fun x : F.obj S.X₁ ⟶ (F.obj S'.X₁)⟦(n : ℤ)⟧ =>
      x ≫ η₁ ≫ p₁⟦(1 : ℤ)⟧' := by
    refine bijective_comp_cut (T' := (Triangle.shiftFunctor C (n : ℤ)).obj _)
      hS (Triangle.shift_distinguished _ hS' _) (e η) η₁ (c n * s) hη₁ (fun f => ?_) ?_ ?_
    · obtain ⟨y, rfl⟩ : ∃ y : Ext S.X₃ S'.X₂ n, e y = f := e.surjective f
      rw [@Subsingleton.elim _ (hΓ n) y 0]
      exact map_zero e
    · let e' : Ext S.X₃ S'.X₁ (n + 1) ≃ (F.obj S.X₃ ⟶ ((F.obj S'.X₁)⟦(n : ℤ)⟧)⟦(1 : ℤ)⟧) :=
        e.toEquiv.trans ((Iso.refl _).homCongr (a _))
      refine (Function.Bijective.of_comp_iff _ e.bijective).1
        (Eq.mp (congrArg Function.Bijective (funext fun x => ?_)) (e'.bijective.comp (hres n)))
      change 𝟙 _ ≫ e (θ.comp x (add_comm 1 n)) ≫ (a _).hom = δ ≫ (e x)⟦1⟧'
      rw [Category.id_comp, hleft, hθ]
    · let e' : Ext S.X₁ S'.X₃ (n + 1) ≃ (F.obj S.X₁ ⟶ ((F.obj S'.X₃)⟦(n : ℤ)⟧)⟦(1 : ℤ)⟧) :=
        e.toEquiv.trans ((Iso.refl _).homCongr (a _))
      refine (Function.Bijective.of_comp_iff _
        ((Functor.FullyFaithful.ofFullyFaithful (shiftFunctor _ (1 : ℤ))).homEquiv.bijective.comp
          e.bijective)).1
        (Eq.mp (congrArg Function.Bijective (funext fun f => ?_)) (e'.bijective.comp (hcut n)))
      change 𝟙 _ ≫ e ((η.comp (Ext.mk₀ S.g) (add_zero 1)).comp f (add_comm 1 n)) ≫ (a _).hom =
        e η ≫ (F.map S.g)⟦(1 : ℤ)⟧' ≫ (e f)⟦(1 : ℤ)⟧'
      rw [Category.id_comp, hleft, hc, h₀]
      simp [ShiftedHom.comp_mk₀]
  let e' : Ext S.X₁ S'.X₃ (n + 1) ≃ (F.obj S.X₁ ⟶ ((F.obj S'.X₃)⟦(n : ℤ)⟧)⟦(1 : ℤ)⟧) :=
    e.toEquiv.trans ((Iso.refl _).homCongr (a _))
  refine (e'.comp_bijective _).1 ((Function.Bijective.of_comp_iff _ e.symm.bijective).1
    (Eq.mp (congrArg Function.Bijective (funext fun y => ?_))
      ((MulAction.bijective s).comp hb)))
  obtain ⟨x, rfl⟩ : ∃ x : Ext S.X₁ S'.X₁ n, e x = y := e.surjective y
  simp only [Function.comp_apply]
  rw [show e.symm (e x) = x from e.symm_apply_apply x, Units.smul_def,
    Functor.map_zsmul, Preadditive.comp_zsmul, Preadditive.comp_zsmul, smul_smul,
    ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul, ← Category.assoc, hcomm x,
    ← Ext.comp_assoc_of_third_deg_zero]
  change _ = 𝟙 _ ≫ e ((x.comp η' rfl).comp (Ext.mk₀ S'.g) (add_zero (n + 1))) ≫ (a _).hom
  rw [Category.id_comp, hc, hc, h₀, ShiftedHom.comp_mk₀]
  simp [a, hc, ShiftedHom.comp]

/-- **Restriction of classes to a cut is bijective.** -/
theorem bijective_comp_cut_ext (hS : S.ShortExact) (hS' : S'.ShortExact) (η : Ext S.X₁ S.X₂ 1)
    (η' : Ext S'.X₁ S'.X₂ 1) (c : ℕ → ℤˣ)
    (hη : ∀ (n : ℕ) (x : Ext S.X₁ S'.X₁ n), ∃ g : Ext S.X₂ S'.X₂ n,
      (Ext.mk₀ S.f).comp g (zero_add n) = x.comp (Ext.mk₀ S'.f) (add_zero n) ∧
        x.comp η' rfl = c n • η.comp g (add_comm 1 n))
    (hΓ : ∀ n, Subsingleton (Ext S.X₃ S'.X₂ n))
    (hres : ∀ n, Function.Bijective fun x : Ext S.X₁ S'.X₁ n =>
      hS.extClass.comp x (add_comm 1 n))
    (hcut : ∀ n, Function.Bijective fun f : Ext S.X₃ S'.X₃ n =>
      (η.comp (Ext.mk₀ S.g) (add_zero 1)).comp f (add_comm 1 n))
    (n : ℕ) : Function.Bijective fun x : Ext S.X₁ S'.X₁ n =>
      x.comp (η'.comp (Ext.mk₀ S'.g) (add_zero 1)) rfl := by
  let _ := HasDerivedCategory.standard M
  exact bijective_comp_cut_of_hom (DerivedCategory.singleFunctor M 0) Ext.homAddEquiv
    (fun x y h => Ext.comp_hom x y h) (fun f => Ext.mk₀_hom f)
    hS.singleTriangle_distinguished hS'.singleTriangle_distinguished
    hS.extClass hS.extClass_hom η η' c hη hΓ hres hcut n

end LanglandsSatake

end
