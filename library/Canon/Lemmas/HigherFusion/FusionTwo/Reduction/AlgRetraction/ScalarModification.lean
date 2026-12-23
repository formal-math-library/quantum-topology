/-
Endomodifications of the identity are scalars when they are at a generator.
-/
import Canon.HigherFusion.FusionTwo.LinearEnd
import Canon.HigherFusion.FusionTwo.ModuleComposite
import Canon.Lemmas.Bicategory.Presemisimple.DirectSum
import Canon.Lemmas.HigherFusion.FusionTwo.Components
import Canon.Lemmas.HigherFusion.FusionTwo.Sums

/-!
# Endomodifications of the identity

An endomodification of the identity transformation of a generated module 2-category that is a
scalar at the generator is that scalar everywhere.

* `HigherFusion.Reduction.eq_zero_of_whiskerLeft_ι`: 2-morphisms are detected on simple summands.
* `HigherFusion.Reduction.modification_app_eq_smul`: the scalar.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion.Reduction

variable {k : Type w} [Field k] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] [LocallyLinear k M]

include k in
/-- A 2-morphism out of a direct sum vanishes if it does on every summand. -/
theorem eq_zero_of_whiskerLeft_ι {X Y : M} (D : SimpleSummands X) {g g' : X ⟶ Y} {d : g ⟶ g'}
    (h : ∀ i, D.ι i ◁ d = 0) : d = 0 := by
  have := postcomp_additive k X g
  have hp : D.bicone.pt ◁ d = 0 := by
    have e : 𝟙 (D.bicone.pt ≫ g) = ∑ i, (D.bicone.π i ≫ D.bicone.ι i) ▷ g :=
      (((postcomp X g).map_id D.bicone.pt).symm.trans
        (congrArg (postcomp X g).map (IsBilimit.total D.isBilimit).symm)).trans
          ((postcomp X g).map_sum _ _)
    rw [← Category.id_comp (D.bicone.pt ◁ d), e, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [comp_whiskerRight, Category.assoc, ← whisker_exchange, comp_whiskerLeft, h i,
      LocallyLinear.whiskerLeft_zero (k := k)]
    simp
  have h1 : 𝟙 X ◁ d = 0 := by
    rw [← Category.id_comp (𝟙 X ◁ d), ← id_whiskerRight, ← D.ptIso.inv_hom_id, comp_whiskerRight,
      Category.assoc, ← whisker_exchange, hp, zero_comp, comp_zero]
  rw [id_whiskerLeft] at h1
  rw [← cancel_epi (λ_ g).hom, ← cancel_mono (λ_ g').inv, Category.assoc, h1]
  simp

variable [IsAlgClosed k] {C : Type u₁} [Bicategory.{w₁, v₁} C] [∀ a b : C, Preadditive (a ⟶ b)]
  [∀ a b : C, Linear k (a ⟶ b)] {MC : MonoidalBicategory C} {A : ModuleTwoCategory MC M}
  [A.IsLinear k]

open ModuleTwoFunctor in
/-- **An endomodification of the identity that is a scalar at a generator is that scalar.** -/
theorem modification_app_eq_smul (hM : IsFiniteSemisimpleTwoCategory M k) {J : M}
    (hgen : ∀ m : M, ¬ IsZero (𝟙 m) → ∃ (c : C) (f : A.actObj c J ⟶ m), ¬ IsZero f)
    (Γ : (𝟙 (ModuleTwoFunctor.id A) : ModuleTwoFunctor.id A ⟶ _) ⟶ 𝟙 _) {s : k}
    (hJ : Γ.1.as.app J = s • 𝟙 (𝟙 J)) (m : M) : Γ.1.as.app m = s • 𝟙 (𝟙 m) := by
  let Δ : ∀ m : M, (𝟙 m ⟶ 𝟙 m) := fun m => Γ.1.as.app m
  change Δ m = _
  have hc (c : C) : Δ (A.actObj c J) = s • 𝟙 (𝟙 _) := by
    have h := Γ.2 c J
    change 𝟙 (A.actObj c J) ◁ Δ (A.actObj c J) ≫ (idComparison (ModuleTwoFunctor.id A) c J).hom =
      (idComparison (ModuleTwoFunctor.id A) c J).hom ≫
        A.act.map₂ (f := 𝟙 c ×ₘ 𝟙 J) (g := 𝟙 c ×ₘ 𝟙 J) (𝟙 (𝟙 c) ×ₘ Δ J) ▷ 𝟙 (A.actObj c J) at h
    have hm : A.act.map₂ (f := 𝟙 c ×ₘ 𝟙 J) (g := 𝟙 c ×ₘ 𝟙 J) (𝟙 (𝟙 c) ×ₘ Δ J) = s • 𝟙 _ := by
      refine (congrArg (fun x => A.act.map₂ (f := 𝟙 c ×ₘ 𝟙 J) (g := 𝟙 c ×ₘ 𝟙 J) (𝟙 (𝟙 c) ×ₘ x))
        hJ).trans ?_
      exact (actHom₂_smul k A (𝟙 (𝟙 c)) (𝟙 (𝟙 J)) s).trans (congrArg (s • ·) (A.act.map₂_id _))
    rw [hm] at h
    have h' : 𝟙 (A.actObj c J) ◁ Δ (A.actObj c J) = s • 𝟙 _ := by
      refine (cancel_mono (idComparison (ModuleTwoFunctor.id A) c J).hom).1 (h.trans ?_)
      refine ((congrArg ((idComparison (ModuleTwoFunctor.id A) c J).hom ≫ ·)
        ((LocallyLinear.smul_whiskerRight s (𝟙 _) _).trans
          (congrArg (s • ·) (id_whiskerRight _ _)))).trans
        ((Linear.comp_smul _ _ _ _ _ _).trans (congrArg (s • ·) (Category.comp_id _)))).trans ?_
      exact ((Linear.smul_comp _ _ _ _ _ _).trans (congrArg (s • ·) (Category.id_comp _))).symm
    rw [id_whiskerLeft] at h'
    rw [← cancel_epi (λ_ (𝟙 (A.actObj c J))).hom, ← cancel_mono (λ_ (𝟙 (A.actObj c J))).inv,
      Category.assoc, h']
    simp
  have hsimple (S : M) [Simple (𝟙 S)] : Δ S = s • 𝟙 (𝟙 S) := by
    obtain ⟨t, ht⟩ := SemisimpleAbelian.exists_smul_id_of_division k
      (fun g : 𝟙 S ⟶ 𝟙 S => (eq_or_ne g 0).imp_right
        (hM.isFiniteSemisimple S S).isIso_of_ne_zero)
      ((hM.isFiniteSemisimple S S).2.1 _ _) (Δ S)
    obtain ⟨c, f, hf⟩ := hgen S (Simple.not_isZero _)
    have h : f ◁ Δ S ≫ ((ρ_ f).hom ≫ (λ_ f).inv) = ((ρ_ f).hom ≫ (λ_ f).inv) ≫ Δ (A.actObj c J) ▷ f :=
      Γ.1.as.naturality f
    rw [hc c, ht, LocallyLinear.whiskerLeft_smul, LocallyLinear.smul_whiskerRight,
      Bicategory.whiskerLeft_id, id_whiskerRight, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id] at h
    by_cases hts : t = s
    · rw [ht, hts]
    · refine absurd ?_ hf
      have h0 : (t - s) • ((ρ_ f).hom ≫ (λ_ f).inv) = 0 := by rw [sub_smul, h, sub_self]
      have h1 : (ρ_ f).hom ≫ (λ_ f).inv = 0 := (smul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 hts)
      refine (IsZero.iff_id_eq_zero f).2 ?_
      rw [← (ρ_ f).inv_hom_id, ← Category.comp_id (ρ_ f).hom, ← (λ_ f).inv_hom_id,
        ← Category.assoc (ρ_ f).hom, h1, zero_comp, comp_zero]
  obtain ⟨D⟩ := exists_simpleSummands hM m
  refine sub_eq_zero.1 (eq_zero_of_whiskerLeft_ι (k := k) D fun i => ?_)
  have := D.simple i
  have h : D.ι i ◁ Δ m ≫ ((ρ_ _).hom ≫ (λ_ _).inv) =
      ((ρ_ _).hom ≫ (λ_ _).inv) ≫ Δ (D.obj i) ▷ D.ι i := Γ.1.as.naturality (D.ι i)
  rw [hsimple (D.obj i), LocallyLinear.smul_whiskerRight, id_whiskerRight, Linear.comp_smul,
    Category.comp_id] at h
  have h' : D.ι i ◁ Δ m = s • 𝟙 _ := by
    refine (cancel_mono ((ρ_ (D.ι i)).hom ≫ (λ_ (D.ι i)).inv)).1 (h.trans ?_)
    rw [Linear.smul_comp, Category.id_comp]
  have := precomp_additive k m (D.ι i)
  refine ((precomp m (D.ι i)).map_sub).trans (sub_eq_zero.2 (h'.trans ?_))
  change _ = D.ι i ◁ (s • 𝟙 (𝟙 m))
  rw [LocallyLinear.whiskerLeft_smul, Bicategory.whiskerLeft_id]

end HigherFusion.Reduction
