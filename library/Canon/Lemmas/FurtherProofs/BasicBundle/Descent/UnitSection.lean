/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.Affine

/-!
# Local generators of the line bundle of a cocycle

Along a flat surjection locally of finite presentation, each point of the base has a neighbourhood
with a function without zeros that changes by a given unit cocycle.

## Main results

* `AlgebraicGeometry.Scheme.UnitCocycle.exists_isUnit_section`: **this function.**
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {S T X Z : Scheme.{u}} {m : Z ⟶ S}

namespace UnitCocycle

variable (c : UnitCocycle m)

/-- Near each point of `Z` some function changes by the cocycle and is not zero at the point. -/
theorem exists_mem_basicOpen [Flat m] (z : Z) :
    ∃ (W : Z.Opens) (e : Γ(Z, W)), z ∈ Z.basicOpen e ∧ ∀ {T : Scheme.{u}} (x y : T ⟶ Z)
      (h : x ≫ m = y ≫ m) (hx : ⊤ ≤ x ⁻¹ᵁ W) (hy : ⊤ ≤ y ⁻¹ᵁ W),
      x.value hx e = c.unit x y h * y.value hy e := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (m z)) isOpen_univ
  obtain ⟨_, ⟨W, hW, rfl⟩, hzW, hWV⟩ :=
    Z.isBasis_affineOpens.exists_subset_of_mem_open (a := z) (u := (m ⁻¹ᵁ V : Z.Opens)) hxV
      (m ⁻¹ᵁ V).2
  by_contra! h
  have h1 := c.span_eq_top hV hW hWV
  let I := (IsLocalRing.maximalIdeal (Z.presheaf.stalk z)).comap (Z.presheaf.germ W z hzW).hom
  have h2 : Ideal.span {e : Γ(Z, W) | ∀ {T : Scheme.{u}} (x y : T ⟶ Z) (h : x ≫ m = y ≫ m)
      (hx : ⊤ ≤ x ⁻¹ᵁ W) (hy : ⊤ ≤ y ⁻¹ᵁ W), x.value hx e = c.unit x y h * y.value hy e} ≤ I := by
    refine Ideal.span_le.2 fun e he => ?_
    by_contra hne
    have hz : z ∈ Z.basicOpen e := by
      rw [Scheme.mem_basicOpen _ _ _ hzW]
      exact of_not_not fun hn => hne ((IsLocalRing.mem_maximalIdeal _).2 hn)
    obtain ⟨T, x, y, hxy, hx, hy, hne⟩ := h W e hz
    exact hne (he x y hxy hx hy)
  rw [h1] at h2
  exact Ideal.comap_ne_top _ (IsLocalRing.maximalIdeal.isMaximal _).ne_top (top_unique h2)

/-- **Near each point of the base there is a function without zeros that changes by the
cocycle.** -/
theorem exists_isUnit_section [Flat m] [Surjective m] [LocallyOfFinitePresentation m] (x : S) :
    ∃ (U : S.Opens) (_ : x ∈ U) (f : c.sections U), IsUnit f.1 := by
  obtain ⟨z, rfl⟩ := m.surjective x
  obtain ⟨W, e, hz, he⟩ := c.exists_mem_basicOpen z
  let D := Z.basicOpen e
  let U : S.Opens := ⟨m '' (D : Set Z), m.isOpenMap _ D.2⟩
  have hDU : D ≤ m ⁻¹ᵁ U := fun d hd => ⟨d, hd, rfl⟩
  have hsurj {T : Scheme.{u}} (y : T ⟶ S) (hy : ⊤ ≤ y ⁻¹ᵁ U) :
      Surjective (pullback.fst y (D.ι ≫ m)) := ⟨fun t => by
    obtain ⟨d, hd, hdt⟩ := hy (trivial : t ∈ (⊤ : T.Opens))
    obtain ⟨p, hp, -⟩ := Pullback.exists_preimage_pullback (f := y) (g := D.ι ≫ m) t ⟨d, hd⟩
      hdt.symm
    exact ⟨p, hp⟩⟩
  have hw {T : Scheme.{u}} (s : T ⟶ D.toScheme) : ⊤ ≤ (s ≫ D.ι) ⁻¹ᵁ W := fun t _ =>
    Z.basicOpen_le e (s t).2
  let β {T : Scheme.{u}} (x : T ⟶ Z) (s : T ⟶ D.toScheme) (h : x ≫ m = (s ≫ D.ι) ≫ m) :
      Γ(T, ⊤) := c.unit x (s ≫ D.ι) h * (s ≫ D.ι).value (hw s) e
  have hβ {T' T : Scheme.{u}} (g : T' ⟶ T) (x : T ⟶ Z) (s : T ⟶ D.toScheme)
      (h : x ≫ m = (s ≫ D.ι) ≫ m) : g.appTop (β x s h) = β (g ≫ x) (g ≫ s) (by
        simp only [Category.assoc] at h ⊢; rw [h]) := by
    simp only [β]
    rw [map_mul, c.map_unit, appTop_value, value_congr (Category.assoc g s D.ι).symm _ (hw _)]
    exact congrArg (·.val * _) (c.unit_congr rfl (Category.assoc g s D.ι).symm _ _)
  have hβc {T : Scheme.{u}} {x x' : T ⟶ Z} {s s' : T ⟶ D.toScheme} (e : x = x') (e' : s = s')
      (h : x ≫ m = (s ≫ D.ι) ≫ m) (h' : x' ≫ m = (s' ≫ D.ι) ≫ m) : β x s h = β x' s' h' := by
    subst e e'
    rfl
  have hβs {T : Scheme.{u}} (x : T ⟶ Z) (s s' : T ⟶ D.toScheme) (h : x ≫ m = (s ≫ D.ι) ≫ m)
      (h' : x ≫ m = (s' ≫ D.ι) ≫ m) : β x s h = β x s' h' := by
    simp only [β]
    rw [he _ (s' ≫ D.ι) (h.symm.trans h') (hw s) (hw s'), ← mul_assoc, ← Units.val_mul, c.mul_unit]
  have hβx {T : Scheme.{u}} (x y : T ⟶ Z) (s : T ⟶ D.toScheme) (h : x ≫ m = y ≫ m)
      (h' : y ≫ m = (s ≫ D.ι) ≫ m) : β x s (h.trans h') = c.unit x y h * β y s h' := by
    simp only [β]
    rw [← mul_assoc, ← Units.val_mul, c.mul_unit]
  have hqr : (pullback.fst ((m ⁻¹ᵁ U).ι ≫ m) (D.ι ≫ m) ≫ (m ⁻¹ᵁ U).ι) ≫ m =
      (pullback.snd ((m ⁻¹ᵁ U).ι ≫ m) (D.ι ≫ m) ≫ D.ι) ≫ m := by
    simp only [Category.assoc]
    exact pullback.condition
  have hq := hsurj ((m ⁻¹ᵁ U).ι ≫ m) (top_le_comp (by rw [Opens.ι_preimage_self]))
  obtain ⟨φ, hφ⟩ := exists_appTop_eq_of_effectiveEpi (pullback.fst ((m ⁻¹ᵁ U).ι ≫ m) (D.ι ≫ m))
    (β _ _ hqr) fun g g' hg => by
      rw [hβ, hβ]
      have h1 : g ≫ pullback.fst ((m ⁻¹ᵁ U).ι ≫ m) (D.ι ≫ m) ≫ (m ⁻¹ᵁ U).ι =
          g' ≫ pullback.fst ((m ⁻¹ᵁ U).ι ≫ m) (D.ι ≫ m) ≫ (m ⁻¹ᵁ U).ι := by
        rw [← Category.assoc, hg, Category.assoc]
      simp only [h1]
      exact hβs _ _ _ _ _
  have hval {T : Scheme.{u}} (x : T ⟶ Z) (hx : ⊤ ≤ x ⁻¹ᵁ m ⁻¹ᵁ U) (s : T ⟶ D.toScheme)
      (h : x ≫ m = (s ≫ D.ι) ≫ m) : x.value hx ((m ⁻¹ᵁ U).topIso.hom φ) = β x s h := by
    obtain ⟨x', rfl⟩ := exists_comp_ι hx
    have h1 := value_topIso_inv x' ((m ⁻¹ᵁ U).topIso.hom φ)
    rw [Iso.hom_inv_id_apply] at h1
    rw [← h1]
    let k := pullback.lift x' s (by simpa only [Category.assoc] using h)
    have hk : k ≫ pullback.fst ((m ⁻¹ᵁ U).ι ≫ m) (D.ι ≫ m) = x' := pullback.lift_fst _ _ _
    have h2 : x'.appTop φ =
        k.appTop ((pullback.fst ((m ⁻¹ᵁ U).ι ≫ m) (D.ι ≫ m)).appTop φ) := by
      rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, hk]
    rw [h2, hφ, hβ]
    exact hβc (by rw [← Category.assoc, hk]) (pullback.lift_snd _ _ _) _ _
  refine ⟨U, ⟨z, hz, rfl⟩, ⟨(m ⁻¹ᵁ U).topIso.hom φ, fun {T} x y h hx hy => ?_⟩, ?_⟩
  · have hp := hsurj (x ≫ m) (top_le_comp hx)
    have hx' : (pullback.fst (x ≫ m) (D.ι ≫ m) ≫ x) ≫ m =
        (pullback.snd (x ≫ m) (D.ι ≫ m) ≫ D.ι) ≫ m := by
      simp only [Category.assoc]
      exact pullback.condition
    have hxy : (pullback.fst (x ≫ m) (D.ι ≫ m) ≫ x) ≫ m =
        (pullback.fst (x ≫ m) (D.ι ≫ m) ≫ y) ≫ m := by
      rw [Category.assoc, h, Category.assoc]
    refine appTop_injective_of_effectiveEpi (pullback.fst (x ≫ m) (D.ι ≫ m)) ?_
    rw [map_mul, appTop_value, appTop_value, c.map_unit, hval _ _ _ hx',
      hval _ _ _ (hxy.symm.trans hx'), hβx _ _ _ hxy]
  · refine IsUnit.map (m ⁻¹ᵁ U).topIso.hom.hom (isUnit_of_isUnit_appTop
      (pullback.fst ((m ⁻¹ᵁ U).ι ≫ m) (D.ι ≫ m)) ?_)
    rw [hφ]
    refine (c.unit _ _ _).isUnit.mul ?_
    have h1 := Z.toRingedSpace.isUnit_res_basicOpen e
    have h2 := value_map (pullback.snd ((m ⁻¹ᵁ U).ι ≫ m) (D.ι ≫ m) ≫ D.ι) (Z.basicOpen_le e)
      (fun t _ => (pullback.snd ((m ⁻¹ᵁ U).ι ≫ m) (D.ι ≫ m) t).2) e
    exact h2 ▸ h1.map _

end UnitCocycle

end AlgebraicGeometry.Scheme
