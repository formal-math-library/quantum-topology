/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.NormalisedStep
import Canon.Lemmas.LanglandsSatake.Convolution.PointClass

/-!
# The normalised step for products with a point

In an exact bifunctor `B` let `R = Q ⋙ B U` be the products with `U` and `F' = Q ⋙ B D` those with
the point `D`, let `w : U ⟶ D` and `κ : Δ ⟶ D` be classes.  Then the classes of the point are
the products of `w` with the identities, and following universal classes into the products with
`Δ` by those of `κ` gives the normalised step.

## Main results

* `LanglandsSatake.exists_step_automorphism`
* `LanglandsSatake.exists_normalised_point_step`
-/

noncomputable section

universe w w₁ w₂ w₃ w₄ v v₁ v₂ v₃ v₄ v₅ u u₁ u₂ u₃ u₄ u₅

open CategoryTheory Limits Abelian

namespace LanglandsSatake

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

variable {A : Type u} [Category.{v} A] [Abelian A] [HasExt.{w} A]
  {T : Type u₁} [Category.{v₁} T] [Abelian T] [HasExt.{w₁} T]
  {S : Type u₂} [Category.{v₂} S] [Abelian S] [HasExt.{w₂} S]
  (G : T ⥤ S) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (H : A ⥤ T) (R I : A ⥤ S) {d d' e : ℕ}

omit [Abelian A] [HasExt.{w} A] in
/-- **One automorphism moves the class `γ · τ` to `u · σ`**, when both are universal and the
endomorphisms of `O` are values of transformations of the identity. -/
theorem exists_step_automorphism (τ : ∀ M, Ext.{w₂} (G.obj (H.obj M)) (I.obj M) d)
    (hτ : ∀ {M N : A} (f : M ⟶ N), (Ext.mk₀ (G.map (H.map f))).comp (τ N) (zero_add d) =
      (τ M).comp (Ext.mk₀ (I.map f)) (add_zero d))
    (σ : ∀ M, Ext.{w₂} (R.obj M) (I.obj M) d')
    (hσ : ∀ {M N : A} (f : M ⟶ N), (Ext.mk₀ (R.map f)).comp (σ N) (zero_add d') =
      (σ M).comp (Ext.mk₀ (I.map f)) (add_zero d'))
    {OW : T} {O : A} (u : G.obj OW ≅ R.obj O) (γ : Ext.{w₁} OW (H.obj O) e) (he : e + d = d')
    (hσb : Function.Bijective fun g : O ⟶ O => (Ext.mk₀ (R.map g)).comp (σ O) (zero_add d'))
    (hτγ : Function.Bijective fun y : Ext.{w₁} OW (H.obj O) e =>
      (y.mapExactFunctor G).comp (τ O) he)
    (hγ : Function.Bijective fun f : O ⟶ O => γ.comp (Ext.mk₀ (H.map f)) (add_zero e))
    (hact : ∀ a : O ≅ O, ∃ η : 𝟭 A ≅ 𝟭 A, η.hom.app O = a.hom) :
    ∃ η : I ⟶ I, (∀ M, IsIso (η.app M)) ∧
      ((γ.mapExactFunctor G).comp (τ O) he).comp (Ext.mk₀ (η.app O)) (add_zero d') =
        (Ext.mk₀ u.hom).comp (σ O) (zero_add d') := by
  obtain ⟨g, hg⟩ := hσb.2
    ((Ext.mk₀ u.inv).comp ((γ.mapExactFunctor G).comp (τ O) he) (zero_add _))
  have h1 : ∀ a : O ⟶ O,
      ((γ.comp (Ext.mk₀ (H.map a)) (add_zero _)).mapExactFunctor G).comp (τ O) he =
        ((γ.mapExactFunctor G).comp (τ O) he).comp (Ext.mk₀ (I.map a)) (add_zero _) := fun a => by
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_second_deg_zero,
      hτ, Ext.comp_assoc_of_third_deg_zero]
  have hb := hτγ.comp hγ
  obtain ⟨f, hf⟩ := hb.2 ((Ext.mk₀ u.hom).comp (σ O) (zero_add _))
  dsimp only [Function.comp_apply] at hf hg
  rw [h1] at hf
  have hgu : (Ext.mk₀ u.hom).comp
      ((σ O).comp (Ext.mk₀ (I.map g)) (add_zero _)) (zero_add _) =
        (γ.mapExactFunctor G).comp (τ O) he := by
    rw [← hσ, hg, Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp]
  have hfg : f ≫ g = 𝟙 O := by
    refine hb.1 ?_
    dsimp only [Function.comp_apply]
    rw [h1, h1, Functor.map_comp, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero, hf,
      Ext.comp_assoc_of_third_deg_zero, hgu, CategoryTheory.Functor.map_id, Ext.comp_mk₀_id]
  have hgf : g ≫ f = 𝟙 O := by
    refine hσb.1 ?_
    dsimp only
    rw [hσ, hσ, CategoryTheory.Functor.map_id, Ext.comp_mk₀_id, Functor.map_comp,
      ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero]
    have h2 : (Ext.mk₀ u.hom).comp (((σ O).comp (Ext.mk₀ (I.map g)) (add_zero _)).comp
        (Ext.mk₀ (I.map f)) (add_zero _)) (zero_add _) =
          (Ext.mk₀ u.hom).comp (σ O) (zero_add _) := by
      rw [← Ext.comp_assoc_of_third_deg_zero, hgu, hf]
    simpa [Ext.mk₀_comp_mk₀_assoc] using
      congrArg (fun x => (Ext.mk₀ u.inv).comp x (zero_add _)) h2
  obtain ⟨a, ha⟩ := hact ⟨f, g, hfg, hgf⟩
  refine ⟨{ app := fun M => I.map (a.hom.app M), naturality := fun M N φ => ?_ },
    fun M => (inferInstance : IsIso (I.map (a.hom.app M))), ?_⟩
  · rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg _ (a.hom.naturality φ)
  · dsimp only
    rw [ha]
    exact hf

variable [EnoughInjectives A]
  {C₁ : Type u₃} [Category.{v₃} C₁] [Abelian C₁] [HasExt.{w₃} C₁] [EnoughInjectives C₁]
  {C₂ : Type u₄} [Category.{v₄} C₂] [Abelian C₂] [HasExt.{w₄} C₂] [EnoughInjectives C₂]
  (B : C₁ ⥤ C₂ ⥤ S) [∀ X, (B.obj X).Additive]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [∀ Y, (B.flip.obj Y).Additive]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
  (Q : A ⥤ C₂) [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
  [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  [I.Additive] [PreservesFiniteLimits I] [PreservesFiniteColimits I]
  (k : Type*) [Field k] [Linear k A] [Linear k T]
  {J : Type u₅} [Category.{v₅} J] (Φ : J ⥤ A) (L : J ⥤ C₂) (P : J ⥤ T)
  {U D Δ : C₁} {n m : ℕ}

/-- **The normalised step for products with a point.** -/
theorem exists_normalised_point_step [∀ j, FiniteDimensional k (Φ.obj j ⟶ Φ.obj j)]
    [∀ j, FiniteDimensional k (H.obj (Φ.obj j) ⟶ H.obj (Φ.obj j))]
    (p : ∀ j, Ext.{w₂} (G.obj (P.obj j)) ((B.obj Δ).obj (L.obj j)) n)
    (hp : ∀ j, Function.Surjective fun g : H.obj (Φ.obj j) ⟶ P.obj j =>
      (Ext.mk₀ (G.map g)).comp (p j) (zero_add n))
    (hpn : ∀ {i j : J} (f : i ⟶ j), (Ext.mk₀ (G.map (P.map f))).comp (p j) (zero_add n) =
      (p i).comp (Ext.mk₀ ((B.obj Δ).map (L.map f))) (add_zero n))
    (κ : Ext.{w₃} Δ D m) (l : L ≅ Φ ⋙ Q) (hnm : n + m = d)
    (hlift : ∀ (j : J) (χ : Ext.{w₂} (G.obj (H.obj (Φ.obj j))) ((Q ⋙ B.obj D).obj (Φ.obj j)) d),
      ∃ φ : Ext.{w₂} (G.obj (H.obj (Φ.obj j))) ((B.obj Δ).obj (L.obj j)) n,
        φ.comp ((κ.mapExactFunctor (B.flip.obj (L.obj j))).comp
          (Ext.mk₀ ((B.obj D).map (l.hom.app j))) (add_zero m)) hnm = χ)
    (hiso : ∀ j, Nonempty (P.obj j ≅ H.obj (Φ.obj j)))
    (hd : Even d) (τ : ∀ M, Ext.{w₂} (G.obj (H.obj M)) (I.obj M) d)
    (hτ : ∀ {M N : A} (f : M ⟶ N), (Ext.mk₀ (G.map (H.map f))).comp (τ N) (zero_add d) =
      (τ M).comp (Ext.mk₀ (I.map f)) (add_zero d))
    (hτs : ∀ {X : ShortComplex A} (hX : X.ShortExact),
      ((hX.extClass.mapExactFunctor H).mapExactFunctor G).comp (τ X.X₁) (add_comm 1 d) =
        ((-1 : ℤ) ^ d) • (τ X.X₃).comp (hX.extClass.mapExactFunctor I) rfl)
    (hτb : ∀ M W, Function.Bijective fun g : W ⟶ H.obj M =>
      (Ext.mk₀ (G.map g)).comp (τ M) (zero_add d))
    (σ : ∀ M, Ext.{w₂} ((Q ⋙ B.obj U).obj M) (I.obj M) d')
    (hσ : ∀ {M N : A} (f : M ⟶ N), (Ext.mk₀ ((Q ⋙ B.obj U).map f)).comp (σ N) (zero_add d') =
      (σ M).comp (Ext.mk₀ (I.map f)) (add_zero d'))
    (hσs : ∀ {X : ShortComplex A} (hX : X.ShortExact),
      (hX.extClass.mapExactFunctor (Q ⋙ B.obj U)).comp (σ X.X₁) (add_comm 1 d') =
        ((-1 : ℤ) ^ d') • (σ X.X₃).comp (hX.extClass.mapExactFunctor I) rfl)
    (hσb : ∀ M N, Function.Bijective fun g : M ⟶ N =>
      (Ext.mk₀ ((Q ⋙ B.obj U).map g)).comp (σ N) (zero_add d'))
    (c : Ext.{w₃} U D d')
    (hcinj : ∀ j, Function.Injective fun z : Φ.obj j ⟶ Φ.obj j =>
      (Ext.mk₀ ((Q ⋙ B.obj U).map z)).comp
        (c.mapExactFunctor (B.flip.obj (Q.obj (Φ.obj j)))) (zero_add d'))
    (θ : ∀ j, (Q ⋙ B.obj D).obj (Φ.obj j) ≅ I.obj (Φ.obj j))
    (hfull : ∀ i j, Function.Surjective fun f : Φ.obj i ⟶ Φ.obj j => I.map f)
    {OW : T} {O : A} (u : G.obj OW ≅ (Q ⋙ B.obj U).obj O) (γ : Ext.{w₁} OW (H.obj O) e)
    (he : e + d = d')
    (hτγ : Function.Bijective fun y : Ext.{w₁} OW (H.obj O) e =>
      (y.mapExactFunctor G).comp (τ O) he)
    (hγ : Function.Bijective fun f : O ⟶ O => γ.comp (Ext.mk₀ (H.map f)) (add_zero e))
    (hact : ∀ a : O ≅ O, ∃ η : 𝟭 A ≅ 𝟭 A, η.hom.app O = a.hom) :
    ∃ ε : P ≅ Φ ⋙ H, ∀ (j : J) {i r q : ℕ} (z : Ext.{w} O (Φ.obj j) i) (hr : e + i = r)
      (hq : r + d = q),
      ((γ.comp (z.mapExactFunctor H) hr).mapExactFunctor G).comp
          ((Ext.mk₀ (G.map (ε.inv.app j))).comp ((p j).comp
            ((κ.mapExactFunctor (B.flip.obj (L.obj j))).comp
              (Ext.mk₀ ((B.obj D).map (l.hom.app j))) (add_zero m)) hnm) (zero_add d)) hq =
        (Ext.mk₀ u.hom).comp ((c.mapExactFunctor (B.flip.obj (Q.obj O))).comp
            (z.mapExactFunctor (Q ⋙ B.obj D)) (rfl : d' + i = d' + i))
          (show 0 + (d' + i) = q by omega) := by
  obtain ⟨η, hηi, hη⟩ := exists_step_automorphism G H (Q ⋙ B.obj U) I τ hτ σ hσ u γ he
    (hσb O O) hτγ hγ hact
  have := hηi
  exact exists_normalised_step k Φ (Q ⋙ B.obj U) I (Q ⋙ B.obj D) σ
    (fun M => c.mapExactFunctor (B.flip.obj (Q.obj M))) G H P (L ⋙ B.obj Δ) p
    (fun j => (κ.mapExactFunctor (B.flip.obj (L.obj j))).comp
      (Ext.mk₀ ((B.obj D).map (l.hom.app j))) (add_zero m)) hnm hp hpn
    (fun {i j} f => by
      simp only [Functor.comp_map]
      rw [← Ext.comp_assoc _ _ _ (zero_add m) (add_zero m) (by omega), mapExactFunctor_flip_natural,
        Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
        Ext.mk₀_comp_mk₀, ← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (fun x => Ext.comp _ (Ext.mk₀ ((B.obj D).map x)) _) (l.hom.naturality f))
    hlift hiso hd τ hτ hτs (fun j W => hτb (Φ.obj j) W) hσ hσs
    (fun i j => hσb (Φ.obj i) (Φ.obj j))
    (fun f => mapExactFunctor_flip_natural B c (Q.map f))
    (fun z h => by
      rw [ExtAction.mapExactFunctor_comp_functor Q (B.obj U) z,
        ExtAction.mapExactFunctor_comp_functor Q (B.obj D) z]
      exact mapExactFunctor_flip_comp_signed B c _ h)
    hcinj θ hfull u.hom γ he η hη

end LanglandsSatake

end
