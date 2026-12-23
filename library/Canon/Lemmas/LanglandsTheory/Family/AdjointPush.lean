import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.InfinityCat.Operators.MonoidalFunctor
import Canon.Lemmas.InfinityCat.Operators.Operations
import Canon.Lemmas.LanglandsSpectral.HK.Family.UniversalOver

/-!
# Universal arrows of tuples from universal arrows of colours

Let a map of categories of operators have a universal arrow out of every object over `{*, 1}`.
Then every tuple has, over every map to `{*, 1}`, an arrow to a value of the map that is universal
over each map of pointed sets that hits every point.  Universality passes along isomorphisms of
functors over identities and along fully faithful functors at the source.

## Main results

* `LanglandsTheory.exists_isUniversalOver_of_colourFunctor`
* `LanglandsTheory.isUniversalOver_comp_natIso`, `LanglandsTheory.isUniversalOver_precomp`
-/

universe w

open CategoryTheory InfinityCat InfinityCat.Operators LanglandsSpectral

namespace LanglandsTheory

section Transfer

variable {C C' C'' D : Type*} [Category* C] [Category* C'] [Category* C''] [Category* D]
  {P : C ⥤ D} {P' : C' ⥤ D} {R R' : C' ⥤ C} {a b c : D} {φ : a ⟶ b} {ψ : b ⟶ c} {x : C} {y : C'}
  {θ : x ⟶ R.obj y}

/-- An isomorphism of functors over identities keeps universal arrows. -/
theorem isUniversalOver_comp_natIso (τ : R ≅ R')
    (hτ : ∀ Z, ∃ e, P.map (τ.hom.app Z) = eqToHom e) (hθ : IsUniversalOver P P' R φ ψ θ) :
    IsUniversalOver P P' R' φ ψ (θ ≫ τ.hom.app y) := by
  intro W g hg
  obtain ⟨e, he⟩ := hτ W
  have hg' : P.IsHomLift (φ ≫ ψ) (g ≫ τ.inv.app W) := by
    refine IsHomLift.of_fac' P _ _ (IsHomLift.domain_eq P (φ ≫ ψ) g)
      (e.trans (IsHomLift.codomain_eq P (φ ≫ ψ) g)) ?_
    have : P.map (τ.inv.app W) = eqToHom e.symm := by
      rw [← cancel_epi (P.map (τ.hom.app W)), ← P.map_comp, Iso.hom_inv_id_app, P.map_id, he]
      simp
    rw [P.map_comp, this, IsHomLift.fac' P (φ ≫ ψ) g]
    simp
  obtain ⟨f, ⟨hf, hfg⟩, huniq⟩ := hθ (g ≫ τ.inv.app W) hg'
  refine ⟨f, ⟨hf, ?_⟩, fun f' hf' => huniq f' ⟨hf'.1, ?_⟩⟩
  · rw [Category.assoc, ← τ.hom.naturality, ← Category.assoc, hfg]
    simp
  · rw [← cancel_mono (τ.hom.app W), Category.assoc, τ.hom.naturality, ← Category.assoc, hf'.2]
    simp

/-- A fully faithful functor over the base at the source keeps universal arrows. -/
theorem isUniversalOver_precomp {P'' : C'' ⥤ D} (E : C'' ⥤ C') [E.Full] [E.Faithful]
    (hE : E ⋙ P' = P'') {z : C''} {θ : x ⟶ R.obj (E.obj z)}
    (hθ : IsUniversalOver P P' R φ ψ θ) : IsUniversalOver P P'' (E ⋙ R) φ ψ θ := by
  subst hE
  intro W g hg
  obtain ⟨f, ⟨hf, hfg⟩, huniq⟩ := hθ g hg
  obtain ⟨f, rfl⟩ := E.map_surjective f
  refine ⟨f, ⟨?_, hfg⟩, fun f' hf' => E.map_injective (huniq _ ⟨?_, hf'.2⟩)⟩
  · exact IsHomLift.of_fac (E ⋙ P') _ _ (IsHomLift.domain_eq P' ψ (E.map f))
      (IsHomLift.codomain_eq P' ψ (E.map f)) (IsHomLift.fac P' ψ (E.map f))
  · have := hf'.1
    exact IsHomLift.of_fac P' _ _ (IsHomLift.domain_eq (E ⋙ P') ψ f')
      (IsHomLift.codomain_eq (E ⋙ P') ψ f') (IsHomLift.fac (E ⋙ P') ψ f')

/-- An arrow over a map of the base whose image lies over it. -/
theorem isHomLift_of_map {E : C' ⥤ C} (hE : E ⋙ P = P') {y' : C'} {f : y ⟶ y'}
    (h : P.IsHomLift φ (E.map f)) : P'.IsHomLift φ f := by
  subst hE
  exact IsHomLift.of_fac (E ⋙ P) _ _ (IsHomLift.domain_eq P φ (E.map f))
    (IsHomLift.codomain_eq P φ (E.map f)) (IsHomLift.fac P φ (E.map f))

section Square

variable {C₁ C₁' : Type*} [Category* C₁] [Category* C₁'] {P₁ : C₁ ⥤ D} {P₁' : C₁' ⥤ D}
  {R₁ : C₁' ⥤ C₁} (EI : C ⥤ C₁) (EJ : C' ⥤ C₁') [EI.Full] [EI.Faithful] [EJ.Full] [EJ.Faithful]

/-- Universal arrows pass through a square of functors over the base whose vertical sides are fully
faithful, the right one surjective on objects, and along an isomorphism over identities. -/
theorem exists_isUniversalOver_of_square (hI : EI ⋙ P₁ = P) (hJ : EJ ⋙ P₁' = P')
    (hsq : R ⋙ EI = EJ ⋙ R₁) (hJs : ∀ y, ∃ z, EJ.obj z = y) (τ : R ≅ R')
    (hτ : ∀ Z, ∃ e, P.map (τ.hom.app Z) = eqToHom e) {S : ∀ ⦃m : D⦄, (b ⟶ m) → Prop}
    (h : ∃ (y : C₁') (θ : EI.obj x ⟶ R₁.obj y), P₁'.obj y = b ∧ P₁.IsHomLift φ θ ∧
      ∀ ⦃m : D⦄ (ψ : b ⟶ m), S ψ → IsUniversalOver P₁ P₁' R₁ φ ψ θ) :
    ∃ (y : C') (θ : x ⟶ R'.obj y), P'.obj y = b ∧ P.IsHomLift φ θ ∧
      ∀ ⦃m : D⦄ (ψ : b ⟶ m), S ψ → IsUniversalOver P P' R' φ ψ θ := by
  obtain ⟨y₁, θ₁, hy₁, hθ₁, hu₁⟩ := h
  obtain ⟨y, rfl⟩ := hJs y₁
  obtain ⟨θ, hθ⟩ := EI.map_surjective (θ₁ ≫ eqToHom (Functor.congr_obj hsq y).symm)
  have hlift : P.IsHomLift φ θ := by
    refine isHomLift_of_map hI ?_
    rw [hθ]
    infer_instance
  obtain ⟨e, he⟩ := hτ y
  refine ⟨y, θ ≫ τ.hom.app y, (Functor.congr_obj hJ y).symm.trans hy₁, ?_, fun m ψ hψ => ?_⟩
  · refine IsHomLift.of_fac' _ _ _ (IsHomLift.domain_eq P φ θ)
      (e.symm.trans (IsHomLift.codomain_eq P φ θ)) ?_
    rw [P.map_comp, IsHomLift.fac' P φ θ, he]
    simp
  refine isUniversalOver_comp_natIso τ hτ ?_
  have hq : IsUniversalOver P₁ P' (R ⋙ EI) φ ψ (EI.map θ) := by
    have key : ∀ {F : C' ⥤ C₁} (θ' : EI.obj x ⟶ F.obj y), F = EJ ⋙ R₁ → θ' ≍ θ₁ →
        IsUniversalOver P₁ P' F φ ψ θ' := by
      rintro F θ' rfl h'
      rw [eq_of_heq h']
      exact isUniversalOver_precomp EJ hJ (hu₁ ψ hψ)
    refine key _ hsq ?_
    rw [hθ]
    exact comp_eqToHom_heq _ _
  exact (IsUniversalOver.map_iff hI).1 hq

end Square

end Transfer

variable {E E' : Type*} [Category* E] [Category* E'] {P : E ⥤ FinPtd.{w}} {Q : E' ⥤ FinPtd.{w}}
  (hP : IsOperatorCategory P) (hQ : IsOperatorCategory Q)

include hP in
/-- Arrows into an object over no point are determined by their source. -/
theorem hom_ext_of_obj_eq_zero {W : E} (hW : P.obj W = FinPtd.of 0) {a : E} (h h' : a ⟶ W) :
    h = h' :=
  (show IsOperatorTuple P (x := fun i : Fin 0 => i.elim0) (fun i => i.elim0) from
    fun i => i.elim0).hom_ext hP hW fun i => i.elim0

include hP in
/-- An object over no point receives an arrow over every map to no point. -/
theorem exists_isHomLift_of_obj_eq_zero {W : E} (hW : P.obj W = FinPtd.of 0) {a : E}
    {b : FinPtd.{w}} (ha : P.obj a = b) (χ : b ⟶ FinPtd.of 0) :
    ∃ f : a ⟶ W, P.IsHomLift χ f := by
  obtain ⟨f, ⟨hf, -⟩, -⟩ := hP.existsUnique_components (x := fun i : Fin 0 => i.elim0)
    (fun i => i.elim0) hW (fun i => i.elim0) a (eqToHom ha ≫ χ) (fun i => i.elim0) fun i => i.elim0
  refine ⟨f, IsHomLift.of_fac' P χ f ha hW ?_⟩
  rw [IsHomLift.fac' P (eqToHom ha ≫ χ) f]
  simp

include hP hQ in
/-- **A universal arrow out of a tuple**: the coCartesian arrow to the tensor product followed by
its universal arrow. -/
theorem exists_isUniversalOver_of_colourFunctor (R : OperatorMap Q P)
    (hR : ∀ X : Colour P, ∃ (Y : Colour Q) (Θ : X ⟶ R.colour Y),
      (colourFunctor hQ hP R).IsUniversalArrowTo (N := Y) Θ)
    {a b : FinPtd.{w}} (φ : a ⟶ b) (hb : b = FinPtd.of 1) {x : E} (hx : P.obj x = a) :
    ∃ (y : E') (θ : x ⟶ R.functor.obj y), Q.obj y = b ∧ P.IsHomLift φ θ ∧
      ∀ ⦃m : FinPtd.{w}⦄ (ψ : b ⟶ m), (∀ i, ∃ j, ψ j = some i) →
        IsUniversalOver P Q R.functor φ ψ θ := by
  subst hb hx
  obtain ⟨X₀, u, hu⟩ := hP.exists_lift x φ
  have := hu.toIsHomLift
  let X : Colour P := ⟨X₀, IsHomLift.codomain_eq P φ u⟩
  obtain ⟨Y, Θ, hΘ⟩ := hR X
  have : P.IsHomLift (𝟙 (FinPtd.of.{w} 1)) Θ.1 := Θ.2
  have hθ : P.IsHomLift φ (u ≫ Θ.1) := by
    simpa using (inferInstance : P.IsHomLift (φ ≫ 𝟙 _) (u ≫ Θ.1))
  refine ⟨Y.1, u ≫ Θ.1, Y.2, hθ, ?_⟩
  rintro ⟨m⟩ ψ hψ
  have hm : ∀ i i' : Fin m, i = i' := fun i i' => by
    obtain ⟨j, hj⟩ := hψ i
    obtain ⟨j', hj'⟩ := hψ i'
    obtain rfl : j = j' := Subsingleton.elim (α := Fin 1) _ _
    exact Option.some_injective _ (hj.symm.trans hj')
  intro W g hg
  have hW : P.obj (R.functor.obj W) = FinPtd.of m := IsHomLift.codomain_eq P (φ ≫ ψ) g
  have hW' : Q.obj W = FinPtd.of m := (R.obj_eq W).symm.trans hW
  match m, hm with
  | 0, _ =>
    obtain ⟨f, hf⟩ := exists_isHomLift_of_obj_eq_zero hQ hW' Y.2 ψ
    exact ⟨f, ⟨hf, hom_ext_of_obj_eq_zero hP hW _ _⟩,
      fun f' _ => hom_ext_of_obj_eq_zero hQ hW' _ _⟩
  | 1, _ =>
    obtain rfl : ψ = 𝟙 _ := funext fun (j : Fin 1) => by
      obtain ⟨j', hj'⟩ := hψ 0
      obtain rfl : j' = j := Subsingleton.elim (α := Fin 1) _ _
      exact hj'.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
    let W' : Colour Q := ⟨W, hW'⟩
    rw [Category.comp_id] at hg
    have := hg
    obtain ⟨k, ⟨hk, hkg⟩, -⟩ := Functor.IsStronglyCocartesian.universal_property P φ u
      (𝟙 (FinPtd.of.{w} 1)) φ (Category.comp_id φ).symm g
    obtain ⟨f, hf⟩ := (hΘ W').2 ⟨k, hk⟩
    refine ⟨f.1, ⟨f.2, ?_⟩, fun f' hf' => ?_⟩
    · rw [Category.assoc]
      exact (congrArg (fun v : X ⟶ R.colour W' => u ≫ v.1) hf).trans hkg
    · refine congrArg Subtype.val ((hΘ W').1 (a₁ := ⟨f', hf'.1⟩) (a₂ := f) ?_)
      refine colourHom_ext (isUniversalArrow_of_isStronglyCocartesian hu) ?_
      refine ((Category.assoc _ _ _).symm.trans hf'.2).trans ?_
      exact (hkg.symm.trans (congrArg (fun v : X ⟶ R.colour W' => u ≫ v.1) hf).symm)
  | n + 2, hm => exact absurd (hm 0 1) (by simp)

end LanglandsTheory
