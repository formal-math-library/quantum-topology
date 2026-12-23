import Canon.Lemmas.LanglandsSpectral.RK1.CurveClasses.InverseImageForms
import Canon.Lemmas.LanglandsSpectral.RK1.CurveClasses.Proofs.LocalisedHoms

/-!
# The forms of classes in a localisation of complexes over the operators

A class from an object isomorphic to the functions to one isomorphic to the functions shifted by
one is represented by a form, unique up to derivatives.  When the horizontal functions are the
constants another choice of the two isomorphisms multiplies the forms by a non-zero constant, and
a functor that is inverse image on the resolution pulls forms back by the chain rule.

Original citation: Hotta, Takeuchi, Tanisaki, D-modules, perverse sheaves, and representation theory.
See more: Schnell, Algebraic D-modules, Lecture 17 (Spencer complex), Example 17.7.

## Main definitions

* `LanglandsSpectral.CurveClasses.IsClassForm`: the form represents the class.

## Main results

* `exists_isClassForm`, `IsClassForm.eq_zero_iff`, `IsClassForm.sub`
* `exists_scalar_isClassForm`: change of the isomorphisms;
* `exists_isClassForm_pullback`: inverse images.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat InfinityFoundations
open DerivedGeometry DerivedGeometry.SmoothCrystals ComplexShape
open SSet.Truncated (mapHomotopyCategory)

namespace LanglandsSpectral.CurveClasses

attribute [local instance] functionsModule

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R]
  (c : CoordinateSystem k R (Fin 1))

section Basic

variable {D : Type*} [Category* D]
  (H : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ ⥤ D) {O N : D}
  (a₀ : O ≅ H.obj (functionsAt k R 0)) (a₁ : N ≅ H.obj (functionsAt k R (-1)))

/-- The form `ω` represents the class `e` through the isomorphisms with the functions. -/
def IsClassForm (e : O ⟶ N) (ω : R) : Prop :=
  H.map (augmentationAt c rel_neg_one_zero) ≫ a₀.inv ≫ e ≫ a₁.hom = H.map (formMap c ω)

/-- The form of a difference is the difference of the forms. -/
theorem IsClassForm.sub [Preadditive D] [H.Additive] {e e' : O ⟶ N} {ω ω' : R}
    (h : IsClassForm c H a₀ a₁ e ω) (h' : IsClassForm c H a₀ a₁ e' ω') :
    IsClassForm c H a₀ a₁ (e - e') (ω - ω') := by
  have hsub : formMap c (ω - ω') = formMap c ω - formMap c ω' :=
    eq_sub_of_add_eq (by rw [← formMap_add, sub_add_cancel])
  simp only [IsClassForm, Preadditive.sub_comp, Preadditive.comp_sub, hsub, Functor.map_sub]
  exact congrArg₂ (· - ·) h h'

omit [CharZero k] in
/-- An endomorphism of the functions is multiplication by its value at one, a horizontal
function. -/
theorem horizontal_of_endomorphism [CharZero k] (φ : functionsObj k R ⟶ functionsObj k R) :
    c.deriv 0 (φ.hom (1 : R)) = 0 ∧ ∀ f : R, φ.hom f = f * φ.hom (1 : R) := by
  refine ⟨?_, fun f => ?_⟩
  · rw [← op_smul c (φ.hom (1 : R)), ← map_smul]
    exact (congrArg φ.hom (op_smul_one c)).trans (map_zero _)
  · rw [← coeff_smul c f (φ.hom (1 : R)), ← map_smul]
    exact congrArg φ.hom ((coeff_smul c f (1 : R)).trans (mul_one f)).symm

variable (hker : ∀ v : R, c.deriv 0 v = 0 → ∃ l : k, algebraMap k R l = v)

include hker in
/-- When the horizontal functions are constants, the automorphisms of the functions are non-zero
constants. -/
theorem exists_eq_smul_id [Nontrivial R] (φ : functionsObj k R ≅ functionsObj k R) :
    ∃ l : k, l ≠ 0 ∧ φ.hom = l • 𝟙 (functionsObj k R) := by
  obtain ⟨hd, hmul⟩ := horizontal_of_endomorphism c φ.hom
  obtain ⟨l, hl⟩ := hker _ hd
  refine ⟨l, fun h0 => ?_, ModuleCat.hom_ext (LinearMap.ext fun f => ?_)⟩
  · have h1 : φ.hom.hom (1 : R) = 0 := by rw [← hl, h0, map_zero]
    have h2 : φ.inv.hom (φ.hom.hom (1 : R)) = (1 : R) := congr($(φ.hom_inv_id) (1 : R))
    exact one_ne_zero (h2.symm.trans ((congrArg _ h1).trans (map_zero _)))
  · change φ.hom.hom f = algebraMap k (differentialOperators k R) l • f
    rw [hmul, ← hl, mul_comm, ← Algebra.smul_def]
    rfl

end Basic

section Pullback

variable [Algebra.Smooth k R] {S : Type u} [CommRing S] [Algebra k S] [Algebra R S]
  [IsScalarTower k R S] (c' : CoordinateSystem k S (Fin 1))
  {D D' : Type*} [Category* D] [Category* D']
  {H : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ ⥤ D}
  {H' : CochainComplex (ModuleCat.{u} (differentialOperators k S)) ℤ ⥤ D'} {F : D ⥤ D'}
  (hinv : ∀ {X Y : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ} (f : X ⟶ Y),
    QuasiIso f → IsIso (H.map f))
  (hinv' : ∀ {X Y : CochainComplex (ModuleCat.{u} (differentialOperators k S)) ℤ} (f : X ⟶ Y),
    QuasiIso f → IsIso (H'.map f))
  (τ : H ⋙ F ⟶ pullComplexes k R S ⋙ H') (hτ : ∀ K, K.IsKProjective → IsIso (τ.app K))

include c hinv hinv' hτ in
/-- The comparison is an isomorphism at the functions in each degree. -/
theorem isIso_app_functionsAt (n : ℤ) : IsIso (τ.app (functionsAt k R n)) := by
  have h : (up ℤ).Rel (n - 1) n := by simp
  have := isKProjective_resolutionAt c h
  have := hτ _ this
  have := hinv _ (quasiIso_augmentationAt c h)
  have := hinv' _ (quasiIso_map_augmentationAt (S := S) c h)
  have : IsIso (τ.app (resolutionAt c h) ≫
      (pullComplexes k R S ⋙ H').map (augmentationAt c h)) :=
    IsIso.comp_isIso' inferInstance this
  rw [← τ.naturality] at this
  have : IsIso ((H ⋙ F).map (augmentationAt c h)) :=
    inferInstanceAs (IsIso (F.map (H.map (augmentationAt c h))))
  exact IsIso.of_isIso_comp_left ((H ⋙ F).map (augmentationAt c h)) _

include hinv hinv' hτ in
/-- **Forms of inverse images are the pullbacks of forms.** -/
theorem exists_isClassForm_pullback {O N : D} (a₀ : O ≅ H.obj (functionsAt k R 0))
    (a₁ : N ≅ H.obj (functionsAt k R (-1))) {O' N' : D'} (q₀ : O' ≅ F.obj O)
    (q₁ : F.obj N ≅ N') :
    ∃ (b₀ : O' ≅ H'.obj (functionsAt k S 0)) (b₁ : N' ≅ H'.obj (functionsAt k S (-1))),
      ∀ e ω, IsClassForm c H a₀ a₁ e ω →
        IsClassForm c' H' b₀ b₁ (q₀.hom ≫ F.map e ≫ q₁.hom)
          (coordinateSlope c c' * algebraMap R S ω) := by
  have := isIso_app_functionsAt c hinv hinv' τ hτ 0
  have := isIso_app_functionsAt c hinv hinv' τ hτ (-1)
  let u : ∀ n, IsIso (τ.app (functionsAt k R n)) → (F.obj (H.obj (functionsAt k R n)) ≅
      H'.obj (functionsAt k S n)) := fun n _ =>
    asIso (τ.app (functionsAt k R n)) ≪≫ H'.mapIso (functionsAtPullback n)
  let b₀ := q₀ ≪≫ F.mapIso a₀ ≪≫ u 0 inferInstance
  let b₁ := q₁.symm ≪≫ F.mapIso a₁ ≪≫ u (-1) inferInstance
  refine ⟨b₀, b₁, fun e ω h => ?_⟩
  have hm : (τ.app (resolution c) ≫ H'.map ((pullComplexes k R S).map
      (augmentationAt c rel_neg_one_zero))) ≫ inv (τ.app (functionsAt k R 0)) =
      F.map (H.map (augmentationAt c rel_neg_one_zero)) :=
    (IsIso.comp_inv_eq _).2 (τ.naturality _).symm
  have hn : F.map (H.map (formMap c ω)) ≫ τ.app (functionsAt k R (-1)) =
      τ.app (resolution c) ≫ H'.map ((pullComplexes k R S).map (formMap c ω)) :=
    τ.naturality _
  have := hτ _ (isKProjective_resolutionAt c rel_neg_one_zero)
  rw [IsClassForm] at h
  rw [IsClassForm, ← chainRule_comp_augmentation c c', ← chainRule_comp_formMap c c',
    Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp]
  simp only [b₀, b₁, u, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Functor.mapIso_hom, Functor.mapIso_inv, asIso_hom, asIso_inv, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp]
  have hm' : H'.map ((pullComplexes k R S).map (augmentationAt c rel_neg_one_zero)) ≫
      inv (τ.app (functionsAt k R 0)) =
      inv (τ.app (resolution c)) ≫ F.map (H.map (augmentationAt c rel_neg_one_zero)) := by
    rw [← hm]
    simp
  simp only [Functor.map_comp, Category.assoc] at hm' ⊢
  rw [reassoc_of% hm']
  refine congrArg (H'.map (chainRule c c' rel_neg_one_zero) ≫ ·) ?_
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    Category.assoc, Category.assoc, h, reassoc_of% hn]
  simp

end Pullback

variable {C : SSet.{u + 1}} [Quasicategory C]
  {L : nerve (CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) ⟶ C}
  (hL : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso
    (ModuleCat.{u} (differentialOperators k R)) (up ℤ))) L)
  [Preadditive (hoFunctor.obj C)]
  {H : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ ⥤ hoFunctor.obj C}
  (hH : nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L) = H)
  {O N : hoFunctor.obj C}
  (a₀ : O ≅ H.obj (functionsAt k R 0)) (a₁ : N ≅ H.obj (functionsAt k R (-1)))

include hL hH in
/-- **Every class has a form.** -/
theorem exists_isClassForm (e : O ⟶ N) : ∃ ω, IsClassForm c H a₀ a₁ e ω := by
  have := isKProjective_resolutionAt c rel_neg_one_zero
  obtain ⟨φ, hφ⟩ := exists_map_eq_of_isKProjective hL hH
    (H.map (augmentationAt c rel_neg_one_zero) ≫ a₀.inv ≫ e ≫ a₁.hom)
  obtain ⟨ω, rfl⟩ := exists_formMap_eq c φ
  exact ⟨ω, hφ.symm⟩

include hL hH in
/-- **A class is zero exactly when its form is a derivative.** -/
theorem IsClassForm.eq_zero_iff {e : O ⟶ N} {ω : R} (h : IsClassForm c H a₀ a₁ e ω) :
    e = 0 ↔ ∃ g, c.deriv 0 g = ω := by
  have := isKProjective_resolutionAt c rel_neg_one_zero
  have := additive_of_isLocalizationAt hL hH
  have := quasiIso_augmentationAt c rel_neg_one_zero
  have := isIso_map_of_quasiIso hL hH (augmentationAt c rel_neg_one_zero)
  rw [← nonempty_homotopy_formMap_zero_iff c ω, ← map_eq_map_iff_of_isKProjective hL hH,
    H.map_zero, ← h, ← cancel_epi a₀.inv, comp_zero, ← cancel_mono a₁.hom, zero_comp,
    ← cancel_epi (H.map (augmentationAt c rel_neg_one_zero)), comp_zero, Category.assoc]

variable (hker : ∀ v : R, c.deriv 0 v = 0 → ∃ l : k, algebraMap k R l = v)

include hL hH hker in
/-- **Another choice of the isomorphisms multiplies forms by a non-zero constant.** -/
theorem exists_scalar_isClassForm [Nontrivial R] (b₀ : O ≅ H.obj (functionsAt k R 0))
    (b₁ : N ≅ H.obj (functionsAt k R (-1))) :
    ∃ l : k, l ≠ 0 ∧ ∀ e ω, IsClassForm c H a₀ a₁ e ω → IsClassForm c H b₀ b₁ e (l • ω) := by
  have hsingle : ∀ (n : ℤ) (u : H.obj (functionsAt k R n) ≅ H.obj (functionsAt k R n)),
      ∃ l : k, l ≠ 0 ∧
        H.map ((HomologicalComplex.single _ (up ℤ) n).map (l • 𝟙 (functionsObj k R))) = u.hom := by
    intro n u
    obtain ⟨φ, hφ⟩ := exists_map_single_eq hL hH n u.hom
    obtain ⟨ψ, hψ⟩ := exists_map_single_eq hL hH n u.inv
    let θ : functionsObj k R ≅ functionsObj k R :=
      { hom := φ
        inv := ψ
        hom_inv_id := map_single_injective hL hH n (by
          rw [Functor.map_comp, Functor.map_comp, hφ, hψ, u.hom_inv_id,
              CategoryTheory.Functor.map_id,
            CategoryTheory.Functor.map_id])
        inv_hom_id := map_single_injective hL hH n (by
          rw [Functor.map_comp, Functor.map_comp, hφ, hψ, u.inv_hom_id,
              CategoryTheory.Functor.map_id,
            CategoryTheory.Functor.map_id]) }
    obtain ⟨l, hl, hθ⟩ := exists_eq_smul_id c hker θ
    exact ⟨l, hl, hθ ▸ hφ⟩
  obtain ⟨s, hs, hu₀⟩ := hsingle 0 (b₀.symm ≪≫ a₀)
  obtain ⟨t, ht, hu₁⟩ := hsingle (-1) (a₁.symm ≪≫ b₁)
  refine ⟨s * t, mul_ne_zero hs ht, fun e ω h => ?_⟩
  have haug : (s • 𝟙 (resolution c)) ≫ augmentationAt c rel_neg_one_zero =
      augmentationAt c rel_neg_one_zero ≫
        (HomologicalComplex.single _ (up ℤ) 0).map (s • 𝟙 (functionsObj k R)) := by
    refine HomologicalComplex.to_single_hom_ext ?_
    simp [HomologicalComplex.single_map_f_self]
  have hform : (s • 𝟙 (resolution c)) ≫ formMap c ω ≫
      (HomologicalComplex.single _ (up ℤ) (-1)).map (t • 𝟙 (functionsObj k R)) =
        formMap c ((s * t) • ω) := by
    refine HomologicalComplex.to_single_hom_ext ?_
    have he : s • t • evalAt (k := k) ω = evalAt ((s * t) • ω) := operators_hom_ext (by
      rw [evalAt_apply_one, mul_smul]
      change algebraMap k (differentialOperators k R) s •
        algebraMap k (differentialOperators k R) t •
          (evalAt (k := k) ω).hom (1 : differentialOperators k R) = _
      rw [evalAt_apply_one]
      rfl)
    simp [HomologicalComplex.single_map_f_self, formMap_f, ← he]
  have haug' := congrArg H.map haug
  rw [H.map_comp, H.map_comp, hu₀] at haug'
  rw [IsClassForm] at h ⊢
  rw [← hform, H.map_comp, H.map_comp, ← h, hu₁]
  simp only [Category.assoc]
  rw [reassoc_of% haug']
  simp

end LanglandsSpectral.CurveClasses

end
