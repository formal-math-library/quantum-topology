import Canon.Lemmas.FurtherNotions.OblomkovRozansky.MapCone
import Mathlib.CategoryTheory.Localization.OfQuotient

/-!
# The homotopy category of factorizations is a localization

The cylinder of a factorization is its sum with the cone of its identity.  Homotopic maps are the
two ends of a map from the cylinder, so the homotopy category is the localization of the category of
factorizations at the maps with an inverse up to homotopy.

## Main definitions

* `FurtherNotions.OblomkovRozansky.prodObj`: the sum of two factorizations.
* `FurtherNotions.OblomkovRozansky.cylinder`: the cylinder of a factorization.

## Main results

* `FurtherNotions.OblomkovRozansky.isLocalization_functor`: the homotopy category is a localization.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace FurtherTheory
open FurtherTheory.EquivariantSplitting
open FurtherTheory.Equation hiding map_smul

namespace FurtherNotions.OblomkovRozansky

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ}

section Prod

variable (X Y : MixedFactorization S F)

/-- The sum of two factorizations. -/
def prodObj : MixedFactorization S F :=
  cone (X := X) (Y := Y) 0 (isHomogeneous_zero 1) fun v => by
    rw [zero_act, zero_act, Y.total_zero, add_zero]

/-- The projection of a sum to the first part. -/
def prodFst : (prodObj X Y).carrier →ₗ[ℂ] X.carrier :=
  LinearMap.fst ℂ X.carrier Y.carrier

/-- The projection of a sum to the second part. -/
def prodSnd : (prodObj X Y).carrier →ₗ[ℂ] Y.carrier :=
  LinearMap.snd ℂ X.carrier Y.carrier

/-- The total operator of a sum acts on both parts. -/
theorem coe_cochainTotal_prodObj (m : S.cochains (prodObj X Y).carrier) :
    (cochainTotal (prodObj X Y) m).1 = fun T z =>
      ((cochainTotal X (valueC (prodFst X Y) m)).1 T z,
        (cochainTotal Y (valueC (prodSnd X Y) m)).1 T z) := by
  have h := totalOp_coneField (X := X) (Y := Y) (isHomogeneous_zero 1)
    (valueC (prodFst X Y) m).2 (valueC (prodSnd X Y) m).2
  rw [zero_act, zero_add] at h
  exact h

/-- The projection of a sum to the first part commutes with the total operators. -/
theorem fst_cochainTotal_prodObj (m : S.cochains (prodObj X Y).carrier) :
    valueC (prodFst X Y) (cochainTotal (prodObj X Y) m) = cochainTotal X (valueC (prodFst X Y) m) :=
  Subtype.ext (funext fun T => funext fun z =>
    congrArg Prod.fst (congrFun₂ (coe_cochainTotal_prodObj X Y m) T z))

/-- The projection of a sum to the second part commutes with the total operators. -/
theorem snd_cochainTotal_prodObj (m : S.cochains (prodObj X Y).carrier) :
    valueC (prodSnd X Y) (cochainTotal (prodObj X Y) m) = cochainTotal Y (valueC (prodSnd X Y) m) :=
  Subtype.ext (funext fun T => funext fun z =>
    congrArg Prod.snd (congrFun₂ (coe_cochainTotal_prodObj X Y m) T z))

end Prod

variable {X Y : MixedFactorization S F}

/-- The sign of the total degree is a map of degree `-1` to the shift. -/
theorem isFormMap_signC_shiftRep : IsFormMap ⊤ (-1) X.rep X.sign (shiftRep X)
    ((-1 : ℂ) ^ 1 • X.sign) (signC (S := S) X.sign) where
  map_ext a m := by
    rw [signC_extC, zpow_neg_one, inv_neg_one]
    module
  map_mul g m := (mulC_signC g m).symm
  map_sign m := by
    rw [signC_pow_smul, zpow_neg_one, inv_neg_one]
    module
  map_weight s _ m := by
    rw [weightC_shiftRep, signC_weightC X.sign_rep, zpow_neg_one,
      inv_smul_smul₀ (Units.ne_zero s.2.2.2)]

/-- The operator of the identity. -/
theorem cochainMap_id (m : S.cochains X.carrier) : cochainMap (𝟙 X) m = m :=
  Subtype.ext (act_idField X.sign_sign m.1)

variable (X) in
/-- The sum of a factorization with the cone of its identity. -/
abbrev cylinderObj : MixedFactorization S F := prodObj X (mapCone (𝟙 X))

/-- The part of a cochain in the factorization itself. -/
abbrev cylinderPart₀ : S.cochains (cylinderObj X).carrier →ₗ[ℂ] S.cochains X.carrier :=
  valueC (prodFst X (mapCone (𝟙 X)))

/-- The part of a cochain in the target of the cone. -/
abbrev cylinderPart₁ : S.cochains (cylinderObj X).carrier →ₗ[ℂ] S.cochains X.carrier :=
  valueC (coneSnd (𝟙 X) ∘ₗ prodSnd X (mapCone (𝟙 X)))

/-- The part of a cochain in the source of the cone. -/
abbrev cylinderShift : S.cochains (cylinderObj X).carrier →ₗ[ℂ] S.cochains X.carrier :=
  valueC (coneFst (𝟙 X) ∘ₗ prodSnd X (mapCone (𝟙 X)))

/-- The total operator of the cylinder, in the target of the cone. -/
theorem cylinderPart₁_cochainTotal (m : S.cochains (cylinderObj X).carrier) :
    cylinderPart₁ (cochainTotal (cylinderObj X) m) =
      signC X.sign (cylinderShift m) + cochainTotal X (cylinderPart₁ m) := by
  have h := congrArg (valueC (coneSnd (𝟙 X))) (snd_cochainTotal_prodObj X (mapCone (𝟙 X)) m)
  rw [snd_cochainTotal_mapCone, coneOperator, LinearMap.comp_apply, cochainMap_id] at h
  exact h

/-- The total operator of the cylinder, in the source of the cone. -/
theorem cylinderShift_cochainTotal (m : S.cochains (cylinderObj X).carrier) :
    cylinderShift (cochainTotal (cylinderObj X) m) = cochainTotal X (cylinderShift m) := by
  have h := congrArg (valueC (coneFst (𝟙 X))) (snd_cochainTotal_prodObj X (mapCone (𝟙 X)) m)
  rw [fst_cochainTotal_mapCone] at h
  exact h

theorem isFormMap_cylinderPart₀ : IsFormMap ⊤ 0 (cylinderObj X).rep (cylinderObj X).sign X.rep
    X.sign (cylinderPart₀ (S := S) (X := X)) :=
  isFormMap_valueC (fun _ _ => rfl) fun _ => rfl

theorem isFormMap_cylinderPart₁ : IsFormMap ⊤ 0 (cylinderObj X).rep (cylinderObj X).sign X.rep
    X.sign (cylinderPart₁ (S := S) (X := X)) :=
  isFormMap_valueC (fun _ _ => rfl) fun _ => rfl

theorem isFormMap_cylinderShift : IsFormMap ⊤ 0 (cylinderObj X).rep (cylinderObj X).sign
    (shiftRep X) ((-1 : ℂ) ^ 1 • X.sign) (cylinderShift (S := S) (X := X)) :=
  isFormMap_valueC (fun _ _ => rfl) fun _ => rfl

/-- A cochain with values in the cylinder is given by its three parts. -/
theorem cylinder_ext {m m' : S.cochains (cylinderObj X).carrier}
    (h₀ : cylinderPart₀ m = cylinderPart₀ m') (hs : cylinderShift m = cylinderShift m')
    (h₁ : cylinderPart₁ m = cylinderPart₁ m') : m = m' :=
  pair_ext h₀ (pair_ext hs h₁)

variable (X) in
/-- The linear map under an inclusion of a factorization in its cylinder. -/
abbrev cylinderInclMap (c : ℂ) : X.carrier →ₗ[ℂ] (cylinderObj X).carrier :=
  LinearMap.id.prod ((0 : X.carrier →ₗ[ℂ] X.carrier).prod (c • LinearMap.id))

theorem cylinderPart₁_incl (c : ℂ) (m : S.cochains X.carrier) :
    cylinderPart₁ (valueC (cylinderInclMap X c) m) = c • m :=
  rfl

theorem cylinderShift_incl (c : ℂ) (m : S.cochains X.carrier) :
    cylinderShift (valueC (cylinderInclMap X c) m) = 0 :=
  rfl

/-- The inclusions of a factorization in its cylinder, for `c = 0` and `c = 1`. -/
def cylinderIncl (c : ℂ) : X ⟶ cylinderObj X :=
  homOfCochainMap (valueC (cylinderInclMap X c))
    (isFormMap_valueC (fun h w => by
      refine Prod.ext rfl (Prod.ext (map_zero (shiftRep X h)).symm ?_)
      exact (LinearMap.map_smul (X.rep h) c w).symm) fun w => by
        refine Prod.ext rfl (Prod.ext (map_zero ((-1 : ℂ) ^ 1 • X.sign)).symm ?_)
        exact (LinearMap.map_smul X.sign c w).symm)
    fun m => by
      refine cylinder_ext ?_ ?_ ?_
      · rw [fst_cochainTotal_prodObj]
        rfl
      · rw [cylinderShift_cochainTotal]
        exact (map_zero (cochainTotal X)).symm
      · rw [cylinderPart₁_cochainTotal, cylinderPart₁_incl, cylinderShift_incl, cylinderPart₁_incl,
          map_zero, zero_add, LinearMap.map_smul]

variable (X) in
/-- The projection of the cylinder to the factorization. -/
def cylinderProj : cylinderObj X ⟶ X :=
  homOfCochainMap cylinderPart₀ isFormMap_cylinderPart₀
    (fst_cochainTotal_prodObj X (mapCone (𝟙 X)))

/-- The inclusions are sections of the projection. -/
theorem cylinderIncl_proj (c : ℂ) : cylinderIncl c ≫ cylinderProj X = 𝟙 X :=
  cochainMap_injective fun m => by
    rw [cochainMap_comp, cylinderProj, cochainMap_homOfCochainMap, cylinderIncl,
      cochainMap_homOfCochainMap, cochainMap_id]
    rfl

variable (X) in
/-- The **cylinder** of a factorization. -/
def cylinder : HomotopicalAlgebra.Precylinder X where
  I := cylinderObj X
  i₀ := cylinderIncl 0
  i₁ := cylinderIncl 1
  π := cylinderProj X
  i₀_π := cylinderIncl_proj 0
  i₁_π := cylinderIncl_proj 1

variable (X) in
/-- The contraction of the cone in the cylinder. -/
def cylinderContraction : Module.End ℂ (S.cochains (cylinderObj X).carrier) :=
  valueC ((0 : X.carrier →ₗ[ℂ] X.carrier).prod (LinearMap.id.prod
    (0 : X.carrier →ₗ[ℂ] X.carrier))) ∘ₗ signC X.sign ∘ₗ cylinderPart₁

theorem isFormMap_cylinderContraction : IsFormMap ⊤ (-1) (cylinderObj X).rep (cylinderObj X).sign
    (cylinderObj X).rep (cylinderObj X).sign (cylinderContraction (S := S) X) :=
  IsFormMap.comp (p := 0) (q := -1) (isFormMap_valueC (fun h w => by
      refine Prod.ext (map_zero (X.rep h)).symm (Prod.ext rfl ?_)
      exact (map_zero (X.rep h)).symm) fun w => by
      refine Prod.ext (map_zero X.sign).symm (Prod.ext rfl ?_)
      exact (map_zero X.sign).symm)
    (IsFormMap.comp (p := -1) (q := 0) isFormMap_signC_shiftRep isFormMap_cylinderPart₁)

/-- The projection of the cylinder is an isomorphism up to homotopy. -/
theorem isIso_cylinderProj :
    IsIso ((CategoryTheory.Quotient.functor EquivariantFactorization.homotopic).map
      (cylinderProj X)) := by
  let q : MixedFactorization S F ⥤ _ :=
    CategoryTheory.Quotient.functor EquivariantFactorization.homotopic
  refine ⟨q.map (cylinderIncl 0), ?_, ?_⟩
  · rw [← q.map_comp, ← q.map_id]
    refine (CategoryTheory.Quotient.sound _ ((homotopic_iff _ _).2 ⟨cylinderContraction X,
      isFormMap_cylinderContraction, fun m => ?_⟩)).symm
    have e₀ : ∀ m, cylinderPart₀ (cylinderContraction (S := S) X m) = 0 := fun _ => rfl
    have e₁ : ∀ m, cylinderPart₁ (cylinderContraction (S := S) X m) = 0 := fun _ => rfl
    have es : ∀ m, cylinderShift (cylinderContraction (S := S) X m) =
        signC X.sign (cylinderPart₁ m) := fun _ => rfl
    rw [cochainMap_id, cochainMap_comp, cylinderProj, cochainMap_homOfCochainMap, cylinderIncl,
      cochainMap_homOfCochainMap]
    refine cylinder_ext ?_ ?_ ?_
    · rw [map_add, fst_cochainTotal_prodObj, e₀, e₀, map_zero, add_zero, map_sub]
      exact sub_self _
    · rw [map_add, cylinderShift_cochainTotal, es, es, cylinderPart₁_cochainTotal, map_add,
        signC_signC X.sign_sign, cochainTotal_signC, map_sub, cylinderShift_incl]
      abel
    · rw [map_add, cylinderPart₁_cochainTotal, e₁, e₁, es, signC_signC X.sign_sign, map_sub,
        cylinderPart₁_incl, map_zero, zero_smul, sub_zero, add_zero, add_zero]
  · rw [← q.map_comp, ← q.map_id, cylinderIncl_proj]

/-- Homotopic maps are the two ends of a map from the cylinder. -/
theorem nonempty_leftHomotopy {f₀ f₁ : X ⟶ Y} (h : EquivariantFactorization.homotopic f₀ f₁) :
    Nonempty ((cylinder X).LeftHomotopy f₀ f₁) := by
  obtain ⟨h, hh, e⟩ := (homotopic_iff _ _).1 h
  let A : S.cochains (cylinderObj X).carrier →ₗ[ℂ] S.cochains Y.carrier :=
    cochainMap f₀ ∘ₗ cylinderPart₀ + (cochainMap f₁ + (-1 : ℂ) • cochainMap f₀) ∘ₗ cylinderPart₁ +
      (-1 : ℂ) • h ∘ₗ signC X.sign ∘ₗ cylinderShift
  have hA : IsFormMap ⊤ 0 (cylinderObj X).rep (cylinderObj X).sign Y.rep Y.sign A :=
    (((isFormMap_cochainMap f₀).comp isFormMap_cylinderPart₀).add
      (((isFormMap_cochainMap f₁).add ((isFormMap_cochainMap f₀).smul (-1))).comp
        isFormMap_cylinderPart₁)).add
      ((IsFormMap.comp (p := -1) (q := 1) hh
        (IsFormMap.comp (p := 1) (q := 0) isFormMap_signC isFormMap_cylinderShift)).smul (-1))
  have hA' : ∀ m, A (cochainTotal (cylinderObj X) m) = cochainTotal Y (A m) := fun m => by
    have e' := e (signC X.sign (cylinderShift m))
    rw [cochainTotal_signC, map_neg] at e'
    simp only [A, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      fst_cochainTotal_prodObj, cylinderPart₁_cochainTotal, cylinderShift_cochainTotal, map_add,
      LinearMap.map_smul, cochainMap_cochainTotal]
    linear_combination (norm := module) (-1 : ℂ) • e'
  have key : ∀ c m, cochainMap (cylinderIncl c ≫ homOfCochainMap A hA hA') m =
      cochainMap f₀ m + c • (cochainMap f₁ m - cochainMap f₀ m) := fun c m => by
    have e₀ : cylinderPart₀ (valueC (cylinderInclMap X c) m) = m := rfl
    rw [cochainMap_comp, cochainMap_homOfCochainMap, cylinderIncl, cochainMap_homOfCochainMap]
    simp only [A, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, e₀,
      cylinderPart₁_incl, cylinderShift_incl, map_zero, LinearMap.map_smul]
    module
  exact ⟨⟨homOfCochainMap A hA hA', cochainMap_injective fun m => (key 0 m).trans (by module),
    cochainMap_injective fun m => (key 1 m).trans (by module)⟩⟩

variable (S F) in
/-- **The homotopy category is the localization of the category of factorizations** at the maps with
an inverse up to homotopy. -/
theorem isLocalization_functor :
    (CategoryTheory.Quotient.functor (EquivariantFactorization.homotopic
      (S := S) (F := F) (split := false))).IsLocalization
        ((MorphismProperty.isomorphisms _).inverseImage (CategoryTheory.Quotient.functor
          (EquivariantFactorization.homotopic (S := S) (F := F) (split := false)))) :=
  CategoryTheory.Quotient.isLocalization_functor _ _ (fun _ _ _ hf => hf) fun X _ _ _ h =>
    ⟨cylinder X, (nonempty_leftHomotopy h).some, isIso_cylinderProj⟩

end FurtherNotions.OblomkovRozansky

end
