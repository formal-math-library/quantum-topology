import Canon.Lemmas.GeometricCanonicalBasis.Comparison.ConstantResolution
import Canon.Lemmas.GeometricCanonicalBasis.Comparison.SheafExact
import Canon.FurtherNotions.GeometricCanonicalBasis.AdicSheaf

/-!
# The constant sheaf and Tate modules of units

The sections of the constant sheaf `ℚ̄_ℓ` over an affine scheme over an algebraically closed field
are the Tate module of the units with coefficients in `ℚ̄_ℓ`, after the choice of a basis of the
Tate module of the units of the field.

## Main definitions

* `unitsToFunctions`: the functions that belong to the elements of the Tate module of the units.
* `constantSheafHom`: the map from the sheaf of the Tate modules of the units to the constant sheaf.

## Main results

* `unitsToFunctions_map`: the functions are natural in the scheme.
* `isIso_constantSheafHom`: the sheaf of the Tate modules of the units is the constant sheaf.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry AddCommGroup TensorProduct
  StatementNotions.EtaleCohomology

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {ℓ : ℕ} [Fact ℓ.Prime]

section

variable {U : Type*} [TopologicalSpace U]

/-- The functions that belong to the elements of the tensor product are sections of the constant
sheaf. -/
theorem exists_mem_adicFunctions (t : C(U, ℤ_[ℓ]) ⊗[ℤ_[ℓ]] PadicAlgCl ℓ) :
    ∃ f ∈ adicFunctions ℓ U, ⇑f = tensorToFunction ℓ U t := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, zero_mem _, by rw [map_zero]; rfl⟩
  | add t t' h h' =>
    obtain ⟨f, hf, h⟩ := h
    obtain ⟨f', hf', h'⟩ := h'
    exact ⟨f + f', add_mem hf hf', by rw [map_add, ← h, ← h']; rfl⟩
  | tmul g a =>
    exact ⟨⟨fun x ↦ (g x : ℚ_[ℓ]) • a, (continuous_subtype_val.comp g.continuous).smul
      continuous_const⟩, fun x ↦ ⟨IntermediateField.adjoin ℚ_[ℓ] {a},
        IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a),
        .of_forall fun y ↦ IntermediateField.smul_mem _
          (IntermediateField.mem_adjoin_simple_self _ a)⟩, rfl⟩

end

section Scheme

variable {k : Type u} [Field k] {x : tateModule (Additive kˣ) (ℓ : ℤ)}
  (hx : ∀ n, addOrderOf (x.1 n) = ℓ ^ n) {T : Scheme.{u}} (q : T ⟶ Spec (.of k))

/-- The functions on a scheme over `k` are a `k`-algebra. -/
@[implicit_reducible]
def functionsAlgebra : Algebra k Γ(T, ⊤) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ q.appTop).hom.toAlgebra

/-- The sections of the constant sheaf that belong to the elements of the Tate module of the
units. -/
def unitsToFunctions :
    (tateModule (Additive Γ(T, ⊤)ˣ) (ℓ : ℤ)) ⊗[ℤ_[ℓ]] PadicAlgCl ℓ →+ adicFunctions ℓ T :=
  letI := functionsAlgebra q
  have h (t : tateModule (Additive Γ(T, ⊤)ˣ) (ℓ : ℤ) ⊗[ℤ_[ℓ]] PadicAlgCl ℓ) :=
    exists_mem_adicFunctions ((tateUnitsEquiv hx).rTensor _ t)
  AddMonoidHom.mk' (fun t ↦ ⟨(h t).choose.comp T.toSpecΓ.base.hom,
    comp_mem_adicFunctions (h t).choose_spec.1 _⟩) fun t t' ↦ by
      ext P
      have h' (t) := congrFun (h t).choose_spec.2 (T.toSpecΓ P)
      refine (h' _).trans (Eq.trans ?_ (congr_arg₂ (· + ·) (h' t) (h' t')).symm)
      rw [map_add, map_add]
      rfl

/-- The value at a point of the function that belongs to an element of the rational Tate module of
the units. -/
theorem unitsToFunctions_apply
    (t : tateModule (Additive Γ(T, ⊤)ˣ) (ℓ : ℤ) ⊗[ℤ_[ℓ]] PadicAlgCl ℓ) (P : T) :
    letI := functionsAlgebra q
    (unitsToFunctions hx q t).1 P = rationalValues hx t (T.toSpecΓ P) :=
  letI := functionsAlgebra q
  congrFun (exists_mem_adicFunctions ((tateUnitsEquiv hx).rTensor _ t)).choose_spec.2 _

/-- Morphisms of schemes over `k` and functions. -/
theorem unitsToFunctions_map {T' : Scheme.{u}} (f : T' ⟶ T)
    (t : tateModule (Additive Γ(T, ⊤)ˣ) (ℓ : ℤ) ⊗[ℤ_[ℓ]] PadicAlgCl ℓ) :
    (unitsToFunctions hx (f ≫ q)
      ((tateMap ℓ (unitsMap f.appTop.hom)).rTensor (PadicAlgCl ℓ) t)).1 =
        (unitsToFunctions hx q t).1.comp f.base.hom := by
  let := functionsAlgebra q
  let := functionsAlgebra (f ≫ q)
  let f' : Γ(T, ⊤) →ₐ[k] Γ(T', ⊤) := { f.appTop.hom with
    commutes' r := by
      refine (ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop f q) _).symm }
  ext P
  refine (unitsToFunctions_apply hx _ _ P).trans ?_
  refine (congrFun (rationalValues_map hx f' t) _).trans ?_
  refine Eq.trans ?_ (unitsToFunctions_apply hx q t (f P)).symm
  exact congr_arg (fun g : T' ⟶ Spec Γ(T, ⊤) ↦ rationalValues hx t (g P))
    (Scheme.toSpecΓ_naturality f).symm

/-- Over an affine scheme the sections of the constant sheaf are the Tate module of the units. -/
theorem bijective_unitsToFunctions [IsAffine T] : Function.Bijective (unitsToFunctions hx q) := by
  let := functionsAlgebra q
  refine ⟨fun t t' h ↦ injective_rationalValues hx (funext fun P ↦ ?_), fun f ↦ ?_⟩
  · obtain ⟨P, rfl⟩ := T.isoSpec.hom.surjective P
    exact (unitsToFunctions_apply hx q t P).symm.trans
      ((congr_arg (fun f : adicFunctions ℓ T ↦ f.1 P) h).trans (unitsToFunctions_apply hx q t' P))
  · obtain ⟨E, _, hE⟩ := exists_finiteDimensional ℓ f
    obtain ⟨t, ht⟩ := exists_rationalValues_eq hx (A := Γ(T, ⊤))
      (f.1.continuous.comp T.isoSpec.inv.continuous) (E := E) fun _ ↦ hE _
    refine ⟨t, Subtype.ext (ContinuousMap.ext fun P ↦ ?_)⟩
    refine (unitsToFunctions_apply hx q t P).trans ((congrFun ht _).trans (congr_arg f.1 ?_))
    exact congr_arg (fun g : T ⟶ T ↦ g P) T.isoSpec.hom_inv_id

end Scheme

variable (ℓ) in
/-- The Tate module of the units with coefficients as a functor on rings. -/
abbrev tateUnits : CommAlgCat.{u} (ULift.{u} ℤ) ⥤ AddCommGrpCat.{u + 1} :=
  unitsFunctor (ULift.{u} ℤ) ⋙ rationalTate ℓ ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}

variable {k : Type u} [Field k] {x : tateModule (Additive kˣ) (ℓ : ℤ)}
  (hx : ∀ n, addOrderOf (x.1 n) = ℓ ^ n) {X : Scheme.{u}} (p : X ⟶ Spec (.of k))

/-- The map from the presheaf of the Tate modules of the units to the constant sheaf. -/
def tateUnitsToConstant : functionPresheaf X (tateUnits ℓ) ⟶
    (SheafOfModules.unit (coefficientSheaf ℓ X)).val.presheaf where
  app U := AddCommGrpCat.ofHom
    { toFun t := ULift.up (unitsToFunctions hx (U.unop.hom ≫ p) (ULift.down t))
      map_zero' := ULift.down_injective (map_zero (unitsToFunctions hx (U.unop.hom ≫ p)))
      map_add' t t' := ULift.down_injective
        (map_add (unitsToFunctions hx (U.unop.hom ≫ p)) t.down t'.down) }
  naturality U V f := by
    ext t
    have h : f.unop.left ≫ U.unop.hom = V.unop.hom := Over.w f.unop.hom
    have h1 := unitsToFunctions_map hx (U.unop.hom ≫ p) f.unop.left t.down
    rw [reassoc_of% h] at h1
    exact ULift.down_injective (Subtype.ext h1)

/-- The map from the Tate modules of the units to the constant sheaf is an isomorphism on affine
objects. -/
theorem bijective_tateUnitsToConstant_app {U : X.ProEt} (hU : IsAffine U.left) :
    Function.Bijective ((tateUnitsToConstant hx p).app (op U)) :=
  (Equiv.ulift.symm.bijective.comp (bijective_unitsToFunctions hx (T := U.left) (U.hom ≫ p))).comp
    Equiv.ulift.bijective

/-- The map from the sheaf of the Tate modules of the units to the constant sheaf. -/
def constantSheafHom : (functionSheaf X).obj (tateUnits ℓ) ⟶
    (SheafOfModules.toSheaf _).obj (SheafOfModules.unit (coefficientSheaf ℓ X)) :=
  ((sheafificationAdjunction _ _).homEquiv _ _).symm (tateUnitsToConstant hx p)

/-- On the presheaf of Tate modules the map of sheaves is the one that it extends. -/
lemma toFunctionSheaf_constantSheafHom :
    toFunctionSheaf X (tateUnits ℓ) ≫ (constantSheafHom hx p).hom = tateUnitsToConstant hx p :=
  ((sheafificationAdjunction _ _).homEquiv _ _).apply_symm_apply _

/-- The sheaf of the Tate modules of the units is the constant sheaf. -/
instance isIso_constantSheafHom : IsIso (constantSheafHom hx p) :=
  isIso_sheafifyLift fun _ ↦ bijective_tateUnitsToConstant_app hx p

end ComparisonTheorems.GeometricCanonicalBasis
