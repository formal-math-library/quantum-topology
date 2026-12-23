/-
The central monad of the induced representations of the Drinfeld double.
-/
import Canon.Lemmas.CategoryTheory.CentralMonad.RMatrix
import Canon.Lemmas.Hopf.DoubleCenter.FreeCoend
import Canon.Lemmas.Hopf.DoubleCenter.RightCenter

/-!
# The structure maps of the conjugation coends `D(H) ⊗_H X`

For the family `Hopf.DoubleCenter.freeCoends` of conjugation coends `T X = D(H) ⊗_H X` in the
monoidal opposite of the representations of `H`, the structure maps of the central monad are
those of induction along `H → D(H)`:

* `Hopf.DoubleCenter.ι_freeCoends`: the inclusion is `x ↦ 1 ⊗ x`;
* `Hopf.DoubleCenter.β_freeCoends`: the half-braiding is that of the representation of `D(H)`;
* `Hopf.DoubleCenter.map_freeCoends`, `Hopf.DoubleCenter.mu_freeCoends`: the functor and the
  multiplication are given by the universal property of induction;
* `Hopf.DoubleCenter.comul_freeCoends`, `Hopf.DoubleCenter.comulUnit_freeCoends`: so are the
  comonoidal maps;
* `Hopf.DoubleCenter.rMatrix_freeCoends`: the R-matrix is the braiding of induced representations.
-/

open TensorProduct

noncomputable section

namespace Hopf

namespace DoubleCenter

universe u v

open CategoryTheory MonoidalCategory MonoidalOpposite DrinfeldDouble FDRep

section Coherence

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- Coherence step for the half-braiding of the induced representation. -/
theorem whiskerLeft_tensor_aux {U Z V A : C} (η : V ⟶ A) (h : Z ⊗ A ⟶ A ⊗ Z)
    (h' : U ⊗ A ⟶ A ⊗ U) :
    (α_ U Z V).inv ≫ (U ⊗ Z) ◁ η ≫ ((α_ U Z A).hom ≫ U ◁ h ≫ (α_ U A Z).inv ≫ h' ▷ Z ≫
        (α_ A U Z).hom) ≫ (α_ A U Z).inv =
      U ◁ (Z ◁ η ≫ h) ≫ (α_ U A Z).inv ≫ h' ▷ Z := by
  monoidal

/-- Coherence step for the comonoidal map of induction: two universal families in sequence. -/
theorem tensorHom_tensor_aux {X Y Z A B : C} (η : X ⟶ A) (η' : Y ⟶ B) (h : Z ⊗ A ⟶ A ⊗ Z)
    (h' : Z ⊗ B ⟶ B ⊗ Z) :
    Z ◁ (η ⊗ₘ η') ≫ (α_ Z A B).inv ≫ h ▷ B ≫ (α_ A Z B).hom ≫ A ◁ h' ≫ (α_ A B Z).inv =
      (α_ Z X Y).inv ≫ (Z ◁ η ≫ h) ▷ Y ≫ (α_ A Z Y).hom ≫ A ◁ (Z ◁ η' ≫ h') ≫
        (α_ A B Z).inv := by
  rw [tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ Z ◁ η ▷ Y ⊗≫ ((Z ⊗ A) ◁ η' ≫ h ▷ B) ⊗≫ A ◁ h' ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

end Coherence

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

variable (k H) in
/-- The conjugation coends `D(H) ⊗_H X` as a family over the monoidal opposite. -/
def freeCoends (V : (FDRep k H)ᴹᵒᵖ) : ConjCoend V :=
  freeConjCoend V.unmop

/-- The universal family. -/
theorem freeCoends_u (V Z : (FDRep k H)ᴹᵒᵖ) :
    (freeCoends k H V).u Z = (freeU V.unmop Z.unmop).mop :=
  rfl

/-- The half-braiding maps commute with morphisms of representations of the double. -/
theorem restrictMap_halfIso {M N : FDRep k (DrinfeldDouble k H)} (φ : M ⟶ N) (Z : FDRep k H) :
    Z ◁ restrictMap φ ≫ (halfIso N Z).hom = (halfIso M Z).hom ≫ restrictMap φ ▷ Z :=
  congrArg Quiver.Hom.unmop (restrictMap_rightHalfBraiding φ (mop Z))

/-- The universal family followed by a morphism of representations of the double. -/
theorem freeU_restrictMap {X : FDRep k H} {M : FDRep k (DrinfeldDouble k H)}
    (φ : freeObj X ⟶ M) (Z : FDRep k H) :
    freeU X Z ≫ restrictMap φ ▷ Z =
      Z ◁ (freeUnit X ≫ restrictMap φ) ≫ (halfIso M Z).hom := by
  rw [freeU, Category.assoc, ← restrictMap_halfIso, MonoidalCategory.whiskerLeft_comp_assoc]

/-- The universal family followed by an induced morphism. -/
theorem freeU_freeLift {X : FDRep k H} (M : FDRep k (DrinfeldDouble k H))
    (g : X ⟶ restrictObj M) (Z : FDRep k H) :
    freeU X Z ≫ restrictMap (freeLift M g) ▷ Z = Z ◁ g ≫ (halfIso M Z).hom := by
  rw [freeU_restrictMap, freeUnit_freeLift]

/-- The inclusion is `x ↦ 1 ⊗ x`. -/
theorem ι_freeCoends (V : (FDRep k H)ᴹᵒᵖ) :
    (freeCoends k H V).ι = (freeUnit V.unmop).mop := by
  refine Quiver.Hom.unmop_inj (FDRep.hom_ext (LinearMap.ext fun x => ?_))
  change (ρ_ (restrictObj (freeObj V.unmop))).hom.1
    ((freeU V.unmop (𝟙_ _)).1 ((λ_ V.unmop).inv.1 x)) = freeTmul V.unmop 1 x
  rw [FDRep.leftUnitor_inv_val, FDRep.rightUnitor_hom_val]
  change (TensorProduct.rid k _) ((freeU V.unmop (𝟙_ _)).1 ((1 : k) ⊗ₜ[k] x)) = _
  rw [freeU_tmul, map_sum]
  conv_rhs => rw [← sum_apply_smul_basisForm (k := k) (1 : Dual k H)]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, Dual.one_apply]
  refine (TensorProduct.rid_tmul _ _).trans (congrArg (· • _) ?_)
  exact (trivialRep_apply (R := k) (basisVec k H i) (1 : k)).trans (mul_one _)

/-- The half-braiding of the conjugation coend is that of the induced representation. -/
theorem β_freeCoends (V U : (FDRep k H)ᴹᵒᵖ) :
    (freeCoends k H V).β U = ((rightHalfBraiding (freeObj V.unmop)).β U).hom := by
  apply (freeCoends k H V).hom_ext
  intro Z
  rw [ConjCoend.u_β, freeCoends_u, freeCoends_u]
  refine Quiver.Hom.unmop_inj ?_
  change (α_ U.unmop Z.unmop V.unmop).inv ≫
      (U.unmop ⊗ Z.unmop) ◁ freeUnit V.unmop ≫
        (halfIso (freeObj V.unmop) (U.unmop ⊗ Z.unmop)).hom ≫
          (α_ (restrictObj (freeObj V.unmop)) U.unmop Z.unmop).inv =
    U.unmop ◁ (Z.unmop ◁ freeUnit V.unmop ≫ (halfIso (freeObj V.unmop) Z.unmop).hom) ≫
      (α_ U.unmop (restrictObj (freeObj V.unmop)) Z.unmop).inv ≫
        (halfIso (freeObj V.unmop) U.unmop).hom ▷ Z.unmop
  rw [halfIso_tensor]
  exact whiskerLeft_tensor_aux (freeUnit V.unmop) (halfIso (freeObj V.unmop) Z.unmop).hom
    (halfIso (freeObj V.unmop) U.unmop).hom

/-- The action on morphisms is induction. -/
theorem map_freeCoends {V V' : (FDRep k H)ᴹᵒᵖ} (f : V ⟶ V') :
    CentralMonad.map (freeCoends k H) f =
      (restrictMap (freeLift (freeObj V'.unmop) (f.unmop ≫ freeUnit V'.unmop))).mop := by
  apply (freeCoends k H V).hom_ext₀
  intro Z
  rw [CentralMonad.u_map, freeCoends_u, freeCoends_u]
  refine Quiver.Hom.unmop_inj ?_
  change Z.unmop ◁ f.unmop ≫ freeU V'.unmop Z.unmop = freeU V.unmop Z.unmop ≫
    restrictMap (freeLift (freeObj V'.unmop) (f.unmop ≫ freeUnit V'.unmop)) ▷ Z.unmop
  rw [freeU_freeLift, MonoidalCategory.whiskerLeft_comp_assoc]
  rfl

/-- The multiplication is the counit of induction. -/
theorem mu_freeCoends (V : (FDRep k H)ᴹᵒᵖ) :
    CentralMonad.mu (freeCoends k H) V =
      (restrictMap (freeLift (freeObj V.unmop) (𝟙 (restrictObj (freeObj V.unmop))))).mop := by
  apply (freeCoends k H (freeCoends k H V).T).hom_ext₀
  intro Z
  rw [CentralMonad.u_mu, β_freeCoends]
  refine Quiver.Hom.unmop_inj ?_
  change (halfIso (freeObj V.unmop) Z.unmop).hom =
    freeU (restrictObj (freeObj V.unmop)) Z.unmop ≫
      restrictMap (freeLift (freeObj V.unmop) (𝟙 (restrictObj (freeObj V.unmop)))) ▷ Z.unmop
  rw [freeU_freeLift, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The comonoidal map of induction, `b ⊗ (x ⊗ y) ↦ ∑ (b₁ ⊗ x) ⊗ (b₂ ⊗ y)`. -/
def freeComul (X Y : FDRep k H) :
    restrictObj (freeObj (X ⊗ Y)) ⟶ restrictObj (freeObj X) ⊗ restrictObj (freeObj Y) :=
  restrictMap (freeLift (freeObj X ⊗ freeObj Y)
      ((freeUnit X ⊗ₘ freeUnit Y) ≫ (restrictTensorIso _ _).hom)) ≫
    (restrictTensorIso _ _).inv

variable (k H) in
/-- The counital map of induction, `b ⊗ c ↦ ε(b) c`. -/
def freeComulUnit : restrictObj (freeObj (𝟙_ (FDRep k H))) ⟶ 𝟙_ (FDRep k H) :=
  restrictMap (freeLift (𝟙_ (FDRep k (DrinfeldDouble k H))) (restrictUnitIso k H).hom) ≫
    (restrictUnitIso k H).inv

/-- The universal family followed by the comonoidal map: the two universal families, one after
the other. -/
theorem freeU_freeComul (X Y Z : FDRep k H) :
    freeU (X ⊗ Y) Z ≫ freeComul X Y ▷ Z =
      (α_ Z X Y).inv ≫ freeU X Z ▷ Y ≫ (α_ (restrictObj (freeObj X)) Z Y).hom ≫
        restrictObj (freeObj X) ◁ freeU Y Z ≫
          (α_ (restrictObj (freeObj X)) (restrictObj (freeObj Y)) Z).inv := by
  rw [freeComul, comp_whiskerRight, ← Category.assoc, freeU_freeLift,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc]
  have h := halfIso_tensorObj (freeObj X) (freeObj Y) Z
  rw [reassoc_of% h, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id]
  exact tensorHom_tensor_aux (freeUnit X) (freeUnit Y) (halfIso (freeObj X) Z).hom
    (halfIso (freeObj Y) Z).hom

/-- The universal family followed by the counital map is the unit constraint. -/
theorem freeU_freeComulUnit (Z : FDRep k H) :
    freeU (𝟙_ (FDRep k H)) Z ≫ freeComulUnit k H ▷ Z = (ρ_ Z).hom ≫ (λ_ Z).inv := by
  have h : Z ◁ (restrictUnitIso k H).hom ≫
      (halfIso (𝟙_ (FDRep k (DrinfeldDouble k H))) Z).hom =
        ((ρ_ Z).hom ≫ (λ_ Z).inv) ≫ (restrictUnitIso k H).hom ▷ Z :=
    congrArg Quiver.Hom.unmop (rightHalfBraiding_unit (k := k) (H := H) (mop Z))
  rw [freeComulUnit, comp_whiskerRight, ← Category.assoc, freeU_freeLift, h, Category.assoc,
    ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id]

section LeftRigid

variable [LeftRigidCategory (FDRep k H)ᴹᵒᵖ]

/-- The comonoidal map is that of induction, in the opposite order. -/
theorem comul_freeCoends (V W : (FDRep k H)ᴹᵒᵖ) :
    CentralMonad.comul (freeCoends k H) V W = (freeComul W.unmop V.unmop).mop := by
  apply (freeCoends k H (V ⊗ W)).hom_ext₀
  intro Z
  rw [CentralMonad.u_comul]
  exact Quiver.Hom.unmop_inj
    ((freeU_freeComul W.unmop V.unmop Z.unmop).trans (by simp; rfl)).symm

/-- The counital map is that of induction. -/
theorem comulUnit_freeCoends :
    CentralMonad.comulUnit (freeCoends k H) = (freeComulUnit k H).mop := by
  apply (freeCoends k H (𝟙_ _)).hom_ext₀
  intro Z
  rw [CentralMonad.u_comulUnit]
  exact Quiver.Hom.unmop_inj (freeU_freeComulUnit Z.unmop).symm

end LeftRigid

/-- The R-matrix is the half-braiding of the induced representation of the second argument. -/
theorem rMatrix_freeCoends (V W : (FDRep k H)ᴹᵒᵖ) :
    CentralMonad.rMatrix (freeCoends k H) V W =
      ((freeUnit W.unmop ⊗ₘ freeUnit V.unmop) ≫
        (halfIso (freeObj V.unmop) (restrictObj (freeObj W.unmop))).hom).mop := by
  rw [CentralMonad.rMatrix, ι_freeCoends, freeCoends_u]
  refine Quiver.Hom.unmop_inj ?_
  change freeU V.unmop W.unmop ≫ restrictObj (freeObj V.unmop) ◁ freeUnit W.unmop = _
  have hn := halfMap_natural (formRep (freeObj V.unmop)) W.unmop.ρ (freeUnit W.unmop).2
  have h : freeUnit W.unmop ▷ restrictObj (freeObj V.unmop) ≫
      (halfIso (freeObj V.unmop) (restrictObj (freeObj W.unmop))).hom =
    (halfIso (freeObj V.unmop) W.unmop).hom ≫
      restrictObj (freeObj V.unmop) ◁ freeUnit W.unmop := FDRep.hom_ext hn
  change (W.unmop ◁ freeUnit V.unmop ≫ (halfIso (freeObj V.unmop) W.unmop).hom) ≫ _ =
    (freeUnit W.unmop ⊗ₘ freeUnit V.unmop) ≫
      (halfIso (freeObj V.unmop) (restrictObj (freeObj W.unmop))).hom
  rw [tensorHom_def', Category.assoc, Category.assoc, h]

/-- The R-matrix is the braiding of the canonical R-matrix at the induced representations. -/
theorem rMatrix_freeCoends_braiding (hR : IsUniversalRMatrix k (DrinfeldDouble.rMatrix k H))
    (V W : (FDRep k H)ᴹᵒᵖ) :
    CentralMonad.rMatrix (freeCoends k H) V W =
      ((freeUnit W.unmop ⊗ₘ freeUnit V.unmop) ≫ (restrictTensorIso _ _).hom ≫
        restrictMap ((FDRep.braidedCategory hR).braiding (freeObj W.unmop) (freeObj V.unmop)).hom ≫
          (restrictTensorIso _ _).inv).mop := by
  rw [rMatrix_freeCoends, reassoc_of% braiding_eq_rightHalfBraiding hR, Iso.hom_inv_id,
    Category.comp_id]
  rfl

end DoubleCenter

end Hopf
