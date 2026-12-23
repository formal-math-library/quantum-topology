/-
The central Hopf monad of the representations of a Hopf algebra is induction to the double.
-/
import Canon.CategoryTheory.Monad.HopfMonad.Opposite
import Canon.Hopf.DrinfeldDoubleInclusion
import Canon.Lemmas.CategoryTheory.CentralMonad.Transfer
import Canon.Lemmas.Hopf.DoubleCenter.FreeStructure
import Canon.Lemmas.Hopf.DoubleCenter.InductionMonad

/-!
# The central Hopf monad of `H`-mod is `D(H) ⊗_H -`

The induced representations in coordinates (`Hopf.DoubleCenter.freeObj`) are isomorphic to the
quotients `D(H) ⊗_H X`, and this turns the structure maps of the conjugation coends `freeCoends`
into those of the monad of induction along `H → D(H)`.

* `Hopf.DoubleCenter.freeInduced`: the isomorphism.
* `Hopf.DoubleCenter.exists_iso_inductionMonad`: the isomorphism of monads with the central Hopf
  monad of any centralizer, opmonoidal and compatible with the R-matrices and the actions.
-/

open TensorProduct

noncomputable section

namespace Hopf

namespace DoubleCenter

universe u

open CategoryTheory MonoidalCategory MonoidalOpposite DrinfeldDouble FDRep

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- The inclusion of `H` in the double, as an algebra map. -/
abbrev inclusionHom (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] : H →ₐ[k] DrinfeldDouble k H :=
  inrBialgHom k H

/-- The representation `D(H) ⊗_H X` of the double. -/
def quotientObj (X : FDRep k H) : FDRep k (DrinfeldDouble k H) :=
  inducedObj (inclusionHom k H) X

/-- The two restrictions to `H` of a representation of the double agree. -/
def restrictIso (M : FDRep k (DrinfeldDouble k H)) :
    restrictObj M ≅ (FDRep.restrict (inclusionHom k H)).obj M :=
  Iso.refl _

/-- The morphism `x ↦ 1 ⊗ x` into the quotient `D(H) ⊗_H X`. -/
def quotientUnit (X : FDRep k H) : X ⟶ (FDRep.restrict (inclusionHom k H)).obj (quotientObj X) :=
  inducedHomEquiv (inclusionHom k H) X (inducedObj (inclusionHom k H) X) (𝟙 _)

/-- The morphism from the induced representation in coordinates to the quotient. -/
def freeToQuotient (X : FDRep k H) : freeObj X ⟶ quotientObj X :=
  freeLift (quotientObj X) (quotientUnit X ≫ (restrictIso (quotientObj X)).inv)

/-- The morphism from the quotient to the induced representation in coordinates. -/
def quotientToFree (X : FDRep k H) : quotientObj X ⟶ freeObj X :=
  (inducedHomEquiv (inclusionHom k H) X (freeObj X)).symm
    (freeUnit X ≫ (restrictIso (freeObj X)).hom)

/-- The morphism to the quotient on the vector `f ⊗ x`. -/
theorem freeToQuotient_tmul (X : FDRep k H) (f : Dual k H) (x : X.V) :
    (freeToQuotient X).1 (freeTmul X f x) = inducedMk (inclusionHom k H) X (inl k H f) x := by
  refine (freeLiftLin_tmul (quotientObj X)
    (quotientUnit X ≫ (restrictIso (quotientObj X)).inv) f x).trans ?_
  exact (inducedObj_ρ_inducedMk (inclusionHom k H) X (inl k H f) 1 x).trans (by rw [mul_one])

/-- The induced representation in coordinates is the quotient `D(H) ⊗_H X`. -/
def freeInduced (X : FDRep k H) : freeObj X ≅ quotientObj X where
  hom := freeToQuotient X
  inv := quotientToFree X
  hom_inv_id := free_hom_ext fun x => by
    change (quotientToFree X).1 ((freeToQuotient X).1 (freeTmul X 1 x)) = freeTmul X 1 x
    rw [freeToQuotient_tmul, inl_one]
    change (freeObj X).ρ 1 ((freeUnit X ≫ (restrictIso (freeObj X)).hom).1 x) = _
    rw [map_one]
    rfl
  inv_hom_id := FDRep.hom_ext (inducedSpace_ext (inclusionHom k H) fun b x => by
    change (freeToQuotient X).1 ((quotientToFree X).1 (inducedMk (inclusionHom k H) X b x)) =
      inducedMk (inclusionHom k H) X b x
    change (freeToQuotient X).1
      ((freeObj X).ρ b ((freeUnit X ≫ (restrictIso (freeObj X)).hom).1 x)) = _
    refine (IsRepHom.apply (freeToQuotient X).2 b _).trans ?_
    refine (congrArg ((quotientObj X).ρ b) (freeToQuotient_tmul X 1 x)).trans ?_
    refine (inducedObj_ρ_inducedMk (inclusionHom k H) X b (inl k H 1) x).trans ?_
    rw [inl_one, mul_one])

/-- The isomorphism on the vector `f ⊗ x`. -/
theorem freeInduced_tmul (X : FDRep k H) (f : Dual k H) (x : X.V) :
    (freeInduced X).hom.1 (freeTmul X f x) = inducedMk (inclusionHom k H) X (inl k H f) x :=
  freeToQuotient_tmul X f x

/-- The isomorphism restricted to `H`. -/
def restrictFreeInduced (X : FDRep k H) :
    restrictObj (freeObj X) ≅ (inductionMonad (inrBialgHom k H)).obj X :=
  restrictIso (freeObj X) ≪≫ (FDRep.restrict (inclusionHom k H)).mapIso (freeInduced X)

/-- The isomorphism restricted to `H`, in the monoidal opposite. -/
def freeCoendsIso (V : (FDRep k H)ᴹᵒᵖ) :
    (freeCoends k H V).T ≅ (inductionMonad (inrBialgHom k H)).mop.obj V :=
  (mopFunctor _).mapIso (restrictFreeInduced V.unmop)

/-- The comparison respects the action on morphisms. -/
theorem map_freeCoendsIso {V W : (FDRep k H)ᴹᵒᵖ} (f : V ⟶ W) :
    CentralMonad.map (freeCoends k H) f ≫ (freeCoendsIso W).hom =
      (freeCoendsIso V).hom ≫ (inductionMonad (inrBialgHom k H)).mop.map f := by
  rw [map_freeCoends]
  refine Quiver.Hom.unmop_inj (FDRep.hom_ext (freeObj_ext fun g x => ?_))
  change (freeInduced W.unmop).hom.1
      (freeLiftLin (freeObj W.unmop) (f.unmop ≫ freeUnit W.unmop) (freeTmul V.unmop g x)) =
    ((inductionMonad (inrBialgHom k H)).map f.unmop).1
      ((freeInduced V.unmop).hom.1 (freeTmul V.unmop g x))
  rw [freeLiftLin_tmul, freeInduced_tmul]
  refine Eq.trans ?_ (inductionMonad_map_inducedMk (inrBialgHom k H) f.unmop (inl k H g) x).symm
  change (freeInduced W.unmop).hom.1
    ((freeObj W.unmop).ρ (inl k H g) (freeTmul W.unmop 1 (f.unmop.1 x))) = _
  rw [freeObj_inl, mul_one, freeInduced_tmul]

/-- The comparison respects the units. -/
theorem ι_freeCoendsIso (V : (FDRep k H)ᴹᵒᵖ) :
    (freeCoends k H V).ι ≫ (freeCoendsIso V).hom =
      (inductionMonad (inrBialgHom k H)).mop.η.app V := by
  rw [ι_freeCoends]
  refine Quiver.Hom.unmop_inj (FDRep.hom_ext (LinearMap.ext fun x => ?_))
  refine Eq.trans ?_ (inductionMonad_η_apply (inrBialgHom k H) V.unmop x).symm
  change (freeInduced V.unmop).hom.1 (freeTmul V.unmop 1 x) = _
  rw [freeInduced_tmul, inl_one]

/-- The multiplication on the class of a linear form is its action. -/
theorem mu_inl_apply (X : FDRep k H) (g : Dual k H)
    (w : ((inductionMonad (inrBialgHom k H)).obj X).V) :
    (quotientObj X).ρ (inl k H g) w = ((inductionMonad (inrBialgHom k H)).μ.app X).1
      (inducedMk (inclusionHom k H) ((inductionMonad (inrBialgHom k H)).obj X) (inl k H g) w) :=
  LinearMap.congr_fun (f := (quotientObj X).ρ (inl k H g))
    (g := ((inductionMonad (inrBialgHom k H)).μ.app X).1 ∘ₗ inducedMk (inclusionHom k H)
      ((inductionMonad (inrBialgHom k H)).obj X) (inl k H g))
    (inducedSpace_ext (inclusionHom k H) fun c x =>
      (inductionMonad_μ_inducedMk (inrBialgHom k H) X (inl k H g) c x).symm) w

/-- The comparison respects the multiplications. -/
theorem mu_freeCoendsIso (V : (FDRep k H)ᴹᵒᵖ) :
    CentralMonad.mu (freeCoends k H) V ≫ (freeCoendsIso V).hom =
      (CentralMonad.map (freeCoends k H) (freeCoendsIso V).hom ≫
        (freeCoendsIso ((inductionMonad (inrBialgHom k H)).mop.obj V)).hom) ≫
          (inductionMonad (inrBialgHom k H)).mop.μ.app V := by
  rw [mu_freeCoends, map_freeCoends]
  refine Quiver.Hom.unmop_inj (FDRep.hom_ext (freeObj_ext fun g m => ?_))
  change (freeToQuotient V.unmop).1
      (freeLiftLin (freeObj V.unmop) (𝟙 (restrictObj (freeObj V.unmop))) (freeTmul _ g m)) =
    ((inductionMonad (inrBialgHom k H)).μ.app V.unmop).1
      ((freeToQuotient ((inductionMonad (inrBialgHom k H)).obj V.unmop)).1
        (freeLiftLin (freeObj ((inductionMonad (inrBialgHom k H)).obj V.unmop))
          ((restrictFreeInduced V.unmop).hom ≫ freeUnit _)
          (freeTmul _ g m)))
  have hL : (freeToQuotient V.unmop).1
      (freeLiftLin (freeObj V.unmop) (𝟙 (restrictObj (freeObj V.unmop))) (freeTmul _ g m)) =
        (quotientObj V.unmop).ρ (inl k H g) ((freeToQuotient V.unmop).1 m) :=
    (congrArg (freeToQuotient V.unmop).1
      (freeLiftLin_tmul (freeObj V.unmop) (𝟙 (restrictObj (freeObj V.unmop))) g m)).trans
        (IsRepHom.apply (freeToQuotient V.unmop).2 (inl k H g) m)
  have hR : (freeToQuotient ((inductionMonad (inrBialgHom k H)).obj V.unmop)).1
      (freeLiftLin (freeObj ((inductionMonad (inrBialgHom k H)).obj V.unmop))
        ((restrictFreeInduced V.unmop).hom ≫ freeUnit _) (freeTmul _ g m)) =
      inducedMk (inclusionHom k H) ((inductionMonad (inrBialgHom k H)).obj V.unmop) (inl k H g)
        ((restrictFreeInduced V.unmop).hom.1 m) := by
    refine (congrArg (freeToQuotient ((inductionMonad (inrBialgHom k H)).obj V.unmop)).1
      (freeLiftLin_tmul (freeObj ((inductionMonad (inrBialgHom k H)).obj V.unmop))
        ((restrictFreeInduced V.unmop).hom ≫ freeUnit _) g m)).trans ?_
    refine (congrArg (freeToQuotient ((inductionMonad (inrBialgHom k H)).obj V.unmop)).1
      (freeObj_inl g 1 ((restrictFreeInduced V.unmop).hom.1 m))).trans ?_
    rw [mul_one]
    exact freeToQuotient_tmul ((inductionMonad (inrBialgHom k H)).obj V.unmop) g _
  refine hL.trans
    (Eq.trans ?_ (congrArg ((inductionMonad (inrBialgHom k H)).μ.app V.unmop).1 hR).symm)
  exact mu_inl_apply V.unmop g ((restrictFreeInduced V.unmop).hom.1 m)

/-- The comparison respects the comonoidal maps of induction. -/
theorem freeComul_freeInduced (X Y : FDRep k H) :
    freeComul X Y ≫ ((restrictFreeInduced X).hom ⊗ₘ
        (restrictFreeInduced Y).hom) =
      (restrictFreeInduced (X ⊗ Y)).hom ≫
        Functor.OplaxMonoidal.δ (inductionMonad (inrBialgHom k H)).toFunctor X Y := by
  refine FDRep.hom_ext (freeObj_ext fun g t => ?_)
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul x y =>
    refine Eq.trans ?_ (congrArg
      (Functor.OplaxMonoidal.δ (inductionMonad (inrBialgHom k H)).toFunctor X Y).1
      (freeInduced_tmul (X ⊗ Y) g (x ⊗ₜ[k] y)).symm)
    refine Eq.trans ?_
      (inductionMonad_δ_inducedMk (inrBialgHom k H) X Y (inl k H g) x y).symm
    change TensorProduct.map (freeInduced X).hom.1 (freeInduced Y).hom.1
      (freeLiftLin (freeObj X ⊗ freeObj Y)
        ((freeUnit X ⊗ₘ freeUnit Y) ≫ (restrictTensorIso _ _).hom)
        (freeTmul (X ⊗ Y) g (x ⊗ₜ[k] y))) = _
    rw [freeLiftLin_tmul]
    have h : (inducedMk (inclusionHom k H) X 1 x ⊗ₜ[k] inducedMk (inclusionHom k H) Y 1 y) =
        TensorProduct.map (freeInduced X).hom.1 (freeInduced Y).hom.1
          (freeTmul X 1 x ⊗ₜ[k] freeTmul Y 1 y) := by
      rw [TensorProduct.map_tmul, freeInduced_tmul, freeInduced_tmul, inl_one]
      rfl
    rw [h]
    exact IsRepHom.apply ((freeInduced X).hom ⊗ₘ (freeInduced Y).hom).2 (inl k H g)
      (freeTmul X 1 x ⊗ₜ[k] freeTmul Y 1 y)

/-- The comparison respects the counits of induction. -/
theorem freeComulUnit_freeInduced :
    freeComulUnit k H = (restrictFreeInduced (𝟙_ (FDRep k H))).hom ≫
      Functor.OplaxMonoidal.η (inductionMonad (inrBialgHom k H)).toFunctor := by
  refine FDRep.hom_ext (freeObj_ext fun g c => ?_)
  refine Eq.trans ?_ (congrArg
    (Functor.OplaxMonoidal.η (inductionMonad (inrBialgHom k H)).toFunctor).1
    (freeInduced_tmul (𝟙_ (FDRep k H)) g c).symm)
  refine Eq.trans ?_ (inductionMonad_counit_inducedMk (inrBialgHom k H) (inl k H g) c).symm
  change freeLiftLin (𝟙_ (FDRep k (DrinfeldDouble k H))) (restrictUnitIso k H).hom
    (freeTmul _ g c) = _
  rw [freeLiftLin_tmul]
  exact trivialRep_apply (R := k) (inl k H g) c

/-- The comparison carries the R-matrix of the conjugation coends to that of the monad. -/
theorem rMatrix_freeCoendsIso (V W : (FDRep k H)ᴹᵒᵖ) :
    CentralMonad.rMatrix (freeCoends k H) V W ≫
        ((freeCoendsIso W).hom ⊗ₘ (freeCoendsIso V).hom) =
      (inducedRMatrix (inrBialgHom k H) (isUniversalRMatrix_rMatrix k H) W.unmop V.unmop).mop := by
  rw [rMatrix_freeCoends_braiding (isUniversalRMatrix_rMatrix k H)]
  refine Quiver.Hom.unmop_inj (FDRep.hom_ext (TensorProduct.ext' fun x y => ?_))
  change TensorProduct.map (freeInduced V.unmop).hom.1 (freeInduced W.unmop).hom.1
      (braidMap (DrinfeldDouble.rMatrix k H) (freeObj W.unmop).ρ (freeObj V.unmop).ρ
        (freeTmul W.unmop 1 x ⊗ₜ[k] freeTmul V.unmop 1 y)) =
    braidMap (DrinfeldDouble.rMatrix k H) (quotientObj W.unmop).ρ (quotientObj V.unmop).ρ
      (inducedMk (inclusionHom k H) W.unmop 1 x ⊗ₜ[k] inducedMk (inclusionHom k H) V.unmop 1 y)
  refine (LinearMap.congr_fun (braidMap_natural (DrinfeldDouble.rMatrix k H)
    (freeInduced W.unmop).hom.2 (freeInduced V.unmop).hom.2) _).symm.trans ?_
  refine congrArg (braidMap (DrinfeldDouble.rMatrix k H) (quotientObj W.unmop).ρ
    (quotientObj V.unmop).ρ) ?_
  rw [TensorProduct.map_tmul, freeInduced_tmul, freeInduced_tmul, inl_one]

/-- The module of a representation of the double has the action of its right half-braiding. -/
theorem comparison_action_freeCoendsIso (M : FDRep k (DrinfeldDouble k H)) :
    (freeCoendsIso (mop (restrictObj M))).hom ≫
        ((Monad.comparison (FDRep.induceAdjunction (inclusionHom k H))).obj M).a.mop =
      CentralMonad.actionOfBraiding (freeCoends k H) (rightHalfBraiding M) := by
  refine (CentralMonad.actionOfBraiding_eq _ fun Z => ?_).symm
  have e : (restrictFreeInduced (restrictObj M)).hom ≫
      ((Monad.comparison (FDRep.induceAdjunction (inclusionHom k H))).obj M).a =
        restrictMap (freeLift M (𝟙 (restrictObj M))) := by
    refine FDRep.hom_ext (freeObj_ext fun g m => ?_)
    refine (congrArg ((Monad.comparison (FDRep.induceAdjunction (inclusionHom k H))).obj M).a.1
      (freeInduced_tmul (restrictObj M) g m)).trans ?_
    exact (freeLiftLin_tmul M (𝟙 (restrictObj M)) g m).symm
  rw [freeCoends_u]
  refine Quiver.Hom.unmop_inj ?_
  change freeU (restrictObj M) Z.unmop ≫
    ((restrictFreeInduced (restrictObj M)).hom ≫
      ((Monad.comparison (FDRep.induceAdjunction (inclusionHom k H))).obj M).a) ▷ Z.unmop = _
  rw [e]
  refine (freeU_freeLift M (𝟙 (restrictObj M)) Z.unmop).trans ?_
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rfl

/-- The central Hopf monad of the monoidal opposite of `H`-mod, of any centralizer, is isomorphic
to `D(H) ⊗_H -`: as monads, opmonoidally, compatibly with the R-matrices, and so that the module
of a representation of the double has the action of its right half-braiding. -/
theorem exists_iso_inductionMonad [RigidCategory (FDRep k H)ᴹᵒᵖ]
    {Z : Centralizer (FDRep k H)ᴹᵒᵖ} (s : Z.Structure) :
    ∃ e : s.toMonad ≅ (inductionMonad (inrBialgHom k H)).mop, Monad.IsBimonadHom e.hom ∧
      (∀ X Y, s.rMatrix X Y ≫ (e.hom.app Y ⊗ₘ e.hom.app X) =
        (inducedRMatrix (inrBialgHom k H) (isUniversalRMatrix_rMatrix k H) Y.unmop X.unmop).mop) ∧
      ∀ M : FDRep k (DrinfeldDouble k H),
        e.hom.app (mop (restrictObj M)) ≫
            ((Monad.comparison (FDRep.induceAdjunction (inclusionHom k H))).obj M).a.mop =
          Z.centerAction ⟨_, rightHalfBraiding M⟩ := by
  obtain ⟨e, he, hR, -, hact⟩ := s.exists_iso_of_conjCoend (inductionMonad (inrBialgHom k H)).mop
    (freeCoends k H) freeCoendsIso (fun f => map_freeCoendsIso f) ι_freeCoendsIso
    mu_freeCoendsIso
    (fun V W => by
      rw [comul_freeCoends]
      exact Quiver.Hom.unmop_inj (freeComul_freeInduced W.unmop V.unmop))
    (by
      rw [comulUnit_freeCoends]
      exact Quiver.Hom.unmop_inj freeComulUnit_freeInduced)
  exact ⟨e, he, fun X Y => (hR X Y).trans (rMatrix_freeCoendsIso X Y),
    fun M => (hact ⟨_, rightHalfBraiding M⟩ _ (comparison_action_freeCoendsIso M)).trans
      (Z.centerAction_eq ⟨_, rightHalfBraiding M⟩).symm⟩

end DoubleCenter

end Hopf
