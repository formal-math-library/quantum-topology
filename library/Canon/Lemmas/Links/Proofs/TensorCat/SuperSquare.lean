import Canon.Lemmas.Links.DeligneProduct.Comparison
import Canon.Lemmas.Links.TensorCat.BosonSum
import Canon.Lemmas.ModularExtension.SVecSquare
import Canon.Published.DeligneProduct.Bifunctor
import Canon.Published.SuperVec.DiagonalAlgebra

/-!
# The Deligne square of super vector spaces

The library has two versions of the Deligne product `sVec ⊠ sVec` of the category of complex super
vector spaces with itself.

* `TensorCat.DeligneProduct ℂ sVec sVec`, for `sVec = TensorCat.SuperVec ℂ`, is the completion of
  the linear product under finite direct sums, with the braided structure
  `TensorCat.DeligneProduct.braidedCategory`. Its bifunctor `(X, Y) ↦ X ⊠ Y` is
  `Published.DeligneProduct.bifunctor`.
* `TensorCat.VecG.SVecSq` is the category of vector spaces graded by `ℤ/2 × ℤ/2`, with the braiding
  `(-1)^(a a' + b b')`. Its bifunctor is `TensorCat.VecG.sVecSqT`.

They are equivalent as linear braided monoidal categories, by the functor `toSVecSq`, which carries
one bifunctor to the other, and the algebra `𝟙 ⊠ 𝟙 ⊕ f ⊠ f` of the first to that of the second.

## Main definitions

* `Published.Links.SuperSquare.toSVecSq`: the functor from the first category to the second.

## Main results

* `Published.Links.SuperSquare.toSVecSq_isBraidedEquivalence`: it is a linear braided equivalence.
* `Published.Links.SuperSquare.exists_iso_sVecSqT`: it carries the bifunctor
  `Published.DeligneProduct.bifunctor` to `TensorCat.VecG.sVecSqT`.
* `Published.Links.SuperSquare.exists_iso_sVecSqAlg`: it carries the algebra
  `Published.SuperVec.diagonalAlgebra` to the algebra `TensorCat.VecG.sVecSqAlg`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj TensorCat TensorCat.VecG
open groupCohomology
open scoped CategoryTheory.Obj

namespace Published.Links.SuperSquare

/-! ### The categories -/

/-- The category of complex super vector spaces. -/
abbrev SV : Type 1 := (SuperVec ℂ).1

/-- The bifunctor `TensorCat.VecG.sVecSqT`, as a functor on pairs of objects of
`TensorCat.SuperVec ℂ`. -/
abbrev square : SV × SV ⥤ SVecSq := sVecSqT

/-- The monoidal structure of `TensorCat.VecG.sVecSqT`. -/
@[instance_reducible]
def monoidalSquare : square.Monoidal := inferInstanceAs sVecSqT.Monoidal

attribute [local instance] monoidalSquare

/-- The bifunctor `TensorCat.VecG.sVecSqT` exhibits its target as the Deligne product. -/
theorem isDeligneProduct_square : IsDeligneProduct ℂ square := isDeligneProduct_sVecSqT

/-- The bifunctor `TensorCat.VecG.sVecSqT` is braided for the product braiding. -/
theorem isProdBraided_square : IsProdBraided square := isProdBraided_sVecSqT

/-- The functor from the Deligne product `TensorCat.DeligneProduct` of two copies of the category of
complex super vector spaces to the category `TensorCat.VecG.SVecSq` of vector spaces graded by
`ℤ/2 × ℤ/2`. It sends the formal direct sum of pairs `(X i, Y i)` to the direct sum of the objects
`TensorCat.VecG.sVecSqT (X i, Y i)`. -/
def toSVecSq : DeligneProduct ℂ SV SV ⥤ SVecSq :=
  DeligneComparison.comparison isDeligneProduct_square

instance : toSVecSq.Braided :=
  DeligneComparison.braidedComparison isDeligneProduct_square isProdBraided_square

instance : toSVecSq.IsEquivalence :=
  DeligneComparison.isEquivalence_comparison isDeligneProduct_square

instance : toSVecSq.Additive :=
  DeligneComparison.additive_comparison isDeligneProduct_square

attribute [local instance] matCompletionLinear in
/-- **The Deligne square of super vector spaces.** The functor `toSVecSq`, from the Deligne product
`TensorCat.DeligneProduct` of `TensorCat.SuperVec ℂ` with itself to `TensorCat.VecG.SVecSq`, is a
linear monoidal equivalence, and its comparison of tensor products takes the braiding
`TensorCat.DeligneProduct.braidedCategory` to the braiding of `TensorCat.VecG.SVecSq`. -/
theorem toSVecSq_isBraidedEquivalence :
    IsTensorFunctor ℂ toSVecSq ∧ toSVecSq.IsEquivalence ∧
      ∀ X Y, Functor.LaxMonoidal.μ toSVecSq X Y ≫ toSVecSq.map (β_ X Y).hom =
        (β_ (toSVecSq.obj X) (toSVecSq.obj Y)).hom ≫ Functor.LaxMonoidal.μ toSVecSq Y X := by
  have : toSVecSq.Linear ℂ := DeligneComparison.linear_comparison isDeligneProduct_square
  exact ⟨IsTensorFunctor.of_isEquivalence _, inferInstance, Functor.LaxBraided.braided⟩

attribute [local instance] DeligneProduct.boxMonoidal in
/-- **The bifunctor `(X, Y) ↦ X ⊠ Y`.** The equivalence `toSVecSq` carries the bifunctor
`Published.DeligneProduct.bifunctor` of the category of complex super vector spaces to the bifunctor
`TensorCat.VecG.sVecSqT`, as a monoidal functor. -/
theorem exists_iso_sVecSqT :
    letI : (Published.DeligneProduct.bifunctor ℂ SV SV).Monoidal :=
      DeligneProduct.boxMonoidal ℂ SV SV
    ∃ e : Published.DeligneProduct.bifunctor ℂ SV SV ⋙ toSVecSq ≅ square,
      NatTrans.IsMonoidal e.hom :=
  ⟨DeligneComparison.boxCompComparisonIso isDeligneProduct_square,
    DeligneComparison.isMonoidal_boxCompComparisonIso isDeligneProduct_square⟩

/-! ### The algebras -/

section BosonSum

open Functor.LaxMonoidal Functor.Monoidal

variable {C D : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
  [Category* D] [Preadditive D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] [F.Additive]
  {A : C} [MonObj A] {X : C} {r : X ⟶ A} {p : A ⟶ 𝟙_ C} {q : A ⟶ X} {ε : X ⊗ X ≅ 𝟙_ C}

/-- An additive monoidal functor carries an algebra on a direct sum `𝟙 ⊕ X` with an isomorphism
`X ⊗ X ≅ 𝟙` as multiplication to another one. -/
theorem isBosonSum_map (h : IsBosonSum A r p q ε) :
    IsBosonSum (F.obj A) (F.map r) (F.map p ≫ (εIso F).inv) (F.map q)
      (μIso F X X ≪≫ F.mapIso ε ≪≫ (εIso F).symm) where
  one_comp_p := by
    rw [Functor.obj.η_def, Category.assoc, ← F.map_comp_assoc, h.one_comp_p]
    simp
  r_comp_q := by rw [← F.map_comp, h.r_comp_q, F.map_id]
  one_comp_q := by
    rw [Functor.obj.η_def, Category.assoc, ← F.map_comp, h.one_comp_q, F.map_zero, comp_zero]
  r_comp_p := by rw [← F.map_comp_assoc, h.r_comp_p, F.map_zero, zero_comp]
  total := by
    rw [Functor.obj.η_def, ← F.map_id, ← h.total, F.map_add, F.map_comp, F.map_comp]
    simp
  mul := by
    rw [Functor.obj.η_def, Functor.obj.μ_def, μ_natural_assoc, ← F.map_comp, h.mul]
    simp

end BosonSum

open Published.SuperVec in
/-- The algebra `Published.SuperVec.diagonalAlgebra ℂ` lives on a direct sum of the unit object and
`f ⊠ f`, for the odd line `f`, and its multiplication on the second summand is an isomorphism
`(f ⊠ f) ⊗ (f ⊠ f) ≅ 𝟙`. -/
theorem exists_isBosonSum_diagonalAlgebra :
    ∃ (r : (DeligneProduct.box ℂ SV SV).obj (line ℂ 1, line ℂ 1) ⟶ (diagonalAlgebra ℂ).X) (p : _)
      (q : _) (ε : _), IsBosonSum (diagonalAlgebra ℂ).X r p q ε := by
  let M : DeligneProduct ℂ SV SV := ⟨ZMod 2, diagonalLine ℂ⟩
  let B : DeligneProduct ℂ SV SV := (DeligneProduct.box ℂ SV SV).obj (line ℂ 1, line ℂ 1)
  let e : line ℂ 1 ⊗ line ℂ 1 ≅ line ℂ (1 + 1) :=
    VecG.singleTensorIso (ω := mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))
      (ofAdd_add (1 : ZMod 2) 1).symm
  let e₂ : diagonalLine ℂ 1 ⊗ diagonalLine ℂ 1 ≅ diagonalLine ℂ (1 + 1) := LinearProduct.isoMk e e
  let ε : B ⊗ B ≅ 𝟙_ (DeligneProduct ℂ SV SV) :=
    Mat_.monoIso (M := B ⊗ B)
      (N := (DeligneProduct.box ℂ SV SV).obj (line ℂ (1 + 1), line ℂ (1 + 1)))
      (fun _ => PUnit.unit) (fun _ => (PUnit.unit, PUnit.unit)) (fun _ => e₂.hom) (fun _ => e₂.inv)
      (fun _ => ⟨rfl, (Category.comp_id _).trans e₂.hom_inv_id⟩)
      (fun _ => ⟨rfl, (Category.comp_id _).trans e₂.inv_hom_id⟩)
  refine ⟨Mat_.memberIncl M 1, Mat_.memberProj M 0, Mat_.memberProj M 1, ε, ?_⟩
  exact
    { one_comp_p := Mat_.memberIncl_memberProj M 0
      r_comp_q := Mat_.memberIncl_memberProj M 1
      one_comp_q := Mat_.memberIncl_memberProj_of_ne M (by decide : (0 : ZMod 2) ≠ 1)
      r_comp_p := Mat_.memberIncl_memberProj_of_ne M (by decide : (1 : ZMod 2) ≠ 0)
      total := (Fin.sum_univ_two fun a : ZMod 2 =>
        Mat_.memberProj M a ≫ Mat_.memberIncl M a).symm.trans (Mat_.sum_memberProj_memberIncl M)
      mul := by
        refine (congrArg (· ≫ _) (Mat_.tensorHom_mono _ _ _ _)).trans
          ((Mat_.mono_comp_mono _ _ _ _).trans (Eq.trans ?_ (Mat_.mono_comp_mono _ _ _ _).symm))
        refine Mat_.mono_congr fun p => ⟨rfl, (Category.comp_id _).trans
          (Eq.trans ?_ (Category.comp_id _).symm)⟩
        exact (congrArg (· ≫ _) (id_tensorHom_id _ _)).trans (Category.id_comp _) }

/-- The line `δ_(1, 1)` of the category `TensorCat.VecG.SVecSq`. -/
abbrev diagLine : SVecSq := single ℂ (mulAbelianCocycles₃.toCocycle sVecSqCocycle) sVecSqDiag

/-- The algebra `TensorCat.VecG.sVecSqAlg` lives on a direct sum of the unit object and any object
`X` isomorphic to the line `δ_(1, 1)`, and its multiplication on the second summand is an
isomorphism `X ⊗ X ≅ 𝟙`. -/
theorem isBosonSum_sVecSqAlg {X : SVecSq} (u : X ≅ diagLine) :
    IsBosonSum sVecSqAlg (u.hom ≫ lineAlgInr sVecSqDiag) (lineAlgFst sVecSqDiag)
      (lineAlgSnd sVecSqDiag ≫ u.inv)
      ((u ⊗ᵢ u) ≪≫ Published.VecG.singleTensorIso (m := 1) sVecSqDiag_mul_self) where
  one_comp_p := (lineAlgBicone sVecSqDiag).inl_fst
  r_comp_q := by
    have h := (lineAlgBicone (k := ℂ) (ω := mulAbelianCocycles₃.toCocycle sVecSqCocycle)
      sVecSqDiag).inr_snd
    exact (Category.assoc _ _ _).trans ((congrArg (u.hom ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ u.inv) h).trans (Category.id_comp _)))).trans u.hom_inv_id)
  one_comp_q := by
    have h := (lineAlgBicone (k := ℂ) (ω := mulAbelianCocycles₃.toCocycle sVecSqCocycle)
      sVecSqDiag).inl_snd
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u.inv) h).trans zero_comp)
  r_comp_p := by
    have h := (lineAlgBicone (k := ℂ) (ω := mulAbelianCocycles₃.toCocycle sVecSqCocycle)
      sVecSqDiag).inr_fst
    exact (Category.assoc _ _ _).trans ((congrArg (u.hom ≫ ·) h).trans comp_zero)
  total := by
    rw [Category.assoc, u.inv_hom_id_assoc]
    exact lineAlgFst_comp_one_add_snd_comp_inr sVecSqDiag
  mul := by
    rw [← tensorHom_comp_tensorHom, Category.assoc]
    refine (congrArg ((u.hom ⊗ₘ u.hom) ≫ ·) ?_).trans (Category.assoc _ _ _).symm
    apply hom_ext
    rintro ⟨⟨⟩, ⟨⟩⟩ b
    refine (mat_comp_apply _ _ _ _).trans (Eq.trans ?_ (mat_mono_comp _
      (Published.VecG.degPreserving_single sVecSqDiag_mul_self) _ _ _ _).symm)
    change ∑ y : Bool × Bool, mat (lineAlgInr sVecSqDiag) PUnit.unit y.1 *
      mat (lineAlgInr sVecSqDiag) PUnit.unit y.2 *
        mat (lineAlgMul sVecSqDiag sVecSqDiag_mul_self) y b =
          1 * mat (lineAlgOne sVecSqDiag) PUnit.unit b
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp only [mat_lineAlgInr, mat_lineAlgMul, mat_lineAlgOne]
    cases b <;> simp

/-- Two isomorphisms of an object of `TensorCat.VecG.SVecSq` with the unit object differ by the
square of a non-zero complex number. -/
theorem exists_eq_mul_self_smul {Y : SVecSq} (ε ε' : Y ≅ 𝟙_ SVecSq) :
    ∃ d : ℂ, d ≠ 0 ∧ ε'.hom = (d * d) • ε.hom := by
  have h := single_hom_eq_smul_id (k := ℂ) (ω := mulAbelianCocycles₃.toCocycle sVecSqCocycle)
    (g := 1) (ε.inv ≫ ε'.hom)
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_eq_mul_self (mat (ε.inv ≫ ε'.hom) PUnit.unit PUnit.unit)
  have h1 : ε'.hom = (d * d) • ε.hom := by
    rw [hd] at h
    refine (ε.hom_inv_id_assoc ε'.hom).symm.trans ((congrArg (ε.hom ≫ ·) h).trans ?_)
    exact (Linear.comp_smul _ _ _ _ _ _).trans (congrArg ((d * d) • ·) (Category.comp_id _))
  refine ⟨d, ?_, h1⟩
  rintro rfl
  refine id_single_ne_zero (k := ℂ) (ω := mulAbelianCocycles₃.toCocycle sVecSqCocycle) 1 ?_
  refine ε'.inv_hom_id.symm.trans ?_
  rw [h1, mul_zero, zero_smul, comp_zero]

/-- **The algebra `𝟙 ⊠ 𝟙 ⊕ f ⊠ f`.** The equivalence `toSVecSq` carries the algebra
`Published.SuperVec.diagonalAlgebra ℂ` to an algebra that is isomorphic to
`TensorCat.VecG.sVecSqAlg`. -/
theorem exists_iso_sVecSqAlg :
    ∃ e : toSVecSq.obj (SuperVec.diagonalAlgebra ℂ).X ≅ sVecSqAlg, IsMonHom e.hom := by
  obtain ⟨r, p, q, ε, h⟩ := exists_isBosonSum_diagonalAlgebra
  let f : SV := SuperVec.line ℂ 1
  let u : toSVecSq.obj ((DeligneProduct.box ℂ SV SV).obj (f, f)) ≅ diagLine :=
    (DeligneComparison.boxCompComparisonIso isDeligneProduct_square).app (f, f) ≪≫
      monoIso (X := square.obj (f, f)) (Y := diagLine) (Equiv.prodPUnit PUnit) (fun _ => rfl)
        fun _ => 1
  obtain ⟨d, hd, hε⟩ := exists_eq_mul_self_smul
    ((u ⊗ᵢ u) ≪≫ Published.VecG.singleTensorIso (m := 1) sVecSqDiag_mul_self)
    (Functor.Monoidal.μIso toSVecSq _ _ ≪≫ toSVecSq.mapIso ε ≪≫
      (Functor.Monoidal.εIso toSVecSq).symm)
  exact (isBosonSum_sVecSqAlg u).exists_iso (isBosonSum_map toSVecSq h) hd hε

end Published.Links.SuperSquare
