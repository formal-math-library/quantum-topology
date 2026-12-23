import Canon.InfinityCat.UnitAndTensor
import Canon.Lemmas.FoundationalLemmas.TensorPresentable.RationalVectorSpaces.Fibres
import Canon.Lemmas.InfinityCat.NerveAssociated
import Canon.Lemmas.InfinityCat.NerveProduct

/-!
# Rational vector spaces form a symmetric monoidal infinity-category

The nerve of the finite families of vector spaces over `ℚ` is a symmetric monoidal
infinity-category, written `RatVect.vectTensor`. Its underlying infinity-category is the nerve
of the category of vector spaces and its tensor product is the tensor product over `ℚ`.

## Main results

* `RatVect.isSymmetricMonoidal_proj`, `RatVect.vectTensor`: the monoidal structure.
* `RatVect.exists_isTensorProduct`: a tensor product, on the pairs with first member fixed, is
  the nerve of the tensor product over `ℚ` with that member.
-/

open CategoryTheory Simplicial SSet InfinityCat Opposite Limits PiTensorProduct
open MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct

noncomputable section

namespace FoundationalLemmas.TensorPresentable.RatVect

/-- Only `i` goes to the point under `ρ^i`. -/
theorem eq_of_rho {n : ℕ} {i : Fin n} {j : Fin 1} (k : Over (FinPtd.rho.{1} n i) j) :
    k.1 = i := by
  by_contra h
  exact absurd ((if_neg h).symm.trans k.2) (by simp)

/-- The point `i`, over the one point, under `ρ^i`. -/
def rhoPoint {n : ℕ} (i : Fin n) (j : Fin 1) : Over (FinPtd.rho.{1} n i) j :=
  ⟨i, (if_pos rfl).trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))⟩

/-- The morphism from a tuple to its member of index `i`. -/
def evalHom {n : ℕ} (i : Fin n) (X : Fin n → Vect) : (fam n).obj X ⟶ single.obj (X i) :=
  ⟨FinPtd.rho.{1} n i, fun j => ofUnique (rhoPoint i j)
    (fun k => Subtype.ext (eq_of_rho k)) LinearMap.id⟩

/-- The morphism to the member of index `i` is universal. -/
theorem isUniversal_evalHom {n : ℕ} (i : Fin n) (X : Fin n → Vect) :
    (evalHom i X).IsUniversal := fun j => by
  dsimp only [evalHom]
  exact bijective_lift_ofUnique _ _ Function.bijective_id

/-- The members of index `i`, as a natural transformation. -/
def evalTransformation (n : ℕ) (i : Fin n) :
    fam n ⟶ Pi.eval (fun _ : Fin n => Vect) i ⋙ single where
  app X := evalHom i X
  naturality _ _ _ := by
    refine hom_ext (funext fun j => ?_) fun _ _ => ?_
    · change (some j).bind (FinPtd.rho.{1} n i) = (FinPtd.rho.{1} n i j).bind some
      exact (Option.bind_fun_some _).symm
    · rfl

/-- A transformation from tuples that lies over a pointed map to one point, as a functor. -/
theorem transformationFunctor_comp_index {n : ℕ} (α : FinPtd.of.{1} n ⟶ FinPtd.of 1)
    {Φ : (Fin n → Vect) ⥤ Vect} (θ : fam n ⟶ Φ ⋙ single) (hθ : ∀ X, (θ.app X).index = α) :
    transformationFunctor θ ⋙ index =
      CategoryTheory.Prod.fst (Fin 2) (Fin n → Vect) ⋙ ComposableArrows.mk₁ α := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨k, X⟩
    fin_cases k <;> rfl
  · rintro ⟨k, X⟩ ⟨l, Y⟩ ⟨f, g⟩
    fin_cases k <;> fin_cases l
    · exact heq_of_eq rfl
    · exact heq_of_eq (funext fun a => (congrArg (fun β : Fin n → Option (Fin 1) =>
        (β a).bind some) (hθ X)).trans (Option.bind_fun_some (α a)))
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
    · exact heq_of_eq rfl

/-- Taking a member is a functor associated to `ρ^i`. -/
theorem isAssociatedFunctor_rho (n : ℕ) (i : Fin n) :
    IsAssociatedFunctor proj (NFin.rho n i)
      ((fibreIso n).inv ≫ nerveMap (Pi.eval (fun _ : Fin n => Vect) i) ≫ underlyingIso.hom) :=
  isAssociatedFunctor_of_transformation index (FinPtd.rho.{1} n i)
    (Pi.eval (fun _ : Fin n => Vect) i) (evalTransformation n i)
    (fibreIso n) (fibreIso_hom_ι n) underlyingIso underlyingIso_hom_ι
    (transformationFunctor_comp_index _ _ fun _ => rfl)
    (fun X => isCoCartesianEdge_of_universal _ (isUniversal_evalHom i X))

/-- **Vector spaces over `ℚ` form a symmetric monoidal infinity-category.** -/
instance isSymmetricMonoidal_proj : IsSymmetricMonoidal proj where
  isCoCartesianFibration := isCoCartesianFibration_proj
  segal n := by
    refine ⟨fun i => (fibreIso n).inv ≫ nerveMap (Pi.eval (fun _ : Fin n => Vect) i) ≫
      underlyingIso.hom, fun i => isAssociatedFunctor_rho n i, ?_⟩
    have : IsIso (Pi.lift fun i : Fin n => nerveMap (Pi.eval (fun _ : Fin n => Vect) i)) :=
      isIso_pi_lift_nerveMap_eval _
    have h2 : (Pi.lift fun i : Fin n => (fibreIso n).inv ≫
          nerveMap (Pi.eval (fun _ : Fin n => Vect) i) ≫ underlyingIso.hom) =
        (fibreIso n).inv ≫
          (Pi.lift fun i : Fin n => nerveMap (Pi.eval (fun _ : Fin n => Vect) i)) ≫
            Limits.Pi.map (fun _ : Fin n => underlyingIso.hom) := by
      refine Limits.Pi.hom_ext _ _ fun i => ?_
      simp
    rw [h2]
    have : InnerFibration proj := isCoCartesianFibration_proj.1
    exact isEquivalence_of_isIso _

/-- Vector spaces over `ℚ` with the tensor product over `ℚ`, as a symmetric monoidal
infinity-category. -/
abbrev vectTensor : SymmetricMonoidalInfinityCategory.{1} :=
  ⟨_, proj, inferInstance⟩

/-- The tensor product over `ℚ` of the members of a tuple. -/
def tensorFunctor (n : ℕ) : (Fin n → Vect) ⥤ Vect where
  obj X := ModuleCat.of ℚ (⨂[ℚ] i : Over (FinPtd.fold.{1} n) 0, X i.1)
  map φ := ModuleCat.ofHom (PiTensorProduct.map fun i : Over (FinPtd.fold.{1} n) 0 => (φ i.1).hom)
  map_id _ := ModuleCat.hom_ext PiTensorProduct.map_id
  map_comp φ ψ := ModuleCat.hom_ext (PiTensorProduct.map_comp
    (fun i : Over (FinPtd.fold.{1} n) 0 => (ψ i.1).hom)
    fun i : Over (FinPtd.fold.{1} n) 0 => (φ i.1).hom)

/-- The morphism from a tuple to its tensor product. -/
def foldHom {n : ℕ} (X : Fin n → Vect) : (fam n).obj X ⟶ single.obj ((tensorFunctor n).obj X) :=
  ⟨FinPtd.fold.{1} n, fun
    | ⟨0, _⟩ => tprod ℚ (s := fun i : Over (FinPtd.fold.{1} n) 0 => (X i.1 : Type))⟩

/-- The morphism to the tensor product is universal. -/
theorem isUniversal_foldHom {n : ℕ} (X : Fin n → Vect) : (foldHom X).IsUniversal
  | ⟨0, _⟩ => isUniversal_toPush (FinPtd.fold.{1} n) X ⟨0, Nat.one_pos⟩

/-- The tensor products of tuples, as a natural transformation. -/
def foldTransformation (n : ℕ) : fam n ⟶ tensorFunctor n ⋙ single where
  app X := foldHom X
  naturality _ _ φ := by
    refine hom_ext (funext fun j => ?_) fun
      | ⟨0, _⟩, x => ?_
    · change (some j).bind (FinPtd.fold.{1} n) = (FinPtd.fold.{1} n j).bind some
      exact (Option.bind_fun_some _).symm
    · exact (PiTensorProduct.map_tprod (fun i : Over (FinPtd.fold.{1} n) 0 => (φ i.1).hom)
        fun i => x ⟨i.1, i.2⟩).symm

/-- The tensor product is a functor associated to the fold map. -/
theorem isAssociatedFunctor_fold (n : ℕ) :
    IsAssociatedFunctor proj (NFin.fold n)
      ((fibreIso n).inv ≫ nerveMap (tensorFunctor n) ≫ underlyingIso.hom) :=
  isAssociatedFunctor_of_transformation index (FinPtd.fold.{1} n) (tensorFunctor n)
    (foldTransformation n) (fibreIso n) (fibreIso_hom_ι n) underlyingIso underlyingIso_hom_ι
    (transformationFunctor_comp_index _ _ fun _ => rfl)
    (fun X => isCoCartesianEdge_of_universal _ (isUniversal_foldHom X))

/-- The pairs whose first member is `W`. -/
def pairWith (W : Vect) : Vect ⥤ (Fin 2 → Vect) :=
  Functor.pi' ![(Functor.const Vect).obj W, 𝟭 Vect]

/-- The tensor product over `ℚ` with `W`. -/
abbrev tensorWith (W : Vect) : Vect ⥤ Vect :=
  pairWith W ⋙ tensorFunctor 2

/-- A tensor product of vector spaces over `ℚ` is, with the first variable fixed at `W`, the
nerve of the tensor product over `ℚ` with `W`. -/
theorem exists_isTensorProduct :
    ∃ T, vectTensor.IsTensorProduct T ∧ ∀ W : Vect,
      CartesianMonoidalCategory.lift (const (underlyingIso.hom.app _ (nerveEquiv.symm W)))
          (𝟙 _) ≫ T =
        underlyingIso.inv ≫ nerveMap (tensorWith W) ≫ underlyingIso.hom := by
  let G (i : Fin 2) : (fibre proj (NFin.pt 2) : SSet.{1}) ⟶ underlying proj :=
    (fibreIso 2).inv ≫ nerveMap (Pi.eval (fun _ : Fin 2 => Vect) i) ≫ underlyingIso.hom
  let F := (fibreIso 2).inv ≫ nerveMap (tensorFunctor 2) ≫ underlyingIso.hom
  have : IsIso (Pi.lift fun i : Fin 2 => nerveMap (Pi.eval (fun _ : Fin 2 => Vect) i)) :=
    isIso_pi_lift_nerveMap_eval _
  have hG : Pi.lift G = (fibreIso 2).inv ≫
      (Pi.lift fun i : Fin 2 => nerveMap (Pi.eval (fun _ : Fin 2 => Vect) i)) ≫
        Limits.Pi.map (fun _ : Fin 2 => underlyingIso.hom) := by
    refine Limits.Pi.hom_ext _ _ fun i => ?_
    simp [G]
  have : IsIso (Pi.lift G) := hG ▸ inferInstance
  let M : (underlying proj : SSet.{1}) ⊗ underlying proj ⟶
      ∏ᶜ fun _ : Fin 2 => (underlying proj : SSet.{1}) :=
    Pi.lift ![fst _ _, snd _ _]
  have hM : ∀ {A : SSet.{1}} (a b : A ⟶ (underlying proj : SSet.{1})),
      CartesianMonoidalCategory.lift a b ≫ M = Pi.lift ![a, b] := fun a b =>
    Limits.Pi.hom_ext _ _ fun i => by fin_cases i <;> simp [M]
  refine ⟨M ≫ inv (Pi.lift G) ≫ F, ⟨F, G, isAssociatedFunctor_fold 2,
    fun i => isAssociatedFunctor_rho 2 i, ?_⟩, fun W => ?_⟩
  · have h : Pi.lift ![G 0, G 1] = Pi.lift G :=
      congrArg Pi.lift (funext fun i => by fin_cases i <;> rfl)
    have := isCoCartesianFibration_proj.1
    rw [← Category.assoc, hM, h, IsIso.hom_inv_id_assoc]
    exact areNaturallyEquivalent_refl _
  · have hL : Pi.lift ![const (underlyingIso.hom.app _ (nerveEquiv.symm W)),
        𝟙 (underlying proj : SSet.{1})] =
          (underlyingIso.inv ≫ nerveMap (pairWith W) ≫ (fibreIso 2).hom) ≫ Pi.lift G := by
      refine Limits.Pi.hom_ext _ _ fun i => ?_
      simp only [Limits.Pi.lift_π, Category.assoc, G, Iso.hom_inv_id_assoc]
      rw [← Category.assoc (nerveMap _), ← nerveMap_comp', pairWith, Functor.pi'_eval]
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, nerveMap_const]
        exact ((congrArg (_ ≫ ·) (const_comp _ _)).trans (comp_const _ _)).symm
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        change 𝟙 _ = underlyingIso.inv ≫ 𝟙 (nerve Vect) ≫ underlyingIso.hom
        rw [Category.id_comp, Iso.inv_hom_id]
    rw [← Category.assoc, hM, hL, Category.assoc, IsIso.hom_inv_id_assoc, nerveMap_comp']
    simp only [F, Category.assoc, Iso.hom_inv_id_assoc]

end FoundationalLemmas.TensorPresentable.RatVect
