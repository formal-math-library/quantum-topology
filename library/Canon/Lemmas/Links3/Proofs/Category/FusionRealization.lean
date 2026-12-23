import Canon.Lemmas.Links3.FusionCategory.CorrespondingFunctors
import Canon.Lemmas.Links3.Proofs.Category.FusionMatrices
import Canon.Other.Proofs.Lemmas.Category.FusionBases.Equivalence
import Canon.Published3.FusionCategory.RealizationTensorFunctor

/-!
# The functor from coordinates to a category with bases of its fusion spaces

Some proofs use the functor that sends a based graded space to the direct sum of the simple objects
with its labels. The official functor `Published3.SplittingBases.realize` starts from the official
category in coordinates. A based graded space is an object of that category, with the same labels
and the same matrices of morphisms, and the two functors agree on it, also as monoidal functors. The
official functor is for fusion categories, in which the simple objects have dual objects.

## Main definitions and results

* `Published3.Links.FusionRealization.coordinates`: the equivalence from the based graded spaces to
  the official category in coordinates.
* `Published3.Links.FusionRealization.realizeIso`: the functors agree.
* `Published3.Links.FusionRealization.realizeIso_isMonoidal`: their monoidal structures agree.
-/

universe w v v' u

open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal

noncomputable section

namespace Published3.Links.FusionRealization

open FSymbol FSymbol.Realization.Decomp FSymbolSystem FusionBases FusionMatrices
open Canon.GradedVect (matrix homMk single)

variable {k : Type v'} [Field k] {L : Type u}

section Lines

open scoped Classical in
/-- The inclusion of the line of a basis vector into a based graded space. -/
def lineι (X : Canon.GradedVect k L) (a : L) (i : X.Index) (h : X.degree i = a) :
    (single a : Canon.GradedVect k L) ⟶ X :=
  homMk (fun _ t => if t = i then 1 else 0) fun _ t h' => if_neg fun e => h' (by rw [e, h])

open scoped Classical in
/-- The projection of a based graded space onto the line of a basis vector. -/
def lineπ (X : Canon.GradedVect k L) (a : L) (i : X.Index) (h : X.degree i = a) :
    X ⟶ (single a : Canon.GradedVect k L) :=
  homMk (fun t _ => if t = i then 1 else 0) fun t _ h' => if_neg fun e => h' (by rw [e, h])

theorem lineι_comp_comp_lineπ {X Y : Canon.GradedVect k L} (f : X ⟶ Y) {a b : L} {i : X.Index}
    {j : Y.Index} (hi : X.degree i = a) (hj : Y.degree j = b) (s t : PUnit) :
    matrix (lineι X a i hi ≫ f ≫ lineπ Y b j hj) s t = matrix f i j := by
  classical
  simp [lineι, lineπ, Matrix.mul_apply]

theorem lineι_comp_lineπ {X : Canon.GradedVect k L} {a : L} {i : X.Index} (hi : X.degree i = a) :
    lineι X a i hi ≫ lineπ X a i hi = 𝟙 (single a : Canon.GradedVect k L) := by
  classical
  ext s t
  simp [lineι, lineπ, Matrix.mul_apply, Canon.GradedVect.matrix_id_apply]

theorem lineι_comp_lineπ_of_ne {X : Canon.GradedVect k L} {a : L} {i j : X.Index}
    (hi : X.degree i = a) (hj : X.degree j = a) (h : i ≠ j) :
    lineι X a i hi ≫ lineπ X a j hj = 0 := by
  classical
  ext s t
  simp [lineι, lineπ, Matrix.mul_apply, h.symm]

theorem sum_lineπ_comp_lineι (X : Canon.GradedVect k L) :
    ∑ i, lineπ X (X.degree i) i rfl ≫ lineι X (X.degree i) i rfl = 𝟙 X := by
  classical
  ext s t
  simp [lineι, lineπ, Matrix.mul_apply, Canon.GradedVect.matrix_id_apply, Matrix.sum_apply, eq_comm]

end Lines

variable [Fintype L] [DecidableEq L]

section Labels

variable (T : FSymbolSystem k L)

/-- The object of the official category in coordinates with the labels of a based graded space. -/
def labels (X : Canon.GradedVect k L) : T.MatrixCat :=
  ⟨X.Index, X.fintype, fun i => some (X.degree i)⟩

variable {T}

theorem degree_eq {X : Canon.GradedVect k L} {a : L} (i : Members (labels T X) a) :
    X.degree i.1 = a :=
  Option.some.inj i.2

variable (T) in
theorem sum_members (X : Canon.GradedVect k L) : ∑ a, ∑ i : Members (labels T X) a,
    lineπ X a i.1 (degree_eq i) ≫ lineι X a i.1 (degree_eq i) = 𝟙 X := by
  classical
  rw [← sum_lineπ_comp_lineι X, ← Finset.sum_fiberwise Finset.univ X.degree]
  refine Finset.sum_congr rfl fun a _ => Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_subtype (Finset.univ.filter fun i => X.degree i = a)
      (p := fun i => some (X.degree i) = some a) (fun i => by simp) _).symm
  obtain ⟨i, hi⟩ := i
  obtain rfl : X.degree i = a := Option.some.inj hi
  rfl

end Labels

variable (S : Canon.FusionSymbols k L)

/-- A based graded space is the direct sum of the lines of its basis vectors. -/
def lines (T : FSymbolSystem k L) (X : S.Cat) :
    (bases S).toRealization.Decomp (Members (labels T X)) X where
  ι _ i := lineι X _ i.1 (degree_eq i)
  π _ i := lineπ X _ i.1 (degree_eq i)
  ι_π _ i := lineι_comp_lineπ (degree_eq i)
  ι_π_of_ne _ i j h := lineι_comp_lineπ_of_ne (degree_eq i) (degree_eq j) fun e => h (Subtype.ext e)
  sum_π_ι := sum_members T X

/-- The coefficients of a morphism between the lines are the entries of its matrix. -/
theorem entry_lines (T : FSymbolSystem k L) {X Y : S.Cat} (f : X ⟶ Y) (a : L)
    (i : Members (labels T X) a) (j : Members (labels T Y) a) :
    (lines S T X).entry (lines S T Y) f a i j = matrix f i.1 j.1 := by
  refine Canon.GradedVect.isSplittingFamily_single.coeff_eq ?_
  refine (Canon.GradedVect.hom_single_eq_smul a _).trans ?_
  rw [← lineι_comp_comp_lineπ f (degree_eq i) (degree_eq j) PUnit.unit PUnit.unit]
  rfl

variable {C : Type w} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (B : Canon.FusionBases k C S.fusion S.unit)
  (hB : ∀ a, ∃ b, Nonempty (ExactPairing ((official B).X a) ((official B).X b)))

/-- The decomposition of the based graded spaces into lines. -/
def lineChoice : (bases S).toRealization.DecompChoice where
  idx X := Members (labels ((official B).fSymbolSystem hB) X)
  decomp := lines S _

/-- The functor from the based graded spaces to the official category in coordinates. It keeps the
labels and the matrices. -/
def coordinates : S.Cat ⥤ ((official B).fSymbolSystem hB).MatrixCat :=
  chosenTransferFunctor (R' := ((official B).fSymbolSystem hB).standardBases.toRealization)
    (lineChoice S B hB) fun X => memberDecomp (labels _ X)

theorem coordinates_obj (X : S.Cat) : (coordinates S B hB).obj X = labels _ X :=
  rfl

/-- A morphism corresponds to its image in coordinates. -/
theorem rel_coordinates_map {X Y : S.Cat} (f : X ⟶ Y) :
    Rel (R' := ((official B).fSymbolSystem hB).standardBases.toRealization)
      ((lineChoice S B hB).decomp X) ((lineChoice S B hB).decomp Y) (memberDecomp (labels _ X))
      (memberDecomp (labels _ Y)) f ((coordinates S B hB).map f) :=
  rel_chosenTransferFunctor_map (lineChoice S B hB)
    (fun X => memberDecomp (labels ((official B).fSymbolSystem hB) X)) f

theorem coordinates_map_apply {X Y : S.Cat} (f : X ⟶ Y) (i : Canon.GradedVect.Index X)
    (j : Canon.GradedVect.Index Y) : ((coordinates S B hB).map f).1 i j = matrix f i j := by
  by_cases h : Canon.GradedVect.degree X i = Canon.GradedVect.degree Y j
  · let i' : Members (labels ((official B).fSymbolSystem hB) X) _ := ⟨i, congrArg some h⟩
    let j' : Members (labels ((official B).fSymbolSystem hB) Y) _ := ⟨j, rfl⟩
    exact (entry_memberDecomp _ _ i' j').symm.trans
      ((rel_coordinates_map S B hB f _ i' j').symm.trans (entry_lines S _ f _ i' j'))
  · rw [Canon.GradedVect.matrix_eq_zero f h]
    exact FusionMat.val_eq_zero _ fun h' => h (Option.some.inj h'.1)

/-- The based graded spaces are equivalent to the official category in coordinates. -/
instance coordinates_isEquivalence : (coordinates S B hB).IsEquivalence := by
  have : HasFiniteBiproducts S.Cat := Abelian.hasFiniteBiproducts
  exact chosenTransferFunctor_isEquivalence_of_generates _ _
    (FusionMat.realization_generates ((official B).fSymbolSystem hB).coherent)

variable [HasFiniteBiproducts C]

/-- The decomposition of the image of a based graded space under the official functor. -/
def members (X : S.Cat) : (official B).toRealization.Decomp
    (Members (labels ((official B).fSymbolSystem hB) X))
    ((coordinates S B hB ⋙ (official B).realize hB).obj X) :=
  (official B).sumDecomp (Members (labels _ X))

/-- A morphism corresponds to its image under the official functor. -/
theorem rel_realize_map (X Y : S.Cat) (f : X ⟶ Y) : Rel ((lineChoice S B hB).decomp X)
    ((lineChoice S B hB).decomp Y) (members S B hB X) (members S B hB Y) f
    ((coordinates S B hB ⋙ (official B).realize hB).map f) := fun a i j =>
  (rel_coordinates_map S B hB f a i j).trans (rel_chosenTransferFunctor_map
    ((official B).fSymbolSystem hB).memberChoice (fun Y => (official B).sumDecomp (Members Y))
    ((coordinates S B hB).map f) a i j)

/-- The direct sum of a single object. -/
def sumOneIso (X : C) : (⨁ fun _ : PUnit.{u + 1} => X) ≅ X where
  hom := biproduct.π (fun _ : PUnit.{u + 1} => X) PUnit.unit
  inv := biproduct.ι (fun _ : PUnit.{u + 1} => X) PUnit.unit
  hom_inv_id := biproduct.hom_ext _ _ fun _ => biproduct.hom_ext' _ _ fun _ => by simp
  inv_hom_id := by simp

omit [Fintype L] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The standard basis vectors are carried to the given ones. -/
theorem incl_comp_tensoratorHom (a b c : L) :
    B.incl a b c ≫ ((sumOneIso (B.obj a)).inv ⊗ₘ (sumOneIso (B.obj b)).inv) ≫
      B.tensoratorHom S (single a) (single b) =
        (sumOneIso (B.obj c)).inv ≫ B.realizeMap S (Canon.FusionBases.standardIncl S a b c) := by
  refine biproduct.hom_ext _ _ fun x => ?_
  obtain ⟨⟨⟨⟩, ⟨⟩⟩, z, hz⟩ := x
  have h1 := B.ι_realizeMap_π S (Canon.FusionBases.standardIncl S a b c) PUnit.unit
    ⟨(PUnit.unit, PUnit.unit), z, hz⟩
  simp only [sumOneIso, Category.assoc]
  refine Eq.trans ?_ h1.symm
  simp only [Canon.FusionBases.tensoratorHom, biproduct.lift_π, tensorHom_comp_tensorHom_assoc]
  by_cases h : c = z
  · subst h
    simp [Canon.FusionBases.standardIncl, B.incl_proj a b c hz]
  · simp [Canon.FusionBases.scalarHom, h, B.incl_proj_of_ne a b h]

/-- The line of a label is carried to the object of this label. -/
def lineIso (a : L) : (B.skeletalFunctor S).obj ((bases S).X a) ≅ (official B).X a :=
  sumOneIso (B.obj a)

/-- **The functors agree**: a based graded space and its official coordinates have the same image,
and so have a morphism of based graded spaces and its matrix. -/
def realizeIso : coordinates S B hB ⋙ (official B).realize hB ≅ B.realize S :=
  isoOfRel (G := B.skeletalFunctor S) (lineChoice S B hB) (members S B hB)
    (fun X => ((lineChoice S B hB).decomp X).map (B.skeletalFunctor S) (lineIso S B))
    (rel_realize_map S B hB) fun _ _ f => rel_map _ _ _ _ f

variable {S B} (hF : ∀ x y z w p q, B.symbol x y z w p q = S.F x y z w p q)

omit [HasFiniteBiproducts C] in
include hF in
/-- The bases of the lines have the same F-symbols as the official standard bases. -/
theorem fSymbol_eq : (bases S).toRealization.fSymbol =
    ((official B).fSymbolSystem hB).standardBases.toRealization.fSymbol := by
  refine (fSymbol_bases S).trans (Eq.trans ?_
    (FusionMat.realization_fSymbol ((official B).fSymbolSystem hB).coherent).symm)
  funext x y z w p q
  exact ((fSymbol_official B x y z w p q).trans (hF x y z w p q)).symm

/-- The functor to the official category in coordinates as a monoidal functor. -/
@[instance_reducible]
def coordinatesMonoidal : (coordinates S B hB).Monoidal :=
  (chosenTransferFunctorCoreMonoidal (lineChoice S B hB)
    (fun X => memberDecomp (labels ((official B).fSymbolSystem hB) X)) (fSymbol_eq hB hF)
    (bases S).isUnital ((official B).fSymbolSystem hB).standardBases.isUnital).toMonoidal

/-- **The monoidal structures agree.** -/
theorem realizeIso_isMonoidal :
    letI := coordinatesMonoidal hB hF
    letI := (official B).realizeMonoidal hB
    letI := (B.skeletalCoreMonoidal S hF).toMonoidal
    NatTrans.IsMonoidal (F₂ := B.skeletalFunctor S) (realizeIso S B hB).hom := by
  let _ := coordinatesMonoidal hB hF
  let _ := (official B).realizeMonoidal hB
  let _ := (B.skeletalCoreMonoidal S hF).toMonoidal
  refine isoOfRel_isMonoidal (R' := (official B).toRealization) (lineChoice S B hB) _ _
    (rel_realize_map S B hB) (fun _ _ f => rel_map _ _ _ _ f) (fun X Y => ?_)
    (fun X Y => rel_map_μ _ _ (incl_comp_tensoratorHom S B) _ _ _)
    (η := (bases S).unitIso) (η' := (official B).unitIso) ?_ (rel_map_ε _ _ ?_ _)
  · have h1 := rel_chosenTransferFunctorμ (lineChoice S B hB)
      (R' := ((official B).fSymbolSystem hB).standardBases.toRealization)
      (fun X => memberDecomp (labels ((official B).fSymbolSystem hB) X)) X Y
    have h2 := (rel_chosenTransferFunctorμ ((official B).fSymbolSystem hB).memberChoice
      (fun Y => (official B).sumDecomp (Members Y)) ((coordinates S B hB).obj X)
      ((coordinates S B hB).obj Y)).comp (rel_chosenTransferFunctor_map
        ((official B).fSymbolSystem hB).memberChoice (fun Y => (official B).sumDecomp (Members Y))
        (μ (coordinates S B hB) X Y))
    rw [Category.id_comp] at h2
    exact fun a i j => (h1 a i j).trans (h2 a i j)
  · have h1 := rel_chosenTransferFunctorε (lineChoice S B hB)
      (R' := ((official B).fSymbolSystem hB).standardBases.toRealization)
      (fun X => memberDecomp (labels ((official B).fSymbolSystem hB) X)) (bases S).unitIso
      ((official B).fSymbolSystem hB).standardBases.unitIso
    have h2 := (rel_chosenTransferFunctorε ((official B).fSymbolSystem hB).memberChoice
      (fun Y => (official B).sumDecomp (Members Y))
      ((official B).fSymbolSystem hB).standardBases.unitIso (official B).unitIso).comp
        (rel_chosenTransferFunctor_map ((official B).fSymbolSystem hB).memberChoice
          (fun Y => (official B).sumDecomp (Members Y)) (ε (coordinates S B hB)))
    rw [Category.id_comp] at h2
    exact fun a i j => (h1 a i j).trans (h2 a i j)
  · exact (Category.comp_id _).symm.trans (congrArg (ε (B.skeletalFunctor S) ≫ ·)
      ((B.skeletalFunctor S).map_id _).symm)

end Published3.Links.FusionRealization
