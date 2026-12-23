/-
Path objects of weak equivalences of Morita contexts.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.TwoOfThree
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Transport
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Simplices.Mixing.Central
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Simplices.Path.JoinCentral
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Simplices.Surjective

/-!
# Path objects

The collage of a morphism `Φ : X ⟶ Y` of linear Gray monoids over a braided category has two
objects, and the unit of `Y` is a point from each of them to the second one.  The squares from the
first object to itself consist of an object `x` of `X`, an object `y` of `Y` and an equivalence from
the image of `x` to `y`.

## Main definitions

* `arrowCat Φ`: the collage.
* `arrowPoint Φ`: the points.

## Main results

* `exists_path`: a weak equivalence out of a complete context is a section of a strictly surjective
  weak equivalence, followed by a strictly surjective one.
-/

universe w u v₁ u₁

open CategoryTheory HigherFusion
open ShortProofs.HigherFusion (InvertibleContext)

namespace FurtherProofs.MultifusionClassification

open Cells GrayWords PathObj
open GrayCategories (collageCat cell_functor cell_collageHalf)
open LinearGrayCat.Functor (IsWeakEquivalence isWeakEquivalence_id)

section

variable {k : Type w} [Field k]

/-- A functor that is an equivalence stays one when it is tensored with a unit. -/
theorem isEquivalence_right_along {D D' : LinearGrayCat.{w, u} k (Fin 1)} {Φ : D ⟶ D'}
    (hΦ : (Φ.fn 0 0).IsEquivalence) :
    ((Φ.fn 0 0).comp (D'.right (i := 0) (D'.unit 0))).IsEquivalence := by
  refine ⟨fun x y => ?_, fun c => ?_⟩
  · have := hΦ.1 x y
    have : ((D'.right (i := 0) (D'.unit 0)).map (Φ.obj 0 0 x) (Φ.obj 0 0 y)).IsEquivalence :=
      isEquivalence_of_heq (P := 𝟭 (Φ.obj 0 0 x ⟶ Φ.obj 0 0 y)) (D'.tensor_unit _).symm
        (D'.tensor_unit _).symm (D'.right_unit _ _).symm
    exact inferInstanceAs ((Φ.fn 0 0).map x y ⋙ (D'.right _).map _ _).IsEquivalence
  · obtain ⟨x, hx⟩ := hΦ.2 c
    rw [← D'.tensor_unit (Φ.obj 0 0 x)] at hx
    exact ⟨x, hx⟩

/-- A linear Gray category with a surjective equivalence to one with duals has duals. -/
theorem hasDuals_of_surjective {ι : Type} {D D' : LinearGrayCat.{w, u} k ι} (Φ : D ⟶ D')
    (hs : ∀ i j, Function.Surjective (Φ.obj i j))
    (hΦ : ∀ i j x y, ((Φ.fn i j).map x y).IsEquivalence) (h : D'.HasDuals) : D.HasDuals := by
  intro i j x
  obtain ⟨⟨y, hy⟩, z, hz⟩ := h (Φ.obj i j x)
  obtain ⟨y, rfl⟩ := hs _ _ y
  obtain ⟨z, rfl⟩ := hs _ _ z
  exact ⟨⟨y, isDualPair_of_map Φ hΦ hy⟩, z, isDualPair_of_map Φ hΦ hz⟩

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {X Y : CentralCat.{w, u} k (Fin 1) E}

/-- The half-braiding of a unit is trivial. -/
theorem cell_halfBraiding_unit (X : CentralCat.{w, u} k (Fin 1) E) (e : E) :
    Cells.cell (X.central.halfBraiding e (X.toGrayCat.unit 0)).hom = 1 := by
  have h := (centralCore X.central).half_tensor e (X.toGrayCat.unit 0) (X.toGrayCat.unit 0)
  rw [tensorRight_unit, tensorLeft_unit, X.toGrayCat.unit_tensor] at h
  exact (mul_cell_cancel _ ((one_mul _).trans h)).symm

variable (Φ : X ⟶ Y)

/-- The source and the target of a morphism as the two objects of one linear Gray category. -/
abbrev arrowCat : CentralCat.{w, u} k Bool E := (collageCat Φ).reindex fun b => ((0 : Fin 1), b)

/-- The unit of the target as a point from both objects to the second one. -/
def arrowPoint (b : Bool) : (arrowCat Φ).toGrayCat.hom b true := Y.toGrayCat.unit 0

/-- Tensoring with the points is an equivalence on categories of 1-morphisms. -/
theorem isEquivalence_arrowPoint (b : Bool) (x y : (arrowCat Φ).toGrayCat.hom true true) :
    (((arrowCat Φ).toGrayCat.left (l := true) (arrowPoint Φ b)).map x y).IsEquivalence :=
  (isEquivalence_left_unit Y.toGrayCat).1 x y

/-- The objects of the source have identities as squares. -/
theorem exists_arrow : ∃ S : X.reindex (fun _ => 0) ⟶
      (pathCat (arrowCat Φ) (arrowPoint Φ)).reindex fun _ : Fin 1 => false,
    S ≫ CentralCat.reindexHom _ (pathCatFst (arrowCat Φ) (arrowPoint Φ)) = 𝟙 _ ∧
      S ≫ CentralCat.reindexHom _ (pathCatSnd (arrowCat Φ) (arrowPoint Φ)
        (isEquivalence_arrowPoint Φ)) = CentralCat.reindexHom (fun _ => 0) Φ := by
  refine exists_join (g := fun _ : Fin 1 => false) (isEquivalence_arrowPoint Φ)
    (𝟙 (X.reindex fun _ => 0)) (CentralCat.reindexHom (fun _ => 0) Φ) ⟨?_⟩ fun i e => ?_
  · intro i j x y f f' α
    exact (cell_functor (Y.toGrayCat.tensor_unit _) (Y.toGrayCat.tensor_unit _)
      (Y.toGrayCat.right_unit _ _) _).trans (cell_functor (Y.toGrayCat.unit_tensor _)
        (Y.toGrayCat.unit_tensor _) (Y.toGrayCat.left_unit _ _) _).symm
  · have h := (cell_collageHalf Φ e (i := 0) (j := 0) (Y.toGrayCat.unit 0)).trans
      (cell_halfAlong Φ e (Y.toGrayCat.unit 0))
    rw [cell_halfBraiding_unit, mul_one, tensorRight_unit] at h
    have h : Cells.cell ((arrowCat Φ).central.halfBraiding e (arrowPoint Φ false)).hom =
      Cells.cell (B := (arrowCat Φ).toGrayCat.hom false true) (compatIso Φ 0 e).hom := h
    refine (congrArg₂ (· * ·) ((congrArg (tensorRight (arrowCat Φ).toGrayCat (arrowPoint Φ false))
      (cell_compatIso_id (X.reindex fun _ : Fin 1 => 0) i e)).trans (map_one _)) h).trans
        ((one_mul _).trans ?_)
    exact (tensorLeft_unit Y.toGrayCat _).symm

end

variable {k : Type u} [Field k] {z z' : BimoduleContext k 0}

/-- The path object of a weak equivalence out of a complete context, for the corners. -/
theorem exists_path_corner (θ : z ⟶ z') (hz : isComplete z) :
    ∃ (P : BimoduleContext k 0) (s : (corner 0).obj z ⟶ P) (p : P ⟶ (corner 0).obj z)
      (q : P ⟶ (corner 0).obj z'), s ≫ p = 𝟙 _ ∧ s ≫ q = (corner 0).map θ ∧
        IsStrictlySurjective p ∧ IsStrictlySurjective q := by
  obtain ⟨S, hS, hS'⟩ := exists_arrow θ.1
  let hl := isEquivalence_arrowPoint θ.1
  have hr : ((arrowCat θ.1).toGrayCat.right (i := false) (arrowPoint θ.1 false)).IsEquivalence :=
    isEquivalence_right_along ⟨θ.2.isEquivalence 0 0, hz θ⟩
  let p := CentralCat.reindexHom (fun _ : Fin 1 => false)
    (pathCatFst (arrowCat θ.1) (arrowPoint θ.1))
  let q := CentralCat.reindexHom (fun _ : Fin 1 => false)
    (pathCatSnd (arrowCat θ.1) (arrowPoint θ.1) hl)
  have hp (i j : Fin 1) : Function.Surjective (p.functor.obj i j) :=
    fst_surjective (i := false) (j := false) (isEquivalence_left_unit (gray z'))
  have hq (i j : Fin 1) : Function.Surjective (q.functor.obj i j) := snd_surjective hr
  have hp' : IsWeakEquivalence p.functor :=
    isWeakEquivalence_of_surjective hp fun _ _ => isEquivalence_fstFun (hl false)
  have hq' : IsWeakEquivalence q.functor :=
    isWeakEquivalence_of_surjective hq fun _ _ => isEquivalence_sndFun hl hr.1
  have hX := ((corner 0).obj z).isInvertible
  let P : BimoduleContext k 0 := ⟨_, InvertibleContext.of_isWeakEquivalence hX p hp'
    (hasDuals_of_surjective p.functor hp hp'.isEquivalence hX.hasDuals)⟩
  have hS₁ : IsWeakEquivalence S.functor := isWeakEquivalence_of_comp_right hp'
    ((congrArg (fun f => IsWeakEquivalence (CentralCat.Hom.functor f)) hS).mpr
      (isWeakEquivalence_id _))
  exact ⟨P, ⟨S, hS₁⟩, ⟨p, hp'⟩, ⟨q, hq'⟩, Subtype.ext hS, Subtype.ext hS',
    ⟨hp 0 0, Hom.fst_surjective (hl false)⟩, hq 0 0, Hom.snd_surjective hr.1⟩

/-- **Path objects**: a weak equivalence out of a complete context is a section of a strictly
surjective weak equivalence, followed by a strictly surjective one. -/
theorem exists_path (θ : z ⟶ z') (hz : isComplete z) :
    ∃ (P : BimoduleContext k 0) (s : z ⟶ P) (p : P ⟶ z) (q : P ⟶ z'),
      s ≫ p = 𝟙 z ∧ s ≫ q = θ ∧ IsStrictlySurjective p ∧ IsStrictlySurjective q := by
  have h : corner (k := k) (0 : Fin 1) = 𝟭 _ :=
    congrArg BimoduleContext.reindex (Subsingleton.elim (fun _ : Fin 1 => (0 : Fin 1)) id)
  have h' := exists_path_corner θ hz
  rw [h] at h'
  exact h'

end FurtherProofs.MultifusionClassification
