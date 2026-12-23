import Canon.HigherCat.Adjoints
import Canon.HigherCat.InvertibleObj
import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Canon.Lemmas.HigherCat.BarSpace
import Canon.Lemmas.HigherCat.InvertibleComponent
import Canon.Lemmas.HigherCat.OrderedGammaInvertible
import Mathlib.Algebra.Group.Pi.Units

/-!
# Invertible morphisms of the double delooping of a commutative monoid

The `Γ`-object of the double bar construction of a commutative monoid `A` is the symmetric
monoidal 2-category with one object, one 1-morphism and the elements of `A` as 2-morphisms,
composed by addition.  Its object and its 1-morphism are invertible
(`barGamma.isInvertibleObj`, `barGamma.isInvertible_cells_one`), and its 2-morphisms are all
invertible exactly when every element of `A` has an additive inverse
(`barGamma.forall_isInvertible_cells_two_iff`): an arrow of a slice of the bar construction is
invertible exactly when its label has an additive inverse (`isInvertible_barSet_slice_iff`).
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace TensorCat

/-- In a simplicial space with at most one arrow every arrow is an identity, hence
invertible. -/
theorem isInvertible_of_subsingleton (S : SimplicialObject SSet.{u})
    [Subsingleton ((S _⦋1⦌) _⦋0⦌)] (e : (S _⦋1⦌) _⦋0⦌) : IsInvertible S e := by
  have h := isInvertible_degenerate S ((S.δ 0).app (op ⦋0⦌) e)
  rwa [Subsingleton.elim ((S.σ 0).app (op ⦋0⦌) ((S.δ 0).app (op ⦋0⦌) e)) e] at h

variable {k : ℕ} {A : Type u} [AddCommMonoid A]

/-- In a slice of the bar construction of a commutative monoid in direction `i`, over a grid
with a single cell in every other direction, an arrow is invertible exactly when its label has
an additive inverse. -/
theorem isInvertible_barSet_slice_iff (i : Fin k) (m : Fin k → SimplexCategory)
    (hm : ∀ j, j ≠ i → (m j).len = 1)
    (e : ((sliceFunctor i m).op ⋙ barSet k A).obj (op ⦋1⦌)) :
    IsInvertible (((sliceFunctor i m).op ⋙ barSet k A : SSet.{u}) ⋙ discrete) e ↔
      IsAddUnit (e.1 (GridVertex.low _) (GridVertex.high _)) := by
  have hM : ∀ j, ((sliceFunctor i m).obj ⦋1⦌ j).len = 1 := fun j => by
    rw [sliceFunctor_len]
    split
    · rfl
    · exact hm j ‹_›
  rw [isInvertible_comp_discrete_iff_exists_compStruct]
  constructor
  · rintro ⟨h, -⟩
    obtain ⟨τ, hτ₂, hτ₁⟩ := (exists_compStruct_edgeOfSimplex_id_iff _ e).1 h
    have hτ₂' : ((sliceFunctor i m).op ⋙ barSet k A).map
        (SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega)).op τ = e := by
      rw [subinterval_zero_one_eq_δ]
      exact hτ₂
    have key := barSet_slice_apply_δ_one i m hm τ
    rw [hτ₂'] at key
    have h0 : (((sliceFunctor i m).op ⋙ barSet k A).map (SimplexCategory.δ (1 : Fin 3)).op τ).1
        (GridVertex.low _) (GridVertex.high _) = 0 :=
      (congrArg (fun t : ((sliceFunctor i m).op ⋙ barSet k A).obj (op ⦋1⦌) =>
        t.1 (GridVertex.low _) (GridVertex.high _)) hτ₁).trans (barSet_slice_σ_apply i m _ _ _)
    exact IsAddUnit.of_add_eq_zero _ (key.symm.trans h0)
  · intro h
    obtain ⟨b, hb⟩ := h.exists_neg
    obtain ⟨e', he'⟩ := barSet.exists_apply_low_high_eq (A := A) hM b
    obtain ⟨τ, ⟨hτ₁, hτ₂⟩, -⟩ := barSet_slice_existsUnique_glue A i m 1 1 e e'
    obtain ⟨τ', ⟨hτ'₁, hτ'₂⟩, -⟩ := barSet_slice_existsUnique_glue A i m 1 1 e' e
    refine ⟨(exists_compStruct_edgeOfSimplex_id_iff _ e).2 ⟨τ, ?_, ?_⟩,
      (exists_compStruct_id_edgeOfSimplex_iff _ e).2 ⟨τ', ?_, ?_⟩⟩
    · have : ((sliceFunctor i m).op ⋙ barSet k A).map (SimplexCategory.δ (2 : Fin 3)).op τ =
          e := by
        rw [← subinterval_zero_one_eq_δ]
        exact hτ₁
      exact this
    · refine barSet.ext_of_len_eq_one hM ?_
      exact ((barSet_slice_apply_δ_one i m hm τ).trans
        (by rw [hτ₁, hτ₂]; exact (congrArg (_ + ·) he').trans hb)).trans (barSet_slice_σ_apply i m _ _ _).symm
    · have : ((sliceFunctor i m).op ⋙ barSet k A).map (SimplexCategory.δ (0 : Fin 3)).op τ' =
          e := by
        rw [← subinterval_one_one_eq_δ]
        exact hτ'₂
      exact this
    · refine barSet.ext_of_len_eq_one hM ?_
      exact ((barSet_slice_apply_δ_one i m hm τ').trans
        (by rw [hτ'₁, hτ'₂]; exact ((congrArg (· + _) he').trans (add_comm _ _)).trans hb)).trans (barSet_slice_σ_apply i m _ _ _).symm

/-- The functor sending a simplex `a` to the multi-index `(1, a)` of the 2-morphisms in two
directions is the slice functor in the second direction over the multi-index `(1, 1)`. -/
theorem sectL_comp_cellIndexFunctor_two :
    Prod.sectL SimplexCategory ⦋0⦌ ⋙ cellIndexFunctor 2 2 =
      sliceFunctor (1 : Fin 2) (fun _ => ⦋1⦌) := by
  apply Functor.pi_ext
  intro i
  fin_cases i <;> rfl

/-- In the bar construction of a commutative monoid read along a functor of multi-indices that
is a slice functor in direction `i`, over a grid with a single cell in every other direction,
an arrow is invertible exactly when its label has an additive inverse. -/
theorem isInvertible_barSet_comp_iff (G : SimplexCategory ⥤ (Fin k → SimplexCategory))
    (i : Fin k) (m : Fin k → SimplexCategory) (hG : G = sliceFunctor i m)
    (hm : ∀ j, j ≠ i → (m j).len = 1) (e : (G.op ⋙ barSet k A).obj (op ⦋1⦌)) :
    IsInvertible ((G.op ⋙ barSet k A : SSet.{u}) ⋙ discrete) e ↔
      IsAddUnit (e.1 (GridVertex.low _) (GridVertex.high _)) := by
  subst hG
  exact isInvertible_barSet_slice_iff i m hm e

namespace barGamma

/-- A level of the `Γ`-object of the bar construction whose multi-index has an entry `0` has
one vertex. -/
theorem subsingleton_obj (m : ℕ) {K : Fin k → SimplexCategory} {i : Fin k}
    (h : (K i).len = 0) :
    Subsingleton (((((barGamma k).obj (AddCommMonCat.of A)).obj m).obj (op K)) _⦋0⦌) :=
  ⟨fun c c' => funext fun β =>
    ((boxSubmonoid.eq_zero_of_len_eq_zero h (c β)).trans
      (boxSubmonoid.eq_zero_of_len_eq_zero h (c' β)).symm)⟩

/-- Every object of the `Γ`-object of the bar construction in at least one direction is
invertible: there is one object. -/
theorem isInvertibleObj (x : (((barGamma (k + 1)).obj (AddCommMonCat.of A)).obj (1 : ℕ)).Obj) :
    IsInvertibleObj ((barGamma (k + 1)).obj (AddCommMonCat.of A)) x := by
  have hs : Subsingleton (((barGamma (k + 1)).obj (AddCommMonCat.of A)).obj (1 : ℕ)).Obj :=
    subsingleton_obj (A := A) 1 (K := zeroIndex (k + 1)) (i := 0) rfl
  have key : ∀ a b : (((barGamma (k + 1)).obj (AddCommMonCat.of A)).obj (1 : ℕ)).Obj,
      IsEquivalentObj (((barGamma (k + 1)).obj (AddCommMonCat.of A)).obj (1 : ℕ)) a b :=
    fun a b => by
      obtain rfl : a = b := Subsingleton.elim a b
      exact isEquivalentObj_self _ _
  exact ⟨x, (fun _ => 0 : Fin 2 → boxSubmonoid A (zeroIndex (k + 1))),
    (fun _ => 0 : Fin 0 → boxSubmonoid A (zeroIndex (k + 1))), key _ _, key _ _, key _ _⟩

/-- The 1-morphisms of the `Γ`-object of the double bar construction are invertible: there is
one 1-morphism. -/
theorem isInvertible_cells_one
    (e : ((((((barGamma 2).obj (AddCommMonCat.of A)).obj (1 : ℕ)).cells 1 ⋙
      (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋0⦌) : SimplicialObject SSet.{u}) _⦋1⦌)
        _⦋0⦌)) :
    IsInvertible ((((barGamma 2).obj (AddCommMonCat.of A)).obj (1 : ℕ)).cells 1 ⋙
      (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋0⦌)) e := by
  have hs : Subsingleton ((((((barGamma 2).obj (AddCommMonCat.of A)).obj (1 : ℕ)).cells 1 ⋙
      (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋0⦌) : SimplicialObject SSet.{u}) _⦋1⦌)
        _⦋0⦌) :=
    subsingleton_obj (A := A) 1 (K := (cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌)) (i := 1) rfl
  exact isInvertible_of_subsingleton _ e

/-- The 2-morphisms of the `Γ`-object of the double bar construction of a commutative monoid
`A` are the elements of `A`, composed by addition: they are all invertible exactly when every
element of `A` has an additive inverse. -/
theorem forall_isInvertible_cells_two_iff :
    (∀ e : ((((((barGamma 2).obj (AddCommMonCat.of A)).obj (1 : ℕ)).cells 2 ⋙
        (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋0⦌) : SimplicialObject SSet.{u}) _⦋1⦌)
          _⦋0⦌),
      IsInvertible ((((barGamma 2).obj (AddCommMonCat.of A)).obj (1 : ℕ)).cells 2 ⋙
        (evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋0⦌)) e) ↔
      ∀ a : A, IsAddUnit a := by
  let G : SimplexCategory ⥤ (Fin 2 → SimplexCategory) :=
    Prod.sectL SimplexCategory ⦋0⦌ ⋙ cellIndexFunctor 2 2
  have hm : ∀ j : Fin 2, j ≠ 1 → ((fun _ => ⦋1⦌ : Fin 2 → SimplexCategory) j).len = 1 :=
    fun _ _ => rfl
  have hM : ∀ j : Fin 2, ((G.obj ⦋1⦌) j).len = 1 := fun j => by
    fin_cases j <;> rfl
  let φ : (G.op ⋙ ((barGamma 2).obj (AddCommMonCat.of A)).obj (1 : ℕ)) ⟶
      (G.op ⋙ barSet 2 (Fin 1 → A) : SSet.{u}) ⋙ discrete :=
    Functor.whiskerLeft G.op (barGammaObjIso A 1).hom
  let ψ : (G.op ⋙ barSet 2 (Fin 1 → A) : SSet.{u}) ⋙ discrete ⟶
      (G.op ⋙ ((barGamma 2).obj (AddCommMonCat.of A)).obj (1 : ℕ)) :=
    Functor.whiskerLeft G.op (barGammaObjIso A 1).inv
  constructor
  · intro h a
    obtain ⟨x, hx⟩ := barSet.exists_apply_low_high_eq (A := Fin 1 → A) hM (fun _ => a)
    have h1 := (h ((ψ.app (op ⦋1⦌)).app (op ⦋0⦌) x)).map φ
    have h2 : IsAddUnit (x.1 (GridVertex.low _) (GridVertex.high _)) :=
      (isInvertible_barSet_comp_iff G 1 _ sectL_comp_cellIndexFunctor_two hm x).1 h1
    rw [hx] at h2
    exact (Pi.isAddUnit_iff.1 h2) 0
  · intro h e
    have h1 : IsInvertible ((G.op ⋙ barSet 2 (Fin 1 → A) : SSet.{u}) ⋙ discrete)
        ((φ.app (op ⦋1⦌)).app (op ⦋0⦌) e) :=
      (isInvertible_barSet_comp_iff G 1 _ sectL_comp_cellIndexFunctor_two hm _).2
        (Pi.isAddUnit_iff.2 fun _ => h _)
    exact h1.map ψ

end barGamma

end HigherCat
