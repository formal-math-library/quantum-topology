import Canon.RepresentationTheory.Categorification.KLR.Diagram

/-!
# Counting the pieces of a diagram

The number of pieces of a Khovanov–Lauda diagram is invariant under isotopy.  Two linear forms on
combinations of diagrams come from it: the sum of the coefficients of the diagrams without pieces
and the sum of all coefficients.
-/

noncomputable section

open CategoryTheory

namespace KLR

variable {I : Type*} {k : Type*} [CommRing k]


/-- the number of pieces of a diagram, as a functor. -/
def pieceFunctor : DiagramCategory I ⥤ SingleObj (Multiplicative ℕ) :=
  CategoryTheory.Quotient.lift _ (Paths.lift
    { obj := fun _ => SingleObj.star _
      map := fun {_ _} _ => Multiplicative.ofAdd 1 })
    (by
      intro x y p' q' hpq
      induction hpq with
      | refl => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih ih' => exact ih.trans ih'
      | comp _ _ ih ih' => rw [Functor.map_comp, Functor.map_comp, ih, ih']
      | exchange => rfl)

/-- the number of pieces of a diagram. -/
def pieceCount {w w' : Word I} (x : DiagramCategory.mk w ⟶ DiagramCategory.mk w') : ℕ :=
  Multiplicative.toAdd (pieceFunctor.map x)

/-- the number of pieces is additive. -/
theorem pieceCount_comp {w w' w'' : Word I}
    (x : DiagramCategory.mk w ⟶ DiagramCategory.mk w')
    (y : DiagramCategory.mk w' ⟶ DiagramCategory.mk w'') :
    pieceCount (x ≫ y) = pieceCount x + pieceCount y := by
  rw [pieceCount, CategoryTheory.Functor.map_comp]
  exact add_comm _ _

/-- an identity has no piece. -/
theorem pieceCount_id (w : Word I) : pieceCount (𝟙 (DiagramCategory.mk w)) = 0 := by
  rw [pieceCount, CategoryTheory.Functor.map_id]
  rfl

/-- a slice has one piece. -/
theorem pieceCount_hom {w w' : Word I} (s : Slice w w') : pieceCount s.hom = 1 := by
  change Multiplicative.toAdd (Multiplicative.ofAdd 1 * 1) = 1
  rw [mul_one, toAdd_ofAdd]

/-- a diagram without pieces does not change its word. -/
theorem eq_of_pieceCount_eq_zero {w w' : Word I}
    (x : DiagramCategory.mk w ⟶ DiagramCategory.mk w') : pieceCount x = 0 → w = w' := by
  refine DiagramCategory.induction (P := fun {v v'} y => pieceCount y = 0 → v = v')
    (fun _ _ => rfl) (fun y t _ h => ?_) x
  rw [pieceCount_comp, pieceCount_hom] at h
  omega

/-- whiskering keeps the number of pieces. -/
theorem pieceCount_whisker (l r : Word I) (F : Word I → Word I) (hF : ∀ w, F w = l ++ w ++ r)
    {w w' : Word I} (x : DiagramCategory.mk w ⟶ DiagramCategory.mk w') :
    pieceCount (w := F w) (w' := F w') ((whisker l r F hF).map x) = pieceCount x := by
  refine DiagramCategory.induction (P := fun {v v'} y =>
    pieceCount (w := F v) (w' := F v') ((whisker l r F hF).map y) = pieceCount y)
    (fun v => ?_) (fun y t hy => ?_) x
  · exact ((congrArg (pieceCount (w := F v) (w' := F v))
      ((whisker l r F hF).map_id (DiagramCategory.mk v))).trans (pieceCount_id (F v))).trans
        (pieceCount_id v).symm
  · refine ((congrArg (pieceCount (w := F _) (w' := F _))
      (((whisker l r F hF).map_comp y t.hom).trans
        (congrArg (_ ≫ ·) (whisker_map_slice l r F hF t)))).trans
          (pieceCount_comp (w := F _) (w' := F _) (w'' := F _) _ _)).trans ?_
    exact ((congrArg₂ (· + ·) hy (pieceCount_hom _)).trans
      (congrArg (pieceCount y + ·) (pieceCount_hom t).symm)).trans (pieceCount_comp _ _).symm

/-- the sum of the coefficients of the diagrams without pieces. -/
def flatCoeff {w w' : Word I} : (Free.of k (DiagramCategory.mk w) ⟶ Free.of k (DiagramCategory.mk w')) →ₗ[k] k :=
  Finsupp.linearCombination k fun x => if pieceCount x = 0 then 1 else 0

/-- the value on one diagram. -/
theorem flatCoeff_single {w w' : Word I}
    (x : DiagramCategory.mk w ⟶ DiagramCategory.mk w') (c : k) :
    flatCoeff (Finsupp.single x c : (Free.of k (DiagramCategory.mk w) ⟶ Free.of k (DiagramCategory.mk w'))) =
      if pieceCount x = 0 then c else 0 := by
  rw [flatCoeff]
  erw [Finsupp.linearCombination_single]
  split_ifs <;> simp

/-- The coefficient of the diagrams without pieces is multiplicative. -/
theorem flatCoeff_comp {w w' w'' : Word I}
    (a : Free.of k (DiagramCategory.mk w) ⟶ Free.of k (DiagramCategory.mk w'))
    (b : Free.of k (DiagramCategory.mk w') ⟶ Free.of k (DiagramCategory.mk w'')) :
    flatCoeff (a ≫ b) = flatCoeff a * flatCoeff b := by
  conv_lhs => rw [← Finsupp.sum_single a, ← Finsupp.sum_single b]
  conv_rhs => rw [← Finsupp.sum_single a, ← Finsupp.sum_single b]
  simp only [Finsupp.sum]
  erw [Preadditive.sum_comp, map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  erw [Preadditive.comp_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  erw [Free.single_comp_single, flatCoeff_single, flatCoeff_single, flatCoeff_single,
    pieceCount_comp]
  split_ifs <;> first | (exfalso; omega) | simp

/-- The sum of all coefficients. -/
def coeffSum {w w' : Word I} :
    (Free.of k (DiagramCategory.mk w) ⟶ Free.of k (DiagramCategory.mk w')) →ₗ[k] k :=
  Finsupp.linearCombination k fun _ => 1

/-- The sum of the coefficients of one diagram. -/
theorem coeffSum_single {w w' : Word I}
    (x : DiagramCategory.mk w ⟶ DiagramCategory.mk w') (c : k) :
    coeffSum (Finsupp.single x c :
      Free.of k (DiagramCategory.mk w) ⟶ Free.of k (DiagramCategory.mk w')) = c :=
  (Finsupp.linearCombination_single k c x).trans (mul_one c)

end KLR
