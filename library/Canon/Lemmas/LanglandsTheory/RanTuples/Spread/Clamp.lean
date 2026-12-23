import Canon.Lemmas.InfinityCat.UniqueLiftsFromStart

/-!
# Clamping one coordinate of an arrow

An arrow in a product `P × Q` and a point `e` of the interval give the arrow whose first
coordinate is run only up to `e` and whose second is kept.  At `e = 1` this is the arrow, at
`e = 0` its first coordinate is constant.

## Main results

* `LanglandsTheory.RanTuples.clampArrow`: the operation, with its source, ends and naturality.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite InfinityCat

noncomputable section

namespace LanglandsTheory.RanTuples

/-- The minimum of two points of the interval. -/
def minMap : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app _ := ↾fun z => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => min ((SSet.stdSimplex.objEquiv z.1).toOrderHom i)
      ((SSet.stdSimplex.objEquiv z.2).toOrderHom i), fun _ _ h =>
        min_le_min ((SSet.stdSimplex.objEquiv z.1).toOrderHom.monotone h)
          ((SSet.stdSimplex.objEquiv z.2).toOrderHom.monotone h)⟩)
  naturality _ _ _ := rfl

variable {P Q T T' : SSet.{u}}

/-- The product of the interval with `T` moved down to `e`. -/
def reparam (e : T ⟶ Δ[1]) : (Δ[1] : SSet.{u}) ⊗ T ⟶ (Δ[1] : SSet.{u}) ⊗ T :=
  lift (((Δ[1] : SSet.{u}) ◁ e) ≫ minMap) (snd _ _)

theorem start_reparam (e : T ⟶ Δ[1]) :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 T) ≫ reparam e =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 T) := by
  apply CartesianMonoidalCategory.hom_ext
  · ext n z
    exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i => min_eq_left (Fin.zero_le _))))
  · simp [reparam]

theorem reparam_one :
    reparam (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : T ⟶ Δ[1]) = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · ext n z
    exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i => min_eq_left (Fin.le_last _))))
  · simp [reparam]

theorem reparam_zero :
    reparam (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : T ⟶ Δ[1]) =
      snd _ _ ≫ lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 T) := by
  apply CartesianMonoidalCategory.hom_ext
  · ext n z
    exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i => min_eq_right (Fin.zero_le _))))
  · simp [reparam]

/-- An arrow in a product with its first coordinate run only up to `e`. -/
def clampArrow (e : T ⟶ Δ[1]) (g : T ⟶ (ihom (Δ[1] : SSet.{u})).obj (P ⊗ Q)) :
    T ⟶ (ihom (Δ[1] : SSet.{u})).obj (P ⊗ Q) :=
  MonoidalClosed.curry (lift (reparam e ≫ MonoidalClosed.uncurry g ≫ fst _ _)
    (MonoidalClosed.uncurry g ≫ snd _ _))

theorem clampArrow_natural (t : T' ⟶ T) (e : T ⟶ Δ[1])
    (g : T ⟶ (ihom (Δ[1] : SSet.{u})).obj (P ⊗ Q)) :
    t ≫ clampArrow e g = clampArrow (t ≫ e) (t ≫ g) := by
  rw [clampArrow, clampArrow, ← MonoidalClosed.curry_natural_left, comp_lift,
    MonoidalClosed.uncurry_natural_left]
  congr 2

theorem clampArrow_source (e : T ⟶ Δ[1]) (g : T ⟶ (ihom (Δ[1] : SSet.{u})).obj (P ⊗ Q)) :
    clampArrow e g ≫ arrowSource (P ⊗ Q) = g ≫ arrowSource (P ⊗ Q) := by
  rw [arrowSource_eq, ← IsDiscreteLeftFibration.lift_const_uncurry,
    ← IsDiscreteLeftFibration.lift_const_uncurry, clampArrow, MonoidalClosed.uncurry_curry,
    comp_lift, reassoc_of% start_reparam e]
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

/-- The second coordinate is kept. -/
theorem clampArrow_snd (e : T ⟶ Δ[1]) (g : T ⟶ (ihom (Δ[1] : SSet.{u})).obj (P ⊗ Q)) :
    clampArrow e g ≫ (ihom (Δ[1] : SSet.{u})).map (snd P Q) =
      g ≫ (ihom (Δ[1] : SSet.{u})).map (snd P Q) := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_natural_right, clampArrow,
    MonoidalClosed.uncurry_curry, lift_snd]

theorem clampArrow_one (g : T ⟶ (ihom (Δ[1] : SSet.{u})).obj (P ⊗ Q)) :
    clampArrow (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) g = g := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [clampArrow, MonoidalClosed.uncurry_curry, reparam_one, Category.id_comp]
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

/-- At `0` the first coordinate is constant at the source. -/
theorem clampArrow_zero_fst (g : T ⟶ (ihom (Δ[1] : SSet.{u})).obj (P ⊗ Q)) :
    clampArrow (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) g ≫
        (ihom (Δ[1] : SSet.{u})).map (fst P Q) =
      g ≫ arrowSource (P ⊗ Q) ≫ fst P Q ≫ constantArrows P := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_natural_right, clampArrow, MonoidalClosed.uncurry_curry, lift_fst,
    reparam_zero, Category.assoc, reassoc_of% IsDiscreteLeftFibration.lift_const_uncurry g,
    arrowSource_eq, constantArrows]
  simp only [← Category.assoc, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    whiskerLeft_snd]

end LanglandsTheory.RanTuples

end
