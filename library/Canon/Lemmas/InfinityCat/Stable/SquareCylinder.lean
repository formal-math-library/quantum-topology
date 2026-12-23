import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.AlgebraicTopology.SimplicialSet.UnitSquare
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.Limits.ConeSpace

/-!
# Pushout and pullback squares on cylinders

A square `z : Δ[1] ⊗ Δ[1] ⟶ X` gives a cocone on its span and a cone on its cospan, by the maps
that collapse an end of the cylinders on the horns onto a corner.  Its two triangles form a
pushout square exactly when this cocone is a colimit cocone, and a pullback square exactly when
this cone is final.

## Main results

* `InfinityCat.isPushoutSquare_iff_isColimitCocone`
* `InfinityCat.isPullbackSquare_iff_isFinalCone`
* `InfinityCat.squareTriangle_hom_ext`: a square is determined by its two triangles.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X : SSet.{u}}

/-- The larger of two coordinates, as a map of the square to the interval. -/
def squareMax : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] where
  app _ := ↾fun st => SSet.stdSimplex.objMk
    ⟨fun l => max (SSet.stdSimplex.asOrderHom st.1 l) (SSet.stdSimplex.asOrderHom st.2 l),
      fun _ _ hij => max_le_max ((SSet.stdSimplex.asOrderHom st.1).monotone hij)
        ((SSet.stdSimplex.asOrderHom st.2).monotone hij)⟩
  naturality _ _ _ := rfl

/-- The smaller of two coordinates, as a map of the square to the interval. -/
def squareMin : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] where
  app _ := ↾fun st => SSet.stdSimplex.objMk
    ⟨fun l => min (SSet.stdSimplex.asOrderHom st.1 l) (SSet.stdSimplex.asOrderHom st.2 l),
      fun _ _ hij => min_le_min ((SSet.stdSimplex.asOrderHom st.1).monotone hij)
        ((SSet.stdSimplex.asOrderHom st.2).monotone hij)⟩
  naturality _ _ _ := rfl

/-- The larger coordinate is the second one along the start of the interval. -/
theorem whiskerRight_δ_one_squareMax :
    (SSet.stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ Δ[1] ≫ squareMax = snd _ _ := by
  ext m ⟨a, t⟩
  refine SSet.stdSimplex.ext _ _ fun l => ?_
  have : SSet.stdSimplex.asOrderHom a l = 0 := Subsingleton.elim (α := Fin 1) _ _
  change max ((1 : Fin 2).succAbove (SSet.stdSimplex.asOrderHom a l))
    (SSet.stdSimplex.asOrderHom t l) = SSet.stdSimplex.asOrderHom t l
  rw [this]
  exact (by decide : ∀ b : Fin 2, max ((1 : Fin 2).succAbove (0 : Fin 1)) b = b) _

/-- The smaller coordinate is the second one along the end of the interval. -/
theorem whiskerRight_δ_zero_squareMin :
    (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ Δ[1] ≫ squareMin = snd _ _ := by
  ext m ⟨a, t⟩
  refine SSet.stdSimplex.ext _ _ fun l => ?_
  have : SSet.stdSimplex.asOrderHom a l = 0 := Subsingleton.elim (α := Fin 1) _ _
  change min ((0 : Fin 2).succAbove (SSet.stdSimplex.asOrderHom a l))
    (SSet.stdSimplex.asOrderHom t l) = SSet.stdSimplex.asOrderHom t l
  rw [this]
  exact (by decide : ∀ b : Fin 2, min ((0 : Fin 2).succAbove (0 : Fin 1)) b = b) _

/-- The collapse of the cylinder on the span of the square onto the square: the two arms go to
the upper and to the left edge, the end of the cylinder to the lower right corner. -/
noncomputable def spanCollapse : (Λ[2, 0] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] ⊗ Δ[1] :=
  (horn₂₀.isPushout.map (tensorRight (Δ[1] : SSet.{u}))).desc
    (lift squareMax (snd _ _)) (lift (snd _ _) squareMax) (by
      change _ ▷ _ ≫ _ = _ ▷ _ ≫ _
      simp only [comp_lift, whiskerRight_δ_one_squareMax, whiskerRight_snd])

/-- The collapse of the cylinder on the cospan of the square onto the square: the two arms go to
the right and to the lower edge, the start of the cylinder to the upper left corner. -/
noncomputable def cospanCollapse : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] ⊗ Δ[1] :=
  (horn₂₂.isPushout.map (tensorRight (Δ[1] : SSet.{u}))).desc
    (lift (snd _ _) squareMin) (lift squareMin (snd _ _)) (by
      change _ ▷ _ ≫ _ = _ ▷ _ ≫ _
      simp only [comp_lift, whiskerRight_δ_zero_squareMin, whiskerRight_snd])

/-- The collapse on the arm to the upper edge. -/
theorem ι₀₁_spanCollapse :
    horn₂₀.ι₀₁.{u} ▷ Δ[1] ≫ spanCollapse = lift squareMax (snd _ _) :=
  (horn₂₀.isPushout.map (tensorRight (Δ[1] : SSet.{u}))).inl_desc _ _ _

/-- The collapse on the arm to the left edge. -/
theorem ι₀₂_spanCollapse :
    horn₂₀.ι₀₂.{u} ▷ Δ[1] ≫ spanCollapse = lift (snd _ _) squareMax :=
  (horn₂₀.isPushout.map (tensorRight (Δ[1] : SSet.{u}))).inr_desc _ _ _

/-- The collapse on the arm to the right edge. -/
theorem ι₀₂_cospanCollapse :
    horn₂₂.ι₀₂.{u} ▷ Δ[1] ≫ cospanCollapse = lift (snd _ _) squareMin :=
  (horn₂₂.isPushout.map (tensorRight (Δ[1] : SSet.{u}))).inl_desc _ _ _

/-- The collapse on the arm to the lower edge. -/
theorem ι₁₂_cospanCollapse :
    horn₂₂.ι₁₂.{u} ▷ Δ[1] ≫ cospanCollapse = lift squareMin (snd _ _) :=
  (horn₂₂.isPushout.map (tensorRight (Δ[1] : SSet.{u}))).inr_desc _ _ _

/-- A square is determined by its two triangles. -/
theorem squareTriangle_hom_ext {F G : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ X}
    (h : ∀ i, squareTriangle F i = squareTriangle G i) : F = G := by
  suffices key : ∀ (m : SimplexCategoryᵒᵖ) (s : (Δ[1] ⊗ Δ[1] : SSet.{u}).obj m), ∃ (i : Fin 2)
      (φ : (Δ[2] : SSet.{u}).obj m), s = (lift
        (SSet.yonedaEquiv.symm (stdSimplex.triangle 0 (1 - i) 1 (Fin.zero_le _) (Fin.le_last _)))
        (SSet.yonedaEquiv.symm (stdSimplex.triangle 0 i 1 (Fin.zero_le _) (Fin.le_last _))) :
          (Δ[2] : SSet.{u}) ⟶ _).app m φ by
    ext m s
    obtain ⟨i, φ, rfl⟩ := key m s
    have e := SSet.yonedaEquiv.injective (h i)
    exact congrArg (fun ψ : (Δ[2] : SSet.{u}) ⟶ X => ψ.app m φ) e
  intro m ⟨a, b⟩
  by_cases hc : ∃ l, SSet.stdSimplex.asOrderHom a l = 1 ∧ SSet.stdSimplex.asOrderHom b l = 0
  · obtain ⟨l, hla, hlb⟩ := hc
    refine ⟨0, SSet.stdSimplex.objMk ⟨fun j =>
      (![![0, 0], ![1, 2]] : Fin 2 → Fin 2 → Fin 3) (SSet.stdSimplex.asOrderHom a j)
        (SSet.stdSimplex.asOrderHom b j), fun p q hpq => by
      have hQ : ∀ a a' b b' : Fin 2, a ≤ a' → b ≤ b' →
          (![![0, 0], ![1, 2]] : Fin 2 → Fin 2 → Fin 3) a b ≤ ![![0, 0], ![1, 2]] a' b' := by
        decide
      exact hQ _ _ _ _ ((SSet.stdSimplex.asOrderHom a).monotone hpq)
        ((SSet.stdSimplex.asOrderHom b).monotone hpq)⟩, ?_⟩
    have hne : ∀ j, ¬ (SSet.stdSimplex.asOrderHom a j = 0 ∧ SSet.stdSimplex.asOrderHom b j = 1) := by
      rintro j ⟨hja, hjb⟩
      rcases le_total l j with hlj | hlj
      · have := (SSet.stdSimplex.asOrderHom a).monotone hlj
        rw [hla, hja] at this
        exact absurd this (by decide)
      · have := (SSet.stdSimplex.asOrderHom b).monotone hlj
        rw [hlb, hjb] at this
        exact absurd this (by decide)
    have hQ : ∀ a b : Fin 2, ¬ (a = 0 ∧ b = 1) →
        a = ![0, 1, 1] ((![![0, 0], ![1, 2]] : Fin 2 → Fin 2 → Fin 3) a b) ∧
          b = ![0, 0, 1] ((![![0, 0], ![1, 2]] : Fin 2 → Fin 2 → Fin 3) a b) := by
      decide
    exact Prod.ext (SSet.stdSimplex.ext _ _ fun j => (hQ _ _ (hne j)).1)
      (SSet.stdSimplex.ext _ _ fun j => (hQ _ _ (hne j)).2)
  · push Not at hc
    refine ⟨1, SSet.stdSimplex.objMk ⟨fun j =>
      (![![0, 1], ![0, 2]] : Fin 2 → Fin 2 → Fin 3) (SSet.stdSimplex.asOrderHom a j)
        (SSet.stdSimplex.asOrderHom b j), fun p q hpq => by
      have hQ : ∀ a a' b b' : Fin 2, a ≤ a' → b ≤ b' →
          (![![0, 1], ![0, 2]] : Fin 2 → Fin 2 → Fin 3) a b ≤ ![![0, 1], ![0, 2]] a' b' := by
        decide
      exact hQ _ _ _ _ ((SSet.stdSimplex.asOrderHom a).monotone hpq)
        ((SSet.stdSimplex.asOrderHom b).monotone hpq)⟩, ?_⟩
    have hQ : ∀ a b : Fin 2, (a = 1 → b ≠ 0) →
        a = ![0, 0, 1] ((![![0, 1], ![0, 2]] : Fin 2 → Fin 2 → Fin 3) a b) ∧
          b = ![0, 1, 1] ((![![0, 1], ![0, 2]] : Fin 2 → Fin 2 → Fin 3) a b) := by
      decide
    exact Prod.ext (SSet.stdSimplex.ext _ _ fun j => (hQ _ _ (hc j)).1)
      (SSet.stdSimplex.ext _ _ fun j => (hQ _ _ (hc j)).2)

/-- The interchange of the two coordinates. -/
noncomputable abbrev squareTransposition : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift (snd _ _) (fst _ _)

variable {K : SSet.{u}} {p : K ⟶ X}

/-- The square of a cocone along an edge of the shape, from its cylinder. -/
theorem coconeSquare_eq_cylinder (c : (coconeSpace p) _⦋0⦌) (e : Δ[1] ⟶ K) :
    coconeSquare c e = squareTransposition ≫ e ▷ Δ[1] ≫ coconeCylinder c := by
  have h : SSet.yonedaEquiv.symm (coconeLegs c) =
      SSet.yonedaEquiv.symm c ≫ pullback.fst _ _ := (yonedaEquiv_symm_comp c _).symm
  have hw : (Δ[1] : SSet.{u}) ◁ lift e (stdSimplex.isTerminalObj₀.from _) =
      squareTransposition ≫ e ▷ Δ[1] ≫
        lift (snd K Δ[1]) (lift (fst K Δ[1]) (const (stdSimplex.obj₀Equiv.symm 0))) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  rw [coconeSquare, MonoidalClosed.uncurry_natural_left, hw, coconeCylinder]
  simp only [Category.assoc]
  exact congrArg (fun L => squareTransposition ≫ e ▷ (Δ[1] : SSet.{u}) ≫ _ ≫
    MonoidalClosed.uncurry (MonoidalClosed.uncurry L)) h

/-- The square of a cone along an edge of the shape, from its cylinder. -/
theorem coneSquare_eq_cylinder (c : (coneSpace p) _⦋0⦌) (e : Δ[1] ⟶ K) :
    coneSquare c e = squareTransposition ≫ e ▷ Δ[1] ≫ coneCylinder c := by
  have h : SSet.yonedaEquiv.symm (coneLegs c) =
      SSet.yonedaEquiv.symm c ≫ pullback.fst _ _ := (yonedaEquiv_symm_comp c _).symm
  have hw : (Δ[1] : SSet.{u}) ◁ lift e (stdSimplex.isTerminalObj₀.from _) =
      squareTransposition ≫ e ▷ Δ[1] ≫
        lift (𝟙 K) (const (stdSimplex.obj₀Equiv.symm 0)) ▷ Δ[1] ≫
          lift (snd (K ⊗ Δ[0]) Δ[1]) (fst (K ⊗ Δ[0]) Δ[1]) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp)
      (CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  rw [coneSquare, MonoidalClosed.uncurry_natural_left, hw, coneCylinder, coneSpaceCylinder]
  simp only [Category.assoc]
  exact congrArg (fun L => squareTransposition ≫ e ▷ (Δ[1] : SSet.{u}) ≫ _ ≫ _ ≫
    MonoidalClosed.uncurry (MonoidalClosed.uncurry L)) h

variable (z : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ X)

/-- The half of a square through a corner, as a simplex. -/
theorem unitSquareTriangle_map_simplex (i j : Fin 2) :
    ((unitSquareTriangle i j).map z).simplex = z.app _
      (SSet.stdSimplex.triangle 0 i 1 (Fin.zero_le _) (Fin.le_last _),
        SSet.stdSimplex.triangle 0 j 1 (Fin.zero_le _) (Fin.le_last _)) :=
  rfl

/-- A triangle of a square after a map of squares. -/
theorem squareTriangle_comp_square (ψ : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) (i : Fin 2) :
    squareTriangle (ψ ≫ z) i = z.app _ (ψ.app _
      (SSet.stdSimplex.triangle 0 (1 - i) 1 (Fin.zero_le _) (Fin.le_last _),
        SSet.stdSimplex.triangle 0 i 1 (Fin.zero_le _) (Fin.le_last _))) := by
  rw [squareTriangle, SSet.yonedaEquiv_comp]
  refine congrArg (fun x => z.app _ (ψ.app _ x)) (Prod.ext ?_ ?_) <;>
    exact SSet.stdSimplex.ext _ _ fun _ => rfl

/-- The collapsed cocone of a square starts at its span. -/
theorem ι₀_spanCollapse_comp :
    ι₀ ≫ spanCollapse ≫ z = hornSpan ((unitSquareEdge 0 0 1 0).map z)
      ((unitSquareEdge 0 0 0 1).map z) := by
  refine horn₂₀.isPushout.hom_ext ?_ ?_
  · rw [hornSpan, horn₂₀.isPushout.inl_desc, ← ι₀_comp_assoc, ← Category.assoc
      (horn₂₀.ι₀₁ ▷ _), ι₀₁_spanCollapse]
    refine SSet.yonedaEquiv.injective ?_
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    refine congrArg (z.app _) (Prod.ext ?_ ?_) <;>
      exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
  · rw [hornSpan, horn₂₀.isPushout.inr_desc, ← ι₀_comp_assoc, ← Category.assoc
      (horn₂₀.ι₀₂ ▷ _), ι₀₂_spanCollapse]
    refine SSet.yonedaEquiv.injective ?_
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    refine congrArg (z.app _) (Prod.ext ?_ ?_) <;>
      exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

/-- The collapsed cocone of a square ends at its lower right corner. -/
theorem ι₁_spanCollapse_comp :
    ι₁ ≫ spanCollapse ≫ z = const (z.app _ (unitSquareVertex 1 1)) := by
  refine horn₂₀.isPushout.hom_ext ?_ ?_
  · rw [← ι₁_comp_assoc, ← Category.assoc (horn₂₀.ι₀₁ ▷ _), ι₀₁_spanCollapse, comp_const]
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp]
    change _ = X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (z.app _ (unitSquareVertex 1 1))
    refine Eq.trans (congrArg (z.app _) (Prod.ext ?_ ?_)) (NatTrans.naturality_apply z _ _) <;>
      exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
  · rw [← ι₁_comp_assoc, ← Category.assoc (horn₂₀.ι₀₂ ▷ _), ι₀₂_spanCollapse, comp_const]
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp]
    change _ = X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (z.app _ (unitSquareVertex 1 1))
    refine Eq.trans (congrArg (z.app _) (Prod.ext ?_ ?_)) (NatTrans.naturality_apply z _ _) <;>
      exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

/-- The triangles of the collapsed square of the upper arm. -/
theorem squareTriangle_ι₀₁_spanCollapse :
    squareTriangle (squareTransposition ≫ horn₂₀.ι₀₁ ▷ Δ[1] ≫ spanCollapse ≫ z) 1 =
        ((unitSquareTriangle 1 0).map z).simplex ∧
      squareTriangle (squareTransposition ≫ horn₂₀.ι₀₁ ▷ Δ[1] ≫ spanCollapse ≫ z) 0 =
        X.σ 1 ((unitSquareEdge 0 0 1 1).map z).edge := by
  rw [← Category.assoc (horn₂₀.ι₀₁ ▷ _), ι₀₁_spanCollapse, ← Category.assoc,
    squareTriangle_comp_square, squareTriangle_comp_square]
  constructor
  · rw [unitSquareTriangle_map_simplex]
    refine congrArg (z.app _) (Prod.ext ?_ ?_) <;>
      exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
  · refine Eq.trans (congrArg (z.app _) (Prod.ext ?_ ?_)) (NatTrans.naturality_apply z
      (SimplexCategory.σ (1 : Fin 2)).op _) <;>
      exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

/-- The triangles of the collapsed square of the left arm. -/
theorem squareTriangle_ι₀₂_spanCollapse :
    squareTriangle (squareTransposition ≫ horn₂₀.ι₀₂ ▷ Δ[1] ≫ spanCollapse ≫ z) 1 =
        ((unitSquareTriangle 0 1).map z).simplex ∧
      squareTriangle (squareTransposition ≫ horn₂₀.ι₀₂ ▷ Δ[1] ≫ spanCollapse ≫ z) 0 =
        X.σ 1 ((unitSquareEdge 0 0 1 1).map z).edge := by
  rw [← Category.assoc (horn₂₀.ι₀₂ ▷ _), ι₀₂_spanCollapse, ← Category.assoc,
    squareTriangle_comp_square, squareTriangle_comp_square]
  constructor
  · rw [unitSquareTriangle_map_simplex]
    refine congrArg (z.app _) (Prod.ext ?_ ?_) <;>
      exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
  · refine Eq.trans (congrArg (z.app _) (Prod.ext ?_ ?_)) (NatTrans.naturality_apply z
      (SimplexCategory.σ (1 : Fin 2)).op _) <;>
      exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

/-- The triangles of the collapsed square of the right arm. -/
theorem squareTriangle_ι₀₂_cospanCollapse :
    squareTriangle (squareTransposition ≫ horn₂₂.ι₀₂ ▷ Δ[1] ≫ cospanCollapse ≫ z) 0 =
        ((unitSquareTriangle 1 0).map z).simplex ∧
      squareTriangle (squareTransposition ≫ horn₂₂.ι₀₂ ▷ Δ[1] ≫ cospanCollapse ≫ z) 1 =
        X.σ 0 ((unitSquareEdge 0 0 1 1).map z).edge := by
  rw [← Category.assoc (horn₂₂.ι₀₂ ▷ _), ι₀₂_cospanCollapse, ← Category.assoc,
    squareTriangle_comp_square, squareTriangle_comp_square]
  constructor
  · rw [unitSquareTriangle_map_simplex]
    refine congrArg (z.app _) (Prod.ext ?_ ?_) <;>
      exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
  · refine Eq.trans (congrArg (z.app _) (Prod.ext ?_ ?_)) (NatTrans.naturality_apply z
      (SimplexCategory.σ (0 : Fin 2)).op _) <;>
      exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

/-- The triangles of the collapsed square of the lower arm. -/
theorem squareTriangle_ι₁₂_cospanCollapse :
    squareTriangle (squareTransposition ≫ horn₂₂.ι₁₂ ▷ Δ[1] ≫ cospanCollapse ≫ z) 0 =
        ((unitSquareTriangle 0 1).map z).simplex ∧
      squareTriangle (squareTransposition ≫ horn₂₂.ι₁₂ ▷ Δ[1] ≫ cospanCollapse ≫ z) 1 =
        X.σ 0 ((unitSquareEdge 0 0 1 1).map z).edge := by
  rw [← Category.assoc (horn₂₂.ι₁₂ ▷ _), ι₁₂_cospanCollapse, ← Category.assoc,
    squareTriangle_comp_square, squareTriangle_comp_square]
  constructor
  · rw [unitSquareTriangle_map_simplex]
    refine congrArg (z.app _) (Prod.ext ?_ ?_) <;>
      exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
  · refine Eq.trans (congrArg (z.app _) (Prod.ext ?_ ?_)) (NatTrans.naturality_apply z
      (SimplexCategory.σ (0 : Fin 2)).op _) <;>
      exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

/-- The collapsed cone of a square starts at its upper left corner. -/
theorem ι₀_cospanCollapse_comp :
    ι₀ ≫ cospanCollapse ≫ z = const (z.app _ (unitSquareVertex 0 0)) := by
  refine horn₂₂.isPushout.hom_ext ?_ ?_
  · rw [← ι₀_comp_assoc, ← Category.assoc (horn₂₂.ι₀₂ ▷ _), ι₀₂_cospanCollapse, comp_const]
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp]
    change _ = X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (z.app _ (unitSquareVertex 0 0))
    refine Eq.trans (congrArg (z.app _) (Prod.ext ?_ ?_)) (NatTrans.naturality_apply z _ _) <;>
      exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
  · rw [← ι₀_comp_assoc, ← Category.assoc (horn₂₂.ι₁₂ ▷ _), ι₁₂_cospanCollapse, comp_const]
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp]
    change _ = X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (z.app _ (unitSquareVertex 0 0))
    refine Eq.trans (congrArg (z.app _) (Prod.ext ?_ ?_)) (NatTrans.naturality_apply z _ _) <;>
      exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

/-- The collapsed cone of a square ends at its cospan. -/
theorem ι₁_cospanCollapse_comp :
    ι₁ ≫ cospanCollapse ≫ z = hornCospan ((unitSquareEdge 1 0 1 1).map z)
      ((unitSquareEdge 0 1 1 1).map z) := by
  refine horn₂₂.isPushout.hom_ext ?_ ?_
  · rw [hornCospan, horn₂₂.isPushout.inl_desc, ← ι₁_comp_assoc, ← Category.assoc
      (horn₂₂.ι₀₂ ▷ _), ι₀₂_cospanCollapse]
    refine SSet.yonedaEquiv.injective ?_
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    refine congrArg (z.app _) (Prod.ext ?_ ?_) <;>
      exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl
  · rw [hornCospan, horn₂₂.isPushout.inr_desc, ← ι₁_comp_assoc, ← Category.assoc
      (horn₂₂.ι₁₂ ▷ _), ι₁₂_cospanCollapse]
    refine SSet.yonedaEquiv.injective ?_
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    refine congrArg (z.app _) (Prod.ext ?_ ?_) <;>
      exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl

/-- Maps out of a cylinder on the span agree when their squares along both arms do. -/
theorem spanCylinder_hom_ext {F G : (Λ[2, 0] : SSet.{u}) ⊗ Δ[1] ⟶ X}
    (h₁ : squareTransposition ≫ horn₂₀.ι₀₁ ▷ Δ[1] ≫ F = squareTransposition ≫ horn₂₀.ι₀₁ ▷ Δ[1] ≫ G)
    (h₂ : squareTransposition ≫ horn₂₀.ι₀₂ ▷ Δ[1] ≫ F = squareTransposition ≫ horn₂₀.ι₀₂ ▷ Δ[1] ≫ G) : F = G := by
  have : IsIso (squareTransposition : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ _) :=
    ⟨squareTransposition, by simp, by simp⟩
  exact (horn₂₀.isPushout.map (tensorRight (Δ[1] : SSet.{u}))).hom_ext
    ((cancel_epi squareTransposition).1 h₁) ((cancel_epi squareTransposition).1 h₂)

/-- Maps out of a cylinder on the cospan agree when their squares along both arms do. -/
theorem cospanCylinder_hom_ext {F G : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ X}
    (h₁ : squareTransposition ≫ horn₂₂.ι₀₂ ▷ Δ[1] ≫ F = squareTransposition ≫ horn₂₂.ι₀₂ ▷ Δ[1] ≫ G)
    (h₂ : squareTransposition ≫ horn₂₂.ι₁₂ ▷ Δ[1] ≫ F = squareTransposition ≫ horn₂₂.ι₁₂ ▷ Δ[1] ≫ G) : F = G := by
  have : IsIso (squareTransposition : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ _) :=
    ⟨squareTransposition, by simp, by simp⟩
  exact (horn₂₂.isPushout.map (tensorRight (Δ[1] : SSet.{u}))).hom_ext
    ((cancel_epi squareTransposition).1 h₁) ((cancel_epi squareTransposition).1 h₂)

variable [Quasicategory X]

/-- **A square is a pushout square exactly when its collapse is a colimit cocone.** -/
theorem isPushoutSquare_iff_isColimitCocone :
    IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ↔
      IsColimitCocone (spanCollapse ≫ z) (z.app _ (unitSquareVertex 1 1)) := by
  obtain ⟨a₁, a₀⟩ := squareTriangle_ι₀₁_spanCollapse z
  obtain ⟨b₁, b₀⟩ := squareTriangle_ι₀₂_spanCollapse z
  constructor
  · rintro ⟨c, e₁, e₂, e₃, e₄, hc⟩
    rw [coconeSquare_eq_cylinder] at e₁ e₂ e₃ e₄
    have he : coconeCylinder c = spanCollapse ≫ z := by
      refine spanCylinder_hom_ext (squareTriangle_hom_ext fun i => ?_) (squareTriangle_hom_ext fun i => ?_) <;>
        fin_cases i
      exacts [e₂.trans a₀.symm, e₁.trans a₁.symm, e₄.trans b₀.symm, e₃.trans b₁.symm]
    have hx : coconeApex c = z.app _ (unitSquareVertex 1 1) := by
      have h := congrArg (fun φ : (Λ[2, 0] : SSet.{u}) ⟶ X => φ.app _
        (horn₂₀.ι₀₁.app _ (stdSimplex.obj₀Equiv.symm 0)))
        ((congrArg (ι₁ ≫ ·) he).symm.trans (ι₁_coconeCylinder c)).symm
      rw [ι₁_spanCollapse_comp] at h
      exact (const_app_vertex _ _).symm.trans (h.trans (const_app_vertex _ _))
    rw [← he, ← hx]
    exact isColimitCocone_of_sset hc
  · intro h
    obtain ⟨c, he, hx⟩ := exists_coconeCylinder_eq (spanCollapse ≫ z) _
      (ι₀_spanCollapse_comp z) (ι₁_spanCollapse_comp z)
    rw [← he, ← hx] at h
    refine ⟨c, ?_, ?_, ?_, ?_, h.sset⟩ <;> rw [coconeSquare_eq_cylinder, he]
    exacts [a₁, a₀, b₁, b₀]

/-- **A square is a pullback square exactly when its collapse is a final cone.** -/
theorem isPullbackSquare_iff_isFinalCone :
    IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ↔
      IsFinalCone (cospanCollapse ≫ z) (z.app _ (unitSquareVertex 0 0)) := by
  obtain ⟨a₁, a₀⟩ := squareTriangle_ι₀₂_cospanCollapse z
  obtain ⟨b₁, b₀⟩ := squareTriangle_ι₁₂_cospanCollapse z
  constructor
  · rintro ⟨c, e₁, e₂, e₃, e₄, hc⟩
    rw [coneSquare_eq_cylinder] at e₁ e₂ e₃ e₄
    have he : coneCylinder c = cospanCollapse ≫ z := by
      refine cospanCylinder_hom_ext (squareTriangle_hom_ext fun i => ?_) (squareTriangle_hom_ext fun i => ?_) <;>
        fin_cases i
      exacts [e₁.trans a₁.symm, e₂.trans a₀.symm, e₃.trans b₁.symm, e₄.trans b₀.symm]
    have hx : coneApex c = z.app _ (unitSquareVertex 0 0) := by
      have h := congrArg (fun φ : (Λ[2, 2] : SSet.{u}) ⟶ X => φ.app _
        (horn₂₂.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 0)))
        ((congrArg (ι₀ ≫ ·) he).symm.trans (ι₀_coneCylinder c)).symm
      rw [ι₀_cospanCollapse_comp] at h
      exact (const_app_vertex _ _).symm.trans (h.trans (const_app_vertex _ _))
    rw [← he, ← hx]
    exact (isLimitCone_iff_isFinalCone c).1 hc
  · intro h
    obtain ⟨c, he, hx⟩ := exists_coneCylinder_eq (p := hornCospan _ _) (cospanCollapse ≫ z) _
      (ι₀_cospanCollapse_comp z) (ι₁_cospanCollapse_comp z)
    rw [← he, ← hx] at h
    refine ⟨c, ?_, ?_, ?_, ?_, (isLimitCone_iff_isFinalCone c).2 h⟩ <;>
      rw [coneSquare_eq_cylinder, he]
    exacts [a₁, a₀, b₁, b₀]

end InfinityCat
