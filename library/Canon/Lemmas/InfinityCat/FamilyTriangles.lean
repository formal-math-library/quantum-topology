import Canon.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoCartesianFunctorEdge
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.Operators.PointwiseFibre
import Canon.Lemmas.InfinityCat.PrLExchange.SquarePasting

/-!
# Triangles of families in coCartesian fibrations

## Main results

* `InfinityCat.exists_triangle_of_coCartesian`: a family of arrows out of the source of a family of
  coCartesian arrows factors through it.
* `InfinityCat.exists_comparison_of_coCartesian`: coCartesian families of arrows with one
  source have equivalent targets.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (curry uncurry)

namespace InfinityCat

variable {X S K : SSet.{u}} {q : X ⟶ S}

/-- A family of simplices, as a simplex of families. -/
noncomputable def familySimplex {n : ℕ} (h : K ⊗ Δ[n] ⟶ X) : ((ihom K).obj X) _⦋n⦌ :=
  SSet.yonedaEquiv (curry h)

/-- A simplex of families, as a family of simplices. -/
noncomputable def simplexFamily {n : ℕ} (t : ((ihom K).obj X) _⦋n⦌) : K ⊗ Δ[n] ⟶ X :=
  uncurry (SSet.yonedaEquiv.symm t)

/-- The two readings are inverse to each other. -/
@[simp]
theorem simplexFamily_familySimplex {n : ℕ} (h : K ⊗ Δ[n] ⟶ X) :
    simplexFamily (familySimplex h) = h := by
  rw [simplexFamily, familySimplex, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]

/-- The two readings are inverse to each other. -/
@[simp]
theorem familySimplex_simplexFamily {n : ℕ} (t : ((ihom K).obj X) _⦋n⦌) :
    familySimplex (simplexFamily t) = t := by
  rw [simplexFamily, familySimplex, MonoidalClosed.curry_uncurry, Equiv.apply_symm_apply]

/-- The faces of a simplex of families. -/
theorem simplexFamily_δ {n : ℕ} (i : Fin (n + 2)) (t : ((ihom K).obj X) _⦋n + 1⦌) :
    simplexFamily (((ihom K).obj X).δ i t) = K ◁ stdSimplex.δ i ≫ simplexFamily t := by
  rw [simplexFamily, simplexFamily, ← MonoidalClosed.uncurry_natural_left,
    stdSimplex.δ_comp_yonedaEquiv_symm]

/-- The faces of a family of simplices. -/
theorem familySimplex_δ {n : ℕ} (i : Fin (n + 2)) (h : K ⊗ Δ[n + 1] ⟶ X) :
    ((ihom K).obj X).δ i (familySimplex h) = familySimplex (K ◁ stdSimplex.δ i ≫ h) := by
  rw [← familySimplex_simplexFamily (((ihom K).obj X).δ i (familySimplex h)), simplexFamily_δ,
    simplexFamily_familySimplex]

/-- The image of a family of simplices. -/
theorem map_familySimplex {n : ℕ} (h : K ⊗ Δ[n] ⟶ X) :
    ((ihom K).map q).app _ (familySimplex h) = familySimplex (h ≫ q) := by
  rw [familySimplex, familySimplex, ← SSet.yonedaEquiv_comp, ← MonoidalClosed.curry_natural_right]

/-- The image of a simplex of families. -/
theorem simplexFamily_map {n : ℕ} (t : ((ihom K).obj X) _⦋n⦌) :
    simplexFamily (((ihom K).map q).app _ t) = simplexFamily t ≫ q := by
  rw [← familySimplex_simplexFamily t, map_familySimplex, simplexFamily_familySimplex,
    simplexFamily_familySimplex]

/-- Families of coCartesian edges are coCartesian. -/
theorem isCoCartesianEdge_familySimplex [Quasicategory S] (hq : InnerFibration q)
    {h : K ⊗ Δ[1] ⟶ X}
    (hc : ∀ x, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h))) :
    IsCoCartesianEdge ((ihom K).map q) (familySimplex h) := by
  refine isCoCartesianEdge_ihom_map hq _ fun x => ?_
  have e : ((ihom.ev K).app X).app _ (K.σ 0 x, familySimplex h) =
      SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h) := by
    have e₁ : K ◁ curry h ≫ (ihom.ev K).app X = h :=
      (MonoidalClosed.uncurry_eq _).symm.trans (MonoidalClosed.uncurry_curry _)
    conv_rhs => rw [SSet.yonedaEquiv_comp, ← e₁]
    exact congrArg (fun y => ((ihom.ev K).app X).app _ (y, familySimplex h))
      (SSet.yonedaEquiv_const_one x).symm
  exact e ▸ hc x

/-- The source and the target of an edge of families. -/
theorem whiskerLeft_δ_comp_congr {i j : Fin 2} (hij : i ≠ j) {i' j' : Fin 2} (hij' : i' ≠ j')
    {h h' : K ⊗ Δ[1] ⟶ X}
    (w : lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ h =
      lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm j')) ≫ h') :
    K ◁ stdSimplex.δ i ≫ h = K ◁ stdSimplex.δ i' ≫ h' := by
  rw [whiskerLeft_δ_eq_fst_ι i j hij, whiskerLeft_δ_eq_fst_ι i' j' hij', Category.assoc, w,
    Category.assoc]

/-- A family of arrows factors through a family of coCartesian arrows with the same source. -/
theorem exists_triangle_of_coCartesian [Quasicategory S] (hq : InnerFibration q)
    (τ : K ⊗ Δ[2] ⟶ S) {h₂ h₁ : K ⊗ Δ[1] ⟶ X} (w₂ : h₂ ≫ q = K ◁ stdSimplex.δ 2 ≫ τ)
    (w₁ : h₁ ≫ q = K ◁ stdSimplex.δ 1 ≫ τ) (w : ι₀ ≫ h₁ = ι₀ ≫ h₂)
    (hc : ∀ x, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h₂))) :
    ∃ T : K ⊗ Δ[2] ⟶ X, T ≫ q = τ ∧ K ◁ stdSimplex.δ 2 ≫ T = h₂ ∧ K ◁ stdSimplex.δ 1 ≫ T = h₁ := by
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := (isCoCartesianEdge_familySimplex hq hc).exists_two_simplex
    (familySimplex h₁) (by
      rw [familySimplex_δ, familySimplex_δ]
      exact congrArg familySimplex
        (whiskerLeft_δ_comp_congr (j := 0) (j' := 0) (by decide) (by decide) w))
    (familySimplex τ) (by rw [familySimplex_δ, map_familySimplex, w₂])
    (by rw [familySimplex_δ, map_familySimplex, w₁])
  refine ⟨simplexFamily σ, ?_, ?_, ?_⟩
  · rw [← simplexFamily_map, hσ, simplexFamily_familySimplex]
  · rw [← simplexFamily_δ, hσ₂, simplexFamily_familySimplex]
  · rw [← simplexFamily_δ, hσ₁, simplexFamily_familySimplex]

/-- The components of a family of arrows are coCartesian. -/
def IsCoCartesianArrows (q : X ⟶ S) (h : K ⊗ Δ[1] ⟶ X) : Prop :=
  ∀ x, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ h))

/-- The components of a side of a family of triangles. -/
theorem yonedaEquiv_component_δ (i : Fin 3) (T : K ⊗ Δ[2] ⟶ X) (x : K _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ K ◁ stdSimplex.δ i ≫ T) =
      X.δ i (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[2]) ≫ T)) := by
  rw [← yonedaEquiv_δ_comp, ← Category.assoc, ← Category.assoc]
  refine congrArg (fun f => SSet.yonedaEquiv (f ≫ T)) ?_
  rw [lift_whiskerLeft, comp_lift, Category.id_comp, Category.comp_id, comp_const]

section Triangles

variable [Quasicategory S] (hq : InnerFibration q) {T : K ⊗ Δ[2] ⟶ X}
include hq

/-- If the first and the long side of a family of triangles are coCartesian, so is the second. -/
theorem IsCoCartesianArrows.second (h₂ : IsCoCartesianArrows q (K ◁ stdSimplex.δ 2 ≫ T))
    (h₁ : IsCoCartesianArrows q (K ◁ stdSimplex.δ 1 ≫ T)) :
    IsCoCartesianArrows q (K ◁ stdSimplex.δ 0 ≫ T) := fun x => by
  have a := h₂ x
  have b := h₁ x
  rw [yonedaEquiv_component_δ] at a b ⊢
  exact IsCoCartesianEdge.second_of_triangle hq _ a b

/-- If the short sides of a family of triangles are coCartesian, so is the long one. -/
theorem IsCoCartesianArrows.long (h₂ : IsCoCartesianArrows q (K ◁ stdSimplex.δ 2 ≫ T))
    (h₀ : IsCoCartesianArrows q (K ◁ stdSimplex.δ 0 ≫ T)) :
    IsCoCartesianArrows q (K ◁ stdSimplex.δ 1 ≫ T) := fun x => by
  have a := h₂ x
  have b := h₀ x
  rw [yonedaEquiv_component_δ] at a b ⊢
  exact IsCoCartesianEdge.long_of_triangle hq _ a b

end Triangles

/-- The second side of a triangle starts where the first one ends. -/
theorem ι₀_second (T : K ⊗ Δ[2] ⟶ X) :
    ι₀ ≫ K ◁ stdSimplex.δ 0 ≫ T = ι₁ ≫ K ◁ stdSimplex.δ 2 ≫ T := by
  have h : (ι₀ : K ⟶ _) ≫ K ◁ stdSimplex.δ 0 = ι₁ ≫ K ◁ stdSimplex.δ 2 := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    simp only [ι₀, ι₁, lift_whiskerLeft, lift_snd, const_comp]
    rfl
  rw [← Category.assoc, h, Category.assoc]

/-- The second side of a triangle ends where the long one does. -/
theorem ι₁_second (T : K ⊗ Δ[2] ⟶ X) :
    ι₁ ≫ K ◁ stdSimplex.δ 0 ≫ T = ι₁ ≫ K ◁ stdSimplex.δ 1 ≫ T := by
  have h : (ι₁ : K ⟶ _) ≫ K ◁ stdSimplex.δ 0 = ι₁ ≫ K ◁ stdSimplex.δ 1 := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    simp only [ι₁, lift_whiskerLeft, lift_snd, const_comp]
    rfl
  rw [← Category.assoc, h, Category.assoc]

/-- The long side of a triangle starts where the first one does. -/
theorem ι₀_long (T : K ⊗ Δ[2] ⟶ X) :
    ι₀ ≫ K ◁ stdSimplex.δ 1 ≫ T = ι₀ ≫ K ◁ stdSimplex.δ 2 ≫ T := by
  have h : (ι₀ : K ⟶ _) ≫ K ◁ stdSimplex.δ 1 = ι₀ ≫ K ◁ stdSimplex.δ 2 := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    simp only [ι₀, lift_whiskerLeft, lift_snd, const_comp]
    rfl
  rw [← Category.assoc, h, Category.assoc]

/-- The ends of a degenerate edge of families agree. -/
theorem ι₀_simplexFamily_σ (v : ((ihom K).obj X) _⦋0⦌) :
    ι₀ ≫ simplexFamily (((ihom K).obj X).σ 0 v) = ι₁ ≫ simplexFamily (((ihom K).obj X).σ 0 v) := by
  have h : simplexFamily (((ihom K).obj X).σ 0 v) = K ◁ stdSimplex.σ 0 ≫ simplexFamily v := by
    rw [simplexFamily, simplexFamily, ← MonoidalClosed.uncurry_natural_left,
      stdSimplex.σ_comp_yonedaEquiv_symm]
  have e : (ι₀ : K ⟶ _) ≫ K ◁ stdSimplex.σ 0 = ι₁ ≫ K ◁ stdSimplex.σ 0 :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [h, ← Category.assoc, e, Category.assoc]

/-- A degenerate edge of families is constant. -/
theorem simplexFamily_σ (v : ((ihom K).obj X) _⦋0⦌) :
    simplexFamily (((ihom K).obj X).σ 0 v) =
      fst _ _ ≫ ι₀ ≫ simplexFamily (((ihom K).obj X).σ 0 v) := by
  have h : simplexFamily (((ihom K).obj X).σ 0 v) = K ◁ stdSimplex.σ 0 ≫ simplexFamily v := by
    rw [simplexFamily, simplexFamily, ← MonoidalClosed.uncurry_natural_left,
      stdSimplex.σ_comp_yonedaEquiv_symm]
  have e : fst K Δ[1] ≫ ι₀ ≫ K ◁ stdSimplex.σ 0 = K ◁ stdSimplex.σ 0 :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [h, ← Category.assoc ι₀, ← Category.assoc (fst _ _), e]

/-- Constant arrows are coCartesian. -/
theorem isCoCartesianArrows_fst_comp [Quasicategory S] (hq : InnerFibration q) (f : K ⟶ X) :
    IsCoCartesianArrows q (fst _ _ ≫ f) := fun x => by
  have : Quasicategory X := have := hq; quasicategory_of_innerFibration q
  have e : SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ fst _ _ ≫ f) =
      (Edge.id (f.app _ x)).edge := component_fst_comp f x
  rw [e]
  exact isCoCartesianEdge_of_isInvertibleEdge hq _
    ((isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_id _))

/-- The first and the long side of a degenerate family of triangles. -/
theorem whiskerLeft_δ_σ (K : SSet.{u}) (i : Fin 3) (hi : i ≠ 0) :
    K ◁ stdSimplex.δ i ≫ K ◁ stdSimplex.σ 1 = 𝟙 (K ⊗ (Δ[1] : SSet.{u})) := by
  have h : (stdSimplex.δ i ≫ stdSimplex.σ 1 : (Δ[1] : SSet.{u}) ⟶ Δ[1]) = 𝟙 _ := by
    refine SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun a => ?_)
    fin_cases i
    · exact absurd rfl hi
    · fin_cases a <;> rfl
    · fin_cases a <;> rfl
  exact (MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans
    ((congrArg (K ◁ ·) h).trans (MonoidalCategory.whiskerLeft_id _ _))

/-- The second side of a degenerate family of triangles. -/
theorem whiskerLeft_δ_σ_zero (τ : K ⊗ Δ[1] ⟶ S) :
    K ◁ stdSimplex.δ 0 ≫ K ◁ stdSimplex.σ 1 ≫ τ = fst _ _ ≫ ι₁ ≫ τ := by
  have h : (stdSimplex.δ 0 ≫ stdSimplex.σ 1 : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    refine SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun a => ?_)
    fin_cases a <;> rfl
  rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h, ← Category.assoc]
  refine congrArg (· ≫ τ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
  refine (whiskerLeft_snd _ _).trans ((comp_const _ _).trans ?_)
  exact ((Category.assoc _ _ _).trans
    ((congrArg (fst _ _ ≫ ·) (lift_snd _ _)).trans (comp_const _ _))).symm

/-- Two families of coCartesian arrows over the same arrows with the same source have equivalent
targets. -/
theorem exists_comparison_of_coCartesian [Quasicategory S] (hq : InnerFibration q)
    {h h' : K ⊗ Δ[1] ⟶ X}
    (w : h ≫ q = h' ≫ q) (w₀ : ι₀ ≫ h = ι₀ ≫ h') (hc : IsCoCartesianArrows q h)
    (hc' : IsCoCartesianArrows q h') :
    ∃ G : K ⊗ Δ[1] ⟶ X, G ≫ q = fst _ _ ≫ ι₁ ≫ h ≫ q ∧ ι₀ ≫ G = ι₁ ≫ h ∧ ι₁ ≫ G = ι₁ ≫ h' ∧
      IsCoCartesianArrows q G := by
  have e₂ := whiskerLeft_δ_σ K 2 (by decide)
  have e₁ := whiskerLeft_δ_σ K 1 (by decide)
  obtain ⟨T, hT, h₂, h₁⟩ := exists_triangle_of_coCartesian hq (K ◁ stdSimplex.σ 1 ≫ h ≫ q)
    (h₂ := h) (h₁ := h') (by rw [reassoc_of% e₂]) (by rw [reassoc_of% e₁, w]) w₀.symm hc
  refine ⟨K ◁ stdSimplex.δ 0 ≫ T, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, hT, whiskerLeft_δ_σ_zero]
  · exact (ι₀_second T).trans (congrArg (ι₁ ≫ ·) h₂)
  · exact (ι₁_second T).trans (congrArg (ι₁ ≫ ·) h₁)
  · exact IsCoCartesianArrows.second hq (h₂.symm ▸ hc) (h₁.symm ▸ hc')

end InfinityCat
