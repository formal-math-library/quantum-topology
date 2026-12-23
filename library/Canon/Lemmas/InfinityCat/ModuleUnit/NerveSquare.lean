import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.NervePrism

/-!
# Commutative squares of natural transformations on nerves

A commutative square of natural transformations of functors `J ⥤ D` gives a map from
`(nerve J ⊗ Δ[1]) ⊗ Δ[1]` to `nerve D` whose four sides are the maps of the transformations.

## Main definitions and results

* `InfinityCat.squareTransformation`, `InfinityCat.nerveSquare`.
* `InfinityCat.nerveMap_whiskerRight_nerveSquare`: restricting a square along a functor.
* `InfinityCat.nerveHomotopy_whiskerRight_nerveHomotopy`: a transformation after another.
* `InfinityCat.nerveHomotopy_congr`: maps of transformations with the same components are equal.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {J J' D D' : Type u} [Category.{v} J] [Category.{v} J'] [Category.{v} D]
  [Category.{v} D']

/-- Maps of natural transformations between equal functors with the same components are
equal. -/
theorem nerveHomotopy_congr {F G F' G' : J ⥤ D} {α : F ⟶ G} {β : F' ⟶ G'} (hF : F = F')
    (hG : G = G') (h : ∀ j, HEq (α.app j) (β.app j)) : nerveHomotopy α = nerveHomotopy β := by
  subst hF hG
  exact congrArg nerveHomotopy (NatTrans.ext (funext fun j => eq_of_heq (h j)))

/-- The map of a transformation followed by a functor. -/
theorem nerveHomotopy_whiskerRight {F G : J ⥤ D} (α : F ⟶ G) (P : D ⥤ D') :
    nerveHomotopy α ≫ nerveMap P = nerveHomotopy (Functor.whiskerRight α P) := by
  have e : transformationFunctor α ⋙ P = transformationFunctor (Functor.whiskerRight α P) := by
    refine CategoryTheory.Functor.hext (fun ⟨b, i⟩ => by fin_cases b <;> rfl) ?_
    rintro ⟨b, i⟩ ⟨b', i'⟩ ⟨g, f⟩
    have hle := leOfHom g
    obtain rfl : g = homOfLE hle := Subsingleton.elim _ _
    fin_cases b <;> fin_cases b'
    · exact heq_of_eq ((congrArg P.map (Category.id_comp _)).trans (Category.id_comp _).symm)
    · exact heq_of_eq (P.map_comp _ _)
    · exact absurd (show (1 : Fin 2) ≤ 0 from hle) (by decide)
    · exact heq_of_eq ((congrArg P.map (Category.id_comp _)).trans (Category.id_comp _).symm)
  exact congrArg (fun Φ => prismMap J 1 ≫ nerveMap Φ) e

/-- The map of a transformation restricted along a functor. -/
theorem nerveMap_whiskerRight_nerveHomotopy (S : J' ⥤ J) {F G : J ⥤ D} (α : F ⟶ G) :
    nerveMap S ▷ Δ[1] ≫ nerveHomotopy α = nerveHomotopy (Functor.whiskerLeft S α) := by
  have e : (𝟭 (Fin 2)).prod S ⋙ transformationFunctor α =
      transformationFunctor (Functor.whiskerLeft S α) := by
    refine CategoryTheory.Functor.hext (fun ⟨b, i⟩ => by fin_cases b <;> rfl) ?_
    rintro ⟨b, i⟩ ⟨b', i'⟩ ⟨g, f⟩
    have hle := leOfHom g
    obtain rfl : g = homOfLE hle := Subsingleton.elim _ _
    fin_cases b <;> fin_cases b'
    · exact HEq.rfl
    · exact HEq.rfl
    · exact absurd (show (1 : Fin 2) ≤ 0 from hle) (by decide)
    · exact HEq.rfl
  exact congrArg (fun Φ => prismMap J' 1 ≫ nerveMap Φ) e

variable {F₀₀ F₁₀ F₀₁ F₁₁ : J ⥤ D} (α : F₀₀ ⟶ F₁₀) (β : F₀₁ ⟶ F₁₁) (θ₀ : F₀₀ ⟶ F₀₁)
  (θ₁ : F₁₀ ⟶ F₁₁) (h : α ≫ θ₁ = θ₀ ≫ β)

/-- The transformation between the functors of two transformations given by a commutative
square. -/
def squareTransformation : transformationFunctor α ⟶ transformationFunctor β :=
  Functor.uncurry.map (ComposableArrows.homMk₁ θ₀ θ₁ h)

/-- The map of a commutative square of transformations. -/
def nerveSquare : (nerve J ⊗ Δ[1]) ⊗ Δ[1] ⟶ nerve D :=
  prismMap J 1 ▷ Δ[1] ≫ nerveHomotopy (squareTransformation α β θ₀ θ₁ h)

/-- The start of the square. -/
@[reassoc]
theorem ι₀_nerveSquare : ι₀ ≫ nerveSquare α β θ₀ θ₁ h = nerveHomotopy α := by
  rw [nerveSquare, ι₀_comp_assoc, ι₀_nerveHomotopy, nerveHomotopy_eq_prismMap]

/-- The end of the square. -/
@[reassoc]
theorem ι₁_nerveSquare : ι₁ ≫ nerveSquare α β θ₀ θ₁ h = nerveHomotopy β := by
  rw [nerveSquare, ι₁_comp_assoc, ι₁_nerveHomotopy, nerveHomotopy_eq_prismMap]

/-- An end of the cylinder, prismwise. -/
theorem lift_const_prismMap (i : Fin 2) :
    lift (𝟙 (nerve J)) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ prismMap J 1 =
      nerveMap (((Functor.const J).obj i).prod' (𝟭 J)) := by
  ext n σ
  rfl

/-- The first side of the square. -/
theorem zero_nerveSquare :
    lift (𝟙 (nerve J)) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ▷ Δ[1] ≫
      nerveSquare α β θ₀ θ₁ h = nerveHomotopy θ₀ := by
  rw [nerveSquare, ← comp_whiskerRight_assoc, lift_const_prismMap]
  refine (nerveMap_whiskerRight_nerveHomotopy _ _).trans ?_
  exact nerveHomotopy_congr
    (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (Category.id_comp _))
    (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (Category.id_comp _))
    fun j => HEq.rfl

/-- The second side of the square. -/
theorem one_nerveSquare :
    lift (𝟙 (nerve J)) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ▷ Δ[1] ≫
      nerveSquare α β θ₀ θ₁ h = nerveHomotopy θ₁ := by
  rw [nerveSquare, ← comp_whiskerRight_assoc, lift_const_prismMap]
  refine (nerveMap_whiskerRight_nerveHomotopy _ _).trans ?_
  exact nerveHomotopy_congr
    (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (Category.id_comp _))
    (CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (Category.id_comp _))
    fun j => HEq.rfl

/-- The square restricted along a functor. -/
theorem nerveMap_whiskerRight_nerveSquare (S : J' ⥤ J) :
    nerveMap S ▷ Δ[1] ▷ Δ[1] ≫ nerveSquare α β θ₀ θ₁ h =
      nerveSquare (Functor.whiskerLeft S α) (Functor.whiskerLeft S β)
        (Functor.whiskerLeft S θ₀) (Functor.whiskerLeft S θ₁)
        (by rw [← Functor.whiskerLeft_comp, h, Functor.whiskerLeft_comp]) := by
  have e : nerveMap S ▷ Δ[1] ≫ prismMap J 1 = prismMap J' 1 ≫ nerveMap ((𝟭 (Fin 2)).prod S) := by
    ext n σ
    rfl
  rw [nerveSquare, nerveSquare, ← comp_whiskerRight_assoc, e, comp_whiskerRight_assoc]
  refine congrArg (prismMap J' 1 ▷ Δ[1] ≫ ·) ?_
  refine (nerveMap_whiskerRight_nerveHomotopy _ _).trans (nerveHomotopy_congr ?_ ?_ ?_)
  · refine CategoryTheory.Functor.hext (fun ⟨b, i⟩ => by fin_cases b <;> rfl) ?_
    rintro ⟨b, i⟩ ⟨b', i'⟩ ⟨g, f⟩
    have hle := leOfHom g
    obtain rfl : g = homOfLE hle := Subsingleton.elim _ _
    fin_cases b <;> fin_cases b'
    · exact HEq.rfl
    · exact HEq.rfl
    · exact absurd (show (1 : Fin 2) ≤ 0 from hle) (by decide)
    · exact HEq.rfl
  · refine CategoryTheory.Functor.hext (fun ⟨b, i⟩ => by fin_cases b <;> rfl) ?_
    rintro ⟨b, i⟩ ⟨b', i'⟩ ⟨g, f⟩
    have hle := leOfHom g
    obtain rfl : g = homOfLE hle := Subsingleton.elim _ _
    fin_cases b <;> fin_cases b'
    · exact HEq.rfl
    · exact HEq.rfl
    · exact absurd (show (1 : Fin 2) ≤ 0 from hle) (by decide)
    · exact HEq.rfl
  · rintro ⟨b, i⟩
    fin_cases b <;> exact HEq.rfl

/-- Squares with the same sides up to a functor after them are equal after it. -/
theorem nerveSquare_comp_nerveMap (β' : F₀₁ ⟶ F₁₁) (h' : α ≫ θ₁ = θ₀ ≫ β') (P : D ⥤ D')
    (hP : ∀ j, P.map (β.app j) = P.map (β'.app j)) :
    nerveSquare α β θ₀ θ₁ h ≫ nerveMap P = nerveSquare α β' θ₀ θ₁ h' ≫ nerveMap P := by
  rw [nerveSquare, nerveSquare, Category.assoc, Category.assoc, nerveHomotopy_whiskerRight,
    nerveHomotopy_whiskerRight]
  refine congrArg (prismMap J 1 ▷ Δ[1] ≫ ·) (nerveHomotopy_congr rfl ?_ fun ⟨b, j⟩ => ?_)
  · refine CategoryTheory.Functor.hext (fun ⟨b, i⟩ => by fin_cases b <;> rfl) ?_
    rintro ⟨b, i⟩ ⟨b', i'⟩ ⟨g, f⟩
    have hle := leOfHom g
    obtain rfl : g = homOfLE hle := Subsingleton.elim _ _
    fin_cases b <;> fin_cases b'
    · exact HEq.rfl
    · refine heq_of_eq ((P.map_comp _ _).trans ((congrArg (· ≫ _) (hP _)).trans ?_))
      exact (P.map_comp _ _).symm
    · exact absurd (show (1 : Fin 2) ≤ 0 from hle) (by decide)
    · exact HEq.rfl
  · fin_cases b <;> exact HEq.rfl

/-- The map of a transformation after the map of one is that of the square of their
whiskerings. -/
theorem nerveHomotopy_whiskerRight_nerveHomotopy {F G : J ⥤ D} (β : F ⟶ G) {P Q : D ⥤ D'}
    (γ : P ⟶ Q) :
    nerveHomotopy β ▷ Δ[1] ≫ nerveHomotopy γ =
      nerveSquare (Functor.whiskerRight β P) (Functor.whiskerRight β Q)
        (Functor.whiskerLeft F γ) (Functor.whiskerLeft G γ)
        (NatTrans.ext (funext fun j => γ.naturality (β.app j))) := by
  rw [nerveHomotopy_eq_prismMap β, comp_whiskerRight_assoc, nerveMap_whiskerRight_nerveHomotopy,
    nerveSquare]
  refine congrArg (prismMap J 1 ▷ Δ[1] ≫ ·) (nerveHomotopy_congr ?_ ?_ fun ⟨b, j⟩ => ?_)
  · refine CategoryTheory.Functor.hext (fun ⟨b, i⟩ => by fin_cases b <;> rfl) ?_
    rintro ⟨b, i⟩ ⟨b', i'⟩ ⟨g, f⟩
    have hle := leOfHom g
    obtain rfl : g = homOfLE hle := Subsingleton.elim _ _
    fin_cases b <;> fin_cases b'
    · exact heq_of_eq ((congrArg P.map (Category.id_comp _)).trans (Category.id_comp _).symm)
    · exact heq_of_eq (P.map_comp _ _)
    · exact absurd (show (1 : Fin 2) ≤ 0 from hle) (by decide)
    · exact heq_of_eq ((congrArg P.map (Category.id_comp _)).trans (Category.id_comp _).symm)
  · refine CategoryTheory.Functor.hext (fun ⟨b, i⟩ => by fin_cases b <;> rfl) ?_
    rintro ⟨b, i⟩ ⟨b', i'⟩ ⟨g, f⟩
    have hle := leOfHom g
    obtain rfl : g = homOfLE hle := Subsingleton.elim _ _
    fin_cases b <;> fin_cases b'
    · exact heq_of_eq ((congrArg Q.map (Category.id_comp _)).trans (Category.id_comp _).symm)
    · exact heq_of_eq (Q.map_comp _ _)
    · exact absurd (show (1 : Fin 2) ≤ 0 from hle) (by decide)
    · exact heq_of_eq ((congrArg Q.map (Category.id_comp _)).trans (Category.id_comp _).symm)
  · fin_cases b <;> exact HEq.rfl

end InfinityCat
