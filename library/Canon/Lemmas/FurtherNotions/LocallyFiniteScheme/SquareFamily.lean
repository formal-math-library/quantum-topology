import Canon.Lemmas.InfinityCat.LeftFibrationLocality

/-!
# Families of squares

Two families of arrows out of the points of a simplicial set `T`, each a map `T ⊗ Δ[1] ⟶ T` that
starts at the identity, give a family of squares: an arrow of the first kind, one of the second,
and one of the second at the end of the first.

## Main definitions and results

* `FurtherNotions.LocallyFiniteScheme.squares`: the family of squares.
* `FurtherNotions.LocallyFiniteScheme.atCorner_star`, `atCorner_left`, `atCorner_right`: its corners.
* `FurtherNotions.LocallyFiniteScheme.squares_side_left`, `squares_side_right`, `squares_side_one`: its
  sides.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet (ι₀ ι₁)

noncomputable section

namespace FurtherNotions.LocallyFiniteScheme

/-- The shape of a square, as the cone over a cospan. -/
abbrev squareShape : SSet.{u + 1} := nerve (AsSmall.{u + 1} (WithInitial WalkingCospan))

/-- A corner of the square. -/
abbrev corner (i : WithInitial WalkingCospan) : squareShape.{u} _⦋0⦌ :=
  nerveEquiv.symm (AsSmall.up.obj i)

/-- The value of a family of squares at a corner. -/
abbrev atCorner {T S : SSet.{u + 1}} (ψ : squareShape.{u} ⊗ T ⟶ S) (i : WithInitial WalkingCospan) :
    T ⟶ S :=
  lift (SSet.const (corner i)) (𝟙 T) ≫ ψ

/-- A corner of the square at a point, as one of the family. -/
theorem app_corner {T S : SSet.{u + 1}} (ψ : squareShape.{u} ⊗ T ⟶ S) (t : T _⦋0⦌)
    (i : WithInitial WalkingCospan) :
    (lift (𝟙 _) (SSet.const t) ≫ ψ).app _ (corner i) = (atCorner ψ i).app _ t :=
  (congrArg (fun c => ψ.app (op ⦋0⦌) (corner i, c)) (SSet.const_app_vertex t (corner i))).trans
    (congrArg (fun c => ψ.app (op ⦋0⦌) (c, t)) (SSet.const_app_vertex (corner i) t)).symm

/-- The map of a nerve to the interval given by a functor to the poset of two elements. -/
def toInterval {J : Type (u + 1)} [Category.{u + 1} J] (F : J ⥤ Fin 2) :
    (nerve J : SSet.{u + 1}) ⟶ Δ[1] where
  app _ := ↾fun σ ↦ SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i ↦ F.obj (σ.obj i), fun _ _ h ↦ leOfHom (F.map (σ.map (homOfLE h)))⟩)
  naturality _ _ _ := rfl

/-- The square as a product of intervals: the coordinate along the left leg. -/
def leftCoordinate : AsSmall.{u + 1} (WithInitial WalkingCospan) ⥤ Fin 2 :=
  AsSmall.down ⋙ WithInitial.lift (Z := 0) (cospan (𝟙 (1 : Fin 2)) (homOfLE (Fin.zero_le 1)))
    (fun _ => homOfLE (Fin.zero_le _)) fun _ _ _ => Subsingleton.elim _ _

/-- The coordinate along the right leg. -/
def rightCoordinate : AsSmall.{u + 1} (WithInitial WalkingCospan) ⥤ Fin 2 :=
  AsSmall.down ⋙ WithInitial.lift (Z := 0) (cospan (homOfLE (Fin.zero_le 1)) (𝟙 (1 : Fin 2)))
    (fun _ => homOfLE (Fin.zero_le _)) fun _ _ _ => Subsingleton.elim _ _

variable {T : SSet.{u + 1}} (U V : T ⊗ Δ[1] ⟶ T)

/-- The squares of two families of arrows out of the points of `T`. -/
def squares : squareShape.{u} ⊗ T ⟶ T :=
  lift (lift (snd _ _) (fst _ _ ≫ toInterval leftCoordinate) ≫ U)
    (fst _ _ ≫ toInterval rightCoordinate) ≫ V

variable {U V} (hU : ι₀ ≫ U = 𝟙 T) (hV : ι₀ ≫ V = 𝟙 T)

include hU hV in
/-- The first corner of the square at a point is the point. -/
theorem atCorner_star : atCorner (squares U V) .star = 𝟙 T := by
  have : atCorner (squares U V) .star = (ι₀ ≫ U) ≫ ι₀ ≫ V := rfl
  rw [this, hU, hV, Category.comp_id]

include hV in
/-- The left corner is the end of the first family. -/
theorem atCorner_left : atCorner (squares U V) (.of .left) = ι₁ ≫ U := by
  have : atCorner (squares U V) (.of .left) = (ι₁ ≫ U) ≫ ι₀ ≫ V := rfl
  rw [this, hV, Category.comp_id]

include hU in
/-- The right corner is the end of the second family. -/
theorem atCorner_right : atCorner (squares U V) (.of .right) = ι₁ ≫ V := by
  have : atCorner (squares U V) (.of .right) = (ι₀ ≫ U) ≫ ι₁ ≫ V := rfl
  rw [this, hU, Category.id_comp]

include hU hV in
/-- A property of endomorphisms that is closed under composites holds at all corners as soon as it
holds for the ends of the two families. -/
theorem atCorner_induction {C : (T ⟶ T) → Prop} (h : C (𝟙 T)) (hCU : C (ι₁ ≫ U))
    (hCV : C (ι₁ ≫ V)) (hC : ∀ F G, C F → C G → C (F ≫ G)) (i : WithInitial WalkingCospan) :
    C (atCorner (squares U V) i) := by
  obtain (_ | _ | _) | _ := i
  · exact hC _ _ hCU hCV
  · exact (atCorner_left hV).symm ▸ hCU
  · exact (atCorner_right hU).symm ▸ hCV
  · exact (atCorner_star hU hV).symm ▸ h

/-- An edge of the nerve of a category with a functor to the poset of two elements lies over the
edge of the interval between the values of its ends. -/
theorem toInterval_edge {J : Type (u + 1)} [Category.{u + 1} J] (F : J ⥤ Fin 2) {i j : J}
    (f : i ⟶ j) (x : (Δ[1] : SSet.{u + 1}) _⦋1⦌) (h₀ : F.obj i = x 0) (h₁ : F.obj j = x 1) :
    (toInterval F).app _ (nerve.edgeMk f).edge = x :=
  SSet.stdSimplex.ext _ _ fun l => by
    fin_cases l
    exacts [h₀, h₁]

/-- An edge between two corners. -/
abbrev side {i j : WithInitial WalkingCospan} (f : i ⟶ j) :
    SSet.Edge (corner.{u} i) (corner.{u} j) :=
  nerve.edgeMk (AsSmall.up.map f)

/-- The sides of the square at a point, in terms of their coordinates. -/
theorem squares_side (t : T _⦋0⦌) {i j : WithInitial WalkingCospan} (f : i ⟶ j)
    (x y : (Δ[1] : SSet.{u + 1}) _⦋1⦌)
    (hx₀ : leftCoordinate.{u}.obj (AsSmall.up.obj i) = x 0)
    (hx₁ : leftCoordinate.{u}.obj (AsSmall.up.obj j) = x 1)
    (hy₀ : rightCoordinate.{u}.obj (AsSmall.up.obj i) = y 0)
    (hy₁ : rightCoordinate.{u}.obj (AsSmall.up.obj j) = y 1) :
    (lift (𝟙 _) (SSet.const t) ≫ squares U V).app _ (side f).edge =
      V.app _ (U.app _ ((SSet.const t : squareShape ⟶ T).app _ (side f).edge, x), y) := by
  rw [← toInterval_edge leftCoordinate.{u} (AsSmall.up.map f) x hx₀ hx₁,
    ← toInterval_edge rightCoordinate.{u} (AsSmall.up.map f) y hy₀ hy₁]
  rfl

include hV in
/-- The side to the left corner is the arrow of the first family. -/
theorem squares_side_left (t : T _⦋0⦌) : (lift (𝟙 _) (SSet.const t) ≫ squares U V).app _
    (side (WithInitial.homTo WalkingCospan.left)).edge =
      SSet.yonedaEquiv (lift (SSet.const t) (𝟙 Δ[1]) ≫ U) := by
  rw [squares_side t _ (SSet.yonedaEquiv (𝟙 Δ[1]))
    ((SSet.const (SSet.stdSimplex.obj₀Equiv.{u + 1}.symm 0) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]).app _
      (SSet.yonedaEquiv (𝟙 Δ[1]))) rfl rfl rfl rfl]
  have : ∀ z : T _⦋1⦌, (ι₀ ≫ V).app _ z = z := fun z => by rw [hV]; rfl
  exact this _

include hU in
/-- The side to the right corner is the arrow of the second family. -/
theorem squares_side_right (t : T _⦋0⦌) : (lift (𝟙 _) (SSet.const t) ≫ squares U V).app _
    (side (WithInitial.homTo WalkingCospan.right)).edge =
      SSet.yonedaEquiv (lift (SSet.const t) (𝟙 Δ[1]) ≫ V) := by
  rw [squares_side t _
    ((SSet.const (SSet.stdSimplex.obj₀Equiv.{u + 1}.symm 0) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]).app _
      (SSet.yonedaEquiv (𝟙 Δ[1]))) (SSet.yonedaEquiv (𝟙 Δ[1])) rfl rfl rfl rfl]
  have : ∀ z : T _⦋1⦌, (ι₀ ≫ U).app _ z = z := fun z => by rw [hU]; rfl
  exact congrArg (fun z : T _⦋1⦌ => V.app (op ⦋1⦌) (z, SSet.yonedaEquiv (𝟙 Δ[1]))) (this _)

/-- The side from the left corner to the last is the arrow of the second family at the left
corner. -/
theorem squares_side_one (t : T _⦋0⦌) : (lift (𝟙 _) (SSet.const t) ≫ squares U V).app _
    (side (WithInitial.incl.map WalkingCospan.Hom.inl)).edge =
      SSet.yonedaEquiv (lift (SSet.const ((ι₁ ≫ U).app _ t)) (𝟙 Δ[1]) ≫ V) := by
  rw [squares_side t _
    ((SSet.const (SSet.stdSimplex.obj₀Equiv.{u + 1}.symm 1) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[1]).app _
      (SSet.yonedaEquiv (𝟙 Δ[1]))) (SSet.yonedaEquiv (𝟙 Δ[1])) rfl rfl rfl rfl]
  have : (ι₁ ≫ U).app _ ((SSet.const t : (Δ[1] : SSet.{u + 1}) ⟶ T).app _
      (SSet.yonedaEquiv (𝟙 Δ[1]))) = (SSet.const ((ι₁ ≫ U).app _ t) :
        (Δ[1] : SSet.{u + 1}) ⟶ T).app _ (SSet.yonedaEquiv (𝟙 Δ[1])) := by
    rw [← SSet.const_comp]
    rfl
  exact congrArg (fun z : T _⦋1⦌ => V.app (op ⦋1⦌) (z, SSet.yonedaEquiv (𝟙 Δ[1]))) this

end FurtherNotions.LocallyFiniteScheme
