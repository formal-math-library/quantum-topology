import Canon.Lemmas.FurtherTheory.Gray.GrayCategoryLaws
import Canon.Lemmas.DefectTQFT.Gray.Builder.Realisation

/-!
# Realised operations satisfy the written-out axioms

Operations that are, cell by cell, those of a linear Gray category satisfy the equations of
`DefectTQFT.GrayOperations.IsCoherent`. With the converse of the builder, realisations exist
exactly for coherent operations.

## Main results

* `FurtherTheory.GrayRealisation.isCoherent`: realised operations are coherent.
* `FurtherTheory.GrayRealisation.isLinearGrayCategory_iff_isCoherent`: the equivalence.
-/

universe w v u u₀ uk

open CategoryTheory Bicategory DefectTQFT
open scoped CategoryTheory.Prod

namespace FurtherTheory.GrayRealisation

section Congr

variable {A B C : Type*} [Bicategory A] [Bicategory B] [Bicategory C]

/-- Equal 1-cells over equal ends have equal images. -/
theorem map_congr (F : B ⥤ᵖ C) {x x' y y' : B} (hx : x = x') (hy : y = y') {f : x ⟶ y}
    {f' : x' ⟶ y'} (h : HEq f f') : HEq (F.map f) (F.map f') := by
  subst hx hy; cases h; rfl

/-- Pairs of equal 1-cells over equal ends are equal. -/
theorem pair_heq {a a₁ a' a₁' : A} {b b₁ b' b₁' : B} (ha : a = a') (ha₁ : a₁ = a₁') (hb : b = b')
    (hb₁ : b₁ = b₁') {f : a ⟶ a₁} {f' : a' ⟶ a₁'} {g : b ⟶ b₁} {g' : b' ⟶ b₁'} (hf : HEq f f')
    (hg : HEq g g') :
    HEq (f ×ₘ g : (a, b) ⟶ (a₁, b₁)) (f' ×ₘ g' : (a', b') ⟶ (a₁', b₁')) := by
  subst ha ha₁ hb hb₁; cases hf; cases hg; rfl

/-- Pairs of equal 2-cells over equal 1-cells are equal. -/
theorem pair₂_heq {a a₁ a' a₁' : A} {b b₁ b' b₁' : B} (ha : a = a') (ha₁ : a₁ = a₁') (hb : b = b')
    (hb₁ : b₁ = b₁') {f i : a ⟶ a₁} {f' i' : a' ⟶ a₁'} {g j : b ⟶ b₁} {g' j' : b' ⟶ b₁'}
    (hf : HEq f f') (hi : HEq i i') (hg : HEq g g') (hj : HEq j j') {η : f ⟶ i} {η' : f' ⟶ i'}
    {θ : g ⟶ j} {θ' : g' ⟶ j'} (hη : HEq η η') (hθ : HEq θ θ') :
    HEq (η ×ₘ θ : (f ×ₘ g : (a, b) ⟶ (a₁, b₁)) ⟶ (i ×ₘ j))
      (η' ×ₘ θ' : (f' ×ₘ g' : (a', b') ⟶ (a₁', b₁')) ⟶ (i' ×ₘ j')) := by
  subst ha ha₁ hb hb₁; cases hf; cases hi; cases hg; cases hj; cases hη; cases hθ; rfl

/-- Identities of equal 1-cells over equal ends are equal. -/
theorem id₂_heq {x x' y y' : B} (hx : x = x') (hy : y = y') {f : x ⟶ y} {f' : x' ⟶ y'}
    (h : HEq f f') : HEq (𝟙 f) (𝟙 f') := by
  subst hx hy; cases h; rfl

/-- Invertibility of a 2-cell transfers along equalities of its ends. -/
theorem isIso_of_heq {x x' y y' : B} (hx : x = x') (hy : y = y') {φ₁ φ₂ : x ⟶ y}
    {ψ₁ ψ₂ : x' ⟶ y'} (h₁ : HEq φ₁ ψ₁) (h₂ : HEq φ₂ ψ₂) {η : φ₁ ⟶ φ₂} {θ : ψ₁ ⟶ ψ₂}
    (h : HEq η θ) (hθ : IsIso θ) : IsIso η := by
  subst hx hy; cases h₁; cases h₂; cases h; exact hθ

end Congr

variable {k : Type uk} [Field k] {O : GrayOperations.{w, v, u, u₀} k False} (R : O.Realisation)
  {a b c d : O.Obj}

/-- The bijection on 2-morphisms reflects equality over equal ends. -/
theorem heq₂ {f f' g g' : O.Hom₁ a b} (hf : f = f') (hg : g = g') {X : O.Hom₂ f g}
    {X' : O.Hom₂ f' g'} (h : HEq (R.e₂ X) (R.e₂ X')) : HEq X X' := by
  subst hf hg; exact heq_of_eq (R.e₂.injective (eq_of_heq h))

/-- The bijection on 3-morphisms reflects equality over equal ends. -/
theorem heq₃ {f f' g g' : O.Hom₁ a b} (hf : f = f') (hg : g = g') {X Y : O.Hom₂ f g}
    {X' Y' : O.Hom₂ f' g'} (hX : HEq X X') (hY : HEq Y Y') {φ : O.Hom₃ X Y} {φ' : O.Hom₃ X' Y'}
    (h : HEq (R.e₃ φ) (R.e₃ φ')) : HEq φ φ' := by
  subst hf hg; cases hX; cases hY; exact heq_of_eq (R.e₃.injective (eq_of_heq h))

/-- The product of 2-morphisms is the image of the pair. -/
theorem mapBox {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c} (X : O.Hom₂ f f') (Y : O.Hom₂ g g') :
    HEq (R.e₂ (O.box₂ X Y)) ((R.G.comp _ _ _).map (R.e₂ X ×ₘ R.e₂ Y)) :=
  (R.map_box₂ X Y).trans (heq_of_eq (Cubical.map_eq (R.G.comp_isCubical _ _ _) _ _).symm)

/-- The product of 3-morphisms is the image of the pair. -/
theorem mapBox₃ {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c} {X X' : O.Hom₂ f f'}
    {Y Y' : O.Hom₂ g g'} (φ : O.Hom₃ X X') (ψ : O.Hom₃ Y Y') :
    HEq (R.e₃ (O.box₃ φ ψ)) ((R.G.comp _ _ _).map₂
      (R.e₃ φ ×ₘ R.e₃ ψ : (R.e₂ X ×ₘ R.e₂ Y) ⟶ (R.e₂ X' ×ₘ R.e₂ Y'))) :=
  (R.map_box₃ φ ψ).trans (GrayLaws.grayProduct₂_heq R.G _ _)

/-- The first whiskering. -/
theorem mapRight {f f' : O.Hom₁ a b} (X : O.Hom₂ f f') (g : O.Hom₁ b c) :
    HEq (R.e₂ (O.box₂ X (O.id₂ g))) ((R.G.comp _ _ _).map (R.e₂ X ×ₘ 𝟙 (R.e₁ g))) :=
  (mapBox R X _).trans (heq_of_eq (by rw [R.map_id₂]))

/-- The second whiskering. -/
theorem mapLeft (f : O.Hom₁ a b) {g g' : O.Hom₁ b c} (Y : O.Hom₂ g g') :
    HEq (R.e₂ (O.box₂ (O.id₂ f) Y)) ((R.G.comp _ _ _).map (𝟙 (R.e₁ f) ×ₘ R.e₂ Y)) :=
  (mapBox R _ Y).trans (heq_of_eq (by rw [R.map_id₂]))

/-- The first whiskering of a 3-morphism. -/
theorem mapRight₃ {f f' : O.Hom₁ a b} {X X' : O.Hom₂ f f'} (φ : O.Hom₃ X X') (g : O.Hom₁ b c) :
    HEq (R.e₃ (O.box₃ φ (O.id₃ (O.id₂ g)))) ((R.G.comp _ _ _).map₂
      (R.e₃ φ ×ₘ 𝟙 (𝟙 (R.e₁ g)) :
        (R.e₂ X ×ₘ 𝟙 (R.e₁ g)) ⟶ (R.e₂ X' ×ₘ 𝟙 (R.e₁ g)))) :=
  (mapBox₃ R φ _).trans (GrayLaws.map₂_congr _ rfl rfl (heq_of_eq (by rw [R.map_id₂]))
    (heq_of_eq (by rw [R.map_id₂])) (Cubical.mkHom_heq rfl rfl (R.map_id₂ g) (R.map_id₂ g)
      HEq.rfl (by rw [R.map_id₃, R.map_id₂])))

/-- The second whiskering of a 3-morphism. -/
theorem mapLeft₃ (f : O.Hom₁ a b) {g g' : O.Hom₁ b c} {Y Y' : O.Hom₂ g g'} (ψ : O.Hom₃ Y Y') :
    HEq (R.e₃ (O.box₃ (O.id₃ (O.id₂ f)) ψ)) ((R.G.comp _ _ _).map₂
      (𝟙 (𝟙 (R.e₁ f)) ×ₘ R.e₃ ψ :
        (𝟙 (R.e₁ f) ×ₘ R.e₂ Y) ⟶ (𝟙 (R.e₁ f) ×ₘ R.e₂ Y'))) :=
  (mapBox₃ R _ ψ).trans (GrayLaws.map₂_congr _ rfl rfl (heq_of_eq (by rw [R.map_id₂]))
    (heq_of_eq (by rw [R.map_id₂])) (Cubical.mkHom_heq (R.map_id₂ f) (R.map_id₂ f) rfl rfl
      (by rw [R.map_id₃, R.map_id₂]) HEq.rfl))

/-- The horizontal composite of 3-morphisms, at equal cells of the Gray category. -/
theorem mapHcomp₃ {f g h : O.Hom₁ a b} {X X' : O.Hom₂ f g} {Y Y' : O.Hom₂ g h}
    (φ : O.Hom₃ X X') (ψ : O.Hom₃ Y Y') {p q r : R.G.Hom (R.e₀ a) (R.e₀ b)} (hp : R.e₁ f = p)
    (hq : R.e₁ g = q) (hr : R.e₁ h = r) {x x' : p ⟶ q} {y y' : q ⟶ r} (hx : HEq (R.e₂ X) x)
    (hx' : HEq (R.e₂ X') x') (hy : HEq (R.e₂ Y) y) (hy' : HEq (R.e₂ Y') y') {α : x ⟶ x'}
    {β : y ⟶ y'} (hα : HEq (R.e₃ φ) α) (hβ : HEq (R.e₃ ψ) β) :
    HEq (R.e₃ (O.hcomp₃ φ ψ)) (α ▷ y ≫ x' ◁ β) := by
  refine (R.map_hcomp₃ φ ψ).trans ?_
  subst hp hq hr; cases hx; cases hx'; cases hy; cases hy'; cases hα; cases hβ; rfl

/-- The image of a vertical composite, at equal cells of the Gray category. -/
theorem mapComp₃ {f g : O.Hom₁ a b} {X Y W : O.Hom₂ f g} (φ : O.Hom₃ X Y) (ψ : O.Hom₃ Y W)
    {p q : R.G.Hom (R.e₀ a) (R.e₀ b)} (hp : R.e₁ f = p) (hq : R.e₁ g = q) {x y z : p ⟶ q}
    (hx : HEq (R.e₂ X) x) (hy : HEq (R.e₂ Y) y) (hz : HEq (R.e₂ W) z) {α : x ⟶ y} {β : y ⟶ z}
    (hα : HEq (R.e₃ φ) α) (hβ : HEq (R.e₃ ψ) β) : HEq (R.e₃ (O.comp₃ φ ψ)) (α ≫ β) := by
  rw [R.map_comp₃]
  exact Pasting.vcomp_heq hp hq hx hy hz hα hβ

/-- The image of an identity, at equal cells of the Gray category. -/
theorem mapId₃ {f g : O.Hom₁ a b} {X : O.Hom₂ f g} {p q : R.G.Hom (R.e₀ a) (R.e₀ b)}
    (hp : R.e₁ f = p) (hq : R.e₁ g = q) {x : p ⟶ q} (hx : HEq (R.e₂ X) x) :
    HEq (R.e₃ (O.id₃ X)) (𝟙 x) := by
  rw [R.map_id₃]
  exact id₂_heq hp hq hx

include R

/-- The identity 1-morphism is a left unit. -/
theorem id_comp₁ (f : O.Hom₁ a b) : O.comp₁ (O.id₁ a) f = f := R.e₁.injective (by
  rw [R.map_comp₁, R.map_id₁]
  exact congrArg (fun F : R.G.Hom (R.e₀ a) (R.e₀ b) ⥤ᵖ R.G.Hom (R.e₀ a) (R.e₀ b) =>
    F.obj (R.e₁ f)) (R.G.id_comp _ _))

/-- The identity 1-morphism is a right unit. -/
theorem comp₁_id (f : O.Hom₁ a b) : O.comp₁ f (O.id₁ b) = f := R.e₁.injective (by
  rw [R.map_comp₁, R.map_id₁]
  exact congrArg (fun F : R.G.Hom (R.e₀ a) (R.e₀ b) ⥤ᵖ R.G.Hom (R.e₀ a) (R.e₀ b) =>
    F.obj (R.e₁ f)) (R.G.comp_id _ _))

/-- Composition of 1-morphisms is associative. -/
theorem comp₁_assoc (f : O.Hom₁ a b) (g : O.Hom₁ b c) (h : O.Hom₁ c d) :
    O.comp₁ (O.comp₁ f g) h = O.comp₁ f (O.comp₁ g h) := R.e₁.injective (by
  rw [R.map_comp₁, R.map_comp₁, R.map_comp₁, R.map_comp₁]
  exact GrayLaws.obj_assoc R.G _ _ _)

/-- The identity 2-morphism is a left unit. -/
theorem id_comp₂ {f g : O.Hom₁ a b} (X : O.Hom₂ f g) : O.comp₂ (O.id₂ f) X = X :=
  R.e₂.injective (by rw [R.map_comp₂, R.map_id₂, Category.id_comp])

/-- The identity 2-morphism is a right unit. -/
theorem comp₂_id {f g : O.Hom₁ a b} (X : O.Hom₂ f g) : O.comp₂ X (O.id₂ g) = X :=
  R.e₂.injective (by rw [R.map_comp₂, R.map_id₂, Category.comp_id])

/-- Horizontal composition of 2-morphisms is associative. -/
theorem comp₂_assoc {f g h i : O.Hom₁ a b} (X : O.Hom₂ f g) (Y : O.Hom₂ g h) (W : O.Hom₂ h i) :
    O.comp₂ (O.comp₂ X Y) W = O.comp₂ X (O.comp₂ Y W) :=
  R.e₂.injective (by simp only [R.map_comp₂, Category.assoc])

/-- The Gray product of 2-morphisms is the composite of its two whiskerings. -/
theorem box₂_eq {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c} (X : O.Hom₂ f f') (Y : O.Hom₂ g g') :
    O.box₂ X Y = O.comp₂ (O.box₂ X (O.id₂ g)) (O.box₂ (O.id₂ f') Y) := by
  refine R.e₂.injective (eq_of_heq ((R.map_box₂ X Y).trans (HEq.symm ?_)))
  rw [R.map_comp₂]
  exact Pasting.comp_heq (R.map_comp₁ f g) (R.map_comp₁ f' g) (R.map_comp₁ f' g')
    (mapRight R X g) (mapLeft R f' Y)

/-- The Gray product of identities is an identity. -/
theorem box₂_id (f : O.Hom₁ a b) (g : O.Hom₁ b c) :
    O.box₂ (O.id₂ f) (O.id₂ g) = O.id₂ (O.comp₁ f g) := by
  refine R.e₂.injective (eq_of_heq ((mapBox R _ _).trans ?_))
  rw [R.map_id₂, R.map_id₂, R.map_id₂, Cubical.map_id (R.G.comp_isCubical _ _ _)]
  exact Pasting.id_heq (R.map_comp₁ f g).symm

/-- The right whiskering preserves composites of 2-morphisms. -/
theorem box₂_comp_id {f f' f'' : O.Hom₁ a b} (X : O.Hom₂ f f') (X' : O.Hom₂ f' f'')
    (g : O.Hom₁ b c) : O.box₂ (O.comp₂ X X') (O.id₂ g) =
      O.comp₂ (O.box₂ X (O.id₂ g)) (O.box₂ X' (O.id₂ g)) := by
  refine R.e₂.injective (eq_of_heq ((mapRight R _ g).trans (HEq.symm ?_)))
  rw [R.map_comp₂, R.map_comp₂]
  refine (Pasting.comp_heq (R.map_comp₁ f g) (R.map_comp₁ f' g) (R.map_comp₁ f'' g)
    (mapRight R X g) (mapRight R X' g)).trans (heq_of_eq ?_)
  exact (Cubical.map_comp_left (R.G.comp_isCubical _ _ _) _ _ _).symm

/-- The left whiskering preserves composites of 2-morphisms. -/
theorem box₂_id_comp (f : O.Hom₁ a b) {g g' g'' : O.Hom₁ b c} (Y : O.Hom₂ g g')
    (Y' : O.Hom₂ g' g'') : O.box₂ (O.id₂ f) (O.comp₂ Y Y') =
      O.comp₂ (O.box₂ (O.id₂ f) Y) (O.box₂ (O.id₂ f) Y') := by
  refine R.e₂.injective (eq_of_heq ((mapLeft R f _).trans (HEq.symm ?_)))
  rw [R.map_comp₂, R.map_comp₂]
  refine (Pasting.comp_heq (R.map_comp₁ f g) (R.map_comp₁ f g') (R.map_comp₁ f g'')
    (mapLeft R f Y) (mapLeft R f Y')).trans (heq_of_eq ?_)
  exact (Cubical.map_comp_right (R.G.comp_isCubical _ _ _) _ _ _).symm

/-- The Gray product of 2-morphisms is associative. -/
theorem box₂_assoc {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c} {h h' : O.Hom₁ c d}
    (X : O.Hom₂ f f') (Y : O.Hom₂ g g') (Z : O.Hom₂ h h') :
    HEq (O.box₂ (O.box₂ X Y) Z) (O.box₂ X (O.box₂ Y Z)) := by
  refine heq₂ R (comp₁_assoc R f g h) (comp₁_assoc R f' g' h')
    ((mapBox R _ _).trans (HEq.trans ?_ (mapBox R _ _).symm))
  refine ((map_congr _ ?_ ?_ (pair_heq (R.map_comp₁ f g) (R.map_comp₁ f' g') rfl rfl
    (mapBox R X Y) HEq.rfl)).trans (GrayLaws.map_assoc R.G _ _ _)).trans
    (map_congr _ ?_ ?_ (pair_heq rfl rfl (R.map_comp₁ g h) (R.map_comp₁ g' h') HEq.rfl
      (mapBox R Y Z))).symm
  all_goals simp only [R.map_comp₁]

/-- The identity object cell is a left unit of the Gray product. -/
theorem id_box₂ {f g : O.Hom₁ a b} (X : O.Hom₂ f g) :
    HEq (O.box₂ (O.id₂ (O.id₁ a)) X) X := by
  refine heq₂ R (id_comp₁ R f) (id_comp₁ R g) ((mapLeft R _ X).trans ?_)
  generalize hu : R.e₁ (O.id₁ a) = u
  obtain rfl : u = R.G.id (R.e₀ a) := hu.symm.trans (R.map_id₁ a)
  exact GrayLaws.map_id_comp R.G _

/-- The identity object cell is a right unit of the Gray product. -/
theorem box₂_id₁ {f g : O.Hom₁ a b} (X : O.Hom₂ f g) :
    HEq (O.box₂ X (O.id₂ (O.id₁ b))) X := by
  refine heq₂ R (comp₁_id R f) (comp₁_id R g) ((mapRight R X _).trans ?_)
  generalize hu : R.e₁ (O.id₁ b) = u
  obtain rfl : u = R.G.id (R.e₀ b) := hu.symm.trans (R.map_id₁ b)
  exact GrayLaws.map_comp_id R.G _

/-- The identity 3-morphism is a left unit. -/
theorem id_comp₃ {f g : O.Hom₁ a b} {X Y : O.Hom₂ f g} (φ : O.Hom₃ X Y) :
    O.comp₃ (O.id₃ X) φ = φ :=
  R.e₃.injective (by rw [R.map_comp₃, R.map_id₃, Category.id_comp])

/-- The identity 3-morphism is a right unit. -/
theorem comp₃_id {f g : O.Hom₁ a b} {X Y : O.Hom₂ f g} (φ : O.Hom₃ X Y) :
    O.comp₃ φ (O.id₃ Y) = φ :=
  R.e₃.injective (by rw [R.map_comp₃, R.map_id₃, Category.comp_id])

/-- Vertical composition is associative. -/
theorem comp₃_assoc {f g : O.Hom₁ a b} {X Y W V : O.Hom₂ f g} (φ : O.Hom₃ X Y)
    (ψ : O.Hom₃ Y W) (χ : O.Hom₃ W V) :
    O.comp₃ (O.comp₃ φ ψ) χ = O.comp₃ φ (O.comp₃ ψ χ) :=
  R.e₃.injective (by simp only [R.map_comp₃, Category.assoc])

/-- The horizontal composite of identities is an identity. -/
theorem hcomp₃_id_id {f g h : O.Hom₁ a b} (X : O.Hom₂ f g) (Y : O.Hom₂ g h) :
    O.hcomp₃ (O.id₃ X) (O.id₃ Y) = O.id₃ (O.comp₂ X Y) := by
  refine R.e₃.injective (eq_of_heq ((R.map_hcomp₃ _ _).trans ?_))
  rw [R.map_id₃, R.map_id₃, R.map_id₃, id_whiskerRight, whiskerLeft_id, Category.comp_id]
  exact id₂_heq rfl rfl (heq_of_eq (R.map_comp₂ X Y).symm)

/-- Horizontal composition of 3-morphisms is associative. -/
theorem hcomp₃_assoc {f g h i : O.Hom₁ a b} {X X' : O.Hom₂ f g} {Y Y' : O.Hom₂ g h}
    {W W' : O.Hom₂ h i} (φ : O.Hom₃ X X') (ψ : O.Hom₃ Y Y') (χ : O.Hom₃ W W') :
    HEq (O.hcomp₃ (O.hcomp₃ φ ψ) χ) (O.hcomp₃ φ (O.hcomp₃ ψ χ)) := by
  refine heq₃ R rfl rfl (heq_of_eq (comp₂_assoc R X Y W)) (heq_of_eq (comp₂_assoc R X' Y' W'))
    ((mapHcomp₃ R _ χ rfl rfl rfl (heq_of_eq (R.map_comp₂ X Y)) (heq_of_eq (R.map_comp₂ X' Y'))
      HEq.rfl HEq.rfl (R.map_hcomp₃ φ ψ) HEq.rfl).trans (HEq.trans ?_
    (mapHcomp₃ R φ _ rfl rfl rfl HEq.rfl HEq.rfl (heq_of_eq (R.map_comp₂ Y W))
      (heq_of_eq (R.map_comp₂ Y' W')) HEq.rfl (R.map_hcomp₃ ψ χ)).symm))
  simp only [comp_whiskerRight, whiskerLeft_comp, whisker_assoc, comp_whiskerLeft,
    whiskerRight_comp, Category.assoc, Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  refine HEq.trans ?_ (eqToHom_comp_heq _ _).symm
  simp only [← Category.assoc]
  exact comp_eqToHom_heq _ _

/-- Horizontal composition with the identity on the left does nothing. -/
theorem id_hcomp₃ {f g : O.Hom₁ a b} {X Y : O.Hom₂ f g} (φ : O.Hom₃ X Y) :
    HEq (O.hcomp₃ (O.id₃ (O.id₂ f)) φ) φ := by
  refine heq₃ R rfl rfl (heq_of_eq (id_comp₂ R X)) (heq_of_eq (id_comp₂ R Y))
    ((mapHcomp₃ R _ φ rfl rfl rfl (heq_of_eq (R.map_id₂ f)) (heq_of_eq (R.map_id₂ f))
      HEq.rfl HEq.rfl (α := 𝟙 _) (by rw [R.map_id₃, R.map_id₂]) HEq.rfl).trans ?_)
  simp only [id_whiskerRight, Category.id_comp]
  exact Cubical.whiskerLeft_id_heq _

/-- Horizontal composition with the identity on the right does nothing. -/
theorem hcomp₃_id {f g : O.Hom₁ a b} {X Y : O.Hom₂ f g} (φ : O.Hom₃ X Y) :
    HEq (O.hcomp₃ φ (O.id₃ (O.id₂ g))) φ := by
  refine heq₃ R rfl rfl (heq_of_eq (comp₂_id R X)) (heq_of_eq (comp₂_id R Y))
    ((mapHcomp₃ R φ _ rfl rfl rfl HEq.rfl HEq.rfl (heq_of_eq (R.map_id₂ g))
      (heq_of_eq (R.map_id₂ g)) HEq.rfl (β := 𝟙 _) (by rw [R.map_id₃, R.map_id₂])).trans ?_)
  simp only [whiskerLeft_id, Category.comp_id]
  exact Cubical.whiskerRight_id_heq _

/-- Vertical and horizontal composition interchange. -/
theorem interchange {f g h : O.Hom₁ a b} {X X' X'' : O.Hom₂ f g} {Y Y' Y'' : O.Hom₂ g h}
    (φ : O.Hom₃ X X') (φ' : O.Hom₃ X' X'') (ψ : O.Hom₃ Y Y') (ψ' : O.Hom₃ Y' Y'') :
    O.hcomp₃ (O.comp₃ φ φ') (O.comp₃ ψ ψ') = O.comp₃ (O.hcomp₃ φ ψ) (O.hcomp₃ φ' ψ') := by
  refine R.e₃.injective (eq_of_heq ((R.map_hcomp₃ _ _).trans (HEq.symm ?_)))
  refine (mapComp₃ R _ _ rfl rfl (heq_of_eq (R.map_comp₂ X Y)) (heq_of_eq (R.map_comp₂ X' Y'))
    (heq_of_eq (R.map_comp₂ X'' Y'')) (R.map_hcomp₃ φ ψ) (R.map_hcomp₃ φ' ψ')).trans ?_
  rw [R.map_comp₃, R.map_comp₃]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, ← whisker_exchange_assoc]
  rfl

/-- The Gray product of 3-morphisms is the composite of its two whiskerings. -/
theorem box₃_eq {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c} {X X' : O.Hom₂ f f'}
    {Y Y' : O.Hom₂ g g'} (φ : O.Hom₃ X X') (ψ : O.Hom₃ Y Y') :
    HEq (O.box₃ φ ψ) (O.hcomp₃ (O.box₃ φ (O.id₃ (O.id₂ g))) (O.box₃ (O.id₃ (O.id₂ f')) ψ)) :=
  heq₃ R rfl rfl (heq_of_eq (box₂_eq R X Y)) (heq_of_eq (box₂_eq R X' Y'))
    ((mapBox₃ R φ ψ).trans ((Cubical.map₂_eq (R.G.comp_isCubical _ _ _) _ _).trans
      (mapHcomp₃ R _ _ (R.map_comp₁ f g) (R.map_comp₁ f' g) (R.map_comp₁ f' g') (mapRight R X g)
        (mapRight R X' g) (mapLeft R f' Y) (mapLeft R f' Y') (mapRight₃ R φ g)
        (mapLeft₃ R f' ψ)).symm))

/-- The Gray product of identity 3-morphisms is an identity. -/
theorem box₃_id_id {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c} (X : O.Hom₂ f f')
    (Y : O.Hom₂ g g') : O.box₃ (O.id₃ X) (O.id₃ Y) = O.id₃ (O.box₂ X Y) := by
  refine R.e₃.injective (eq_of_heq ((mapBox₃ R _ _).trans ?_))
  rw [R.map_id₃, R.map_id₃, R.map_id₃, ← CategoryTheory.prod_id, PrelaxFunctor.map₂_id]
  exact id₂_heq (R.map_comp₁ f g).symm (R.map_comp₁ f' g').symm (mapBox R X Y).symm

/-- The Gray product preserves vertical composites. -/
theorem box₃_comp {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c} {X X' X'' : O.Hom₂ f f'}
    {Y Y' Y'' : O.Hom₂ g g'} (φ : O.Hom₃ X X') (φ' : O.Hom₃ X' X'') (ψ : O.Hom₃ Y Y')
    (ψ' : O.Hom₃ Y' Y'') :
    O.box₃ (O.comp₃ φ φ') (O.comp₃ ψ ψ') = O.comp₃ (O.box₃ φ ψ) (O.box₃ φ' ψ') := by
  refine R.e₃.injective (eq_of_heq ((mapBox₃ R _ _).trans (HEq.symm ?_)))
  refine (mapComp₃ R _ _ (R.map_comp₁ f g) (R.map_comp₁ f' g') (mapBox R X Y) (mapBox R X' Y')
    (mapBox R X'' Y'') (mapBox₃ R φ ψ) (mapBox₃ R φ' ψ')).trans (heq_of_eq ?_)
  rw [R.map_comp₃, R.map_comp₃, ← PrelaxFunctor.map₂_comp]
  rfl

/-- The right whiskering preserves horizontal composites. -/
theorem box₃_hcomp_id {f f' f'' : O.Hom₁ a b} {X X' : O.Hom₂ f f'} {Z Z' : O.Hom₂ f' f''}
    (φ : O.Hom₃ X X') (χ : O.Hom₃ Z Z') (g : O.Hom₁ b c) :
    HEq (O.box₃ (O.hcomp₃ φ χ) (O.id₃ (O.id₂ g)))
      (O.hcomp₃ (O.box₃ φ (O.id₃ (O.id₂ g))) (O.box₃ χ (O.id₃ (O.id₂ g)))) := by
  refine heq₃ R rfl rfl (heq_of_eq (box₂_comp_id R X Z g))
    (heq_of_eq (box₂_comp_id R X' Z' g)) ((mapRight₃ R _ g).trans ?_)
  refine (GrayLaws.map₂_congr _ rfl rfl (heq_of_eq (congrArg (· ×ₘ _) (R.map_comp₂ X Z)))
    (heq_of_eq (congrArg (· ×ₘ _) (R.map_comp₂ X' Z'))) (Cubical.mkHom_heq (R.map_comp₂ X Z)
      (R.map_comp₂ X' Z') rfl rfl (R.map_hcomp₃ φ χ) HEq.rfl)).trans ?_
  exact (Cubical.map₂_hcomp_left (R.G.comp_isCubical _ _ _) _ _ _).trans
    (mapHcomp₃ R _ _ (R.map_comp₁ f g) (R.map_comp₁ f' g) (R.map_comp₁ f'' g) (mapRight R X g)
      (mapRight R X' g) (mapRight R Z g) (mapRight R Z' g) (mapRight₃ R φ g)
      (mapRight₃ R χ g)).symm

/-- The left whiskering preserves horizontal composites. -/
theorem box₃_id_hcomp (f : O.Hom₁ a b) {g g' g'' : O.Hom₁ b c} {Y Y' : O.Hom₂ g g'}
    {Z Z' : O.Hom₂ g' g''} (ψ : O.Hom₃ Y Y') (χ : O.Hom₃ Z Z') :
    HEq (O.box₃ (O.id₃ (O.id₂ f)) (O.hcomp₃ ψ χ))
      (O.hcomp₃ (O.box₃ (O.id₃ (O.id₂ f)) ψ) (O.box₃ (O.id₃ (O.id₂ f)) χ)) := by
  refine heq₃ R rfl rfl (heq_of_eq (box₂_id_comp R f Y Z))
    (heq_of_eq (box₂_id_comp R f Y' Z')) ((mapLeft₃ R f _).trans ?_)
  refine (GrayLaws.map₂_congr _ rfl rfl (heq_of_eq (congrArg (_ ×ₘ ·) (R.map_comp₂ Y Z)))
    (heq_of_eq (congrArg (_ ×ₘ ·) (R.map_comp₂ Y' Z'))) (Cubical.mkHom_heq rfl rfl
      (R.map_comp₂ Y Z) (R.map_comp₂ Y' Z') HEq.rfl (R.map_hcomp₃ ψ χ))).trans ?_
  exact (Cubical.map₂_hcomp_right (R.G.comp_isCubical _ _ _) _ _ _).trans
    (mapHcomp₃ R _ _ (R.map_comp₁ f g) (R.map_comp₁ f g') (R.map_comp₁ f g'') (mapLeft R f Y)
      (mapLeft R f Y') (mapLeft R f Z) (mapLeft R f Z') (mapLeft₃ R f ψ)
      (mapLeft₃ R f χ)).symm

/-- The Gray product of 3-morphisms is associative. -/
theorem box₃_assoc {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c} {h h' : O.Hom₁ c d}
    {X X' : O.Hom₂ f f'} {Y Y' : O.Hom₂ g g'} {Z Z' : O.Hom₂ h h'} (φ : O.Hom₃ X X')
    (ψ : O.Hom₃ Y Y') (χ : O.Hom₃ Z Z') :
    HEq (O.box₃ (O.box₃ φ ψ) χ) (O.box₃ φ (O.box₃ ψ χ)) := by
  refine heq₃ R (comp₁_assoc R f g h) (comp₁_assoc R f' g' h') (box₂_assoc R X Y Z)
    (box₂_assoc R X' Y' Z') ((mapBox₃ R _ _).trans (HEq.trans ?_ (mapBox₃ R _ _).symm))
  refine ((GrayLaws.map₂_congr _ ?_ ?_
    (pair_heq (R.map_comp₁ f g) (R.map_comp₁ f' g') rfl rfl (mapBox R X Y) HEq.rfl)
    (pair_heq (R.map_comp₁ f g) (R.map_comp₁ f' g') rfl rfl (mapBox R X' Y') HEq.rfl)
    (pair₂_heq (R.map_comp₁ f g) (R.map_comp₁ f' g') rfl rfl (mapBox R X Y) (mapBox R X' Y')
      HEq.rfl HEq.rfl (mapBox₃ R φ ψ) HEq.rfl)).trans (GrayLaws.map₂_assoc R.G _ _ _)).trans
    (GrayLaws.map₂_congr _ ?_ ?_
      (pair_heq rfl rfl (R.map_comp₁ g h) (R.map_comp₁ g' h') HEq.rfl (mapBox R Y Z))
      (pair_heq rfl rfl (R.map_comp₁ g h) (R.map_comp₁ g' h') HEq.rfl (mapBox R Y' Z'))
      (pair₂_heq rfl rfl (R.map_comp₁ g h) (R.map_comp₁ g' h') HEq.rfl HEq.rfl (mapBox R Y Z)
        (mapBox R Y' Z') HEq.rfl (mapBox₃ R ψ χ))).symm
  all_goals simp only [R.map_comp₁]

/-- The identity object cell is a left unit on 3-morphisms. -/
theorem id_box₃ {f g : O.Hom₁ a b} {X Y : O.Hom₂ f g} (φ : O.Hom₃ X Y) :
    HEq (O.box₃ (O.id₃ (O.id₂ (O.id₁ a))) φ) φ := by
  refine heq₃ R (id_comp₁ R f) (id_comp₁ R g) (id_box₂ R X) (id_box₂ R Y)
    ((mapLeft₃ R _ φ).trans ?_)
  generalize hu : R.e₁ (O.id₁ a) = u
  obtain rfl : u = R.G.id (R.e₀ a) := hu.symm.trans (R.map_id₁ a)
  exact GrayLaws.map₂_id_comp R.G _

/-- The identity object cell is a right unit on 3-morphisms. -/
theorem box₃_id₁ {f g : O.Hom₁ a b} {X Y : O.Hom₂ f g} (φ : O.Hom₃ X Y) :
    HEq (O.box₃ φ (O.id₃ (O.id₂ (O.id₁ b)))) φ := by
  refine heq₃ R (comp₁_id R f) (comp₁_id R g) (box₂_id₁ R X) (box₂_id₁ R Y)
    ((mapRight₃ R φ _).trans ?_)
  generalize hu : R.e₁ (O.id₁ b) = u
  obtain rfl : u = R.G.id (R.e₀ b) := hu.symm.trans (R.map_id₁ b)
  exact GrayLaws.map₂_comp_id R.G _

/-- The two orders in the Gray category, and the tensorator between them. -/
theorem tensoratorData {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c} (X : O.Hom₂ f f')
    (Y : O.Hom₂ g g') :
    HEq (R.e₂ (O.comp₂ (O.box₂ X (O.id₂ g)) (O.box₂ (O.id₂ f') Y)))
        ((R.G.comp _ _ _).map (R.e₂ X ×ₘ 𝟙 (R.e₁ g)) ≫
          (R.G.comp _ _ _).map (𝟙 (R.e₁ f') ×ₘ R.e₂ Y)) ∧
      HEq (R.e₂ (O.comp₂ (O.box₂ (O.id₂ f) Y) (O.box₂ X (O.id₂ g'))))
        ((R.G.comp _ _ _).map (𝟙 (R.e₁ f) ×ₘ R.e₂ Y) ≫
          (R.G.comp _ _ _).map (R.e₂ X ×ₘ 𝟙 (R.e₁ g'))) := by
  constructor <;> rw [R.map_comp₂]
  · exact Pasting.comp_heq (R.map_comp₁ f g) (R.map_comp₁ f' g) (R.map_comp₁ f' g')
      (mapRight R X g) (mapLeft R f' Y)
  · exact Pasting.comp_heq (R.map_comp₁ f g) (R.map_comp₁ f g') (R.map_comp₁ f' g')
      (mapLeft R f Y) (mapRight R X g')

/-- The tensorator is invertible. -/
theorem tensorator_invertible {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c} (X : O.Hom₂ f f')
    (Y : O.Hom₂ g g') : ∃ t,
      O.comp₃ (O.tensorator X Y) t = O.id₃ _ ∧ O.comp₃ t (O.tensorator X Y) = O.id₃ _ := by
  have : IsIso (R.e₃ (O.tensorator X Y)) := isIso_of_heq (R.map_comp₁ f g) (R.map_comp₁ f' g')
    (tensoratorData R X Y).1 (tensoratorData R X Y).2 (R.map_tensorator X Y) inferInstance
  refine ⟨R.e₃.symm (CategoryTheory.inv (R.e₃ (O.tensorator X Y))), R.e₃.injective ?_,
    R.e₃.injective ?_⟩ <;> rw [R.map_comp₃, R.map_id₃, LinearEquiv.apply_symm_apply]
  · exact IsIso.hom_inv_id _
  · exact IsIso.inv_hom_id _

/-- The tensorator is natural in both 2-morphisms. -/
theorem tensorator_natural {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c} {X X' : O.Hom₂ f f'}
    {Y Y' : O.Hom₂ g g'} (φ : O.Hom₃ X X') (ψ : O.Hom₃ Y Y') :
    O.comp₃ (O.hcomp₃ (O.box₃ φ (O.id₃ (O.id₂ g))) (O.box₃ (O.id₃ (O.id₂ f')) ψ))
        (O.tensorator X' Y') =
      O.comp₃ (O.tensorator X Y)
        (O.hcomp₃ (O.box₃ (O.id₃ (O.id₂ f)) ψ) (O.box₃ φ (O.id₃ (O.id₂ g')))) := by
  refine R.e₃.injective (eq_of_heq ?_)
  refine (mapComp₃ R _ _ (R.map_comp₁ f g) (R.map_comp₁ f' g') (tensoratorData R X Y).1
    (tensoratorData R X' Y').1 (tensoratorData R X' Y').2
    (mapHcomp₃ R _ _ (R.map_comp₁ f g) (R.map_comp₁ f' g) (R.map_comp₁ f' g') (mapRight R X g)
      (mapRight R X' g) (mapLeft R f' Y) (mapLeft R f' Y') (mapRight₃ R φ g) (mapLeft₃ R f' ψ))
    (R.map_tensorator X' Y')).trans ?_
  refine HEq.trans (heq_of_eq ?_) (mapComp₃ R _ _ (R.map_comp₁ f g) (R.map_comp₁ f' g')
    (tensoratorData R X Y).1 (tensoratorData R X Y).2 (tensoratorData R X' Y').2
    (R.map_tensorator X Y)
    (mapHcomp₃ R _ _ (R.map_comp₁ f g) (R.map_comp₁ f g') (R.map_comp₁ f' g') (mapLeft R f Y)
      (mapLeft R f Y') (mapRight R X g') (mapRight R X' g') (mapLeft₃ R f ψ)
      (mapRight₃ R φ g'))).symm
  exact GrayLaws.tensorator_natural R.G (R.e₃ φ) (R.e₃ ψ)

/-- The tensorator with an identity in front is an identity. -/
theorem tensorator_id_left (f : O.Hom₁ a b) {g g' : O.Hom₁ b c} (Y : O.Hom₂ g g') :
    HEq (O.tensorator (O.id₂ f) Y) (O.id₃ (O.box₂ (O.id₂ f) Y)) := by
  have h₁ : O.comp₂ (O.box₂ (O.id₂ f) (O.id₂ g)) (O.box₂ (O.id₂ f) Y) = O.box₂ (O.id₂ f) Y := by
    rw [box₂_id R, id_comp₂ R]
  have h₂ : O.comp₂ (O.box₂ (O.id₂ f) Y) (O.box₂ (O.id₂ f) (O.id₂ g')) = O.box₂ (O.id₂ f) Y := by
    rw [box₂_id R, comp₂_id R]
  refine heq₃ R rfl rfl (heq_of_eq h₁) (heq_of_eq h₂)
    ((R.map_tensorator _ _).trans ((GrayLaws.tensorator_heq R.G _ _).trans ?_))
  rw [R.map_id₃, R.map_id₂]
  obtain ⟨e, he⟩ := (R.G.comp_isCubical _ _ _).2.1 (𝟙 (R.e₁ f)) (R.e₂ Y) (𝟙 (R.e₁ g'))
  rw [he]
  refine (Pasting.eqToHom_heq rfl rfl e rfl ?_).trans
    ((heq_of_eq (eqToHom_refl _ _)).trans (id₂_heq (R.map_comp₁ f g).symm
    (R.map_comp₁ f g').symm (mapLeft R f Y).symm))
  exact heq_of_eq (congrArg _ (Prod.ext (Category.comp_id _) (Category.comp_id _)))

/-- The tensorator with an identity behind is an identity. -/
theorem tensorator_id_right {f f' : O.Hom₁ a b} (X : O.Hom₂ f f') (g : O.Hom₁ b c) :
    HEq (O.tensorator X (O.id₂ g)) (O.id₃ (O.box₂ X (O.id₂ g))) := by
  have h₁ : O.comp₂ (O.box₂ X (O.id₂ g)) (O.box₂ (O.id₂ f') (O.id₂ g)) = O.box₂ X (O.id₂ g) := by
    rw [box₂_id R, comp₂_id R]
  have h₂ : O.comp₂ (O.box₂ (O.id₂ f) (O.id₂ g)) (O.box₂ X (O.id₂ g)) = O.box₂ X (O.id₂ g) := by
    rw [box₂_id R, id_comp₂ R]
  refine heq₃ R rfl rfl (heq_of_eq h₁) (heq_of_eq h₂)
    ((R.map_tensorator _ _).trans ((GrayLaws.tensorator_heq R.G _ _).trans ?_))
  rw [R.map_id₃, R.map_id₂]
  obtain ⟨e, he⟩ := (R.G.comp_isCubical _ _ _).2.2 (𝟙 (R.e₁ f)) (R.e₂ X) (𝟙 (R.e₁ g))
  rw [he]
  refine (Pasting.eqToHom_heq rfl rfl e rfl ?_).trans
    ((heq_of_eq (eqToHom_refl _ _)).trans (id₂_heq (R.map_comp₁ f g).symm
    (R.map_comp₁ f' g).symm (mapRight R X g).symm))
  exact heq_of_eq (congrArg _ (Prod.ext (Category.id_comp _) (Category.comp_id _)))

/-- A 3-morphism with its source rewritten has the same image. -/
theorem map_castSource {f g : O.Hom₁ a b} {X X' Y : O.Hom₂ f g} (h : X = X')
    (φ : O.Hom₃ X Y) : HEq (R.e₃ (O.castSource h φ)) (R.e₃ φ) := by
  subst h; rfl

/-- The tensorator of a composite in front is the paste of two tensorators. -/
theorem tensorator_comp_left {f f' f'' : O.Hom₁ a b} {g g' : O.Hom₁ b c} (X : O.Hom₂ f f')
    (X' : O.Hom₂ f' f'') (Y : O.Hom₂ g g') :
    HEq (O.tensorator (O.comp₂ X X') Y)
      (O.comp₃ (O.hcomp₃ (O.id₃ (O.box₂ X (O.id₂ g))) (O.tensorator X' Y))
        (O.castSource (comp₂_assoc R _ _ _)
          (O.hcomp₃ (O.tensorator X Y) (O.id₃ (O.box₂ X' (O.id₂ g')))))) := by
  refine heq₃ R rfl rfl (heq_of_eq (by rw [box₂_comp_id R, comp₂_assoc R]))
    (heq_of_eq (by rw [box₂_comp_id R, comp₂_assoc R]))
    ((R.map_tensorator _ _).trans ?_)
  rw [R.map_comp₂]
  refine (GrayLaws.tensorator_comp_left R.G _ _ _).trans (HEq.symm ?_)
  rw [← Category.comp_id ((R.G.comp _ _ _).map (R.e₂ X ×ₘ 𝟙 (R.e₁ g)) ◁ _)]
  refine (mapComp₃ R _ _ (R.map_comp₁ f g) (R.map_comp₁ f'' g') ?_ ?_ ?_ ?_ ?_).trans
    (heq_of_eq (congrArg₂ (· ≫ ·) (Category.comp_id _).symm rfl))
  · rw [R.map_comp₂]
    exact Pasting.comp_heq (R.map_comp₁ f g) (R.map_comp₁ f' g) (R.map_comp₁ f'' g')
      (mapRight R X g) (tensoratorData R X' Y).1
  · rw [R.map_comp₂]
    exact Pasting.comp_heq (R.map_comp₁ f g) (R.map_comp₁ f' g) (R.map_comp₁ f'' g')
      (mapRight R X g) (tensoratorData R X' Y).2
  · rw [R.map_comp₂]
    exact Pasting.comp_heq (R.map_comp₁ f g) (R.map_comp₁ f' g') (R.map_comp₁ f'' g')
      (tensoratorData R X Y).2 (mapRight R X' g')
  · refine (mapHcomp₃ R _ _ (R.map_comp₁ f g) (R.map_comp₁ f' g) (R.map_comp₁ f'' g')
      (mapRight R X g) (mapRight R X g) (tensoratorData R X' Y).1 (tensoratorData R X' Y).2
      (α := 𝟙 _) (mapId₃ R (R.map_comp₁ f g) (R.map_comp₁ f' g) (mapRight R X g))
        (R.map_tensorator X' Y)).trans (heq_of_eq ?_)
    rw [id_whiskerRight, Category.id_comp]
  · refine (map_castSource R _ _).trans (HEq.trans ?_ (eqToHom_comp_heq _ _).symm)
    refine (mapHcomp₃ R _ _ (R.map_comp₁ f g) (R.map_comp₁ f' g') (R.map_comp₁ f'' g')
      (tensoratorData R X Y).1 (tensoratorData R X Y).2 (mapRight R X' g') (mapRight R X' g')
      (R.map_tensorator X Y) (β := 𝟙 _) (mapId₃ R (R.map_comp₁ f' g') (R.map_comp₁ f'' g')
        (mapRight R X' g'))).trans (heq_of_eq ?_)
    rw [whiskerLeft_id, Category.comp_id]

/-- The tensorator of a composite behind is the paste of two tensorators. -/
theorem tensorator_comp_right {f f' : O.Hom₁ a b} {g g' g'' : O.Hom₁ b c} (X : O.Hom₂ f f')
    (Y : O.Hom₂ g g') (Y' : O.Hom₂ g' g'') :
    HEq (O.tensorator X (O.comp₂ Y Y'))
      (O.comp₃ (O.hcomp₃ (O.tensorator X Y) (O.id₃ (O.box₂ (O.id₂ f') Y')))
        (O.castSource (comp₂_assoc R _ _ _).symm
          (O.hcomp₃ (O.id₃ (O.box₂ (O.id₂ f) Y)) (O.tensorator X Y')))) := by
  refine heq₃ R rfl rfl (heq_of_eq (by rw [box₂_id_comp R, comp₂_assoc R]))
    (heq_of_eq (by rw [box₂_id_comp R, comp₂_assoc R]))
    ((R.map_tensorator _ _).trans ?_)
  rw [R.map_comp₂]
  refine (GrayLaws.tensorator_comp_right R.G _ _ _).trans (HEq.symm ?_)
  refine mapComp₃ R _ _ (R.map_comp₁ f g) (R.map_comp₁ f' g'') ?_ ?_ ?_ ?_ ?_
  · rw [R.map_comp₂]
    exact Pasting.comp_heq (R.map_comp₁ f g) (R.map_comp₁ f' g') (R.map_comp₁ f' g'')
      (tensoratorData R X Y).1 (mapLeft R f' Y')
  · rw [R.map_comp₂]
    exact Pasting.comp_heq (R.map_comp₁ f g) (R.map_comp₁ f' g') (R.map_comp₁ f' g'')
      (tensoratorData R X Y).2 (mapLeft R f' Y')
  · rw [R.map_comp₂]
    exact Pasting.comp_heq (R.map_comp₁ f g) (R.map_comp₁ f g') (R.map_comp₁ f' g'')
      (mapLeft R f Y) (tensoratorData R X Y').2
  · refine (mapHcomp₃ R _ _ (R.map_comp₁ f g) (R.map_comp₁ f' g') (R.map_comp₁ f' g'')
      (tensoratorData R X Y).1 (tensoratorData R X Y).2 (mapLeft R f' Y') (mapLeft R f' Y')
      (R.map_tensorator X Y) (β := 𝟙 _) (mapId₃ R (R.map_comp₁ f' g') (R.map_comp₁ f' g'')
        (mapLeft R f' Y'))).trans (heq_of_eq ?_)
    rw [whiskerLeft_id, Category.comp_id]
  · refine (map_castSource R _ _).trans (HEq.trans ?_ (eqToHom_comp_heq _ _).symm)
    refine (mapHcomp₃ R _ _ (R.map_comp₁ f g) (R.map_comp₁ f g') (R.map_comp₁ f' g'')
      (mapLeft R f Y) (mapLeft R f Y) (tensoratorData R X Y').1 (tensoratorData R X Y').2
      (α := 𝟙 _) (mapId₃ R (R.map_comp₁ f g) (R.map_comp₁ f g') (mapLeft R f Y))
      (R.map_tensorator X Y')).trans (heq_of_eq ?_)
    rw [id_whiskerRight, Category.id_comp]

omit R in
/-- Composites of equal 2-morphisms over equal ends are equal. -/
theorem comp₂_congr {f f' g g' h h' : O.Hom₁ a b} (hf : f = f') (hg : g = g') (hh : h = h')
    {X : O.Hom₂ f g} {X' : O.Hom₂ f' g'} {Y : O.Hom₂ g h} {Y' : O.Hom₂ g' h'} (hX : HEq X X')
    (hY : HEq Y Y') : HEq (O.comp₂ X Y) (O.comp₂ X' Y') := by
  subst hf hg hh; cases hX; cases hY; rfl

omit R in
/-- Tensorators of equal cells are equal. -/
theorem tensorator_congr {G : GrayCategory.{w, v, u, u₀}} {a b c : G.Obj} {f f₁ f' f₁' : G.Hom a b}
    {g g₁ g' g₁' : G.Hom b c} (hf : f = f₁) (hf' : f' = f₁') (hg : g = g₁) (hg' : g' = g₁')
    {X : f ⟶ f'} {X₁ : f₁ ⟶ f₁'} {Y : g ⟶ g'} {Y₁ : g₁ ⟶ g₁'} (hX : HEq X X₁) (hY : HEq Y Y₁) :
    HEq (G.tensorator X Y).hom (G.tensorator X₁ Y₁).hom := by
  subst hf hf' hg hg'; cases hX; cases hY; rfl

/-- The tensorator of a whiskered cell in front, the whiskering in the middle. -/
theorem tensorator_box_left {f f' : O.Hom₁ a b} (X : O.Hom₂ f f') (g : O.Hom₁ b c)
    {h h' : O.Hom₁ c d} (Z : O.Hom₂ h h') :
    HEq (O.tensorator (O.box₂ X (O.id₂ g)) Z) (O.tensorator X (O.box₂ (O.id₂ g) Z)) := by
  have a₁ := box₂_assoc R X (O.id₂ g) (O.id₂ h)
  have a₂ := box₂_assoc R (O.id₂ f') (O.id₂ g) Z
  have a₃ := box₂_assoc R (O.id₂ f) (O.id₂ g) Z
  have a₄ := box₂_assoc R X (O.id₂ g) (O.id₂ h')
  rw [box₂_id R] at a₁ a₂ a₃ a₄
  refine heq₃ R (comp₁_assoc R f g h) (comp₁_assoc R f' g h')
    (comp₂_congr (comp₁_assoc R f g h) (comp₁_assoc R f' g h) (comp₁_assoc R f' g h') a₁ a₂)
    (comp₂_congr (comp₁_assoc R f g h) (comp₁_assoc R f g h') (comp₁_assoc R f' g h') a₃ a₄) ?_
  refine (R.map_tensorator _ _).trans (HEq.trans ?_ (R.map_tensorator _ _).symm)
  exact ((tensorator_congr (R.map_comp₁ f g) (R.map_comp₁ f' g) rfl rfl (mapRight R X g)
    HEq.rfl).trans (GrayLaws.tensorator_map_left R.G _ _ _)).trans
    (tensorator_congr rfl rfl (R.map_comp₁ g h) (R.map_comp₁ g h') HEq.rfl (mapLeft R g Z)).symm

/-- The tensorator commutes with whiskering on the left. -/
theorem tensorator_box_middle (f : O.Hom₁ a b) {g g' : O.Hom₁ b c} (Y : O.Hom₂ g g')
    {h h' : O.Hom₁ c d} (Z : O.Hom₂ h h') :
    HEq (O.tensorator (O.box₂ (O.id₂ f) Y) Z) (O.box₃ (O.id₃ (O.id₂ f)) (O.tensorator Y Z)) := by
  have a₁ := box₂_assoc R (O.id₂ f) Y (O.id₂ h)
  have a₂ := box₂_assoc R (O.id₂ f) (O.id₂ g') Z
  have a₃ := box₂_assoc R (O.id₂ f) (O.id₂ g) Z
  have a₄ := box₂_assoc R (O.id₂ f) Y (O.id₂ h')
  rw [box₂_id R f g'] at a₂
  rw [box₂_id R f g] at a₃
  refine heq₃ R (comp₁_assoc R f g h) (comp₁_assoc R f g' h')
    ((comp₂_congr (comp₁_assoc R f g h) (comp₁_assoc R f g' h) (comp₁_assoc R f g' h') a₁
      a₂).trans (heq_of_eq (box₂_id_comp R f _ _).symm))
    ((comp₂_congr (comp₁_assoc R f g h) (comp₁_assoc R f g h') (comp₁_assoc R f g' h') a₃
      a₄).trans (heq_of_eq (box₂_id_comp R f _ _).symm)) ?_
  refine (R.map_tensorator _ _).trans (HEq.trans ?_ (mapLeft₃ R f _).symm)
  refine ((tensorator_congr (R.map_comp₁ f g) (R.map_comp₁ f g') rfl rfl (mapLeft R f Y)
    HEq.rfl).trans (GrayLaws.tensorator_map_middle R.G _ _ _)).trans ?_
  refine GrayLaws.map₂_congr _ ?_ ?_ ?_ ?_ ?_
  · exact congrArg (Prod.mk _) (R.map_comp₁ g h).symm
  · exact congrArg (Prod.mk _) (R.map_comp₁ g' h').symm
  · exact (pair_heq rfl rfl (R.map_comp₁ g h) (R.map_comp₁ g' h') HEq.rfl
      (tensoratorData R Y Z).1).symm
  · exact (pair_heq rfl rfl (R.map_comp₁ g h) (R.map_comp₁ g' h') HEq.rfl
      (tensoratorData R Y Z).2).symm
  · exact (pair₂_heq rfl rfl (R.map_comp₁ g h) (R.map_comp₁ g' h') HEq.rfl HEq.rfl
      (tensoratorData R Y Z).1 (tensoratorData R Y Z).2 HEq.rfl (R.map_tensorator Y Z)).symm

/-- The tensorator commutes with whiskering on the right. -/
theorem tensorator_box_right {f f' : O.Hom₁ a b} (X : O.Hom₂ f f') {g g' : O.Hom₁ b c}
    (Y : O.Hom₂ g g') (h : O.Hom₁ c d) :
    HEq (O.box₃ (O.tensorator X Y) (O.id₃ (O.id₂ h))) (O.tensorator X (O.box₂ Y (O.id₂ h))) := by
  have a₁ := box₂_assoc R X (O.id₂ g) (O.id₂ h)
  have a₂ := box₂_assoc R (O.id₂ f') Y (O.id₂ h)
  have a₃ := box₂_assoc R (O.id₂ f) Y (O.id₂ h)
  have a₄ := box₂_assoc R X (O.id₂ g') (O.id₂ h)
  rw [box₂_id R g h] at a₁
  rw [box₂_id R g' h] at a₄
  refine heq₃ R (comp₁_assoc R f g h) (comp₁_assoc R f' g' h)
    ((heq_of_eq (box₂_comp_id R _ _ h)).trans (comp₂_congr (comp₁_assoc R f g h)
      (comp₁_assoc R f' g h) (comp₁_assoc R f' g' h) a₁ a₂))
    ((heq_of_eq (box₂_comp_id R _ _ h)).trans (comp₂_congr (comp₁_assoc R f g h)
      (comp₁_assoc R f g' h) (comp₁_assoc R f' g' h) a₃ a₄)) ?_
  refine (mapRight₃ R _ h).trans (HEq.trans ?_ (R.map_tensorator _ _).symm)
  refine HEq.trans ?_ (tensorator_congr rfl rfl (R.map_comp₁ g h) (R.map_comp₁ g' h) HEq.rfl
    (mapRight R Y h)).symm
  refine HEq.trans ?_ (GrayLaws.tensorator_map_right R.G (R.e₂ X) (R.e₂ Y) (R.e₁ h))
  refine GrayLaws.map₂_congr _ ?_ ?_ ?_ ?_ ?_
  · exact congrArg (·, _) (R.map_comp₁ f g)
  · exact congrArg (·, _) (R.map_comp₁ f' g')
  · exact pair_heq (R.map_comp₁ f g) (R.map_comp₁ f' g') rfl rfl (tensoratorData R X Y).1 HEq.rfl
  · exact pair_heq (R.map_comp₁ f g) (R.map_comp₁ f' g') rfl rfl (tensoratorData R X Y).2 HEq.rfl
  · exact pair₂_heq (R.map_comp₁ f g) (R.map_comp₁ f' g') rfl rfl (tensoratorData R X Y).1
      (tensoratorData R X Y).2 HEq.rfl HEq.rfl (R.map_tensorator X Y) HEq.rfl

/-- Realised operations satisfy every written-out axiom. -/
theorem isCoherent : O.IsCoherent where
  id_comp₁ := id_comp₁ R
  comp₁_id := comp₁_id R
  comp₁_assoc := comp₁_assoc R
  id_comp₂ := id_comp₂ R
  comp₂_id := comp₂_id R
  comp₂_assoc := comp₂_assoc R
  box₂_eq := box₂_eq R
  box₂_id := box₂_id R
  box₂_comp_id := box₂_comp_id R
  box₂_id_comp := box₂_id_comp R
  box₂_assoc := box₂_assoc R
  id_box₂ := id_box₂ R
  box₂_id₁ := box₂_id₁ R
  id_comp₃ := id_comp₃ R
  comp₃_id := comp₃_id R
  comp₃_assoc := comp₃_assoc R
  hcomp₃_assoc := hcomp₃_assoc R
  id_hcomp₃ := id_hcomp₃ R
  hcomp₃_id := hcomp₃_id R
  hcomp₃_id_id := hcomp₃_id_id R
  interchange := interchange R
  box₃_eq := box₃_eq R
  box₃_id_id := box₃_id_id R
  box₃_comp := box₃_comp R
  box₃_hcomp_id := box₃_hcomp_id R
  box₃_id_hcomp := box₃_id_hcomp R
  box₃_assoc := box₃_assoc R
  id_box₃ := id_box₃ R
  box₃_id₁ := box₃_id₁ R
  tensorator_invertible := tensorator_invertible R
  tensorator_natural := tensorator_natural R
  tensorator_id_left := tensorator_id_left R
  tensorator_id_right := tensorator_id_right R
  tensorator_comp_left := tensorator_comp_left R
  tensorator_comp_right := tensorator_comp_right R
  tensorator_box_left := tensorator_box_left R
  tensorator_box_middle := tensorator_box_middle R
  tensorator_box_right := tensorator_box_right R

omit R in
/-- Operations form a linear Gray category exactly when they satisfy the written-out axioms. -/
theorem isLinearGrayCategory_iff_isCoherent (O : GrayOperations.{w, v, u, u₀} k False) :
    O.IsLinearGrayCategory ↔ O.IsCoherent :=
  ⟨fun ⟨R⟩ => isCoherent R, fun h => h.isLinearGrayCategory⟩

end FurtherTheory.GrayRealisation
