import Canon.Lemmas.HigherFusion.Ribbon.Delooping.LevelReading

/-!
# Reading the levels as grids commutes with the operators

Operators of the first two indices select the squares that restriction of grids selects, so the
levels of a double delooping are read as grids strictly naturally in the pair of indices.  At the
level `(1, 1, •)` the only square is read by the functor along which the products are read.

## Main results

* `HigherFusion.levelReading_restrict`: reading after an operator is restriction of what is read.
* `HigherFusion.levelReading_value`: the only square of the truncation is read by the functor.
-/

universe v u w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

section Congruence

variable {C : Type*} [Category C] {x x' y y' : C}

/-- Isomorphisms with the same morphism between equal objects agree. -/
theorem iso_heq_of_hom (hx : x = x') (hy : y = y') {e : x ≅ y} {e' : x' ≅ y'}
    (h : HEq e.hom e'.hom) : HEq e e' := by
  subst hx hy
  exact heq_of_eq (Iso.ext (eq_of_heq h))

/-- Isomorphisms that agree between equal objects have the same morphism. -/
theorem hom_heq_of_iso (hx : x = x') (hy : y = y') {e : x ≅ y} {e' : x' ≅ y'} (h : HEq e e') :
    HEq e.hom e'.hom := by
  subst hx hy
  obtain rfl := eq_of_heq h
  rfl

variable {M : Type w} [Category.{v} M] [MonoidalCategory M] {n : SimplexCategory}

/-- Chains with the same objects, units and products are equal. -/
theorem Chain.ext_heq {X Y : Chain M n}
    (ho : ∀ {i j : Fin (n.len + 1)} (h : i ≤ j), X.obj h = Y.obj h)
    (hu : ∀ i, HEq (X.unit i) (Y.unit i))
    (hm : ∀ {i j k : Fin (n.len + 1)} (h : i ≤ j) (h' : j ≤ k),
      HEq (X.mul h h') (Y.mul h h')) : X = Y := by
  obtain ⟨oX, uX, mX, _, _, _⟩ := X
  obtain ⟨oY, uY, mY, _, _, _⟩ := Y
  obtain rfl : @oX = @oY := funext fun i => funext fun j => funext fun h => ho h
  obtain rfl : uX = uY := funext fun i => eq_of_heq (hu i)
  obtain rfl : @mX = @mY := funext fun i => funext fun j => funext fun k => funext fun h =>
    funext fun h' => eq_of_heq (hm h h')
  rfl

/-- Morphisms of chains with the same components between equal chains agree. -/
theorem Chain.hom_heq {X X' Y Y' : Chain M n} (hX : X = X') (hY : Y = Y') {f : X ⟶ Y}
    {f' : X' ⟶ Y'} (h : ∀ {i j : Fin (n.len + 1)} (h : i ≤ j), HEq (f.app h) (f'.app h)) :
    HEq f f' := by
  subst hX hY
  exact heq_of_eq (Chain.hom_ext fun h' => eq_of_heq (h h'))

omit [MonoidalCategory M] in
/-- Tensor products of equal objects are equal. -/
theorem tensor_congr {m : MonoidalCategory M} {X X' Z Z' : M} (hX : X = X') (hZ : Z = Z') :
    m.tensorObj X Z = m.tensorObj X' Z' :=
  congrArg₂ _ hX hZ

end Congruence

variable {Y : NUpleSimplicialSpace.{u} (2 + 1)} {a b a' b' : SimplexCategory}

/-- A pair of operators after a pair selects the composite. -/
theorem biFunctor_comp_eq {a'' b'' : SimplexCategory} (f : a' ⟶ a) (g : b' ⟶ b) {f' : a'' ⟶ a'}
    {g' : b'' ⟶ b'} {p : a'' ⟶ a} {q : b'' ⟶ b} (e : f' ≫ f = p) (e' : g' ≫ g = q) :
    biFunctor Y f g ⋙ biFunctor Y f' g' = biFunctor Y p q :=
  (biFunctor_comp Y f g f' g').trans (congrArg₂ (biFunctor Y) e e')

variable {E : Type w} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  {G : BraidedTruncation Y ⥤ E} (A : AlongComparisons G)
  (hA : A.stackIso.IsAssociator (X := secondDirection Y ⦋1⦌) (G := G))

/-- The row of a restricted point is the restricted row. -/
theorem cellRow_restrict (f : a' ⟶ a) (g : b' ⟶ b)
    (t : hoCat ((firstDirection Y b).obj (op a))) {k l : Fin (b'.len + 1)} (r : k ≤ l) :
    (cellRow A r).obj ((biFunctor Y f g).obj t) =
      (Chain.restrict f).obj ((cellRow A (g.toOrderHom.monotone r)).obj t) := by
  have e : ∀ {i j : Fin (a'.len + 1)} (h : i ≤ j),
      (levelCellFunctor Y h r).obj ((biFunctor Y f g).obj t) =
        (levelCellFunctor Y (f.toOrderHom.monotone h) (g.toOrderHom.monotone r)).obj t := fun h =>
    Functor.congr_obj (biFunctor_comp_eq f g (intervalOp_comp h f) (intervalOp_comp r g)) t
  refine Chain.ext_heq (fun h => congrArg G.obj (e h)) (fun i => ?_) fun h h' => ?_
  · exact A.unitIso.atIso_heq
      (Functor.congr_obj (biFunctor_comp_eq f g (pointOp_comp f i) (intervalOp_comp r g)) t)
      (e _) _ _
  · exact A.tensorIso.atIso_heq
      (Functor.congr_obj (biFunctor_comp_eq f g (tripleOp_comp h h' f) (intervalOp_comp r g)) t)
      (e h) (e h') (e _) _ _ _ _ _ _

/-- The grid of a restricted point is the restricted grid. -/
theorem levelReading_obj_restrict (f : a' ⟶ a) (g : b' ⟶ b)
    (t : hoCat ((firstDirection Y b).obj (op a))) :
    (levelReading a' b' A hA).obj ((biFunctor Y f g).obj t) =
      (Grid.restrict f g).obj ((levelReading a b A hA).obj t) := by
  let := rowMonoidal E a
  let := rowMonoidal E a'
  have er := fun {k l : Fin (b'.len + 1)} (r : k ≤ l) => cellRow_restrict A f g t r
  have e : ∀ {i j : Fin (a'.len + 1)} {k l : Fin (b'.len + 1)} (h : i ≤ j) (r : k ≤ l),
      (levelCellFunctor Y h r).obj ((biFunctor Y f g).obj t) =
        (levelCellFunctor Y (f.toOrderHom.monotone h) (g.toOrderHom.monotone r)).obj t :=
    fun h r =>
      Functor.congr_obj (biFunctor_comp_eq f g (intervalOp_comp h f) (intervalOp_comp r g)) t
  refine Chain.ext_heq er (fun k => ?_) fun r r' => ?_
  · refine iso_heq_of_hom rfl (er _) (Chain.hom_heq rfl (er _) fun h => ?_)
    exact hom_heq_of_iso rfl (congrArg G.obj (e h _))
      (A.stackUnitIso.atIso_heq (X := secondDirection Y ⦋1⦌) (G := G)
        (Functor.congr_obj (biFunctor_comp_eq f g (intervalOp_comp h f) (pointOp_comp g k)) t)
        (e h _) _ _)
  · refine iso_heq_of_hom (tensor_congr (er r) (er r')) (er _)
      (Chain.hom_heq (tensor_congr (er r) (er r')) (er _) fun h => ?_)
    exact hom_heq_of_iso (tensor_congr (congrArg G.obj (e h r)) (congrArg G.obj (e h r')))
      (congrArg G.obj (e h _)) (A.stackIso.atIso_heq (X := secondDirection Y ⦋1⦌) (G := G)
        (Functor.congr_obj (biFunctor_comp_eq f g (intervalOp_comp h f) (tripleOp_comp r r' g)) t)
        (e h r) (e h r') (e h _) _ _ _ _ _ _)

/-- **Reading after an operator is restriction of what is read.** -/
theorem levelReading_restrict (f : a' ⟶ a) (g : b' ⟶ b) :
    biFunctor Y f g ⋙ levelReading a' b' A hA =
      levelReading a b A hA ⋙ Grid.restrict f g := by
  let := rowMonoidal E a'
  refine Functor.hext (levelReading_obj_restrict A hA f g) fun t t' q => ?_
  refine Chain.hom_heq (levelReading_obj_restrict A hA f g t)
    (levelReading_obj_restrict A hA f g t') fun r => ?_
  refine Chain.hom_heq (cellRow_restrict A f g t r) (cellRow_restrict A f g t' r) fun h => ?_
  exact Functor.hcongr_hom (congrArg (· ⋙ G)
    (biFunctor_comp_eq f g (intervalOp_comp h f) (intervalOp_comp r g))) q

/-- **The only square of the truncation is read by the functor.** -/
theorem levelReading_value :
    levelReading ⦋1⦌ ⦋1⦌ A hA ⋙
      Grid.value (Fin.zero_le (1 : Fin 2)) (Fin.zero_le (1 : Fin 2)) = G :=
  (congrArg (· ⋙ G) ((congrArg₂ (biFunctor Y) intervalOp_unit intervalOp_unit).trans
    (biFunctor_id Y))).trans (Functor.id_comp G)

end HigherFusion

end
