import Canon.Lemmas.HigherFusion.Ribbon.Delooping.AlongLaws
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.GridProducts
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.LevelOperators

/-!
# The levels of a double delooping read as grids

Comparisons of the two products of a triple simplicial space along a functor to a braided
category read the level `(a, b, •)` as grids: the object over a pair of intervals is the value of
the square that the pair selects, and the products are the comparisons at the selected pairs of
adjacent squares.  The associativity of the second product is a hypothesis.

## Main definitions

* `HigherFusion.cellFunctor Y h g`: the square selected by two intervals.
* `HigherFusion.cellRow`: the chain of the first direction over an interval of the second.
* `HigherFusion.levelReading A hA a b`: the functor to the grids.

## Main results

* `HigherFusion.cell_interchange`: the exchange at the selected squares.
-/

universe v u w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

variable (Y : NUpleSimplicialSpace.{u} (2 + 1)) {a b a' b' : SimplexCategory}

/-- The square of a level selected by two intervals. -/
abbrev levelCellFunctor {i j : Fin (a.len + 1)} (h : i ≤ j) {k l : Fin (b.len + 1)} (g : k ≤ l) :
    hoCat ((firstDirection Y b).obj (op a)) ⥤ BraidedTruncation Y :=
  biFunctor Y (intervalOp h) (intervalOp g)

/-- An operator of the first index after a pair selects the composite. -/
theorem biFunctor_first_eq {a'' : SimplexCategory} {f : a' ⟶ a} {f' : a'' ⟶ a'} {p : a'' ⟶ a}
    (e : f' ≫ f = p) (g : b' ⟶ b) :
    biFunctor Y f g ⋙ hoCat.map ((firstDirection Y b').map f'.op) = biFunctor Y p g :=
  (biFunctor_comp_first Y f g f').trans (congrArg (fun q => biFunctor Y q g) e)

/-- An operator of the second index after a pair selects the composite. -/
theorem biFunctor_second_eq {b'' : SimplexCategory} (f : a' ⟶ a) {g : b' ⟶ b} {g' : b'' ⟶ b'}
    {q : b'' ⟶ b} (e : g' ≫ g = q) :
    biFunctor Y f g ⋙ hoCat.map ((secondDirection Y a').map g'.op) = biFunctor Y f q :=
  (biFunctor_comp_second Y f g g').trans (congrArg (biFunctor Y f) e)

variable {Y}

/-- An operator of the first index after a pair, at a point. -/
theorem biFunctor_first_obj {a'' : SimplexCategory} {f : a' ⟶ a} {f' : a'' ⟶ a'} {p : a'' ⟶ a}
    (e : f' ≫ f = p) (g : b' ⟶ b) (t : hoCat ((firstDirection Y b).obj (op a))) :
    (hoCat.map ((firstDirection Y b').map f'.op)).obj ((biFunctor Y f g).obj t) =
      (biFunctor Y p g).obj t :=
  Functor.congr_obj (biFunctor_first_eq Y e g) t

/-- An operator of the second index after a pair, at a point. -/
theorem biFunctor_second_obj {b'' : SimplexCategory} (f : a' ⟶ a) {g : b' ⟶ b} {g' : b'' ⟶ b'}
    {q : b'' ⟶ b} (e : g' ≫ g = q) (t : hoCat ((firstDirection Y b).obj (op a))) :
    (hoCat.map ((secondDirection Y a').map g'.op)).obj ((biFunctor Y f g).obj t) =
      (biFunctor Y f q).obj t :=
  Functor.congr_obj (biFunctor_second_eq Y f e) t

variable {E : Type w} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  {G : BraidedTruncation Y ⥤ E} (A : AlongComparisons G)

/-- The product of squares adjacent in the first direction. -/
def cellTensor (t : hoCat ((firstDirection Y b).obj (op a))) {i j m : Fin (a.len + 1)} (h : i ≤ j)
    (h' : j ≤ m) {k l : Fin (b.len + 1)} (g : k ≤ l) :
    G.obj ((levelCellFunctor Y h g).obj t) ⊗ G.obj ((levelCellFunctor Y h' g).obj t) ≅
      G.obj ((levelCellFunctor Y (h.trans h') g).obj t) :=
  A.tensorIso.atIso ((biFunctor Y (tripleOp h h') (intervalOp g)).obj t)
    (biFunctor_first_obj (δ_two_tripleOp h h') _ t).symm
    (biFunctor_first_obj (δ_zero_tripleOp h h') _ t).symm
    (biFunctor_first_obj (δ_one_tripleOp h h') _ t)

/-- The unit of the first direction at a degenerate square. -/
def cellUnit (t : hoCat ((firstDirection Y b).obj (op a))) (i : Fin (a.len + 1))
    {k l : Fin (b.len + 1)} (g : k ≤ l) :
    𝟙_ E ≅ G.obj ((levelCellFunctor Y (le_refl i) g).obj t) :=
  A.unitIso.atIso ((biFunctor Y (pointOp i) (intervalOp g)).obj t)
    (biFunctor_first_obj (σ_pointOp i) _ t)

/-- The product of squares adjacent in the second direction. -/
def cellStack (t : hoCat ((firstDirection Y b).obj (op a))) {i j : Fin (a.len + 1)} (h : i ≤ j)
    {k l n : Fin (b.len + 1)} (g : k ≤ l) (g' : l ≤ n) :
    G.obj ((levelCellFunctor Y h g).obj t) ⊗ G.obj ((levelCellFunctor Y h g').obj t) ≅
      G.obj ((levelCellFunctor Y h (g.trans g')).obj t) :=
  A.stackIso.atIso (X := secondDirection Y ⦋1⦌) (G := G)
    ((biFunctor Y (intervalOp h) (tripleOp g g')).obj t)
    (biFunctor_second_obj _ (δ_two_tripleOp g g') t).symm
    (biFunctor_second_obj _ (δ_zero_tripleOp g g') t).symm
    (biFunctor_second_obj _ (δ_one_tripleOp g g') t)

/-- The unit of the second direction at a degenerate square. -/
def cellStackUnit (t : hoCat ((firstDirection Y b).obj (op a))) {i j : Fin (a.len + 1)}
    (h : i ≤ j) (k : Fin (b.len + 1)) :
    𝟙_ E ≅ G.obj ((levelCellFunctor Y h (le_refl k)).obj t) :=
  A.stackUnitIso.atIso (X := secondDirection Y ⦋1⦌) (G := G)
    ((biFunctor Y (intervalOp h) (pointOp k)).obj t)
    (biFunctor_second_obj _ (σ_pointOp k) t)

variable (t : hoCat ((firstDirection Y b).obj (op a))) {i j m p : Fin (a.len + 1)}
  {k l n q : Fin (b.len + 1)}

/-- The products of the first direction are associative. -/
theorem cellTensor_assoc (h : i ≤ j) (h' : j ≤ m) (h'' : m ≤ p) (g : k ≤ l) :
    ((cellTensor A t h h' g).hom ▷ G.obj ((levelCellFunctor Y h'' g).obj t)) ≫
        (cellTensor A t (h.trans h') h'' g).hom =
      (α_ _ _ _).hom ≫ (G.obj ((levelCellFunctor Y h g).obj t) ◁ (cellTensor A t h' h'' g).hom) ≫
        (cellTensor A t h (h'.trans h'') g).hom :=
  A.associator_eq.eq_at ((biFunctor Y (quadOp h h' h'') (intervalOp g)).obj t)
    (biFunctor_first_obj (δ_zero_quadOp h h' h'') _ t)
    (biFunctor_first_obj (δ_one_quadOp h h' h'') _ t)
    (biFunctor_first_obj (δ_two_quadOp h h' h'') _ t)
    (biFunctor_first_obj (δ_three_quadOp h h' h'') _ t)
    (biFunctor_first_obj (δ_two_tripleOp h h') _ t).symm
    (biFunctor_first_obj (δ_zero_tripleOp h h') _ t).symm
    (biFunctor_first_obj (δ_one_tripleOp h h') _ t)
    (biFunctor_first_obj (δ_two_tripleOp (h.trans h') h'') _ t).symm
    (biFunctor_first_obj (δ_zero_tripleOp (h.trans h') h'') _ t).symm
    (biFunctor_first_obj (δ_one_tripleOp (h.trans h') h'') _ t)
    (biFunctor_first_obj (δ_two_tripleOp h' h'') _ t).symm
    (biFunctor_first_obj (δ_zero_tripleOp h' h'') _ t).symm
    (biFunctor_first_obj (δ_one_tripleOp h' h'') _ t)
    (biFunctor_first_obj (δ_two_tripleOp h (h'.trans h'')) _ t).symm
    (biFunctor_first_obj (δ_zero_tripleOp h (h'.trans h'')) _ t).symm
    (biFunctor_first_obj (δ_one_tripleOp h (h'.trans h'')) _ t)

/-- The units of the first direction are left units. -/
theorem cellUnit_left (h : i ≤ j) (g : k ≤ l) :
    (cellUnit A t i g).hom ▷ G.obj ((levelCellFunctor Y h g).obj t) ≫
        (cellTensor A t le_rfl h g).hom = (λ_ _).hom :=
  A.leftUnitor_eq.eq_at
    (biFunctor_first_obj (δ_one_intervalOp h) _ t)
    (biFunctor_first_obj (σ_zero_intervalOp h) _ t)
    (biFunctor_first_obj (σ_pointOp i) _ t) (biFunctor_first_obj (δ_two_tripleOp le_rfl h) _ t).symm
    (biFunctor_first_obj (δ_zero_tripleOp le_rfl h) _ t).symm
    (biFunctor_first_obj (δ_one_tripleOp le_rfl h) _ t)

/-- They are right units. -/
theorem cellUnit_right (h : i ≤ j) (g : k ≤ l) :
    G.obj ((levelCellFunctor Y h g).obj t) ◁ (cellUnit A t j g).hom ≫
        (cellTensor A t h le_rfl g).hom = (ρ_ _).hom :=
  right_unit_of_left (cellUnit A t j g) (cellUnit_left A t le_rfl g)
    (cellTensor_assoc A t h le_rfl le_rfl g)

/-- **The exchange at four squares.** -/
theorem cell_interchange (h : i ≤ j) (h' : j ≤ m) (g : k ≤ l) (g' : l ≤ n) :
    ((cellTensor A t h h' g).hom ⊗ₘ (cellTensor A t h h' g').hom) ≫
        (cellStack A t (h.trans h') g g').hom =
      tensorμ _ _ _ _ ≫ ((cellStack A t h g g').hom ⊗ₘ (cellStack A t h' g g').hom) ≫
        (cellTensor A t h h' (g.trans g')).hom :=
  IsInterchangeAlong.eq_at A.interchange_eq
    ((biFunctor Y (tripleOp h h') (tripleOp g g')).obj t)
    (biFunctor_second_obj _ (δ_zero_tripleOp g g') t)
    (biFunctor_second_obj _ (δ_one_tripleOp g g') t)
    (biFunctor_second_obj _ (δ_two_tripleOp g g') t)
    (biFunctor_first_obj (δ_zero_tripleOp h h') _ t)
    (biFunctor_first_obj (δ_one_tripleOp h h') _ t)
    (biFunctor_first_obj (δ_two_tripleOp h h') _ t)
    (biFunctor_first_obj (δ_two_tripleOp h h') _ t).symm
    (biFunctor_first_obj (δ_zero_tripleOp h h') _ t).symm
    (biFunctor_first_obj (δ_one_tripleOp h h') _ t)
    (biFunctor_first_obj (δ_two_tripleOp h h') _ t).symm
    (biFunctor_first_obj (δ_zero_tripleOp h h') _ t).symm
    (biFunctor_first_obj (δ_one_tripleOp h h') _ t)
    (biFunctor_first_obj (δ_two_tripleOp h h') _ t).symm
    (biFunctor_first_obj (δ_zero_tripleOp h h') _ t).symm
    (biFunctor_first_obj (δ_one_tripleOp h h') _ t)
    (biFunctor_second_obj _ (δ_two_tripleOp g g') t).symm
    (biFunctor_second_obj _ (δ_zero_tripleOp g g') t).symm
    (biFunctor_second_obj _ (δ_one_tripleOp g g') t)
    (biFunctor_second_obj _ (δ_two_tripleOp g g') t).symm
    (biFunctor_second_obj _ (δ_zero_tripleOp g g') t).symm
    (biFunctor_second_obj _ (δ_one_tripleOp g g') t)
    (biFunctor_second_obj _ (δ_two_tripleOp g g') t).symm
    (biFunctor_second_obj _ (δ_zero_tripleOp g g') t).symm
    (biFunctor_second_obj _ (δ_one_tripleOp g g') t)

/-- The unit of the second direction is a left unit. -/
theorem cellStackUnit_left (h : i ≤ j) (g : k ≤ l) :
    (cellStackUnit A t h k).hom ▷ G.obj ((levelCellFunctor Y h g).obj t) ≫
        (cellStack A t h le_rfl g).hom = (λ_ _).hom :=
  A.stackLeftUnitor_eq.eq_at (X := secondDirection Y ⦋1⦌)
    (biFunctor_second_obj _ (δ_one_intervalOp g) t)
    (biFunctor_second_obj _ (σ_zero_intervalOp g) t)
    (biFunctor_second_obj _ (σ_pointOp k) t)
    (biFunctor_second_obj _ (δ_two_tripleOp le_rfl g) t).symm
    (biFunctor_second_obj _ (δ_zero_tripleOp le_rfl g) t).symm
    (biFunctor_second_obj _ (δ_one_tripleOp le_rfl g) t)

/-- It is a right unit. -/
theorem cellStackUnit_right (h : i ≤ j) (g : k ≤ l) :
    G.obj ((levelCellFunctor Y h g).obj t) ◁ (cellStackUnit A t h l).hom ≫
        (cellStack A t h g le_rfl).hom = (ρ_ _).hom :=
  A.stackRightUnitor_eq.eq_at (X := secondDirection Y ⦋1⦌)
    (biFunctor_second_obj _ (δ_zero_intervalOp g) t)
    (biFunctor_second_obj _ (σ_one_intervalOp g) t)
    (biFunctor_second_obj _ (σ_pointOp l) t)
    (biFunctor_second_obj _ (δ_two_tripleOp g le_rfl) t).symm
    (biFunctor_second_obj _ (δ_zero_tripleOp g le_rfl) t).symm
    (biFunctor_second_obj _ (δ_one_tripleOp g le_rfl) t)

/-- The products of the second direction respect the units of the first. -/
theorem cellUnit_stack (i : Fin (a.len + 1)) (g : k ≤ l) (g' : l ≤ n) :
    ((λ_ (𝟙_ E)).inv ≫ ((cellUnit A t i g).hom ⊗ₘ (cellUnit A t i g').hom)) ≫
        (cellStack A t le_rfl g g').hom = (cellUnit A t i (g.trans g')).hom := by
  have hU : ∀ {k l : Fin (b.len + 1)} (g : k ≤ l),
      ((cellUnit A t i g).hom ⊗ₘ (cellUnit A t i g).hom) ≫ (cellTensor A t le_rfl le_rfl g).hom =
        (λ_ (𝟙_ E)).hom ≫ (cellUnit A t i g).hom := fun g =>
    idem_of_left_unit _ (cellUnit_left A t le_rfl g)
  have h := cell_interchange A t (le_refl i) le_rfl g g'
  have h' : ((cellStack A t (le_refl i) g g').hom ⊗ₘ (cellStack A t (le_refl i) g g').hom) ≫
        (cellTensor A t le_rfl le_rfl (g.trans g')).hom =
      tensorδ _ _ _ _ ≫ ((cellTensor A t le_rfl le_rfl g).hom ⊗ₘ
          (cellTensor A t le_rfl le_rfl g').hom) ≫ (cellStack A t le_rfl g g').hom := by
    rw [h, tensorδ_tensorμ_assoc]
  refine (Category.assoc _ _ _).trans (congrArg Iso.hom (eq_of_idem (cellUnit A t i (g.trans g'))
    ((λ_ (𝟙_ E)).symm ≪≫ (cellUnit A t i g ⊗ᵢ cellUnit A t i g') ≪≫ cellStack A t le_rfl g g')
    (hU _) ?_))
  exact idem_product (hU g) (hU g') (tensorδ_of_units _ _ _ _) h'

/-- The two units agree at a doubly degenerate square. -/
theorem cellStackUnit_eq (i : Fin (a.len + 1)) (k : Fin (b.len + 1)) :
    cellStackUnit A t (le_refl i) k = cellUnit A t i (le_refl k) :=
  units_eq_of_interchange (m := (cellTensor A t (le_refl i) le_rfl (le_refl k)).hom)
    (s := (cellStack A t (le_refl i) (le_refl k) le_rfl).hom) _ _
    (idem_of_left_unit _ (cellUnit_left A t le_rfl le_rfl))
    (idem_of_left_unit _ (cellStackUnit_left A t le_rfl le_rfl))
    (cell_interchange A t le_rfl le_rfl le_rfl le_rfl)

/-- The products of the first direction respect the units of the second. -/
theorem cellStackUnit_tensor (h : i ≤ j) (h' : j ≤ m) (k : Fin (b.len + 1)) :
    ((cellStackUnit A t h k).hom ⊗ₘ (cellStackUnit A t h' k).hom) ≫
        (cellTensor A t h h' le_rfl).hom =
      (λ_ (𝟙_ E)).hom ≫ (cellStackUnit A t (h.trans h') k).hom := by
  have hV : ∀ {i j : Fin (a.len + 1)} (h : i ≤ j),
      ((cellStackUnit A t h k).hom ⊗ₘ (cellStackUnit A t h k).hom) ≫
          (cellStack A t h le_rfl le_rfl).hom =
        (λ_ (𝟙_ E)).hom ≫ (cellStackUnit A t h k).hom := fun h =>
    idem_of_left_unit _ (cellStackUnit_left A t h le_rfl)
  refine (Iso.inv_comp_eq _).1 (congrArg Iso.hom (eq_of_idem (cellStackUnit A t (h.trans h') k)
    ((λ_ (𝟙_ E)).symm ≪≫ (cellStackUnit A t h k ⊗ᵢ cellStackUnit A t h' k) ≪≫
      cellTensor A t h h' le_rfl) (hV _) ?_))
  exact idem_product (hV h) (hV h') (tensorμ_of_units _ _ _ _)
    (cell_interchange A t h h' le_rfl le_rfl)

/-- The chain of the first direction over an interval of the second. -/
def cellRow (g : k ≤ l) : hoCat ((firstDirection Y b).obj (op a)) ⥤ Chain E a where
  obj t :=
    { obj := fun h => G.obj ((levelCellFunctor Y h g).obj t)
      unit := fun i => cellUnit A t i g
      mul := fun h h' => cellTensor A t h h' g
      assoc := fun h h' h'' => cellTensor_assoc A t h h' h'' g
      left_unit := fun h => cellUnit_left A t h g
      right_unit := fun h => cellUnit_right A t h g }
  map f :=
    { app := fun h => G.map ((levelCellFunctor Y h g).map f)
      unit_app := fun i => A.unitIso.at_natural (biFunctor_first_eq Y (σ_pointOp i) _) f
      mul_app := fun h h' => (A.tensorIso.at_natural
        (biFunctor_first_eq Y (δ_two_tripleOp h h') _).symm
        (biFunctor_first_eq Y (δ_zero_tripleOp h h') _).symm
        (biFunctor_first_eq Y (δ_one_tripleOp h h') _) f).symm }
  map_id t := Chain.hom_ext fun h =>
    (congrArg G.map ((levelCellFunctor Y h g).map_id t)).trans (G.map_id _)
  map_comp f f' := Chain.hom_ext fun h =>
    (congrArg G.map ((levelCellFunctor Y h g).map_comp f f')).trans (G.map_comp _ _)

variable (hA : A.stackIso.IsAssociator (X := secondDirection Y ⦋1⦌) (G := G))

include hA in
/-- The products of the second direction are associative. -/
theorem cellStack_assoc (h : i ≤ j) (g : k ≤ l) (g' : l ≤ n) (g'' : n ≤ q) :
    ((cellStack A t h g g').hom ▷ G.obj ((levelCellFunctor Y h g'').obj t)) ≫
        (cellStack A t h (g.trans g') g'').hom =
      (α_ _ _ _).hom ≫ (G.obj ((levelCellFunctor Y h g).obj t) ◁ (cellStack A t h g' g'').hom) ≫
        (cellStack A t h g (g'.trans g'')).hom :=
  hA.eq_at (X := secondDirection Y ⦋1⦌)
    ((biFunctor Y (intervalOp h) (quadOp g g' g'')).obj t)
    (biFunctor_second_obj _ (δ_zero_quadOp g g' g'') t)
    (biFunctor_second_obj _ (δ_one_quadOp g g' g'') t)
    (biFunctor_second_obj _ (δ_two_quadOp g g' g'') t)
    (biFunctor_second_obj _ (δ_three_quadOp g g' g'') t)
    (biFunctor_second_obj _ (δ_two_tripleOp g g') t).symm
    (biFunctor_second_obj _ (δ_zero_tripleOp g g') t).symm
    (biFunctor_second_obj _ (δ_one_tripleOp g g') t)
    (biFunctor_second_obj _ (δ_two_tripleOp (g.trans g') g'') t).symm
    (biFunctor_second_obj _ (δ_zero_tripleOp (g.trans g') g'') t).symm
    (biFunctor_second_obj _ (δ_one_tripleOp (g.trans g') g'') t)
    (biFunctor_second_obj _ (δ_two_tripleOp g' g'') t).symm
    (biFunctor_second_obj _ (δ_zero_tripleOp g' g'') t).symm
    (biFunctor_second_obj _ (δ_one_tripleOp g' g'') t)
    (biFunctor_second_obj _ (δ_two_tripleOp g (g'.trans g'')) t).symm
    (biFunctor_second_obj _ (δ_zero_tripleOp g (g'.trans g'')) t).symm
    (biFunctor_second_obj _ (δ_one_tripleOp g (g'.trans g'')) t)

variable (a b)

/-- **A level read as grids.** -/
def levelReading : hoCat ((firstDirection Y b).obj (op a)) ⥤ Grid E a b :=
  letI := rowMonoidal E a
  { obj := fun t =>
      { obj := fun g => (cellRow A g).obj t
        unit := fun k => Chain.isoMk (fun h => cellStackUnit A t h k)
          (fun i => (Category.id_comp _).trans (congrArg Iso.hom (cellStackUnit_eq A t i k)))
          (fun h h' => (cellStackUnit_tensor A t h h' k).symm)
        mul := fun g g' => Chain.isoMk (fun h => cellStack A t h g g')
          (fun i => cellUnit_stack A t i g g')
          (fun h h' => ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
            (cell_interchange A t h h' g g'))).trans ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ _) (tensorδ_tensorμ _ _ _ _)).trans (Category.id_comp _))))
        assoc := fun g g' g'' => Chain.hom_ext fun h =>
          ((congrArg (· ≫ _) (tensorHom_id _ _))).trans
            ((cellStack_assoc A t hA h g g' g'').trans (congrArg (fun u => _ ≫ u ≫ _)
              (id_tensorHom _ _).symm))
        left_unit := fun g => Chain.hom_ext fun h =>
          (congrArg (· ≫ _) (tensorHom_id _ _)).trans (cellStackUnit_left A t h g)
        right_unit := fun g => Chain.hom_ext fun h =>
          (congrArg (· ≫ _) (id_tensorHom _ _)).trans (cellStackUnit_right A t h g) }
    map := fun f =>
      { app := fun g => (cellRow A g).map f
        unit_app := fun k => Chain.hom_ext fun _ =>
          A.stackUnitIso.at_natural (X := secondDirection Y ⦋1⦌) (G := G)
            (biFunctor_second_eq Y _ (σ_pointOp k)) f
        mul_app := fun g g' => Chain.hom_ext fun _ =>
          (A.stackIso.at_natural (X := secondDirection Y ⦋1⦌) (G := G)
            (biFunctor_second_eq Y _ (δ_two_tripleOp g g')).symm
            (biFunctor_second_eq Y _ (δ_zero_tripleOp g g')).symm
            (biFunctor_second_eq Y _ (δ_one_tripleOp g g')) f).symm }
    map_id := fun t => Chain.hom_ext fun g => (cellRow A g).map_id t
    map_comp := fun f f' => Chain.hom_ext fun g => (cellRow A g).map_comp f f' }

end HigherFusion

end
