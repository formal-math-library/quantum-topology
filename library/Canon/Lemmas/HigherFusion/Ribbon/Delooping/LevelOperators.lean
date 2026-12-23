import Canon.HigherFusion.Ribbon.BraidedTruncation
import Canon.Lemmas.HigherCat.HoCat

/-!
# Operators of the levels of a triple simplicial space in both directions

A pair of operators of the first two indices of a triple simplicial space acts on its levels, and
so on their homotopy categories, functorially in the pair.  An interval, a pair or a triple of
adjacent intervals and a point of an ordinal are operators out of `⦋1⦌`, `⦋2⦌`, `⦋3⦌` and `⦋0⦌`,
and these restrict as the intervals do.

## Main definitions

* `HigherFusion.biFunctor Y f g`: the action on homotopy categories.
* `HigherFusion.intervalOp`, `tripleOp`, `quadOp`, `pointOp`: the operators.

## Main results

* `HigherFusion.biFunctor_comp`, `HigherFusion.biFunctor_id`.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

variable (Y : NUpleSimplicialSpace.{u} (2 + 1)) {a a' a'' b b' b'' : SimplexCategory}

/-- An operator of the first two indices on the levels. -/
def biOperator (f : a' ⟶ a) (g : b' ⟶ b) :
    (firstDirection Y b).obj (op a) ⟶ (firstDirection Y b').obj (op a') :=
  (firstDirection Y b).map f.op ≫ (secondDirection Y a').map g.op

/-- The operators compose. -/
theorem biOperator_comp (f : a' ⟶ a) (g : b' ⟶ b) (f' : a'' ⟶ a') (g' : b'' ⟶ b') :
    biOperator Y f g ≫ biOperator Y f' g' = biOperator Y (f' ≫ f) (g' ≫ g) := by
  have key : ∀ {C : Type (u + 1)} [Category.{u} C] {P Q R Q' T U : C} {A : P ⟶ Q} {B : Q ⟶ R}
      {C₁ : R ⟶ T} {D : T ⟶ U} {C' : Q ⟶ Q'} {B' : Q' ⟶ T} {E₁ : P ⟶ Q'} {E₂ : Q' ⟶ U},
      B ≫ C₁ = C' ≫ B' → A ≫ C' = E₁ → B' ≫ D = E₂ → (A ≫ B) ≫ C₁ ≫ D = E₁ ≫ E₂ := by
    intro C _ P Q R Q' T U A B C₁ D C' B' E₁ E₂ h h₁ h₂
    rw [Category.assoc, reassoc_of% h, ← h₁, ← h₂, Category.assoc]
  exact key (firstDirection_map_comm Y f' g).symm
    ((firstDirection Y b).map_comp f.op f'.op).symm
    ((secondDirection Y a'').map_comp g.op g'.op).symm

/-- The identities do nothing. -/
theorem biOperator_id : biOperator Y (𝟙 a) (𝟙 b) = 𝟙 _ := by
  rw [biOperator, op_id, op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  exact Category.id_comp _

/-- An operator of the first index alone. -/
theorem biOperator_id_right (f : a' ⟶ a) :
    biOperator Y f (𝟙 b) = (firstDirection Y b).map f.op := by
  rw [biOperator, op_id, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

/-- An operator of the second index alone. -/
theorem biOperator_id_left (g : b' ⟶ b) :
    biOperator Y (𝟙 a) g = (secondDirection Y a).map g.op := by
  rw [biOperator, op_id, CategoryTheory.Functor.map_id]
  exact Category.id_comp _

/-- An operator of the first two indices on the homotopy categories of the levels. -/
def biFunctor (f : a' ⟶ a) (g : b' ⟶ b) :
    hoCat ((firstDirection Y b).obj (op a)) ⥤ hoCat ((firstDirection Y b').obj (op a')) :=
  hoCat.map (biOperator Y f g)

/-- The actions compose. -/
theorem biFunctor_comp (f : a' ⟶ a) (g : b' ⟶ b) (f' : a'' ⟶ a') (g' : b'' ⟶ b') :
    biFunctor Y f g ⋙ biFunctor Y f' g' = biFunctor Y (f' ≫ f) (g' ≫ g) :=
  (hoCat.map_comp _ _).symm.trans (congrArg hoCat.map (biOperator_comp Y f g f' g'))

/-- The identities act as the identity. -/
theorem biFunctor_id : biFunctor Y (𝟙 a) (𝟙 b) = 𝟭 _ :=
  (congrArg hoCat.map (biOperator_id Y)).trans (hoCat.map_id _)

/-- An operator of the first index after a pair. -/
theorem biFunctor_comp_first (f : a' ⟶ a) (g : b' ⟶ b) (f' : a'' ⟶ a') :
    biFunctor Y f g ⋙ hoCat.map ((firstDirection Y b').map f'.op) = biFunctor Y (f' ≫ f) g := by
  rw [← biOperator_id_right Y f']
  exact (biFunctor_comp Y f g f' (𝟙 b')).trans
    (congrArg (biFunctor Y (f' ≫ f)) (Category.id_comp g))

/-- An operator of the second index after a pair. -/
theorem biFunctor_comp_second (f : a' ⟶ a) (g : b' ⟶ b) (g' : b'' ⟶ b') :
    biFunctor Y f g ⋙ hoCat.map ((secondDirection Y a').map g'.op) = biFunctor Y f (g' ≫ g) := by
  rw [← biOperator_id_left Y g']
  exact (biFunctor_comp Y f g (𝟙 a') g').trans
    (congrArg (fun h => biFunctor Y h (g' ≫ g)) (Category.id_comp f))

section Intervals

variable {n m : SimplexCategory}

/-- An interval as an operator. -/
def intervalOp {i j : Fin (n.len + 1)} (h : i ≤ j) : ⦋1⦌ ⟶ n :=
  SimplexCategory.mkOfLe (n := n.len) i j h

/-- A point as an operator. -/
def pointOp (i : Fin (n.len + 1)) : ⦋0⦌ ⟶ n :=
  SimplexCategory.const ⦋0⦌ n i

/-- Two adjacent intervals as an operator. -/
def tripleOp {i j k : Fin (n.len + 1)} (h : i ≤ j) (h' : j ≤ k) : ⦋2⦌ ⟶ n :=
  SimplexCategory.mkOfLeComp (n := n.len) i j k h h'

/-- Three adjacent intervals as an operator. -/
def quadOp {i j k l : Fin (n.len + 1)} (h : i ≤ j) (h' : j ≤ k) (h'' : k ≤ l) : ⦋3⦌ ⟶ n :=
  SimplexCategory.Hom.mk ⟨![i, j, k, l],
    Fin.monotone_iff_le_succ.2 fun t => by fin_cases t <;> assumption⟩

/-- Operators out of an ordinal agree when they agree at its vertices. -/
theorem hom_ext_vertices {f g : m ⟶ n} (h : ∀ x, f.toOrderHom x = g.toOrderHom x) : f = g :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h))

variable {i j k l : Fin (n.len + 1)} (h : i ≤ j) (h' : j ≤ k) (h'' : k ≤ l)

/-- The first interval of two. -/
theorem δ_two_tripleOp : SimplexCategory.δ 2 ≫ tripleOp h h' = intervalOp h :=
  hom_ext_vertices fun x => by fin_cases x <;> rfl

/-- The second interval of two. -/
theorem δ_zero_tripleOp : SimplexCategory.δ 0 ≫ tripleOp h h' = intervalOp h' :=
  hom_ext_vertices fun x => by fin_cases x <;> rfl

/-- The union of two adjacent intervals. -/
theorem δ_one_tripleOp : SimplexCategory.δ 1 ≫ tripleOp h h' = intervalOp (h.trans h') :=
  hom_ext_vertices fun x => by fin_cases x <;> rfl

/-- The last two intervals of three. -/
theorem δ_zero_quadOp : SimplexCategory.δ 0 ≫ quadOp h h' h'' = tripleOp h' h'' :=
  hom_ext_vertices fun x => by fin_cases x <;> rfl

/-- The union of the first two of three intervals, and the last. -/
theorem δ_one_quadOp : SimplexCategory.δ 1 ≫ quadOp h h' h'' = tripleOp (h.trans h') h'' :=
  hom_ext_vertices fun x => by fin_cases x <;> rfl

/-- The first of three intervals, and the union of the last two. -/
theorem δ_two_quadOp : SimplexCategory.δ 2 ≫ quadOp h h' h'' = tripleOp h (h'.trans h'') :=
  hom_ext_vertices fun x => by fin_cases x <;> rfl

/-- The first two intervals of three. -/
theorem δ_three_quadOp : SimplexCategory.δ 3 ≫ quadOp h h' h'' = tripleOp h h' :=
  hom_ext_vertices fun x => by fin_cases x <;> rfl

/-- The source of an interval. -/
theorem δ_one_intervalOp : SimplexCategory.δ 1 ≫ intervalOp h = pointOp i :=
  hom_ext_vertices fun x => by fin_cases x; rfl

/-- The target of an interval. -/
theorem δ_zero_intervalOp : SimplexCategory.δ 0 ≫ intervalOp h = pointOp j :=
  hom_ext_vertices fun x => by fin_cases x; rfl

/-- A degenerate interval. -/
theorem σ_pointOp (i : Fin (n.len + 1)) :
    SimplexCategory.σ 0 ≫ pointOp i = intervalOp (le_refl i) :=
  hom_ext_vertices fun x => by fin_cases x <;> rfl

/-- A degenerate interval before an interval. -/
theorem σ_zero_intervalOp : SimplexCategory.σ 0 ≫ intervalOp h = tripleOp le_rfl h :=
  hom_ext_vertices fun x => by fin_cases x <;> rfl

/-- A degenerate interval after an interval. -/
theorem σ_one_intervalOp : SimplexCategory.σ 1 ≫ intervalOp h = tripleOp h le_rfl :=
  hom_ext_vertices fun x => by fin_cases x <;> rfl

variable {n' : SimplexCategory} (θ : n ⟶ n')

/-- Intervals restrict. -/
theorem intervalOp_comp : intervalOp h ≫ θ = intervalOp (θ.toOrderHom.monotone h) :=
  hom_ext_vertices fun x => by fin_cases x <;> rfl

/-- Points restrict. -/
theorem pointOp_comp (i : Fin (n.len + 1)) : pointOp i ≫ θ = pointOp (θ.toOrderHom i) :=
  hom_ext_vertices fun x => by fin_cases x; rfl

/-- Pairs of intervals restrict. -/
theorem tripleOp_comp :
    tripleOp h h' ≫ θ = tripleOp (θ.toOrderHom.monotone h) (θ.toOrderHom.monotone h') :=
  hom_ext_vertices fun x => by fin_cases x <;> rfl

/-- The only interval of an interval. -/
theorem intervalOp_unit : intervalOp (n := ⦋1⦌) (Fin.zero_le (1 : Fin 2)) = 𝟙 _ :=
  hom_ext_vertices fun x => by fin_cases x <;> rfl

end Intervals

end HigherFusion

end
