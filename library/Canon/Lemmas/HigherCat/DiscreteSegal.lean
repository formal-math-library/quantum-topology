import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.StrictSegalGlue

/-!
# Simplicial spaces with discrete levels

A simplicial set `X` gives the simplicial space `X ⋙ discrete`, whose level `n` is the set of
`n`-simplices of `X` viewed as a discrete simplicial set. Squares of levels of such a simplicial
space are homotopy pullback squares exactly when the squares of sets of simplices are pullback
squares, so that the Segal condition becomes the strict Segal condition of `X`.

## Main results

* `HigherCat.isHomotopyPullback_discrete_iff`: homotopy pullback squares of discrete simplicial
  sets are the pullback squares of types.
* `HigherCat.isHomotopyPullback_comp_discrete_iff`: homotopy pullback squares of levels are
  pullback squares of sets of simplices.
* `HigherCat.forall_isHomotopyPullback_comp_discrete_iff_isStrictSegal`: the family of squares
  of the Segal condition consists of homotopy pullback squares exactly when `X` is strict Segal.
* `HigherCat.not_isStrictSegal_horn_two_one`: the inner horn `Λ[2, 1]` is not strict Segal.
-/

universe v u

open CategoryTheory Simplicial Opposite Limits SimplexCategory

namespace HigherCat

/-- A square of discrete simplicial sets is a homotopy pullback square exactly when the
underlying square of types is a pullback square. -/
theorem isHomotopyPullback_discrete_iff {A B C D : Type u} (a : A ⟶ B) (b : A ⟶ C) (f : B ⟶ D)
    (g : C ⟶ D) :
    IsHomotopyPullback (discrete.map a) (discrete.map b) (discrete.map f) (discrete.map g) ↔
      IsPullback a b f g :=
  ⟨fun h => (exists_isWeakEquivalence_hoPullback_lift_discrete_iff a b f g).1
      ⟨h.w, h.isWeakEquivalence_lift⟩,
    fun h => by
      obtain ⟨w, hw⟩ := (exists_isWeakEquivalence_hoPullback_lift_discrete_iff a b f g).2 h
      exact .of_isWeakEquivalence_lift w hw⟩

/-- In any simplicial object, the front `m`-face and the back `n`-face of level `m + n` have the
same common vertex: the square of the Segal condition commutes. -/
theorem map_subinterval_comp_map_const {C : Type*} [Category C] (X : SimplicialObject C)
    (m n : ℕ) :
    X.map (subinterval (n := m + n) 0 m (by omega)).op ≫
        X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op =
      X.map (subinterval (n := m + n) m n le_rfl).op ≫
        X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op := by
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, const_last_subinterval_eq]

/-- A square in the simplicial space with discrete levels of a simplicial set `X` is a homotopy
pullback square exactly when the corresponding square of sets of simplices of `X` is a pullback
square. -/
theorem isHomotopyPullback_comp_discrete_iff (X : SSet.{u}) {k l m n : SimplexCategory}
    (a : l ⟶ k) (b : m ⟶ k) (f : n ⟶ l) (g : n ⟶ m) :
    IsHomotopyPullback ((X ⋙ discrete).map a.op) ((X ⋙ discrete).map b.op)
        ((X ⋙ discrete).map f.op) ((X ⋙ discrete).map g.op) ↔
      IsPullback (X.map a.op) (X.map b.op) (X.map f.op) (X.map g.op) :=
  isHomotopyPullback_discrete_iff _ _ _ _

/-- In a homotopy pullback square of the simplicial space with discrete levels of a simplicial
set, the two composites take the same value on every simplex. -/
theorem map_map_eq_of_isHomotopyPullback_comp_discrete (X : SSet.{u})
    {k l m n : SimplexCategory} {a : l ⟶ k} {b : m ⟶ k} {f : n ⟶ l} {g : n ⟶ m}
    (h : IsHomotopyPullback ((X ⋙ discrete).map a.op) ((X ⋙ discrete).map b.op)
      ((X ⋙ discrete).map f.op) ((X ⋙ discrete).map g.op)) (x : X.obj (op k)) :
    X.map f.op (X.map a.op x) = X.map g.op (X.map b.op x) := by
  exact congrArg (fun φ : (X ⋙ discrete).obj (op k) ⟶ (X ⋙ discrete).obj (op n) =>
    φ.app (op ⦋0⦌) x) h.w

/-- A simplicial set `X` is strict Segal exactly when, in its simplicial space with discrete
levels, the square formed by the front `m`-face, the back `n`-face and their common vertex is a
homotopy pullback square for all `m` and `n`. -/
theorem forall_isHomotopyPullback_comp_discrete_iff_isStrictSegal (X : SSet.{u}) :
    (∀ m n : ℕ, IsHomotopyPullback
      ((X ⋙ discrete).map (subinterval (n := m + n) 0 m (by omega)).op)
      ((X ⋙ discrete).map (subinterval (n := m + n) m n le_rfl).op)
      ((X ⋙ discrete).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      ((X ⋙ discrete).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op)) ↔ X.IsStrictSegal := by
  rw [isStrictSegal_iff_forall_isPullback]
  exact forall₂_congr fun m n => isHomotopyPullback_comp_discrete_iff X _ _ _ _

/-- The inner horn `Λ[2, 1]` is not strict Segal: its edges `0 ⟶ 1` and `1 ⟶ 2` are not the
front and back faces of any of its `2`-simplices. -/
theorem not_isStrictSegal_horn_two_one : ¬ (Λ[2, 1] : SSet.{u}).IsStrictSegal := by
  intro h
  let y : (Λ[2, 1] : SSet.{u}) _⦋1⦌ :=
    ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 2),
      (SSet.objEquiv_symm_δ_mem_horn_iff 2 1).2 (by decide)⟩
  let z : (Λ[2, 1] : SSet.{u}) _⦋1⦌ :=
    ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ 0),
      (SSet.objEquiv_symm_δ_mem_horn_iff 0 1).2 (by decide)⟩
  have hyz : (Λ[2, 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)).op y =
      (Λ[2, 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op z := by
    apply Subtype.ext
    apply SSet.stdSimplex.ext
    intro i
    fin_cases i
    rfl
  obtain ⟨x, ⟨hx₁, hx₂⟩, -⟩ :=
    existsUnique_glue_of_strictSegal (SSet.StrictSegal.ofIsStrictSegal _) 1 1 y z hyz
  have e : x.1 = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌) := by
    apply SSet.stdSimplex.ext
    intro i
    have h₁ := fun j => congrArg (fun w : (Λ[2, 1] : SSet.{u}) _⦋1⦌ => w.1 j) hx₁
    have h₂ := fun j => congrArg (fun w : (Λ[2, 1] : SSet.{u}) _⦋1⦌ => w.1 j) hx₂
    fin_cases i
    · exact h₁ 0
    · exact h₁ 1
    · exact h₂ 1
  exact SSet.objEquiv_symm_notMem_horn_of_isIso 1 (𝟙 ⦋2⦌) (e ▸ x.2)

end HigherCat
