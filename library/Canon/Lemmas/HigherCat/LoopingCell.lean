import Canon.HigherCat.Looping
import Canon.Lemmas.HigherCat.HomSpaceKan
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.VertexPower

/-!
# The cell map of a looping of a connected space

If the levels `X_{1, …, 1, 0, •}` of a diagram `X` with Kan levels, with fewer than `k` entries
`1` in front of the `0`, are weakly contractible, then the map from a level of the `k`-fold
looping of `X` to the level `X_{1, …, 1, •}` with `k` entries `1` is a weak homotopy
equivalence: the homotopy fibres that define the looping are taken over weakly contractible
spaces.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

/-- A map from the point to a weakly contractible simplicial set is a weak homotopy
equivalence. -/
theorem isWeakEquivalence_of_isWeakEquivalence_toUnit {B : SSet.{u}} (b : Δ[0] ⟶ B)
    (hB : IsWeakEquivalence (toUnit B)) : IsWeakEquivalence b := by
  have : IsIso (toUnit (Δ[0] : SSet.{u})) :=
    Limits.isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ isTerminalTensorUnit _
  have e : b ≫ toUnit B = toUnit Δ[0] := toUnit_unique _ _
  exact hB.of_comp_right (by rw [e]; exact isWeakEquivalence_of_isIso _)

/-- The pair of two maps from the point to weakly contractible Kan complexes is a weak homotopy
equivalence from the point to their product. -/
theorem isWeakEquivalence_lift_of_isWeakEquivalence_toUnit {B C : SSet.{u}} [SSet.KanComplex B]
    [SSet.KanComplex C] (b : Δ[0] ⟶ B) (c : Δ[0] ⟶ C) (hB : IsWeakEquivalence (toUnit B))
    (hC : IsWeakEquivalence (toUnit C)) : IsWeakEquivalence (lift b c) := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have hd : IsIso (lift (𝟙 (Δ[0] : SSet.{u})) (𝟙 Δ[0])) :=
    ⟨fst _ _, by simp, by
      ext : 1
      · simp
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have e : lift b c = lift (𝟙 Δ[0]) (𝟙 Δ[0]) ≫ (b ⊗ₘ c) := by
    ext : 1 <;> simp
  rw [e]
  exact (isWeakEquivalence_of_isIso _).comp
    (isWeakEquivalence_tensorHom_of_kanComplex
      (isWeakEquivalence_of_isWeakEquivalence_toUnit b hB)
      (isWeakEquivalence_of_isWeakEquivalence_toUnit c hC))

namespace NUpleSimplicialSpace

variable {n : ℕ}

/-- If the level `X_{0, K}` of a diagram with Kan levels is weakly contractible, the projection
from the level `K` of a space of arrows to the level `X_{1, K}` is a weak homotopy
equivalence. -/
theorem isWeakEquivalence_homSpace_fst {X : NUpleSimplicialSpace.{u} (n + 1)}
    (kX : ∀ M, SSet.KanComplex (X.obj M)) (x y : X.Obj) (K : Fin n → SimplexCategory)
    (h : IsWeakEquivalence (toUnit (X.obj (op ((consFunctor n).obj (⦋0⦌, K)))))) :
    IsWeakEquivalence
      (hoPullback.fst
        ((lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op K))
        ((lift (X.objPoint x) (X.objPoint y)).app (op K))) := by
  have k₁ : SSet.KanComplex ((X.curry _⦋1⦌).obj (op K)) := kX _
  have k₀ : SSet.KanComplex ((X.curry _⦋0⦌).obj (op K)) := kX _
  have k₂ : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj (op K)) :=
    kanComplex_tensor ((X.curry _⦋0⦌).obj (op K)) ((X.curry _⦋0⦌).obj (op K))
  have k₃ : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
      (Δ[0] : SSet.{u})).obj (op K)) := kanComplex_stdSimplex_zero
  have h' : IsWeakEquivalence (toUnit ((X.curry _⦋0⦌).obj (op K))) := h
  exact isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence _
    (isWeakEquivalence_lift_of_isWeakEquivalence_toUnit
      ((X.objPoint x).app (op K)) ((X.objPoint y).app (op K)) h' h')

/-- If the levels `X_{0, K}` and `X_{1, K}` of a diagram with Kan levels are weakly
contractible, so is the level `K` of every space of arrows. -/
theorem isWeakEquivalence_toUnit_homSpace_obj {X : NUpleSimplicialSpace.{u} (n + 1)}
    (kX : ∀ M, SSet.KanComplex (X.obj M)) (x y : X.Obj) (K : Fin n → SimplexCategory)
    (h₀ : IsWeakEquivalence (toUnit (X.obj (op ((consFunctor n).obj (⦋0⦌, K))))))
    (h₁ : IsWeakEquivalence (toUnit (X.obj (op ((consFunctor n).obj (⦋1⦌, K)))))) :
    IsWeakEquivalence (toUnit ((X.homSpace x y).obj (op K))) := by
  have e : toUnit ((X.homSpace x y).obj (op K)) =
      hoPullback.fst
        ((lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op K))
        ((lift (X.objPoint x) (X.objPoint y)).app (op K)) ≫
      toUnit (X.obj (op ((consFunctor n).obj (⦋1⦌, K)))) := toUnit_unique _ _
  rw [e]
  exact (isWeakEquivalence_homSpace_fst kX x y K h₀).comp h₁

/-- The cell map of a looping of a connected diagram: if the levels of `X` are Kan complexes and
every level `X_L` at a multi-index `L` with a `0` at one of the first `k` places and `1` at all
earlier places is weakly contractible, then the map from the level `K` of the `k`-fold looping
of `X` at any object to the level `X_{1, …, 1, K}` is a weak homotopy equivalence. -/
theorem isWeakEquivalence_toCell :
    ∀ (k : ℕ) {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + k)) (x : X.Obj)
      (_ : ∀ M, SSet.KanComplex (X.obj M))
      (_ : ∀ (L : Fin (n + k) → SimplexCategory) (i : Fin (n + k)), (i : ℕ) < k → L i = ⦋0⦌ →
        (∀ a : Fin (n + k), a < i → L a = ⦋1⦌) → IsWeakEquivalence (toUnit (X.obj (op L))))
      (K : Fin n → SimplexCategory), IsWeakEquivalence (iteratedLooping.toCell k X x K)
  | 0, _, _, _, _, _, _ => isWeakEquivalence_id _
  | k + 1, n, X, x, kX, hX, K => by
      have h₀ : ∀ L : Fin (n + k) → SimplexCategory,
          IsWeakEquivalence (toUnit (X.obj (op ((consFunctor (n + k)).obj (⦋0⦌, L))))) :=
        fun L => hX _ 0 (Nat.succ_pos k) rfl fun a ha => absurd ha (Fin.not_lt_zero a)
      have h₁ : IsWeakEquivalence (iteratedLooping.toCell k (X.homSpace x x) (X.idHom x) K) := by
        refine isWeakEquivalence_toCell k (X.homSpace x x) (X.idHom x)
          (fun M => kanComplex_homSpace_obj kX x x M) (fun L i hi h0 h1 => ?_) K
        refine isWeakEquivalence_toUnit_homSpace_obj kX x x L (h₀ L) ?_
        refine hX _ i.succ (Nat.succ_lt_succ hi) h0 fun a ha => ?_
        induction a using Fin.cases with
        | zero => rfl
        | succ a => exact h1 a (Fin.succ_lt_succ_iff.1 ha)
      exact h₁.comp (isWeakEquivalence_homSpace_fst kX x x _ (h₀ _))

end NUpleSimplicialSpace

end HigherCat
