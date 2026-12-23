import Canon.HigherCat.LoopGamma
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.HomSpaceKan

/-!
# Loopings and products

Let `f i : X ⟶ Y i` be a family of maps of (n+1)-uple simplicial spaces with Kan levels such
that, in every level, the map from `X` to the product of the `Y i` is a weak homotopy
equivalence. Then the same holds for the maps induced on the spaces of arrows, and hence on all
iterated loopings.

## Main results

* `HigherCat.isWeakEquivalence_pi_lift_homSpaceMapOfEq_app`: spaces of arrows.
* `HigherCat.isWeakEquivalence_pi_lift_iteratedLoopingMap_app`: iterated loopings.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

namespace HigherCat

open NUpleSimplicialSpace

variable {ι : Type} {n : ℕ}

/-- Spaces of arrows and products. Let `f i : X ⟶ Y i` be maps of (n+1)-uple simplicial spaces
with Kan levels, sending the objects `x`, `x'` of `X` to the objects `y i`, `y' i`. If in every
level the map from `X` to the product of the `Y i` is a weak homotopy equivalence, then in every
level the map from the space of arrows from `x` to `x'` to the product of the spaces of arrows
from `y i` to `y' i` is a weak homotopy equivalence. -/
theorem isWeakEquivalence_pi_lift_homSpaceMapOfEq_app {X : NUpleSimplicialSpace.{u} (n + 1)}
    {Y : ι → NUpleSimplicialSpace.{u} (n + 1)} (f : ∀ i, X ⟶ Y i) {x x' : X.Obj}
    {y y' : ∀ i, (Y i).Obj} (hx : ∀ i, objMap (f i) x = y i)
    (hx' : ∀ i, objMap (f i) x' = y' i) (kX : ∀ M, SSet.KanComplex (X.obj M))
    (kY : ∀ i M, SSet.KanComplex ((Y i).obj M))
    (h : ∀ M, IsWeakEquivalence (Pi.lift fun i => (f i).app M))
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (Pi.lift fun i => (homSpaceMapOfEq (f i) (hx i) (hx' i)).app K) := by
  have : SSet.KanComplex ((X.curry _⦋1⦌).obj K) := kX _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj K) := kX _
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj K) :=
    kanComplex_tensor ((X.curry _⦋0⦌).obj K) ((X.curry _⦋0⦌).obj K)
  have : SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
      (Δ[0] : SSet.{u})).obj K) := kanComplex_stdSimplex_zero
  have : ∀ i, SSet.KanComplex (((Y i).curry _⦋1⦌).obj K) := fun i => kY i _
  have k0 : ∀ i, SSet.KanComplex (((Y i).curry _⦋0⦌).obj K) := fun i => kY i _
  have : ∀ i, SSet.KanComplex (((Y i).curry _⦋0⦌ ⊗ (Y i).curry _⦋0⦌).obj K) := fun i =>
    kanComplex_tensor (((Y i).curry _⦋0⦌).obj K) (((Y i).curry _⦋0⦌).obj K)
  have : ∀ _ : ι, SSet.KanComplex (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj
      (Δ[0] : SSet.{u})).obj K) := fun _ => kanComplex_stdSimplex_zero
  have e₁ : ∀ i, lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫
        ((curryMap (f i)).app (op ⦋0⦌) ⊗ₘ (curryMap (f i)).app (op ⦋0⦌)) =
      (curryMap (f i)).app (op ⦋1⦌) ≫
        lift ((Y i).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          ((Y i).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) := fun i => by
    ext : 1 <;> simp
  have e₂ : ∀ i, lift (X.objPoint x) (X.objPoint x') ≫
        ((curryMap (f i)).app (op ⦋0⦌) ⊗ₘ (curryMap (f i)).app (op ⦋0⦌)) =
      𝟙 _ ≫ lift ((Y i).objPoint (y i)) ((Y i).objPoint (y' i)) := fun i => by
    rw [← hx i, ← hx' i]
    ext : 1 <;> simp [objPoint_comp_curryMap]
  have key := isWeakEquivalence_pi_lift_hoPullback_map
    (fun i => ((curryMap (f i)).app (op ⦋1⦌)).app K)
    (fun _ => NatTrans.app
      (𝟙 ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{u}))) K)
    (fun i => ((curryMap (f i)).app (op ⦋0⦌) ⊗ₘ (curryMap (f i)).app (op ⦋0⦌)).app K)
    (fun i => (NatTrans.comp_app _ _ K).symm.trans
      ((congrArg (fun t => t.app K) (e₁ i)).trans (NatTrans.comp_app _ _ K)))
    (fun i => (NatTrans.comp_app _ _ K).symm.trans
      ((congrArg (fun t => t.app K) (e₂ i)).trans (NatTrans.comp_app _ _ K)))
    (h (op ((consFunctor n).obj (⦋1⦌, K.unop))))
    (isWeakEquivalence_pi_lift_of_isTerminal SSet.stdSimplex.isTerminalObj₀
      (fun _ => SSet.stdSimplex.isTerminalObj₀) _)
    (isWeakEquivalence_pi_lift_tensorHom
      (fun i => ((curryMap (f i)).app (op ⦋0⦌)).app K)
      (fun i => ((curryMap (f i)).app (op ⦋0⦌)).app K)
      (h (op ((consFunctor n).obj (⦋0⦌, K.unop)))) (h (op ((consFunctor n).obj (⦋0⦌, K.unop)))))
  exact key

/-- Iterated loopings and products. Let `f i : X ⟶ Y i` be maps of (n+k)-uple simplicial spaces
with Kan levels, sending the object `x` of `X` to the objects `y i`. If in every level the map
from `X` to the product of the `Y i` is a weak homotopy equivalence, then in every level the map
from the `k`-fold looping of `X` at `x` to the product of the `k`-fold loopings of the `Y i` at
`y i` is a weak homotopy equivalence. -/
theorem isWeakEquivalence_pi_lift_iteratedLoopingMap_app :
    ∀ (k : ℕ) {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + k)}
      {Y : ι → NUpleSimplicialSpace.{u} (n + k)} (f : ∀ i, X ⟶ Y i) {x : X.Obj}
      {y : ∀ i, (Y i).Obj} (hx : ∀ i, objMap (f i) x = y i),
      (∀ M, SSet.KanComplex (X.obj M)) → (∀ i M, SSet.KanComplex ((Y i).obj M)) →
      (∀ M, IsWeakEquivalence (Pi.lift fun i => (f i).app M)) →
      ∀ K : (Fin n → SimplexCategory)ᵒᵖ,
        IsWeakEquivalence (Pi.lift fun i => (iteratedLoopingMap k (f i) (hx i)).app K)
  | 0, _, _, _, _, _, _, _, _, _, h, K => h K
  | k + 1, _, _, _, f, x, y, hx, kX, kY, h, K =>
      isWeakEquivalence_pi_lift_iteratedLoopingMap_app k
        (fun i => homSpaceMapOfEq (f i) (hx i) (hx i))
        (fun i => objMap_homSpaceMapOfEq_idHom (f i) (hx i))
        (fun M => kanComplex_homSpace_obj kX x x M)
        (fun i M => kanComplex_homSpace_obj (kY i) (y i) (y i) M)
        (fun M => isWeakEquivalence_pi_lift_homSpaceMapOfEq_app f hx hx kX kY h M) K

/-- The levels of the iterated loopings of a diagram with Kan levels are Kan complexes. -/
theorem kanComplex_iteratedLooping_obj :
    ∀ (k : ℕ) {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + k)},
      (∀ M, SSet.KanComplex (X.obj M)) → ∀ (x : X.Obj) (K : (Fin n → SimplexCategory)ᵒᵖ),
        SSet.KanComplex ((iteratedLooping k X x).obj K)
  | 0, _, _, kX, _, K => kX K
  | k + 1, _, X, kX, x, K =>
      kanComplex_iteratedLooping_obj k (fun M => kanComplex_homSpace_obj kX x x M) (X.idHom x) K

end HigherCat
