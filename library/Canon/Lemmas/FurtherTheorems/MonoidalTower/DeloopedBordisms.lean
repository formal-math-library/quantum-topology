import Canon.Lemmas.Bordism.Higher.GammaEntry
import Canon.Lemmas.FurtherTheorems.MonoidalTower.HeldPieces
import Canon.FurtherTheorems.MonoidalTower.Layers

/-!
# Bordisms that are empty over new intervals as deloopings

The maps to the delooping with one direction less, composed over all new directions, make the
bordisms that are empty over their intervals in `k` new directions the cells of the `k`-fold
delooping of the `Γ`-object of disjoint bordisms, up to weak homotopy equivalence at every level.

## Main definitions

* `FurtherTheorems.MonoidalTower.iteratedDeloopingMap α k`: a map of `Γ`-objects, delooped.
* `FurtherTheorems.MonoidalTower.emptyToDelooping n d k`: the map from the bordisms.

## Main results

* `FurtherTheorems.MonoidalTower.exists_isWeakEquivalence_emptyPBord`
-/

open CategoryTheory Opposite Simplicial HigherCat HigherBord HigherBord.PBordGamma

universe u

namespace FurtherTheorems.MonoidalTower

variable {n d k : ℕ} {F G : SegalGamma ⥤ NUpleSimplicialSpace.{u} d}

/-- A map of `Γ`-objects, delooped. -/
def deloopingMap (α : F ⟶ G) : delooping F ⟶ delooping G :=
  Functor.whiskerLeft SegalGamma.smashRight
    (Functor.whiskerRight ((Functor.whiskeringRight _ _ _).map α) (deloopingSpaceFunctor d))

/-- A map of `Γ`-objects, delooped `k` times. -/
def iteratedDeloopingMap (α : F ⟶ G) : ∀ k : ℕ, iteratedDelooping k F ⟶ iteratedDelooping k G
  | 0 => α
  | k + 1 => deloopingMap (iteratedDeloopingMap α k)

/-- A weak homotopy equivalence at every level stays one when delooped. -/
theorem isWeakEquivalence_iteratedDeloopingMap {α : F ⟶ G}
    (hα : ∀ m K, IsWeakEquivalence ((α.app m).app K)) :
    ∀ (k : ℕ) m K, IsWeakEquivalence (((iteratedDeloopingMap α k).app m).app K)
  | 0, m, K => hα m K
  | k + 1, _, _ => isWeakEquivalence_iteratedDeloopingMap hα k _ _

/-- The bordisms that are empty over the intervals of `k` new directions as cells of the `k`-fold
delooping of bordisms. -/
noncomputable def emptyToDelooping (n d : ℕ) :
    ∀ k : ℕ, emptyGamma n d k ⟶ iteratedDelooping k (PBordGamma n d)
  | 0 => { app := fun m => { app := fun K => (emptyTuples n d 0 m K).ι } }
  | k + 1 => gapMap n d k ≫ deloopingMap (emptyToDelooping n d k)

/-- With no new direction nothing is asked. -/
theorem isWeakEquivalence_emptyTuples_zero (m : SegalGamma) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (emptyTuples n d 0 m K).ι := by
  have : IsIso (emptyTuples n d 0 m K).ι := (Subfunctor.eq_top_iff_isIso _).1
    (top_le_iff.1 fun _ _ _ _ _ _ _ hi => absurd hi (Nat.not_lt_zero _))
  exact isWeakEquivalence_of_isIso _

/-- **Bordisms that are empty over the intervals of new directions are cells of a delooping**, up to
weak homotopy equivalence at every level. -/
theorem isWeakEquivalence_emptyToDelooping (n d : ℕ) :
    ∀ (k : ℕ) m K, IsWeakEquivalence (((emptyToDelooping n d k).app m).app K)
  | 0, m, K => isWeakEquivalence_emptyTuples_zero m K
  | k + 1, m, K => (isWeakEquivalence_gapMap n d k m K).comp
      (isWeakEquivalence_emptyToDelooping n d k _ _)

/-- The bordisms that are empty over the intervals of new directions are the `1`-tuples of them. -/
def emptySingleIso (n d k : ℕ) : emptyPBord n d k ≅ (emptyGamma n d k).obj (1 : ℕ) :=
  NatIso.ofComponents
    (fun K => NatIso.ofComponents
      (fun L => Equiv.toIso
        { toFun := fun p => ⟨(single K).app L p.1, fun _ => p.2⟩
          invFun := fun q => ⟨(entry 0 K).app L q.1, q.2 0⟩
          left_inv := fun _ => rfl
          right_inv := fun q => Subtype.ext (PBordGamma.ext rfl (funext fun β => by
            rw [Subsingleton.elim β 0]
            rfl)) })
      fun f => by
        ext p : 3
        rfl)
    fun g => by
      ext L p : 4
      rfl

/-- The bordisms that are empty over the intervals of `k` new directions are, up to weak homotopy
equivalence at every level, the `k`-fold delooping of every replacement of the `Γ`-object of
bordisms. -/
theorem exists_isWeakEquivalence_emptyPBord {P : SegalGamma ⥤ NUpleSimplicialSpace.{0} d}
    (j : PBordGamma n d ⟶ P) (hj : ∀ m K, IsWeakEquivalence ((j.app m).app K)) (k : ℕ) :
    ∃ j' : emptyPBord n d k ⟶ (iteratedDelooping k P).obj (1 : ℕ),
      ∀ K, IsWeakEquivalence (j'.app K) :=
  ⟨(emptySingleIso n d k).hom ≫ (emptyToDelooping n d k).app _ ≫ (iteratedDeloopingMap j k).app _,
    fun K => (isWeakEquivalence_of_isIso ((emptySingleIso n d k).hom.app K)).comp
      ((isWeakEquivalence_emptyToDelooping n d k _ K).comp
        (isWeakEquivalence_iteratedDeloopingMap hj k _ K))⟩

end FurtherTheorems.MonoidalTower
