/-
Chains in a commutative monoid and the Γ-set of the monoid.
-/
import Canon.Lemmas.HigherCat.OrderedMonoidNerve
import Canon.Published2.GammaMonoid

/-!
# Chains in a commutative monoid

A chain of `m` elements of a commutative monoid (`HigherCat.MonoidChain`) is the same as the tuple
of its steps (`chainSteps`). The construction `HigherCat.MonoidChain.push` of a chain along a map
`⟨m⟩ → ⟨k⟩` is the action of the corresponding pointed map on the official Γ-set
`Published2.GammaMonoid.gammaSet` of the monoid (`chainSteps_push`); values at the base point do not
matter, and for a pointed map it is the map itself (`pointedMap_hom`).
-/

universe u

open CategoryTheory HigherCat Published2.GammaMonoid

namespace Published2.Links.HigherCat

variable {M : Type u} [CommMonoid M]

/-- Chains of `m` elements of a commutative monoid are the tuples of their steps. -/
noncomputable def chainSteps (m : ℕ) : MonoidChain M m ≃ (Fin m → Additive M) :=
  Equiv.ofBijective (fun c j => Additive.ofMul (c.1 j.castSucc j.succ)) <| by
    constructor
    · intro c c' h
      refine Subtype.ext (funext fun x => funext fun y => ?_)
      rw [← prod_steps_eq c.1 c.2.1 c.2.2, ← prod_steps_eq c'.1 c'.2.1 c'.2.2]
      exact Finset.prod_congr rfl fun j _ => if_congr Iff.rfl
        (Additive.ofMul.injective (congrFun h j)) rfl
    · intro a
      refine ⟨MonoidChain.ofList (List.ofFn fun j => (a j).toMul) m, funext fun j => ?_⟩
      refine congrArg Additive.ofMul (a₂ := (a j).toMul)
        ((MonoidChain.ofList_apply _ _ _ _).trans ?_)
      have hj : j.1 < (List.ofFn fun j => (a j).toMul).length := by simp
      simp [List.drop_eq_getElem_cons hj]

/-- The pointed map that agrees with a map off the base point. -/
def pointedMap {m k : ℕ} (φ : Fin (m + 1) → Fin (k + 1)) : @Quiver.Hom SegalGamma _ m k :=
  InducedCategory.homMk { toFun := Fin.cases 0 fun j => φ j.succ, map_point := rfl }

/-- A pointed map is the pointed map of its values. -/
theorem pointedMap_hom {m k : ℕ} (f : @Quiver.Hom SegalGamma _ m k) :
    pointedMap f.hom.toFun = f := by
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun x => ?_))
  exact Fin.cases f.hom.map_point.symm (fun _ => rfl) x

/-- **The steps of the chain constructed along a map `φ` are the image of the steps under the
action of `φ` on the official Γ-set of the monoid.** -/
theorem chainSteps_push {m k : ℕ} (φ : Fin (m + 1) → Fin (k + 1)) (c : MonoidChain M m) :
    chainSteps k (MonoidChain.push φ c) =
      ((gammaSet.obj (AddCommMonCat.of (Additive M))).map (pointedMap φ))
        (show Fin m → Additive M from chainSteps m c) := by
  funext l
  refine (congrArg Additive.ofMul (MonoidChain.push_step φ c l)).trans ?_
  change _ = ∑ i with φ (Fin.succ i) = l.succ, chainSteps m c i
  rw [ofMul_prod, Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> rfl

end Published2.Links.HigherCat
