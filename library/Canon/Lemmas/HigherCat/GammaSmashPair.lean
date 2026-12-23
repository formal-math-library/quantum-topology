import Canon.HigherCat.GammaSmash

/-!
# The smash product of pointed maps on pairs

The points of `⟨a⟩ ∧ ⟨b⟩` other than the base point are the pairs `(x, y)` of a point of `⟨a⟩`
and a point of `⟨b⟩`, neither of them the base point. The value of the smash product of two
morphisms of Segal's category `Γ` at such a pair is expressed by the values of the two
morphisms, read in the skeletal category of pointed finite sets.

## Main results

* `InfinityCat.FinPtd.ofGamma_map_apply_of_eq_succ`,
  `InfinityCat.FinPtd.ofGamma_map_apply_of_eq_zero`: the values of the function that
  `FinPtd.ofGamma` assigns to a pointed map.
* `HigherCat.SegalGamma.smash_map_hom_toFun_succ`: the value of a smash product of pointed maps
  at a pair.
-/

open CategoryTheory

namespace InfinityCat

namespace FinPtd

/-- The functor `FinPtd.ofGamma` sends a pointed map `f` to the function taking the point with
number `x` to the point with number `x'` when `f (x + 1) = x' + 1`. -/
theorem ofGamma_map_apply_of_eq_succ {a a' : ℕ} (f : @Quiver.Hom HigherCat.SegalGamma _ a a')
    (x : Fin a) (x' : Fin a') (hx : f.hom.toFun x.succ = x'.succ) :
    ofGamma.{0}.map f x = some x' := by
  change (if h : f.hom.toFun x.succ = 0 then none else some ((f.hom.toFun x.succ).pred h)) = _
  have h0 : ¬ f.hom.toFun x.succ = 0 := by
    rw [hx]
    exact Fin.succ_ne_zero x'
  rw [dif_neg h0]
  exact congrArg some ((Fin.pred_eq_iff_eq_succ h0).2 hx)

/-- The functor `FinPtd.ofGamma` sends a pointed map `f` to the function taking the point with
number `x` to the base point when `f (x + 1) = 0`. -/
theorem ofGamma_map_apply_of_eq_zero {a a' : ℕ} (f : @Quiver.Hom HigherCat.SegalGamma _ a a')
    (x : Fin a) (hx : f.hom.toFun x.succ = 0) : ofGamma.{0}.map f x = none :=
  dif_pos hx

end FinPtd

end InfinityCat

namespace HigherCat

namespace SegalGamma

open InfinityCat

/-- The value of the smash product of two pointed maps `f` and `g` at the pair `(x, y)`: the
base point if the function of `f` sends `x` to the base point or that of `g` sends `y` to the
base point, and the pair of their values otherwise. -/
theorem smash_map_hom_toFun_succ {a a' b b' : ℕ} (f : @Quiver.Hom SegalGamma _ a a')
    (g : @Quiver.Hom SegalGamma _ b b') (x : Fin a) (y : Fin b) :
    (smash.map (X := ((a : ℕ), (b : ℕ))) (Y := ((a' : ℕ), (b' : ℕ))) (f, g)).hom.toFun
        (finProdFinEquiv (x, y)).succ =
      ((FinPtd.ofGamma.{0}.map f x).bind fun x' =>
        (FinPtd.ofGamma.{0}.map g y).map fun y' => finProdFinEquiv (x', y')).elim 0 Fin.succ := by
  change ((FinPtd.ofGamma.{0}.map f (finProdFinEquiv.symm (finProdFinEquiv (x, y))).1).bind
    fun x' => (FinPtd.ofGamma.{0}.map g (finProdFinEquiv.symm (finProdFinEquiv (x, y))).2).map
      fun y' => finProdFinEquiv (x', y')).elim 0 Fin.succ = _
  rw [Equiv.symm_apply_apply]

end SegalGamma

end HigherCat
