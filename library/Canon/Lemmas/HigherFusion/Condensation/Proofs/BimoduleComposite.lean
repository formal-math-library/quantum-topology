import Canon.HigherFusion.Condensation.Proofs.Calculus.Calculus

/-!
# Composition of bimodules between condensation monads

Let `x` condense onto `y`, with the arrows `f` from `x` to `y` and `g` from `y` to `x`. An arrow
`p` from `a` to `y` gives the left module `g p` of the monad `g f` on `x`, and an arrow `q` from
`y` to `b` the right module `q f`. In a string of condensation bimodules the bimodule along the long
edge is `q p`. It is the tensor product of the two modules: the composite of their underlying
arrows condenses onto it, in the higher category of arrows from `a` to `b`.

## Main results

* `HigherFusion.Condensation.condenses_bimodule_composite`
-/

universe u

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)} {a b x y : X.Obj}

/-- **The composite of two bimodules is their tensor product.** Let `c` be a condensation of `x`
onto `y` with arrows `f` and `g`, let `s` compose `p` with `g`, let `t` compose `f` with `q` and
let `w` compose `p` with `q`. Then every composite of the two arrows `g p` and `q f`, through `x`,
condenses onto the composite `q p` through `y`. -/
theorem condenses_bimodule_composite (hX : IsNFoldSegal X) (c : Condensation X x y)
    {s : (X.compSpace a y x).Obj} {t : (X.compSpace x y b).Obj} {r : (X.compSpace a x b).Obj}
    {w : (X.compSpace a y b).Obj}
    (hs : SSet.π₀.mk (objMap (X.compSecond a y x) s) = SSet.π₀.mk c.inclusion)
    (ht : SSet.π₀.mk (objMap (X.compFirst x y b) t) = SSet.π₀.mk c.projection)
    (hr : SSet.π₀.mk (objMap (X.compFirst a x b) r) =
      SSet.π₀.mk (objMap (X.compComposite a y x) s))
    (hr' : SSet.π₀.mk (objMap (X.compSecond a x b) r) =
      SSet.π₀.mk (objMap (X.compComposite x y b) t))
    (hw : SSet.π₀.mk (objMap (X.compFirst a y b) w) = SSet.π₀.mk (objMap (X.compFirst a y x) s))
    (hw' : SSet.π₀.mk (objMap (X.compSecond a y b) w) =
      SSet.π₀.mk (objMap (X.compSecond x y b) t)) :
    Condenses (X.homSpace a b) (objMap (X.compComposite a x b) r)
      (objMap (X.compComposite a y b) w) := by
  have kX := hX.kanComplex_level
  have kY := kanComplex_homSpace_obj kX
  obtain ⟨u, hu, hu'⟩ := exists_compSpace_π₀_mk_eq hX (objMap (X.compComposite a y x) s)
    c.projection
  obtain ⟨e, he, he'⟩ := exists_compSpace_π₀_mk_eq hX (objMap (X.compFirst a y x) s) c.composite
  obtain ⟨i, hi, hi', hi''⟩ := exists_compSpace_idHom_right hX (objMap (X.compFirst a y x) s)
  obtain ⟨v, hv, hv'⟩ := exists_compSpace_π₀_mk_eq hX (objMap (X.compComposite a x y) u)
    (objMap (X.compSecond x y b) t)
  have A₁ := π₀_mk_compComposite_assoc hX s u c.1 e hu hs hu' he he'
  have A₂ := π₀_mk_compComposite_assoc hX u v t r hv (hu'.trans ht.symm) hv' (hr.trans hu.symm) hr'
  have h₁ : Condenses (X.homSpace a y) (objMap (X.compComposite a y y) e)
      (objMap (X.compFirst a y x) s) :=
    condenses_congr (hX.homSpace a y) (kY a y) rfl hi''
      (condenses_compComposite_left hX (he.trans hi.symm)
        (condenses_congr (hX.homSpace y y) (kY y y) he'.symm hi'.symm ⟨c.inner⟩))
  exact condenses_congr (hX.homSpace a b) (kY a b) A₂.symm rfl
    (condenses_compComposite_right hX (hv'.trans hw'.symm)
      (condenses_congr (hX.homSpace a y) (kY a y) (hv.trans A₁.symm).symm hw.symm h₁))

end HigherFusion.Condensation
