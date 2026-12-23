/-
Composites of finite bimodule categories are composites in `Alg₁(Cat_k)`.
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Adjunction
import Canon.Lemmas.HigherFusion.GappedBoundary.FinToAlgCatC.Cells
import Canon.Lemmas.HigherFusion.GappedBoundary.RelativeDeligneKellyGenerated
import Canon.TensorCat.TC.Adjunction

/-!
# Composites and adjunctions of finite bimodule categories in `Alg₁(Cat_k)`

A composite of finite bimodule categories, semisimple or not, is a composite in `Alg₁(Cat_k)`,
with the order of the factors reversed; so an adjunction `F ⊣ G` between finite bimodule
categories gives `G ⊣ F`, and a chain of adjunctions gives a chain.

* `HigherFusion.finCompositeToCatC`.
* `HigherFusion.finAdjunctionToCatC`.
* `HigherFusion.finAdjunctionChainToCatC`.
-/

namespace HigherFusion

open CategoryTheory MonoidalCategory TensorCat

universe w

variable {k : Type w} [Field k]
variable {A B C : FinTensorCat.{w, w, w + 1} k}

/-- A composite of finite bimodule categories, as a composite in `Alg₁(Cat_k)`. -/
def finCompositeToCatC {M : FinBimodCat k A B} {N : FinBimodCat k B C} {P : FinBimodCat k A C}
    (c : FinBimodCat.Composite M N P) :
    BimodCatC.Composite (finBimodToCatC N) (finBimodToCatC M) (finBimodToCatC P) where
  functor := c.functor
  isRelativeDeligneKellyProduct :=
    isRelativeDeligneKellyProduct_of_finite B.rigid M.rightAction_bilinear N.leftAction_bilinear
      c.isRelativeDeligneProduct
  leftLinear := c.leftLinear
  rightLinear := c.rightLinear
  isBimoduleBalanced := c.isBimoduleBalanced

/-- An adjunction of finite bimodule categories as an adjunction in `Alg₁(Cat_k)`, in which the
adjoints change sides. -/
def finAdjunctionToCatC {F : FinBimodCat k A B} {G : FinBimodCat k B A}
    (a : FinBimodCat.Adjunction F G) :
    BimodCatC.Adjunction (finBimodToCatC G) (finBimodToCatC F) where
  GF := finBimodToCatC a.GF
  compGF := finCompositeToCatC a.compGF
  FG := finBimodToCatC a.FG
  compFG := finCompositeToCatC a.compFG
  unit := finHomToCatC a.unit
  counit := finHomToCatC a.counit
  left_zigzag := by
    obtain ⟨X, Y, cX, cY, u₁, t, t', u₂, hu₁, ht, hl, hr, hu₂, hz⟩ := a.right_zigzag
    exact ⟨finBimodToCatC X, finBimodToCatC Y, finCompositeToCatC cX, finCompositeToCatC cY,
      finHomToCatC u₁, finHomToCatC t, finHomToCatC t', finHomToCatC u₂, hu₁, ht, hl, hr, hu₂,
      hz⟩
  right_zigzag := by
    obtain ⟨X, Y, cX, cY, u₁, t, u₂, hu₁, ht, hu₂, hz⟩ := a.left_zigzag
    exact ⟨finBimodToCatC X, finBimodToCatC Y, finCompositeToCatC cX, finCompositeToCatC cY,
      finHomToCatC u₁, finHomToCatC t, finHomToCatC u₂, hu₁, ht, hu₂, hz⟩

/-- A chain of adjunctions through a finite bimodule category as one in `Alg₁(Cat_k)`: it is
read backwards, as the adjoints change sides. -/
def finAdjunctionChainToCatC {M : FinBimodCat k A B} (c : FinBimodCat.AdjunctionChain M) :
    BimodCatC.AdjunctionChain (finBimodToCatC M) where
  forward n := finBimodToCatC (c.forward (-n))
  backward n := finBimodToCatC (c.backward (-n - 1))
  forward_zero := by rw [neg_zero, c.forward_zero]
  adjunction n := finAdjunctionToCatC
    (cast (congrArg (fun j => FinBimodCat.Adjunction (c.backward (-n - 1)) (c.forward j))
      (show -n - 1 + 1 = -n by omega)) (c.adjunction' (-n - 1)))
  adjunction' n := finAdjunctionToCatC
    (cast (congrArg (fun j => FinBimodCat.Adjunction (c.forward (-(n + 1))) (c.backward j))
      (show -(n + 1) = -n - 1 by omega)) (c.adjunction (-(n + 1))))

end HigherFusion
