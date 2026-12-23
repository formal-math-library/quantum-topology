/-
Functors between relative nerves, read on the coCartesian simplices over a chain.
-/
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveLift
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The cells of a functor between relative nerves

Let `c` be a chain `i₀ ⟶ ⋯ ⟶ iₙ` of the index category. Every object of the value `F i₀` starts a
coCartesian simplex over `c` in the relative nerve of `F`, which moves it along the chain. A functor
from the relative nerve of `F` to that of `G` over the nerve of the index category sends these
simplices to simplices over `c`, and their last values give an `n`-cell of functors from `F i₀` to
`G iₙ`.

## Main definitions

* `AdditionalLemmas.RelativeNerve.chainHom`: the coCartesian simplices over a chain.
* `AdditionalLemmas.RelativeNerve.cells`: the cell that a functor of relative nerves has at a chain.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat.Monadicity

namespace AdditionalLemmas.RelativeNerve

open Export (relativeNerve)

noncomputable section

variable {I : Type u} [SmallCategory I] (F : I ⥤ SSet.{u}) {G : I ⥤ SSet.{u}} {n : ℕ}

/-- The simplex of the nerve of a chain. -/
abbrev chainMap (c : ComposableArrows I n) : Δ[n] ⟶ nerve I :=
  SSet.yonedaEquiv.symm c

/-- The simplices over a chain `c` that move the objects of the first value along the chain, as a
family. -/
def chainFamily (c : ComposableArrows I n) :
    Family (snd (F.obj c.left) Δ[n] ≫ chainMap c) F where
  val k a := (F.map (c.map
    (homOfLE (Fin.zero_le ((stdSimplex.objEquiv a.2).toOrderHom (Fin.last k.len)))))).app (op k) a.1
  compat {k l} ψ a := by
    refine (map_map_apply F _ _ _).trans ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply (F.map _) ψ.op a.1)
    refine congrArg (fun g => (F.map g).app (op l) ((F.obj c.left).map ψ.op a.1)) ?_
    refine (congrArg (c.map (homOfLE _) ≫ ·) (Category.id_comp _)).trans ?_
    exact (c.map_comp _ _).symm

/-- The coCartesian simplices over a chain `c`: an object of the first value is moved along the
chain. -/
def chainHom (c : ComposableArrows I n) : F.obj c.left ⊗ Δ[n] ⟶ relativeNerve F :=
  (chainFamily F c).toHom

/-- The simplices of `chainHom` lie over the chain. -/
theorem chainHom_proj (c : ComposableArrows I n) :
    chainHom F c ≫ Export.relativeNerve.proj F = snd _ _ ≫ chainMap c :=
  rfl

variable {F}

/-- The cell that a functor of relative nerves over the nerve of the index category has at a chain
`c`: the last values of the images of the coCartesian simplices over `c`. -/
def cells (σ : relativeNerve F ⟶ relativeNerve G)
    (hσ : σ ≫ Export.relativeNerve.proj G = Export.relativeNerve.proj F)
    (c : ComposableArrows I n) : F.obj c.left ⊗ Δ[n] ⟶ G.obj c.right :=
  pushLast (chainMap c) (snd _ _) (chainHom F c ≫ σ)
    (by rw [Category.assoc, hσ, chainHom_proj])

end

end AdditionalLemmas.RelativeNerve
