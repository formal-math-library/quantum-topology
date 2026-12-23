/-
The topology of the moduli space of stable maps to the sphere.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.StableMap

/-!
# The topology of the space of stable maps

Let `q 0`, `q 1`, `q 2` be points of the sphere over which a stable map of degree `d` has `d` points
each, none of them a node or a marked point.  The domain with these `3 d` points as further marked
points is a stable curve, and it determines the map.  The topology of the space of stable maps is
that of the moduli spaces of stable curves, read in this way.

## Main definitions

* `GromovWitten.FixedMaps.StableMap.IsFibreCurve`: the domain marked by three fibres.
* `GromovWitten.FixedMaps.StableMap.Moduli.topologicalSpace`: the topology.
-/

open Function Set

noncomputable section

namespace GromovWitten.FixedMaps.StableMap

variable {g n d : ℕ}

/-- The stable curve `C` is the **domain of the stable map `f`, marked by the fibres** over the
points `q i`: it has the marked points of `f`, and then `d` points for each `q i`, which are all the
points over it. -/
def IsFibreCurve (f : StableMap g n d) (q : Fin 3 → OnePoint ℂ)
    (C : StableNodalCurve g (n + 3 * d)) : Prop :=
  ∃ e : RiemannSurface.Biholomorph C.carrier f.curve.carrier,
    Sym2.map e.toEquiv '' C.nodePairs = f.curve.nodePairs ∧
      (∀ i, e.toEquiv (C.mark (Fin.castAdd (3 * d) i)) = f.curve.mark i) ∧
        ∀ i, f.toFun ⁻¹' {q i} =
          range fun j => e.toEquiv (C.mark (Fin.natAdd n (finProdFinEquiv (i, j))))

/-- The **topology of the moduli space of stable maps**.  For three different points `q i` and an
open set `O` of classes of stable curves, the classes of the stable maps whose domain, marked by the
fibres over the points `q i`, has its class in `O` are an open set, and these sets generate the
topology. -/
instance Moduli.topologicalSpace : TopologicalSpace (Moduli g n d) :=
  .generateFrom {S | ∃ (q : Fin 3 → OnePoint ℂ) (O : Set (StableNodalCurve.Moduli g (n + 3 * d))),
    Injective q ∧ IsOpen O ∧
      S = {x | ∃ f C, toModuli f = x ∧ IsFibreCurve f q C ∧ StableNodalCurve.Moduli.mk C ∈ O}}

end GromovWitten.FixedMaps.StableMap
