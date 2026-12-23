/-
A criterion for a product of layers to be no foam between two webs.
-/
import Canon.FoamCategories.Foam.Generators
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.LinearAlgebra.Finsupp.SumProd

/-!
# Chains of layers

A layer moves a web to another one when it fits it. Following the layers of a combination from
a web `x` detects combinations that are no foams from `x` to `y`.

* `FoamCat.layerStep`: the move of one layer, `none` when it does not fit.
* `FoamCat.chainRep`: the layers followed one after the other, linearly.
* `FoamCat.chainRep_mem_span`: foams from `x` to `y` take `x` to a multiple of `y`.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable (k : Type u) [CommRing k] (n : ℕ) (o : Option (List ℕ))

/-- The web after one layer, when the layer fits the web; `none` otherwise. -/
def layerStep (l : Layer WebStep FoamGen) : Option (List WebStep) → Option (List WebStep)
  | none => none
  | some x =>
    if FoamGen.reg l.2.1 = wordAct (webAct n) l.2.2 o ∧ x = l.1 ++ FoamGen.dom l.2.1 ++ l.2.2 then
      some (l.1 ++ FoamGen.cod l.2.1 ++ l.2.2)
    else none

/-- The layers followed one after the other, the first first. -/
noncomputable def chainRep :
    FoamCell k →ₐ[k] (Module.End k (Option (List WebStep) →₀ k))ᵐᵒᵖ :=
  FreeAlgebra.lift k fun l => MulOpposite.op (Finsupp.lmapDomain k k (layerStep n o l))

variable {k n o}

/-- A diagram from `x` to `y` takes `x` to `y`. -/
theorem chainRep_isDiag {x y : List WebStep} {d : List (Layer WebStep FoamGen)}
    (h : IsDiag (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod o x y d) :
    (chainRep k n o (d.map fun l => FreeAlgebra.ι k l).prod).unop
        (Finsupp.single (some x) (1 : k)) = Finsupp.single (some y) (1 : k) := by
  induction d generalizing x with
  | nil =>
    obtain rfl : x = y := h
    simp
  | cons l d ih =>
    obtain ⟨hr, -, hx, hd⟩ := h
    rw [List.map_cons, List.prod_cons, map_mul, MulOpposite.unop_mul, Module.End.mul_apply,
      chainRep, FreeAlgebra.lift_ι_apply, MulOpposite.unop_op, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, layerStep, if_pos ⟨hr, hx⟩]
    exact ih hd

/-- A combination of foams from `x` to `y` takes `x` to a multiple of `y`. -/
theorem chainRep_mem_span {x y : List WebStep} {ρ : FoamCell k}
    (h : ρ ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod o x y) :
    (chainRep k n o ρ).unop (Finsupp.single (some x) (1 : k)) ∈
      Submodule.span k {Finsupp.single (some y) (1 : k)} := by
  induction h using Submodule.span_induction with
  | mem ρ h =>
    obtain ⟨d, hd, rfl⟩ := h
    rw [chainRep_isDiag (k := k) hd]
    exact Submodule.subset_span rfl
  | zero => simp
  | add a b _ _ ha hb => simpa using add_mem ha hb
  | smul c a _ ha => simpa using Submodule.smul_mem _ c ha

/-- A product of layers that breaks the chain is no foam from `x` to `y`. -/
theorem notMem_of_chain_eq_none {x y : List WebStep} {ρ : FoamCell k}
    (c : k) (hc : c ≠ 0)
    (h : (chainRep k n o ρ).unop (Finsupp.single (some x) (1 : k)) = Finsupp.single none c) :
    ρ ∉ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod o x y := fun hρ => by
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (h ▸ chainRep_mem_span hρ)
  exact hc (by simpa using (congrArg (fun f => f none) hr).symm)

end FoamCat
