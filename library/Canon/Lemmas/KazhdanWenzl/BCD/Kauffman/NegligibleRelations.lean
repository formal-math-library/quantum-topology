/-
Kauffman's relations are negligible combinations of framed tangles.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.NegligibleTangles
import Canon.Lemmas.FurtherNotions.UndirectedTangle.Monoidal

/-!
# Kauffman's relations are negligible

The closure of a composite with a framed tangle `x` is a framed tangle with `x` in one region.
Therefore the differences of the two sides of Kauffman's local relations are negligible.

## Main results

* `FurtherNotions.UndirectedTangle.closure_comp_eq_plug`: the closure, with `x` in one region.
* `FurtherNotions.FramedTangleAlgebra.skein_mem_negligible`,
  `FurtherNotions.FramedTangleAlgebra.curl_mem_negligible`,
  `FurtherNotions.FramedTangleAlgebra.loop_mem_negligible`: the relations.
-/

open CategoryTheory MonoidalCategory
open FurtherNotions.UndirectedTangle

noncomputable section

namespace FurtherNotions

namespace UndirectedTangle

variable {a b : ℕ}

/-- No strands beside a framed tangle do not change it. -/
theorem tensor_strands_zero (x : UndirectedTangle a b) : tensor x (strands 0) = x := by
  have h := rightUnitor_naturality (C := UndirectedTangleCat) (X := ⟨a⟩) (Y := ⟨b⟩) x
  exact (comp_strands _).symm.trans (h.trans (strands_comp _))

/-- The closure of a composite with a framed tangle is a framed tangle with this one in one
region. -/
theorem closure_comp_eq_plug (x : UndirectedTangle a b) (y : UndirectedTangle b a) :
    closure (comp x y) = plug (l := a) (r := 0) (ofRows (minRows a) (isSliced_minRows a))
      (comp (tensor (strands a) y) (ofRows (maxRows a) (isSliced_maxRows a))) x := by
  have h := MonoidalCategory.whiskerLeft_comp (C := UndirectedTangleCat) ⟨a⟩ (X := ⟨a⟩) (Y := ⟨b⟩)
    (Z := ⟨a⟩) x y
  rw [closure, plug, tensor_strands_zero]
  exact congrArg (comp _) ((congrArg (comp · _) h).trans (comp_assoc _ _ _))

end UndirectedTangle

namespace FramedTangleAlgebra

variable {R : Type*} [CommRing R] (lam : Rˣ) (δ z : R) {a b : ℕ}

/-- **The skein relation is negligible.** -/
theorem skein_mem_negligible :
    Finsupp.single (crossing true) 1 - Finsupp.single (crossing false) 1 -
      z • (Finsupp.single (comp cap cup) 1 - Finsupp.single (strands 2) 1) ∈
        negligible lam δ z 2 2 := by
  refine (Submodule.mem_iInf _).2 fun y => ?_
  have h := RingQuot.mkAlgHom_rel R (s := Rel R lam δ z 0) ⟨2, 0, .inl
    ⟨ofRows (minRows 2) (isSliced_minRows 2),
      comp (tensor (strands 2) y) (ofRows (maxRows 2) (isSliced_maxRows 2)), rfl, rfl⟩⟩
  simp only [map_sub, map_smul] at h
  simp only [LinearMap.mem_ker, map_sub, map_smul, Finsupp.linearCombination_single, one_smul,
    closure_comp_eq_plug]
  exact sub_eq_zero.2 h

/-- **The relation for curls is negligible.** -/
theorem curl_mem_negligible :
    Finsupp.single (comp cup (crossing true)) 1 - ((lam⁻¹ : Rˣ) : R) • Finsupp.single cup 1 ∈
      negligible lam δ z 0 2 := by
  refine (Submodule.mem_iInf _).2 fun y => ?_
  have h := RingQuot.mkAlgHom_rel R (s := Rel R lam δ z 0) ⟨0, 0, .inr (.inl
    ⟨ofRows (minRows 0) (isSliced_minRows 0),
      comp (tensor (strands 0) y) (ofRows (maxRows 0) (isSliced_maxRows 0)), .inl ⟨rfl, rfl⟩⟩)⟩
  simp only [Units.smul_def, map_smul] at h
  simp only [LinearMap.mem_ker, map_sub, map_smul, Finsupp.linearCombination_single, one_smul,
    closure_comp_eq_plug]
  exact sub_eq_zero.2 h

/-- **The relation for free loops is negligible.** -/
theorem loop_mem_negligible :
    Finsupp.single (comp cup cap) 1 - δ • Finsupp.single (strands 0) 1 ∈
      negligible lam δ z 0 0 := by
  refine (Submodule.mem_iInf _).2 fun y => ?_
  have h := RingQuot.mkAlgHom_rel R (s := Rel R lam δ z 0) ⟨0, 0, .inr (.inr
    ⟨ofRows (minRows 0) (isSliced_minRows 0),
      comp (tensor (strands 0) y) (ofRows (maxRows 0) (isSliced_maxRows 0)), rfl, rfl⟩)⟩
  simp only [map_smul] at h
  simp only [LinearMap.mem_ker, map_sub, map_smul, Finsupp.linearCombination_single, one_smul,
    closure_comp_eq_plug]
  exact sub_eq_zero.2 h

end FramedTangleAlgebra

end FurtherNotions
