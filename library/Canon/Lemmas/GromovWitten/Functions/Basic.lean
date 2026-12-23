/-
Functions on a stable curve with given polar parts at the marks.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Stabilisation
import Mathlib.Geometry.Manifold.Complex

/-!
# Functions with given polar parts

On a stable curve `C` let functions `R i` be given, holomorphic near the mark `i` off the mark
itself.  We look at the functions on the normalisation that are holomorphic off the marks, have
equal values at the branches of each node and differ from `R i` by a function holomorphic at the
mark `i`.  Two of them differ by a constant.

The functions `R i` that are used are `Q i (u i / z i)` with a polynomial `Q i` without constant
term, a coordinate `z i` at the mark and a number `u i`; for `u i = 0` this is no pole.

## Main definitions

* `GromovWitten.IsPolarFunction`, `GromovWitten.polarPart`.

## Main results

* `GromovWitten.IsPolarFunction.exists_eq_add`: uniqueness up to a constant.
-/

open Set Filter Topology
open scoped Manifold

noncomputable section

namespace GromovWitten

variable {g n : ℕ}

/-- The function `f` on the stable curve `C` is holomorphic off the marks, has equal values at the
branches of each node, and `f - R i` is holomorphic at the mark `i`. -/
structure IsPolarFunction (C : StableNodalCurve g n) (R : Fin n → C.carrier → ℂ)
    (f : C.carrier → ℂ) : Prop where
  mdifferentiableAt : ∀ y, (∀ i, C.mark i ≠ y) → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y
  node_eq : ∀ k, f (C.node k).1 = f (C.node k).2
  sub : ∀ i, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => f y - R i y) (C.mark i)

/-- The polynomial `Q` in `u / z`. -/
def polarPart {X : Type*} (Q : Polynomial ℂ) (u : ℂ) (z : X → ℂ) (y : X) : ℂ :=
  Q.eval (u / z y)

/-- A holomorphic function on the normalisation with equal values at the branches of each node is
constant. -/
theorem eq_of_mdifferentiable (C : StableNodalCurve g n) {f : C.carrier → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hn : ∀ k, f (C.node k).1 = f (C.node k).2)
    (x y : C.carrier) : f x = f y := by
  classical
  have := C.compactSpace
  have hl := hf.isLocallyConstant
  have hF : Continuous fun z => decide (f z = f y) :=
    (hl.comp fun v => decide (v = f y)).continuous
  have h := StableMappingClass.Moduli.constant_of_eq_on_nodePairs C hF (fun z hz a ha b hb => ?_)
    x y
  · simpa using h
  · obtain ⟨k, rfl⟩ := hz
    simp only [Sym2.mem_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hn]

/-- **Uniqueness**: two functions with the same polar parts differ by a constant. -/
theorem IsPolarFunction.exists_eq_add {C : StableNodalCurve g n} {R : Fin n → C.carrier → ℂ}
    {f f' : C.carrier → ℂ} (h : IsPolarFunction C R f) (h' : IsPolarFunction C R f') :
    ∃ c, ∀ y, f y = f' y + c := by
  have hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun y => f y - f' y := by
    intro y
    by_cases hy : ∃ i, C.mark i = y
    · obtain ⟨i, rfl⟩ := hy
      exact ((h.sub i).sub (h'.sub i)).congr_of_eventuallyEq
        (Eventually.of_forall fun y => by simp)
    · exact (h.mdifferentiableAt y fun i hi => hy ⟨i, hi⟩).sub
        (h'.mdifferentiableAt y fun i hi => hy ⟨i, hi⟩)
  have hc := eq_of_mdifferentiable C hd fun k => by rw [h.node_eq, h'.node_eq]
  have : Nonempty C.carrier := C.connected.toNonempty.elim fun z => ⟨z.out⟩
  refine ⟨f (Classical.arbitrary _) - f' (Classical.arbitrary _), fun y => ?_⟩
  rw [← hc y, add_sub_cancel]

/-- Multiples have the multiples of the polar parts. -/
theorem IsPolarFunction.const_mul {C : StableNodalCurve g n} {R : Fin n → C.carrier → ℂ}
    {f : C.carrier → ℂ} (h : IsPolarFunction C R f) (c : ℂ) :
    IsPolarFunction C (fun i y => c * R i y) fun y => c * f y where
  mdifferentiableAt y hy := (h.mdifferentiableAt y hy).const_smul c
  node_eq k := by rw [h.node_eq]
  sub i := ((h.sub i).const_smul c).congr_of_eventuallyEq (Eventually.of_forall fun y => by
    simp [mul_sub])

end GromovWitten
