/-
Quotients of a filtered complex by the images of two involutions whose sum is null-homotopic.
-/
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Abel

/-!
# Two involutions with null-homotopic sum

Let `d` square to zero on a module, let `a` and `b` be involutions that commute with `d`, and let
`a + b = d ∘ H + H ∘ d`.  Let `Y i` and `X i` be submodules with `d` mapping `Y i` to `Y (i + 1)`,
`a` and `b` mapping `X i` into `Y i`, and `H` lowering the index by one from `X` to `Y`.  Then the
homology of the quotient complex `Y / a X` is that of `Y / b X`: the map `v ↦ v - H (a (d v))`
carries the cycles of the first onto those of the second, with inverse `v ↦ v - H (b (d v))`, and
boundaries to boundaries.  No homology of `X` or `Y` enters.

## Main results

* `InvolutionQuotient.cycles`, `InvolutionQuotient.boundaries`: cycles and boundaries of
  `Y / a X`, as submodules of the ambient module.
* `InvolutionQuotient.Hyp.nonempty_linearEquiv`: the isomorphism of the two homologies.
-/

namespace InvolutionQuotient

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  (d H a b : Module.End R V) (X Y : ℤ → Submodule R V)

/-- The chains of `Y i` that `d` sends into `a X`: the cycles of the quotient complex. -/
def cycles (i : ℤ) : Submodule R V :=
  Y i ⊓ (Submodule.map a (X (i + 1))).comap d

/-- The boundaries of the quotient complex, together with the chains of `a X`. -/
def boundaries (i : ℤ) : Submodule R V :=
  Submodule.map d (Y (i - 1)) ⊔ Submodule.map a (X i)

/-- The hypotheses on the differential, the two involutions, the homotopy and the submodules. -/
structure Hyp : Prop where
  /-- the differential squares to zero -/
  sq : ∀ v, d (d v) = 0
  /-- `a` is an involution -/
  inv_left : ∀ v, a (a v) = v
  /-- `b` is an involution -/
  inv_right : ∀ v, b (b v) = v
  /-- `a` commutes with the differential -/
  comm_left : ∀ v, a (d v) = d (a v)
  /-- `b` commutes with the differential -/
  comm_right : ∀ v, b (d v) = d (b v)
  /-- the sum of the involutions is null-homotopic -/
  homotopy : ∀ v, a v + b v = d (H v) + H (d v)
  /-- the homotopy from `X` to `Y` one index lower -/
  homotopy_mem : ∀ i, ∀ v ∈ X i, H v ∈ Y (i - 1)
  /-- `a` maps `X` into `Y` -/
  left_mem : ∀ i, ∀ v ∈ X i, a v ∈ Y i
  /-- `b` maps `X` into `Y` -/
  right_mem : ∀ i, ∀ v ∈ X i, b v ∈ Y i

variable {d H a b X Y}

/-- The hypotheses are symmetric in the two involutions. -/
theorem Hyp.symm (h : Hyp d H a b X Y) : Hyp d H b a X Y where
  sq := h.sq
  inv_left := h.inv_right
  inv_right := h.inv_left
  comm_left := h.comm_right
  comm_right := h.comm_left
  homotopy v := by rw [add_comm, h.homotopy]
  homotopy_mem := h.homotopy_mem
  left_mem := h.right_mem
  right_mem := h.left_mem

/-- The map on chains that carries the cycles for `a` to those for `b`. -/
def shift (d H a : Module.End R V) : Module.End R V :=
  LinearMap.id - H ∘ₗ a ∘ₗ d

/-- The value of `InvolutionQuotient.shift` at a chain. -/
theorem shift_apply (v : V) : shift d H a v = v - H (a (d v)) :=
  rfl

/-- On a cycle for `a` the differential of the shifted chain is in the image of `b`. -/
theorem Hyp.d_shift (h : Hyp d H a b X Y) (v : V) : d (shift d H a v) = -b (a (d v)) := by
  have h1 := h.homotopy (a (d v))
  have h2 : d (a (d v)) = 0 := by rw [← h.comm_left, h.sq, map_zero]
  rw [h.inv_left, h2, map_zero, add_zero] at h1
  rw [shift_apply, map_sub, ← h1]
  abel

/-- Cycles go to cycles. -/
theorem Hyp.shift_mem_cycles (h : Hyp d H a b X Y) {i : ℤ} {v : V} (hv : v ∈ cycles d a X Y i) :
    shift d H a v ∈ cycles d b X Y i := by
  obtain ⟨hy, u, hu, hua⟩ := hv
  have hu' : a (d v) = u := by rw [← hua, h.inv_left]
  refine ⟨?_, -u, neg_mem hu, ?_⟩
  · rw [shift_apply, hu']
    refine sub_mem hy ?_
    have := h.homotopy_mem (i + 1) u hu
    rwa [add_sub_cancel_right] at this
  · show b (-u) = d (shift d H a v)
    rw [map_neg, h.d_shift, hu']

/-- The shift for `b` undoes the shift for `a`. -/
theorem Hyp.shift_shift (h : Hyp d H a b X Y) (v : V) :
    shift d H b (shift d H a v) = v := by
  rw [shift_apply, h.d_shift, map_neg, h.inv_right, map_neg, sub_neg_eq_add, shift_apply]
  abel

/-- Boundaries go to boundaries. -/
theorem Hyp.shift_mem_boundaries (h : Hyp d H a b X Y) {i : ℤ} {v : V}
    (hv : v ∈ boundaries d a X Y i) : shift d H a v ∈ boundaries d b X Y i := by
  obtain ⟨_, ⟨y, hy, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv
  have e : shift d H a (d y + a x) = d (y + H x) + b (-x) := by
    have h1 : a x = d (H x) + H (d x) - b x := eq_sub_of_add_eq (h.homotopy x)
    rw [shift_apply, map_add d, h.sq, zero_add, h.comm_left, h.inv_left, map_add d, map_neg, h1]
    abel
  rw [e]
  exact Submodule.add_mem_sup (Submodule.mem_map_of_mem (add_mem hy (h.homotopy_mem i x hx)))
    (Submodule.mem_map_of_mem (neg_mem hx))

/-- **The two quotient complexes have isomorphic homology.** -/
theorem Hyp.nonempty_linearEquiv (h : Hyp d H a b X Y) (i : ℤ) :
    Nonempty ((↥(cycles d a X Y i) ⧸ (boundaries d a X Y i).submoduleOf (cycles d a X Y i)) ≃ₗ[R]
      (↥(cycles d b X Y i) ⧸ (boundaries d b X Y i).submoduleOf (cycles d b X Y i))) := by
  let e : cycles d a X Y i ≃ₗ[R] cycles d b X Y i :=
    LinearEquiv.ofLinearMap ((shift d H a).restrict fun _ hv => h.shift_mem_cycles hv)
      ((shift d H b).restrict fun _ hv => h.symm.shift_mem_cycles hv)
      (LinearMap.ext fun v => Subtype.ext (h.symm.shift_shift (v : V)))
      (LinearMap.ext fun v => Subtype.ext (h.shift_shift (v : V)))
  refine ⟨Submodule.Quotient.equiv _ _ e ?_⟩
  refine le_antisymm ?_ fun w hw => ⟨e.symm w, ?_, e.apply_symm_apply w⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact h.shift_mem_boundaries hv
  · exact h.symm.shift_mem_boundaries hw

end InvolutionQuotient
