/-
The universal invariant for the trivial quasitriangular structure.
-/
import Canon.Lemmas.Hopf.UniversalInvariant

/-!
# The universal invariant for `R = 1 ⊗ 1`, `v = 1`

With the two-tensor `1 ⊗ 1` and the element `1` every bead is `1`, so every bottom tangle has the
invariant `1 ⊗ ⋯ ⊗ 1`.

## Main results

* `Hopf.universalInvariant_one_one`: this value.
-/

open TensorProduct Diagram.Sliced

namespace Hopf

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- With `R = 1 ⊗ 1` and `v = 1` every bottom tangle has universal invariant `1 ⊗ ⋯ ⊗ 1`. -/
theorem universalInvariant_one_one {n : ℕ} {w : List (List Diagram.Elementary)}
    (hw : IsBottomTangle w n) : universalInvariant k (1 : A ⊗[k] A) (1 : A) w n = 1 := by
  have hg : balancingElement k (1 : A ⊗[k] A) (1 : A) = 1 := by
    rw [balancingElement, Ring.inverse_one, mul_one, drinfeldElement,
      Algebra.TensorProduct.one_def]
    simp
  rw [universalInvariant_of_isBottomTangle _ _ hw, hg, beadProduct, Ring.inverse_one,
    Ring.inverse_one]
  have hcode : (tangleBeads w n).length = n := by simp [tangleBeads]
  generalize tangleBeads w n = code at hcode ⊢
  have hlt : ∀ s ∈ beadSlots code, s.1 < n := fun s hs => by
    simp only [beadSlots, List.mem_flatMap, List.mem_map] at hs
    obtain ⟨⟨l, i⟩, hl, b, -, rfl⟩ := hs
    exact hcode ▸ (List.mem_zipIdx' hl).1
  suffices key : ∀ slots : List (ℕ × Bead), (∀ s ∈ slots, s.1 < n) →
      PiTensorProduct.lift (beadMul k (HopfAlgebra.antipode k) n slots.length slots)
        (List.ofFn (slotElement k (1 : A ⊗[k] A) 1 (1 : A) 1 slots.length slots)).prod = 1 from
    key _ hlt
  clear hlt hcode code
  intro slots hlt
  have he : ∀ p : Fin slots.length,
      slotElement k (1 : A ⊗[k] A) 1 (1 : A) 1 slots.length slots p = 1 := fun p => by
    unfold slotElement
    split
    · split
      · rw [Algebra.TensorProduct.one_def, ite_self]
        simp
        rfl
      · rfl
    · simp
      rfl
    · rfl
  rw [List.prod_eq_one fun y hy => by obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hy; exact he p,
    PiTensorProduct.one_def, PiTensorProduct.lift.tprod, beadMul,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebraFin_apply]
  refine List.prod_eq_one fun y hy => ?_
  obtain ⟨p, rfl⟩ := List.mem_ofFn.1 hy
  rw [List.getElem?_eq_getElem p.isLt]
  have hp := hlt _ (List.getElem_mem p.isLt)
  generalize slots[p.val] = s at hp ⊢
  obtain ⟨i, ⟨c, b₁, b₂, b₃⟩ | b⟩ := s
  · cases b₃ <;> simp [slotMap, show i < n from hp, HopfAlgebra.antipode_one] <;> rfl
  · simp [slotMap, show i < n from hp]
    rfl

end Hopf
