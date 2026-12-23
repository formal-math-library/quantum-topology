import Canon.Lemmas.HenningsSmall.ComponentCut
import Canon.Published2.ClosedBeads

/-!
# The value of a closed diagram of beads

`HenningsSmall.CrossingReduction.closedValue` puts `K⁻¹` in front of each bead of a closed diagram,
multiplies the beads along every component and applies a linear form to each product. This is the
official value of beads on closed curves.
-/

open HenningsSmall TensorProduct

noncomputable section

namespace Published2.Links.Hennings

/-- The positions of a diagram, numbered along its components. -/
def placeEquiv {ι C : Type*} (P : Paths ι C) : (Σ c : C, Fin (P.path c).length) ≃ ι :=
  Equiv.ofBijective (fun p => (P.path p.1).get p.2) (by
    constructor
    · rintro ⟨c, i⟩ ⟨c', j⟩ h
      obtain rfl : c = c' := by
        rw [← (P.mem_path _ c).1 (List.get_mem _ i), ← (P.mem_path _ c').1 (List.get_mem _ j)]
        exact congrArg P.cmp h
      exact congrArg (Sigma.mk c) ((P.nodup c).injective_get h)
    · intro p
      obtain ⟨i, hi⟩ := List.get_of_mem ((P.mem_path p _).2 rfl)
      exact ⟨⟨_, i⟩, hi⟩)

variable {k A H : Type*} [CommSemiring k] [Semiring A] [HopfAlgebra k A] [Semiring H]
  [HopfAlgebra k H] {q : kˣ} {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {D : CartanGrading q 𝒜}
  {ℓ : ℕ} [NeZero ℓ] (r : CrossingReduction D H ℓ) {ι C : Type} [Fintype C] [DecidableEq C]
  (P : Paths ι C)

/-- **The value of a closed diagram of beads** is the official one of the beads with `K⁻¹` in front
of each, numbered along the components. -/
theorem closedValue_eq (μ : H →ₗ[k] k) (y : ⨂[k] _ : ι, H) :
    r.closedValue P μ y = ClosedBeads.value μ
      (PiTensorProduct.reindex k (fun _ => H) (placeEquiv P).symm
        (PiTensorProduct.map (fun _ => LinearMap.mulLeft k (r.red (D.Kz (-1)))) y)) := by
  induction y using PiTensorProduct.induction_on with
  | add x y hx hy =>
    rw [map_add, map_add, map_add, ← hx, ← hy]
    simp only [CrossingReduction.closedValue, mul_add, map_add]
  | smul_tprod c b =>
    rw [CrossingReduction.closedValue, CartanGrading.KzVec, r.redPi_tprod, mul_smul_comm,
      PiTensorProduct.tprod_mul_tprod]
    simp only [map_smul, PiTensorProduct.lift.tprod, Paths.mergeMul_apply, prodForm_tprod,
      PiTensorProduct.map_tprod, PiTensorProduct.reindex_tprod, ClosedBeads.value]
    refine congrArg (c • ·) (Finset.prod_congr rfl fun j _ => congrArg μ ?_)
    conv_lhs => rw [← List.ofFn_get (P.path j), List.map_ofFn]
    exact (MultilinearMap.mkPiAlgebraFin_apply _).symm

/-- **The value of a closed diagram of beads** is linear in their tensor product, and for single
beads it is the product over the components of the values of the linear form at the products of
these beads, with `K⁻¹` in front of each. -/
theorem closedValue_spec (μ : H →ₗ[k] k) :
    IsLinearMap k (r.closedValue P μ) ∧ ∀ b : ι → H,
      r.closedValue P μ (PiTensorProduct.tprod k b) =
        ∏ c, μ ((P.path c).map fun p => r.red (D.Kz (-1)) * b p).prod := by
  refine ⟨⟨fun x y => ?_, fun c x => ?_⟩, fun b => ?_⟩
  · simp only [CrossingReduction.closedValue, mul_add, map_add]
  · simp only [CrossingReduction.closedValue, mul_smul_comm, map_smul]
  · rw [CrossingReduction.closedValue, CartanGrading.KzVec, r.redPi_tprod,
      PiTensorProduct.tprod_mul_tprod, PiTensorProduct.lift.tprod, Paths.mergeMul_apply,
      prodForm_tprod]
    rfl

end Published2.Links.Hennings
