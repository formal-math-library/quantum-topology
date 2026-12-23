import Canon.Lemmas.Lie.BlockForm

/-!
# The blocks of a split semisimple Lie algebra with an invariant form

Let `g` be a Lie algebra over a commutative `ℚ`-algebra with Chevalley generators for
a Cartan datum of finite type, and `B` a symmetric invariant form on `g` inducing a bijection
onto the dual.  A colouring `κ` of the nodes that is constant on adjacent nodes cuts `g` into
blocks, and `B` is matched to the Cartan datum by one scalar for each colour:
`B(hᵢ, hᵢ) · c(κ i) · dᵢ = 1`.  This file gives, for each colour `a`, a form on the whole of `g`
that is matched by the single scalar `c a` and has the Casimir tensor of `B` on the block `a`.

## Main results

* `LieAlgebra.Basis.exists_isBlockFamily_blockForm`: the block family of the colouring and the
  forms of the colours.
-/

open scoped TensorProduct

namespace LieAlgebra

namespace Basis

open QuantumGroup

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} [Fintype I]
  {g : Type*} [LieRing g] [LieAlgebra k g] [Module.Finite k g] [Module.Projective k g]
  {H : LieSubalgebra k g} {A : Type*} [Fintype A] [DecidableEq A]

/-- **The blocks of a split semisimple Lie algebra with an invariant form.**  Let `g` be a Lie
algebra over a commutative `ℚ`-algebra, finitely generated projective as a module,
with Chevalley generators for a Cartan datum of finite type, and `B` a symmetric invariant form
inducing a bijection onto the dual.  Let `κ` be a colouring of the nodes that is constant on
adjacent nodes, and `c` units, one for each colour, with `B(hᵢ, hᵢ) · c(κ i) · dᵢ = 1` for all
nodes `i`.  Then there are the block family `π` of the colouring and, for each colour `a`, a
symmetric invariant form `B' a` inducing a bijection onto the dual, with
`B' a (hᵢ, hᵢ) · c a · dᵢ = 1` for all nodes `i` at the single scalar `c a`, whose Casimir tensor
has the same component in the block `a` as the Casimir tensor of `B`; and the Casimir tensor of
`B` is the sum of its components in the blocks. -/
theorem exists_isBlockFamily_blockForm (b : Basis I H) (C : CartanDatum I)
    (hb : ∀ i j, b.A i j = C.cartan j i) (hC : C.IsFiniteType) (B : LinearMap.BilinForm k g)
    (hB : Function.Bijective B) (hsymm : B.IsSymm) (hinv : B.lieInvariant g) (κ : I → A)
    (hκ : ∀ i j, b.A i j ≠ 0 → κ i = κ j) (c : A → kˣ)
    (hc : ∀ i, B (b.h i) (b.h i) * ((c (κ i) : k) * C.d i) = 1) :
    ∃ (π : A → g →ₗ⁅k⁆ g) (B' : A → LinearMap.BilinForm k g), IsBlockFamily π ∧
      (∀ a i, π a (b.e i) = if κ i = a then b.e i else 0) ∧
      (∀ a i, π a (b.f i) = if κ i = a then b.f i else 0) ∧
      (∀ a i, π a (b.h i) = if κ i = a then b.h i else 0) ∧
      (∀ a, Function.Bijective (B' a)) ∧ (∀ a, (B' a).IsSymm) ∧
      (∀ a, (B' a).lieInvariant g) ∧
      (∀ a i, B' a (b.h i) (b.h i) * ((c a : k) * C.d i) = 1) ∧
      (∀ a, TensorProduct.map (π a : g →ₗ[k] g) (π a : g →ₗ[k] g) (casimirTensor (B' a)) =
        TensorProduct.map (π a : g →ₗ[k] g) (π a : g →ₗ[k] g) (casimirTensor B)) ∧
      ∑ a, TensorProduct.map (π a : g →ₗ[k] g) (π a : g →ₗ[k] g) (casimirTensor B) =
        casimirTensor B := by
  obtain ⟨π, hπ, he, hf, hh⟩ := b.exists_isBlockFamily C hb hC B
    (fun x hx => hB.1 ((LinearMap.ext hx).trans (map_zero B).symm)) hinv κ hκ
  have hg := b.mem_span_range_lie
  obtain ⟨B₀, -, hbij, hsy, hin, hval, hcas⟩ :=
    hπ.exists_blockForm_family hg B hB hsymm hinv c
  refine ⟨π, fun a => (((c a)⁻¹ : kˣ) : k) • B₀, hπ, he, hf, hh, hbij, hsy, hin, fun a i => ?_,
    hcas, hπ.sum_map_casimirTensor hg hB hsymm hinv⟩
  have hi : b.h i = π (κ i) (b.h i) := by rw [hh, if_pos rfl]
  rw [hi, hval, ← hi, Units.val_mul]
  calc (((c a)⁻¹ : kˣ) : k) * (c (κ i) : k) * B (b.h i) (b.h i) * ((c a : k) * C.d i)
      = ((((c a)⁻¹ : kˣ) : k) * (c a : k)) * (B (b.h i) (b.h i) * ((c (κ i) : k) * C.d i)) := by
        ring
    _ = 1 := by rw [Units.inv_mul, hc, one_mul]

end Basis

end LieAlgebra
