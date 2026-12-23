import Canon.Lemmas.Lie.RationalForm.UnitForm
import Canon.QuantumGroup.Component

/-!
# The scalars of an invariant form on the components of a Cartan datum

Let `g` be a Lie algebra over a commutative `ℚ`-algebra `k`, finitely generated as a module, with
Chevalley generators whose matrix is the transpose of the Cartan matrix of a Cartan datum `C` with
symmetrizers `d`, and let `B` be a symmetric invariant bilinear form on `g` that is bijective as
a map from `g` to its dual. The numbers `B (h i) (h i) * d i` are units of `k`, and they agree
for adjacent nodes, so their inverses depend only on the connected component of `i`.

## Main statements

* `LieAlgebra.Basis.exists_component_scalar`: there is a family `c` of units of `k` indexed by
  the components with `B (h i) (h i) * (c (component i) * d i) = 1` for every node `i`.
* `LieAlgebra.Basis.component_scalar_unique`: such a family of elements of `k` is unique.
-/

namespace LieAlgebra.Basis

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} [Finite I]
  {g : Type*} [LieRing g] [LieAlgebra k g] {H : LieSubalgebra k g} [Module.Finite k g]

/-- For a symmetric bijective invariant form on a Lie algebra over a commutative `ℚ`-algebra,
the product `B (h i) (h i) * d i` with a symmetrizer of a Cartan datum is a unit. -/
theorem isUnit_bilin_h_h_mul_d (b : Basis I H) (C : QuantumGroup.CartanDatum I)
    (B : LinearMap.BilinForm k g) (hB : Function.Bijective B) (hsymm : B.IsSymm)
    (hinv : B.lieInvariant g) (i : I) : IsUnit (B (b.h i) (b.h i) * (C.d i : k)) := by
  refine (b.isUnit_bilin_h_h B hB hsymm hinv i).mul ?_
  have h : algebraMap ℚ k (C.d i : ℚ) = (C.d i : k) := map_natCast (algebraMap ℚ k) _
  rw [← h]
  exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (C.d_pos i).ne')).map (algebraMap ℚ k)

/-- **Existence of the component scalars.** Let `g` be a Lie algebra over a commutative
`ℚ`-algebra, finitely generated as a module, with Chevalley generators whose matrix is the
transpose of the Cartan matrix of a Cartan datum `C` with symmetrizers `d`, and let `B` be a
symmetric bijective invariant bilinear form on `g`. Then there are units `c x` of `k`, one for
each connected component `x` of the datum, such that
`B (h i) (h i) * (c (component i) * d i) = 1` for every node `i`: the unit
`B (h i) (h i) * d i` is the same for adjacent nodes, and `c` is its inverse. -/
theorem exists_component_scalar (b : Basis I H) (C : QuantumGroup.CartanDatum I)
    (hb : ∀ i j, b.A i j = C.cartan j i) (B : LinearMap.BilinForm k g)
    (hB : Function.Bijective B) (hsymm : B.IsSymm) (hinv : B.lieInvariant g) :
    ∃ c : C.Component → kˣ,
      ∀ i, B (b.h i) (b.h i) * ((c (C.component i) : k) * (C.d i : k)) = 1 := by
  have hu := b.isUnit_bilin_h_h_mul_d C B hB hsymm hinv
  have hadj : ∀ i j, C.cartan i j ≠ 0 → (hu i).unit = (hu j).unit := fun i j hij =>
    Units.ext (b.bilin_h_h_mul_d_eq C hb B hinv hij)
  refine ⟨Quot.lift (fun i => (hu i).unit⁻¹) fun i j hij => by rw [hadj i j hij], fun i => ?_⟩
  change B (b.h i) (b.h i) * ((((hu i).unit⁻¹ : kˣ) : k) * (C.d i : k)) = 1
  calc B (b.h i) (b.h i) * ((((hu i).unit⁻¹ : kˣ) : k) * (C.d i : k))
      = (((hu i).unit⁻¹ : kˣ) : k) * (B (b.h i) (b.h i) * (C.d i : k)) := by ring
    _ = 1 := (hu i).val_inv_mul

/-- **Uniqueness of the component scalars.** In the situation of
`LieAlgebra.Basis.exists_component_scalar`, two families `c`, `c'` of elements of `k` indexed by
the connected components with `B (h i) (h i) * (c (component i) * d i) = 1` for every node `i`
are equal. -/
theorem component_scalar_unique (b : Basis I H) (C : QuantumGroup.CartanDatum I)
    (B : LinearMap.BilinForm k g) (hB : Function.Bijective B) (hsymm : B.IsSymm)
    (hinv : B.lieInvariant g) (c c' : C.Component → k)
    (hc : ∀ i, B (b.h i) (b.h i) * (c (C.component i) * (C.d i : k)) = 1)
    (hc' : ∀ i, B (b.h i) (b.h i) * (c' (C.component i) * (C.d i : k)) = 1) : c = c' := by
  funext x
  obtain ⟨i, rfl⟩ := C.component_surjective x
  refine (b.isUnit_bilin_h_h_mul_d C B hB hsymm hinv i).mul_right_cancel ?_
  linear_combination hc i - hc' i

end LieAlgebra.Basis
