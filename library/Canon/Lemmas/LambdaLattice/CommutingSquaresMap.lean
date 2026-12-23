import Canon.Lemmas.LambdaLattice.Basic
import Canon.Lemmas.LambdaLattice.CommutingSquares
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Logic.Small.Basic

/-!
# Transport of λ-lattices of commuting squares

A λ-lattice of commuting squares is transported along an isomorphism of star-algebras, and the
transport is isomorphic to it. The union of a λ-lattice of commuting squares is the union of the
finite-dimensional algebras `A 0 n`, so it has countable dimension: the lattice has an isomorphic
copy on a star-algebra whose type lies in the lowest universe.

## Main definitions and statements

* `CommutingSquareLattice.map L σ`: the transport of `L` along `σ : 𝔄 ≃⋆ₐ[ℂ] 𝔅`.
* `CommutingSquareLattice.isomorphic_map`: `L` is isomorphic to `L.map σ`.
* `CommutingSquareLattice.small`: the union of a λ-lattice of commuting squares is a small type.
* `CommutingSquareLattice.exists_starAlgEquiv_type`,
  `CommutingSquareLattice.exists_isomorphic_type`: the union has a star-isomorphic copy in
  `Type`, and the lattice an isomorphic copy on it.
-/

open Module

universe u

namespace CommutingSquareLattice

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]

/-- The inverse of an isomorphism of star-algebras carries the image of a star-subalgebra back
into it. -/
theorem symm_apply_mem_of_mem_map {S : StarSubalgebra ℂ 𝔄} {σ : 𝔄 ≃⋆ₐ[ℂ] 𝔅} {y : 𝔅}
    (hy : y ∈ S.map (σ : 𝔄 →⋆ₐ[ℂ] 𝔅)) : σ.symm y ∈ S := by
  obtain ⟨x, hx, rfl⟩ := hy
  change σ.symm (σ x) ∈ S
  rw [σ.symm_apply_apply]
  exact hx

/-- The transport of a λ-lattice of commuting squares along an isomorphism `σ` of star-algebras:
the algebras and the Jones projections are the images under `σ`, the expectations are the
conjugates `σ ∘ condR i j ∘ σ⁻¹` and `σ ∘ condL i j ∘ σ⁻¹`, and the modulus is the same. -/
noncomputable def map (L : CommutingSquareLattice 𝔄) (σ : 𝔄 ≃⋆ₐ[ℂ] 𝔅) :
    CommutingSquareLattice 𝔅 where
  alg i j := (L.alg i j).map (σ : 𝔄 →⋆ₐ[ℂ] 𝔅)
  condR i j :=
    { toFun := fun y => ⟨σ (L.er i j (σ.symm y)), _, L.er_mem i j _, rfl⟩
      map_add' := fun y z => Subtype.ext (by
        show σ (L.er i j (σ.symm ((y : 𝔅) + z))) =
          σ (L.er i j (σ.symm y)) + σ (L.er i j (σ.symm z))
        rw [map_add, L.er_add (symm_apply_mem_of_mem_map y.2) (symm_apply_mem_of_mem_map z.2),
          map_add])
      map_smul' := fun c y => Subtype.ext (by
        show σ (L.er i j (σ.symm (c • (y : 𝔅)))) = c • σ (L.er i j (σ.symm y))
        rw [map_smul, L.er_smul c (symm_apply_mem_of_mem_map y.2), map_smul]) }
  condL i j :=
    { toFun := fun y => ⟨σ (L.el i j (σ.symm y)), _, L.el_mem i j _, rfl⟩
      map_add' := fun y z => Subtype.ext (by
        show σ (L.el i j (σ.symm ((y : 𝔅) + z))) =
          σ (L.el i j (σ.symm y)) + σ (L.el i j (σ.symm z))
        rw [map_add, L.el_add (symm_apply_mem_of_mem_map y.2) (symm_apply_mem_of_mem_map z.2),
          map_add])
      map_smul' := fun c y => Subtype.ext (by
        show σ (L.el i j (σ.symm (c • (y : 𝔅)))) = c • σ (L.el i j (σ.symm y))
        rw [map_smul, L.el_smul c (symm_apply_mem_of_mem_map y.2), map_smul]) }
  e j := σ (L.e j)
  modulus := L.modulus
  alg_eq_bot i j h := by
    rw [L.alg_eq_bot i j h]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨c, rfl⟩ := StarSubalgebra.mem_bot.1 hx
      exact StarSubalgebra.mem_bot.2 ⟨c, by simp [Algebra.algebraMap_eq_smul_one]⟩
    · intro hy
      obtain ⟨c, rfl⟩ := StarSubalgebra.mem_bot.1 hy
      exact ⟨algebraMap ℂ 𝔄 c, StarSubalgebra.mem_bot.2 ⟨c, rfl⟩,
        by simp [Algebra.algebraMap_eq_smul_one]⟩
  alg_mono i j k l h₁ h₂ := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, L.alg_mono i j k l h₁ h₂ hx, rfl⟩
  nontrivial := by
    have := L.nontrivial
    exact σ.injective.nontrivial
  alg_finite i j := by
    have := L.alg_finite i j
    exact Module.Finite.equiv
      (LambdaLattice.nonempty_linearEquiv_map_starAlgEquiv σ (L.alg i j)).some
  exists_mem_alg y := by
    obtain ⟨n, hn⟩ := L.exists_mem_alg (σ.symm y)
    exact ⟨n, σ.symm y, hn, σ.apply_symm_apply y⟩
  condR_of_mem i j y hy := by
    show σ (L.er i j (σ.symm y)) = y
    rw [L.er_of_mem (symm_apply_mem_of_mem_map hy), σ.apply_symm_apply]
  condR_mul_mul i j a b x y h := by
    show σ (L.er i j (σ.symm y)) = a * σ (L.er i j (σ.symm x)) * b
    rw [h, map_mul, map_mul, L.er_mul_mul (symm_apply_mem_of_mem_map a.2)
      (symm_apply_mem_of_mem_map b.2) (symm_apply_mem_of_mem_map x.2), map_mul, map_mul,
      σ.apply_symm_apply, σ.apply_symm_apply]
  condR_nonneg i j x := by
    obtain ⟨y, hy, h⟩ := L.exists_er_star_mul_self (symm_apply_mem_of_mem_map x.2)
    refine ⟨⟨σ y, y, hy, rfl⟩, Subtype.ext ?_⟩
    show σ (L.er i j (σ.symm (star (x : 𝔅) * x))) = star (σ y) * σ y
    rw [map_mul, map_star, h, map_mul, map_star]
  condR_faithful i j x h := by
    have h1 : σ (L.er i j (σ.symm (star (x : 𝔅) * x))) = 0 := congrArg Subtype.val h
    rw [map_mul, map_star, map_eq_zero_iff σ σ.injective] at h1
    have h2 := L.eq_zero_of_er_star_mul_self (symm_apply_mem_of_mem_map x.2) h1
    exact Subtype.ext ((map_eq_zero_iff σ.symm σ.symm.injective).1 h2)
  condL_of_mem i j y hy := by
    show σ (L.el i j (σ.symm y)) = y
    rw [L.el_of_mem (symm_apply_mem_of_mem_map hy), σ.apply_symm_apply]
  condL_mul_mul i j a b x y h := by
    show σ (L.el i j (σ.symm y)) = a * σ (L.el i j (σ.symm x)) * b
    rw [h, map_mul, map_mul, L.el_mul_mul (symm_apply_mem_of_mem_map a.2)
      (symm_apply_mem_of_mem_map b.2) (symm_apply_mem_of_mem_map x.2), map_mul, map_mul,
      σ.apply_symm_apply, σ.apply_symm_apply]
  condL_nonneg i j x := by
    obtain ⟨y, hy, h⟩ := L.exists_el_star_mul_self (symm_apply_mem_of_mem_map x.2)
    refine ⟨⟨σ y, y, hy, rfl⟩, Subtype.ext ?_⟩
    show σ (L.el i j (σ.symm (star (x : 𝔅) * x))) = star (σ y) * σ y
    rw [map_mul, map_star, h, map_mul, map_star]
  condL_faithful i j x h := by
    have h1 : σ (L.el i j (σ.symm (star (x : 𝔅) * x))) = 0 := congrArg Subtype.val h
    rw [map_mul, map_star, map_eq_zero_iff σ σ.injective] at h1
    have h2 := L.eq_zero_of_el_star_mul_self (symm_apply_mem_of_mem_map x.2) h1
    exact Subtype.ext ((map_eq_zero_iff σ.symm σ.symm.injective).1 h2)
  condL_condR i j hij x := by
    apply Subtype.ext
    show σ (L.el i j (σ.symm (σ (L.er i j (σ.symm x))))) =
      σ (L.er (i + 1) j (σ.symm (σ (L.el i (j + 1) (σ.symm x)))))
    rw [σ.symm_apply_apply, σ.symm_apply_apply, L.el_er hij (symm_apply_mem_of_mem_map x.2)]
  e_zero := by rw [L.e_zero, map_zero]
  e_mem j hj := ⟨_, L.e_mem j hj, rfl⟩
  e_isStarProjection j hj := by
    have h := L.e_isStarProjection j hj
    refine ⟨?_, ?_⟩
    · show σ (L.e j) * σ (L.e j) = σ (L.e j)
      rw [← map_mul, h.isIdempotentElem.eq]
    · show star (σ (L.e j)) = σ (L.e j)
      rw [← map_star, h.isSelfAdjoint.star_eq]
  e_mul_comm i j hi hij := by rw [← map_mul, ← map_mul, L.e_mul_comm i j hi hij]
  modulus_pos := L.modulus_pos
  e_mul_e_succ_mul_e j hj := by
    rw [← map_mul, ← map_mul, L.e_mul_e_succ_mul_e j hj, map_smul]
  e_succ_mul_e_mul_e_succ j hj := by
    rw [← map_mul, ← map_mul, L.e_succ_mul_e_mul_e_succ j hj, map_smul]
  e_mul_mul_e i j hij x := by
    show σ (L.e (j + 1)) * x * σ (L.e (j + 1)) = σ (L.er i j (σ.symm x)) * σ (L.e (j + 1))
    rw [← map_mul, ← L.e_mul_mul_e_eq hij (symm_apply_mem_of_mem_map x.2), map_mul, map_mul,
      σ.apply_symm_apply]
  e_mul_mul_e' i j hi hij x := by
    show σ (L.e i) * x * σ (L.e i) = σ (L.el i j (σ.symm x)) * σ (L.e i)
    rw [← map_mul, ← L.e_mul_mul_e_eq' hi hij (symm_apply_mem_of_mem_map x.2), map_mul,
      map_mul, σ.apply_symm_apply]
  finrank_alg_succ i j hij := by
    rw [LambdaLattice.finrank_map_starAlgEquiv, LambdaLattice.finrank_map_starAlgEquiv,
      L.finrank_alg_succ i j hij]
  finrank_alg_mul_e i j hij := by
    rw [LambdaLattice.finrank_map_mulRight_starAlgEquiv, LambdaLattice.finrank_map_starAlgEquiv,
      L.finrank_alg_mul_e i j hij]
  condR_e i j hij x hx := by
    show σ (L.er i j (σ.symm x)) = _
    rw [hx, σ.symm_apply_apply, L.er_e hij, map_smul, map_one]
  condL_e i j hij x hx := by
    show σ (L.el i j (σ.symm x)) = _
    rw [hx, σ.symm_apply_apply, L.el_e hij, map_smul, map_one]

/-- Membership in the algebras of a transported λ-lattice of commuting squares. -/
theorem mem_map_alg (L : CommutingSquareLattice 𝔄) (σ : 𝔄 ≃⋆ₐ[ℂ] 𝔅) (i j : ℕ) (x : 𝔄) :
    σ x ∈ (L.map σ).alg i j ↔ x ∈ L.alg i j := by
  show σ x ∈ (L.alg i j).map (σ : 𝔄 →⋆ₐ[ℂ] 𝔅) ↔ _
  constructor
  · rintro ⟨y, hy, h⟩
    rwa [← σ.injective h]
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- The horizontal expectations of a transported λ-lattice of commuting squares are the
conjugates of the original ones. -/
theorem map_er (L : CommutingSquareLattice 𝔄) (σ : 𝔄 ≃⋆ₐ[ℂ] 𝔅) {i j : ℕ} {x : 𝔄}
    (hx : x ∈ L.alg i (j + 1)) : (L.map σ).er i j (σ x) = σ (L.er i j x) := by
  rw [(L.map σ).er_eq ((L.mem_map_alg σ i (j + 1) x).2 hx)]
  show σ (L.er i j (σ.symm (σ x))) = _
  rw [σ.symm_apply_apply]

/-- The vertical expectations of a transported λ-lattice of commuting squares are the conjugates
of the original ones. -/
theorem map_el (L : CommutingSquareLattice 𝔄) (σ : 𝔄 ≃⋆ₐ[ℂ] 𝔅) {i j : ℕ} {x : 𝔄}
    (hx : x ∈ L.alg i j) : (L.map σ).el i j (σ x) = σ (L.el i j x) := by
  rw [(L.map σ).el_eq ((L.mem_map_alg σ i j x).2 hx)]
  show σ (L.el i j (σ.symm (σ x))) = _
  rw [σ.symm_apply_apply]

/-- A λ-lattice of commuting squares is isomorphic to its transport along an isomorphism of
star-algebras. -/
theorem isomorphic_map (L : CommutingSquareLattice 𝔄) (σ : 𝔄 ≃⋆ₐ[ℂ] 𝔅) :
    L.Isomorphic (L.map σ) :=
  isomorphic_iff.2 ⟨σ, fun i j x => (L.mem_map_alg σ i j x).symm, fun _ => rfl,
    fun _ _ _ hx => (L.map_er σ hx).symm, fun _ _ _ hx => (L.map_el σ hx).symm⟩

/-- The union of a λ-lattice of commuting squares is small: it is the image of the family of
the coordinate spaces of the finite-dimensional algebras `A 0 n`. -/
theorem small {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
    (L : CommutingSquareLattice 𝔄) : Small.{0} 𝔄 := by
  have hfin : ∀ n, Module.Finite ℂ (L.alg 0 n) := fun n => L.alg_finite 0 n
  let f : (Σ n : ℕ, (Fin (Module.finrank ℂ (L.alg 0 n)) → ℂ)) → 𝔄 := fun p =>
    ∑ i, p.2 i • ((Module.finBasis ℂ (L.alg 0 p.1) i : L.alg 0 p.1) : 𝔄)
  refine small_of_surjective (f := f) fun x => ?_
  obtain ⟨n, hn⟩ := L.exists_mem_alg x
  refine ⟨⟨n, (Module.finBasis ℂ (L.alg 0 n)).repr ⟨x, hn⟩⟩, ?_⟩
  have h := congrArg (Subtype.val : L.alg 0 n → 𝔄)
    ((Module.finBasis ℂ (L.alg 0 n)).sum_repr ⟨x, hn⟩)
  rw [AddSubmonoidClass.coe_finsetSum] at h
  exact h

/-- The union of a λ-lattice of commuting squares is a star-algebra of countable dimension, so
it has a copy in the lowest universe. -/
theorem exists_starAlgEquiv_type {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] (L : CommutingSquareLattice 𝔄) :
    ∃ (𝔅 : Type) (_ : Ring 𝔅) (_ : StarRing 𝔅) (_ : Algebra ℂ 𝔅) (_ : StarModule ℂ 𝔅),
      Nonempty (𝔄 ≃⋆ₐ[ℂ] 𝔅) := by
  have : Small.{0} 𝔄 := L.small
  let a : Shrink.{0} 𝔄 ≃ₐ[ℂ] 𝔄 := Shrink.algEquiv ℂ 𝔄
  let _ : StarRing (Shrink.{0} 𝔄) :=
    { star := fun x => a.symm (star (a x))
      star_involutive := fun x => by simp
      star_mul := fun x y => by simp
      star_add := fun x y => by simp }
  have hstar : ∀ x : Shrink.{0} 𝔄, star x = a.symm (star (a x)) := fun _ => rfl
  let _ : StarModule ℂ (Shrink.{0} 𝔄) :=
    ⟨fun c x => by rw [hstar, hstar, map_smul, star_smul, map_smul]⟩
  exact ⟨Shrink.{0} 𝔄, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨StarAlgEquiv.ofAlgEquiv a.symm fun x => by rw [hstar, AlgEquiv.apply_symm_apply]⟩⟩

/-- Every λ-lattice of commuting squares, on a star-algebra of any universe, is isomorphic to a
λ-lattice of commuting squares on a star-algebra whose type lies in the lowest universe. -/
theorem exists_isomorphic_type {𝔄 : Type u} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] (L : CommutingSquareLattice 𝔄) :
    ∃ (𝔅 : Type) (_ : Ring 𝔅) (_ : StarRing 𝔅) (_ : Algebra ℂ 𝔅) (_ : StarModule ℂ 𝔅)
      (L' : CommutingSquareLattice 𝔅), L.Isomorphic L' := by
  obtain ⟨𝔅, i1, i2, i3, i4, ⟨σ⟩⟩ := L.exists_starAlgEquiv_type
  exact ⟨𝔅, i1, i2, i3, i4, L.map σ, L.isomorphic_map σ⟩

end CommutingSquareLattice
