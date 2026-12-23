import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldQuantization.Monomial
import Canon.Published2.PBWFiltration
import Mathlib.Algebra.Lie.DirectSum

/-!
# The filtration of a tensor power of an enveloping algebra

The tensor power `U(g)^{⊗n}` of the enveloping algebra of a Lie algebra `g` is the enveloping
algebra of the direct sum of `n` copies of `g`.  The products of at most `d` elements of `g`, placed
in legs, span the term of degree `d` of its PBW filtration.
-/

noncomputable section

open scoped TensorProduct DirectSum

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published2.Links.EnvelopingPowerDegree

open Canon.FiniteType Canon.FiniteType.EnvelopingPower

variable (k : Type*) [CommRing k] (g : Type*) [LieRing g] [LieAlgebra k g] (n : ℕ)

/-- The legs, together: a homomorphism of Lie algebras from the direct sum of `n` copies of `g` to
`U(g)^{⊗n}`. -/
def legs : (⨁ _ : Fin n, g) →ₗ⁅k⁆ Canon.FiniteType.EnvelopingPower k g n :=
  DirectSum.toLieAlgebra _ (fun i => leg i) fun i j h x y => by
    rw [LieRing.of_associative_ring_bracket, (commute_leg h x y).eq, sub_self]

variable {k g n}

theorem legs_of (i : Fin n) (x : g) :
    legs k g n (DirectSum.of (fun _ => g) i x) = leg (k := k) i x :=
  DirectSum.toModule_lof (M := fun _ : Fin n => g) k
    (φ := fun i => (leg (k := k) i).toLinearMap) i x

/-- Different copies of `g` commute in the enveloping algebra of the direct sum. -/
theorem commute_ι_of {i j : Fin n} (h : i ≠ j) (x y : g) :
    Commute (UniversalEnvelopingAlgebra.ι k (DirectSum.of (fun _ : Fin n => g) i x))
      (UniversalEnvelopingAlgebra.ι k (DirectSum.of (fun _ : Fin n => g) j y)) := by
  rw [commute_iff_eq, ← sub_eq_zero, ← LieRing.of_associative_ring_bracket, ← LieHom.map_lie,
    DirectSum.lie_of_of_ne _ h, map_zero]

variable (k g n)

/-- The homomorphism from the tensor power that puts the `i`-th leg into the `i`-th copy of `g`. -/
def ofPower : Canon.FiniteType.EnvelopingPower k g n →ₐ[k]
    UniversalEnvelopingAlgebra k (⨁ _ : Fin n, g) :=
  EnvelopingPower.lift
    (fun i => (UniversalEnvelopingAlgebra.ι k).comp
      (DirectSum.lieAlgebraOf k (Fin n) (fun _ => g) i))
    fun _ _ h x y => commute_ι_of h x y

variable {k g n} in
theorem ofPower_leg (i : Fin n) (x : g) : ofPower k g n (leg i x) =
    UniversalEnvelopingAlgebra.ι k (DirectSum.of (fun _ => g) i x) :=
  lift_leg _ _ i x

/-- The enveloping algebra of the direct sum of `n` copies of `g` is the tensor power
`U(g)^{⊗n}`: an element of the `i`-th copy of `g` goes to the `i`-th leg. -/
def powerEquiv : UniversalEnvelopingAlgebra k (⨁ _ : Fin n, g) ≃ₐ[k]
    Canon.FiniteType.EnvelopingPower k g n :=
  AlgEquiv.ofAlgHom (UniversalEnvelopingAlgebra.lift k (legs k g n)) (ofPower k g n)
    (PiTensorProduct.algHom_ext fun i => UniversalEnvelopingAlgebra.hom_ext k <| LieHom.ext
      fun x => by
        change UniversalEnvelopingAlgebra.lift k (legs k g n) (ofPower k g n (leg i x)) = leg i x
        rw [ofPower_leg, UniversalEnvelopingAlgebra.lift_ι_apply, legs_of])
    (UniversalEnvelopingAlgebra.hom_ext k <| LieHom.ext fun z => by
      change ofPower k g n (UniversalEnvelopingAlgebra.lift k (legs k g n)
        (UniversalEnvelopingAlgebra.ι k z)) = UniversalEnvelopingAlgebra.ι k z
      rw [UniversalEnvelopingAlgebra.lift_ι_apply]
      induction z using DirectSum.induction_on with
      | zero => simp only [map_zero]
      | of i x => rw [legs_of, ofPower_leg]
      | add z w hz hw => rw [map_add, map_add, hz, hw, map_add])

variable {k g n} in
/-- The homomorphism to the tensor power puts an element of the direct sum into the legs. -/
theorem powerEquiv_ι (z : ⨁ _ : Fin n, g) :
    powerEquiv k g n (UniversalEnvelopingAlgebra.ι k z) = legs k g n z :=
  UniversalEnvelopingAlgebra.lift_ι_apply k (legs k g n) z

variable {k g n} in
/-- Multiplying by an element of the legs raises the degree by at most one. -/
theorem legs_mul_mem {d : ℕ} (z : ⨁ _ : Fin n, g) {u : Canon.FiniteType.EnvelopingPower k g n}
    (hu : u ∈ degreeLE k g n d) : legs k g n z * u ∈ degreeLE k g n (d + 1) := by
  induction z using DirectSum.induction_on with
  | zero => rw [map_zero, zero_mul]; exact zero_mem _
  | of i x =>
    rw [legs_of]
    refine Submodule.span_induction (p := fun u _ => leg (k := k) i x * u ∈ degreeLE k g n (d + 1))
      ?_ ?_ (fun u v _ _ hu hv => ?_) (fun r u _ hu => ?_) hu
    · rintro _ ⟨L, hL, rfl⟩
      refine Submodule.subset_span ⟨L ++ [(i, x)], by simpa using hL, ?_⟩
      rw [monomial_append, monomial_cons, monomial_nil, one_mul]
    · rw [mul_zero]; exact zero_mem _
    · rw [mul_add]; exact add_mem hu hv
    · rw [mul_smul_comm]; exact Submodule.smul_mem _ r hu
  | add z w hz hw => rw [map_add, add_mul]; exact add_mem hz hw

/-- **The degree in the legs.**  For every Lie algebra `g` over a commutative ring the combinations
of products of at most `d` elements of `g` in the legs of `U(g)^{⊗n}` are the term of degree `d` of
the official PBW filtration, of the enveloping algebra of the direct sum of `n` copies of `g`. -/
theorem degreeLE_eq_filtration (d : ℕ) : degreeLE k g n d =
    (PBWFiltration.filtration k (⨁ _ : Fin n, g) d).map (powerEquiv k g n).toLinearMap := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.map_le_iff_le_comap.2
    (Submodule.span_le.2 ?_))
  · rintro _ ⟨L, hL, rfl⟩
    refine ⟨_, Submodule.subset_span ⟨(L.map fun p => DirectSum.of (fun _ => g) p.1 p.2).reverse,
      by simpa using hL, rfl⟩, ?_⟩
    simp only [AlgEquiv.toLinearMap_apply, map_list_prod, List.map_reverse, List.map_map, monomial]
    congr 2
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, powerEquiv_ι, legs_of]
  · rintro _ ⟨l, hl, rfl⟩
    change powerEquiv k g n _ ∈ degreeLE k g n d
    induction l generalizing d with
    | nil =>
      rw [List.map_nil, List.prod_nil, map_one]
      exact Submodule.subset_span ⟨[], Nat.zero_le d, monomial_nil⟩
    | cons z l ih =>
      obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := Nat.exists_eq_succ_of_ne_zero (by
        rintro rfl
        simp at hl
        omega)
      rw [List.map_cons, List.prod_cons, map_mul, powerEquiv_ι]
      refine legs_mul_mem z (ih d ?_)
      simpa using hl

end Published2.Links.EnvelopingPowerDegree
