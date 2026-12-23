/-
The virtual class of the space of stable maps to the resolved conifold.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.ConifoldVirtual
import Canon.Lemmas.GromovWitten.VirtualClass.OrdinaryClass

/-!
# The virtual class of the stable maps to the resolved conifold

The stable maps to the resolved conifold `O(-1) ⊕ O(-1)` are the stable maps `f : C → ℙ¹`, with the
spaces `H¹(C, f^*(O(-1) ⊕ O(-1)))` as further obstructions.  So their virtual class is the cap
product of the virtual class of the space of stable maps to the sphere with the Euler class of the
bundle of these spaces.  The rank of this bundle is the virtual dimension.  So the cap product is an
equivariant class of dimension zero, it has no poles, and it comes from ordinary homology.

## Main results

* `GromovWitten.FixedMaps.IsVirtualClass.exists_capProduct`: cap products of the virtual class with
  classes whose degree is the virtual dimension.
* `GromovWitten.FixedMaps.exists_conifoldClass`: the virtual class of the stable maps to the
  resolved conifold, in ordinary homology.
-/

open AlgebraicTopology StableMappingClass.Moduli StableMappingClass.Recon
  StatementNotions.GromovWitten
open scoped LaurentPolynomial

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] nonzeroSeqAction VirtualClass.scalarAction

variable {g d r : ℕ} {hd : 0 < d} {c : MapCohomology g d →ₗ[ℂ] ℂ[T;T⁻¹]}

/-- **Cap products with the virtual class are classes of the whole space** in ordinary homology when
their dimension is zero: let `e` be an equivariant class whose degree is the virtual dimension.
Then the constant coefficient of `c (x * e)` depends only on the restriction of `x` to the space of
stable maps. -/
theorem IsVirtualClass.exists_capProduct (hc : IsVirtualClass hd c) (hr : r + 2 = 2 * g + 2 * d)
    {e : MapCohomology g d} (he : IsPureDegree (2 * r) e) :
    ∃ c₀ : ComplexCohomology (StableMap.SmallModuli g 0 d) →ₗ[ℂ] ℂ,
      ∀ x, c₀ (ordinaryRestriction g d x) = (c (x * e)).coeff 0 := by
  let φ : MapCohomology g d →ₗ[ℂ] ℂ :=
    { toFun x := (c (x * e)).coeff 0
      map_add' x y := by rw [add_mul, map_add]; rfl
      map_smul' a x := by rw [smul_mul_assoc, map_smul]; rfl }
  have h0 : φ ∘ₗ LinearMap.mulRight ℂ (mapParameter hd) = 0 :=
    DirectSum.linearMap_ext ℂ fun n => LinearMap.ext fun a => by
      change (c (ComplexCohomology.of n a * mapParameter hd * e)).coeff 0 = 0
      have h1 : IsPureDegree (n + 2 + 2 * r) (ComplexCohomology.of n a * mapParameter hd * e) :=
        .mul ⟨_, of_mul_of_eq a _⟩ he
      exact hc.coeff_eq_zero hr h1 (by omega)
  have hφ : φ ∈ (LinearMap.ker (ordinaryRestriction g d).toLinearMap).dualAnnihilator := by
    refine (Submodule.mem_dualAnnihilator _).2 fun x hx => ?_
    obtain ⟨y, rfl⟩ := (ordinaryRestriction_eq_zero_iff hd).1 hx
    exact LinearMap.congr_fun h0 y
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hφ
  obtain ⟨c₀, h⟩ := hφ
  exact ⟨c₀, fun x => LinearMap.congr_fun h x⟩

/-- **The virtual class of the space of stable maps to the resolved conifold** is a class `c₀` of
dimension zero on the whole space of stable maps, in ordinary homology: the cap product of the
virtual class `c` with the Euler class `k r` of the bundle of the spaces
`H¹(C, f^*(O(-1) ⊕ O(-1)))`.  Its degree is the number `virtualIntegral`. -/
theorem exists_conifoldClass (hr : r + 2 = 2 * g + 2 * d) {w : Fin 2 → ℤ}
    {k : ℕ → MapCohomology g d} (hc : IsVirtualClass hd c)
    (hk : IsChernClasses (conifoldObstruction g hd w) r k) :
    ∃ c₀ : ComplexCohomology (StableMap.SmallModuli g 0 d) →ₗ[ℂ] ℂ,
      (∀ x, c₀ (ordinaryRestriction g d x) = (c (x * k r)).coeff 0) ∧
        c₀ 1 = virtualIntegral 1 g d (w 0) (w 1) := by
  obtain ⟨c₀, h⟩ := hc.exists_capProduct hr (hk.2.2.2.1 r)
  refine ⟨c₀, h, ?_⟩
  rw [← map_one (ordinaryRestriction g d), h, one_mul,
    (virtualIntegral_eq_integral hd hr w).2.2 c k hc hk, LaurentPolynomial.C_apply, if_pos rfl]

end GromovWitten.FixedMaps
