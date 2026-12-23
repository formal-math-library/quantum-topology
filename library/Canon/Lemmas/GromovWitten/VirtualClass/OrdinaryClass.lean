/-
The virtual class of the space of stable maps in ordinary cohomology.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.BranchPushforward
import Canon.Lemmas.GromovWitten.VirtualClass.ParameterMultiples
import Canon.Lemmas.GromovWitten.VirtualClass.VirtualDimension

/-!
# The virtual class in ordinary cohomology

A space with an action of the multiplicative group is a part of its homotopy quotient, so its
equivariant classes restrict to ordinary ones.  The virtual class of the space of stable maps takes
values in the localised equivariant cohomology of a point.  This file is about the linear forms on
ordinary cohomology that agree with it.

## Main definitions

* `GromovWitten.FixedMaps.ordinaryRestriction`: the restriction of equivariant classes.
* `GromovWitten.FixedMaps.IsOrdinaryVirtualClass`: the virtual class in ordinary cohomology.

## Main results

* `GromovWitten.FixedMaps.IsOrdinaryVirtualClass.apply_eq`: uniqueness.
* `GromovWitten.FixedMaps.exists_isOrdinaryVirtualClass_iff`: existence, in terms of the equivariant
  virtual class.
* `GromovWitten.FixedMaps.IsOrdinaryVirtualClass.apply_pointClass_eq_finsum`: the virtual class
  counts the stable maps over a general branch divisor.
-/

open AlgebraicTopology GromovWitten.TorusKnotBrane StableMappingClass.Moduli
  StableMappingClass.Recon
open scoped LaurentPolynomial

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] nonzeroSeqAction

variable {g d r : ℕ}

variable (g d) in
/-- The restriction of the equivariant classes of the space of stable maps to ordinary ones. -/
def ordinaryRestriction :
    MapCohomology g d →ₐ[ℂ] ComplexCohomology (StableMap.SmallModuli g 0 d) :=
  ComplexCohomology.pullback (atBasic _)

/-- The restriction is zero at the multiples of the parameter only. -/
theorem ordinaryRestriction_eq_zero_iff (hd : 0 < d) {x : MapCohomology g d} :
    ordinaryRestriction g d x = 0 ↔ ∃ y, y * mapParameter hd = x :=
  have := StableMap.continuousSMul (g := g) (n := 0) hd
  pullback_atBasic_eq_zero_iff

/-- The **virtual class in ordinary cohomology** of the space of stable maps `f : C → ℙ¹` of genus
`g` and degree `d`: a linear form `c₀` on the cohomology of this space, whose value at the
restriction of an equivariant class `x` is the constant coefficient of `c x`.  Here `c` is the
equivariant virtual class (`IsVirtualClass`), the localised Euler class of the obstruction theory of
the maps.

The class that Behrend and Fantechi construct from the obstruction theory on the whole space is such
a form, by the theorem of Graber and Pandharipande on virtual localisation.  Their construction is
not carried out here.  So it is not proved that there is such a form, which means that `c` is zero
below the virtual dimension (`exists_isOrdinaryVirtualClass_iff`).

Any two such forms agree on the restrictions of equivariant classes
(`IsOrdinaryVirtualClass.apply_eq`).  They count the stable maps over a general branch divisor
(`IsOrdinaryVirtualClass.apply_pointClass_eq_finsum`), and their value at the Euler class of the
bundle of the spaces `H¹(C, f^*(O(-1) ⊕ O(-1)))` is the invariant of the resolved conifold
(`IsOrdinaryVirtualClass.apply_eulerClass`). -/
def IsOrdinaryVirtualClass (hd : 0 < d)
    (c₀ : ComplexCohomology (StableMap.SmallModuli g 0 d) →ₗ[ℂ] ℂ) : Prop :=
  ∃ c : MapCohomology g d →ₗ[ℂ] ℂ[T;T⁻¹], IsVirtualClass hd c ∧
    ∀ x, c₀ (ordinaryRestriction g d x) = (c x).coeff 0

variable {hd : 0 < d} {c : MapCohomology g d →ₗ[ℂ] ℂ[T;T⁻¹]}
  {c₀ c₁ : ComplexCohomology (StableMap.SmallModuli g 0 d) →ₗ[ℂ] ℂ}

/-- The values at the restrictions of equivariant classes. -/
theorem IsOrdinaryVirtualClass.apply (h : IsOrdinaryVirtualClass hd c₀) (hc : IsVirtualClass hd c)
    (x : MapCohomology g d) : c₀ (ordinaryRestriction g d x) = (c x).coeff 0 := by
  obtain ⟨c', hc', h⟩ := h
  rw [h, (existsUnique_isVirtualClass hd).unique hc hc']

/-- **Uniqueness**: the virtual class in ordinary cohomology is determined on the restrictions of
equivariant classes. -/
theorem IsOrdinaryVirtualClass.apply_eq (h : IsOrdinaryVirtualClass hd c₀)
    (h' : IsOrdinaryVirtualClass hd c₁) (x : MapCohomology g d) :
    c₀ (ordinaryRestriction g d x) = c₁ (ordinaryRestriction g d x) := by
  obtain ⟨c, hc, h1⟩ := h
  rw [h1, h'.apply hc]

/-- The value of the virtual class at a class of degree `k` has only the power `k / 2 - r` of the
parameter. -/
theorem IsVirtualClass.coeff_eq_zero (h : IsVirtualClass hd c) (hr : r + 2 = 2 * g + 2 * d) {k : ℕ}
    {x : MapCohomology g d} (hx : IsPureDegree k x) {n : ℤ} (hn : (k : ℤ) ≠ 2 * (n + r)) :
    (c x).coeff n = 0 := by
  obtain hk | hk := Nat.even_or_odd' k |>.choose_spec
  · rw [hk] at hx
    obtain ⟨q, hq⟩ := h.exists_eq_C_mul_T_sub hr hx
    rw [hq, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_of_ne (by omega)]
  · rw [h.eq_zero_of_odd_degree ⟨_, hk⟩ hx]
    rfl

/-- **The degree**: the virtual class in ordinary cohomology is zero off the degree `2 r`, for the
virtual dimension `r = 2 g - 2 + 2 d`. -/
theorem IsOrdinaryVirtualClass.apply_eq_zero (h : IsOrdinaryVirtualClass hd c₀)
    (hr : r + 2 = 2 * g + 2 * d) {k : ℕ} (hk : k ≠ 2 * r) {x : MapCohomology g d}
    (hx : IsPureDegree k x) : c₀ (ordinaryRestriction g d x) = 0 := by
  obtain ⟨c, hc, h⟩ := h
  rw [h, hc.coeff_eq_zero hr hx (by omega)]

/-- **Existence**: there is a virtual class in ordinary cohomology exactly when the equivariant one
is zero below the virtual dimension. -/
theorem exists_isOrdinaryVirtualClass_iff (hr : r + 2 = 2 * g + 2 * d) (hc : IsVirtualClass hd c) :
    (∃ c₀, IsOrdinaryVirtualClass (g := g) hd c₀) ↔
      ∀ k < r, ∀ x : MapCohomology g d, IsPureDegree (2 * k) x → c x = 0 := by
  constructor
  · rintro ⟨c₀, h⟩ k hk x hx
    obtain ⟨q, hq⟩ := hc.exists_eq_C_mul_T_sub hr hx
    have h1 (n : ℕ) : c (x * mapParameter hd ^ n) = LaurentPolynomial.T n * c x := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ← mul_assoc, hc.1, ih, ← mul_assoc, ← LaurentPolynomial.T_add, add_comm,
          Nat.cast_succ]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hk
    have h2 : ordinaryRestriction g d (x * mapParameter hd ^ (n + 1)) = 0 :=
      (ordinaryRestriction_eq_zero_iff hd).2 ⟨x * mapParameter hd ^ n, by rw [pow_succ, mul_assoc]⟩
    have h3 := h.apply hc (x * mapParameter hd ^ (n + 1))
    rw [h2, map_zero, h1, hq, mul_left_comm, ← LaurentPolynomial.T_add,
      ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single] at h3
    have h4 : ((n + 1 : ℕ) : ℤ) + (k - (k + n + 1 : ℕ)) = 0 := by push_cast; ring
    rw [h4, Finsupp.single_eq_same] at h3
    rw [hq, ← h3, map_zero, zero_mul]
  · intro h
    let φ : MapCohomology g d →ₗ[ℂ] ℂ :=
      { toFun x := (c x).coeff 0
        map_add' x y := by rw [map_add]; rfl
        map_smul' a x := by rw [map_smul]; rfl }
    have h0 : φ ∘ₗ LinearMap.mulRight ℂ (mapParameter hd) = 0 :=
      DirectSum.linearMap_ext ℂ fun n => LinearMap.ext fun a => by
        change (c (ComplexCohomology.of n a * mapParameter hd)).coeff 0 = 0
        obtain hn | hn := eq_or_ne (n + 2) (2 * r)
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ r by omega)
          obtain rfl : n = 2 * k := by omega
          rw [hc.1, h k (by omega) _ ⟨a, rfl⟩, mul_zero]
          rfl
        · exact hc.coeff_eq_zero hr ⟨_, of_mul_of_eq a _⟩ (by omega)
    have hφ : φ ∈ (LinearMap.ker (ordinaryRestriction g d).toLinearMap).dualAnnihilator := by
      refine (Submodule.mem_dualAnnihilator _).2 fun x hx => ?_
      obtain ⟨y, rfl⟩ := (ordinaryRestriction_eq_zero_iff hd).1 hx
      exact LinearMap.congr_fun h0 y
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hφ
    obtain ⟨c₀, h0⟩ := hφ
    exact ⟨c₀, c, hc, fun x => LinearMap.congr_fun h0 x⟩

/-- **The virtual class counts the stable maps over a general branch divisor.**  Its value at the
pull-back of the class of a point in the projective space of branch divisors is the number of stable
maps with any `r` different branch points, one over the number of automorphisms for each. -/
theorem IsOrdinaryVirtualClass.apply_pointClass_eq_finsum (h : IsOrdinaryVirtualClass hd c₀)
    (hr : r + 2 = 2 * g + 2 * d) (j : Fin (r + 1)) {B : Multiset (OnePoint ℂ)} (hB : B.Nodup)
    (hc : B.card = r) : c₀ (ComplexCohomology.pullback (branchMap hd hr)
      (ComplexCohomology.pullback (atBasic _) (pointClass j))) =
        ∑ᶠ x ∈ {x : StableMap.Moduli g 0 d | x.branchPoints = B}, (x.cardAut : ℂ)⁻¹ := by
  obtain ⟨c, hv, h⟩ := h
  have h1 := h (ComplexCohomology.pullback (homotopyQuotientMap id (branchMap hd hr)
    (branchMap_smul hd hr)) (pointClass j))
  rw [hv.apply_pointClass_eq_finsum j hB hc, LaurentPolynomial.C_apply, if_pos rfl] at h1
  rw [← h1]
  exact congrArg c₀ ((singularCohomologyRingMap_map ..).trans (singularCohomologyRingMap_map ℂ
    (homotopyQuotientMap id (branchMap hd hr) (branchMap_smul hd hr)) (atBasic _) _).symm)

end GromovWitten.FixedMaps
