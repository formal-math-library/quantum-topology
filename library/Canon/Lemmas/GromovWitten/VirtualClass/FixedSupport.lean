/-
The virtual class of the space of stable maps is carried by the maps that a torus fixes.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.Basic

/-!
# The virtual class is carried by the fixed maps

The value of the virtual class at an equivariant class depends only on the restriction of this class
to the stable maps that the torus fixes.  In particular the classes with support off the fixed maps
have the value zero, so that a chart of the space away from the fixed maps puts no condition on the
virtual class.

## Main results

* `GromovWitten.FixedMaps.IsVirtualClass.apply_eq_zero`
* `GromovWitten.FixedMaps.IsVirtualClass.apply_eq_of_subset`
-/

open AlgebraicTopology GromovWitten.TorusKnotBrane Polynomial StableMappingClass.Moduli
  StableMappingClass.Recon
open scoped LaurentPolynomial

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] nonzeroSeqAction

variable {g d : ℕ} {hd : 0 < d} {c : MapCohomology g d →ₗ[ℂ] ℂ[T;T⁻¹]}

/-- **The virtual class is carried by the fixed maps**: its value at a class that vanishes on the
stable maps which the torus fixes is zero. -/
theorem IsVirtualClass.apply_eq_zero (hc : IsVirtualClass hd c) {x : MapCohomology g d}
    (hx : fixedPullback (⟨(↑), continuous_subtype_val⟩ :
      C({m : StableMap.SmallModuli g 0 d // ∀ t : Unit → ℂˣ, t • m = m}, _)) (fun t y => y.2 t) x =
        0) : c x = 0 := by
  have h {a b e} (Γ : FixedGraph g d 0 a b e) : graphPullback hd Γ x = 0 := by
    have h1 := fixedPullback_comp (⟨(↑), continuous_subtype_val⟩ :
      C({m : StableMap.SmallModuli g 0 d // ∀ t : Unit → ℂˣ, t • m = m}, _)) (fun t y => y.2 t)
        ⟨fun y => ⟨graphMap hd Γ y, fun t => smul_graphMap hd Γ t y⟩, by fun_prop⟩ x
    rw [hx, Polynomial.map_zero] at h1
    exact (congrArg (mapAlgHom _) h1).trans (map_zero _)
  have h0 (j : ℕ) : localForm hd j x = 0 := by
    refine Polynomial.funext fun t => (eval_localForm hd j x t).trans ?_
    simp [h, sumFixedGraph]
  have hr : 2 * g + 2 * d - 2 + 2 = 2 * g + 2 * d := by omega
  have h1 := ((isVirtualClass_iff_hasLocalForms hd hr).1 hc).T_mul_eq_sum x
  simp only [h0, smul_zero, Finset.sum_const_zero, map_zero] at h1
  exact (LaurentPolynomial.isUnit_T _).mul_right_eq_zero.1 h1

/-- Equivariant classes that agree on a neighbourhood of the fixed maps have the same value. -/
theorem IsVirtualClass.apply_eq_of_subset (hc : IsVirtualClass hd c)
    {U : SubMulAction (Unit → ℂˣ) (StableMap.SmallModuli g 0 d)}
    (hU : ∀ m : StableMap.SmallModuli g 0 d, (∀ t : Unit → ℂˣ, t • m = m) → m ∈ U)
    {x y : MapCohomology g d} (h : ComplexCohomology.pullback (homotopyQuotientMap id
      (subInclusion U) (subInclusion_smul U)) x = ComplexCohomology.pullback (homotopyQuotientMap id
        (subInclusion U) (subInclusion_smul U)) y) : c x = c y := by
  refine sub_eq_zero.1 ((map_sub c x y).symm.trans (hc.apply_eq_zero ?_))
  have h1 := fixedPullback_pullback (⟨fun m => ⟨m.1, hU m.1 m.2⟩, by fun_prop⟩ :
    C({m : StableMap.SmallModuli g 0 d // ∀ t : Unit → ℂˣ, t • m = m}, U))
      (fun t m => Subtype.ext (m.2 t)) (subInclusion U) (subInclusion_smul U) (x - y)
  exact h1.symm.trans ((congrArg _ ((map_sub _ x y).trans (sub_eq_zero.2 h))).trans (map_zero _))

end GromovWitten.FixedMaps
