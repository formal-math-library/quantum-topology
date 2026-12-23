/-
The integrals over the virtual class that belong to the resolved conifold.
-/
import Canon.Lemmas.GromovWitten.ChernClass.Frames.Main
import Canon.Lemmas.GromovWitten.VirtualClass.Basic
import Canon.Lemmas.GromovWitten.VirtualClass.BundleTopology
import Canon.Lemmas.GromovWitten.VirtualClass.EquivariantObstruction
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionClass

/-!
# The resolved conifold and the virtual class

The stable maps to the zero section of the resolved conifold `O(-1) ⊕ O(-1)` contribute to its
Gromov-Witten invariants an integral over the virtual class of the space of stable maps to the
sphere: that of the Euler class of the bundle of the spaces `H¹(C, f^*(O(-1) ⊕ O(-1)))`.  This is
the number `virtualIntegral`, for every action of the multiplicative group on `O(-1) ⊕ O(-1)`.

## Main definitions

* `GromovWitten.FixedMaps.conifoldObstruction`: the bundle.

## Main results

* `GromovWitten.FixedMaps.isComplexOrbibundle_conifoldObstruction`: it is a vector bundle.
* `GromovWitten.FixedMaps.virtualIntegral_eq_integral`: the integral of its Euler class.
-/

open AlgebraicTopology StableMappingClass.Recon StatementNotions.GromovWitten

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] nonzeroSeqAction VirtualClass.scalarAction

variable {g d r : ℕ}

variable (g) in
/-- The **bundle of the spaces `H¹(C, f^*(O(-1) ⊕ O(-1)))`** over the space of stable maps `f` of
genus `g` and degree `d` to the sphere, as an equivariant bundle: the map of the homotopy quotients.
The multiplicative group acts on the fibres of the two copies of `O(-1)` over `0` with the weights
`w 0` and `w 1`. -/
def conifoldObstruction (hd : 0 < d) (w : Fin 2 → ℤ) :
    C(HomotopyQuotient Unit (StableMap.SmallObstruction w g 0 d),
      HomotopyQuotient Unit (StableMap.SmallModuli g 0 d)) :=
  VirtualClass.quotientProj (StableMap.SmallObstruction.proj hd)
    (StableMap.SmallObstruction.proj_smul hd)

/-- **The spaces `H¹(C, f^*(O(-1) ⊕ O(-1)))` form a complex vector bundle** over the orbifold of
stable maps `f : C → ℙ¹`, and so do their homotopy quotients.  The rank is the virtual dimension. -/
theorem isComplexOrbibundle_conifoldObstruction (hd : 0 < d) (hr : r + 2 = 2 * g + 2 * d)
    (w : Fin 2 → ℤ) : IsComplexOrbibundle (conifoldObstruction g hd w) r :=
  StableMap.SmallObstruction.isComplexOrbibundle_quotientProj hd w (by
    rw [Fintype.card_fin]
    omega)

/-- **The integral over the virtual class.**  The space of stable maps of genus `g` and degree
`d > 0` to the sphere has exactly one virtual class `c`, and the virtual dimension
`r = 2 g - 2 + 2 d`.  The bundle of the spaces `H¹(C, f^*(O(-1) ⊕ O(-1)))` has the rank `r`, and it
has Chern classes `k`.  The integral of its Euler class `k r` over the virtual class is the number
`virtualIntegral`, for every action of the multiplicative group on `O(-1) ⊕ O(-1)`. -/
theorem virtualIntegral_eq_integral (hd : 0 < d) (hr : r + 2 = 2 * g + 2 * d) (w : Fin 2 → ℤ) :
    (∃! c : MapCohomology g d →ₗ[ℂ] _, IsVirtualClass hd c) ∧
      (∃ k, IsChernClasses (conifoldObstruction g hd w) r k) ∧ ∀ c k, IsVirtualClass hd c → IsChernClasses (conifoldObstruction g hd w) r k →
        c (k r) = LaurentPolynomial.C (virtualIntegral 1 g d (w 0) (w 1)) := by
  have := StableMap.continuousSMul hd (g := g) (n := 0)
  have := StableMap.t2Space_stableMaps hd (g := g) (n := 0)
  exact ⟨existsUnique_isVirtualClass hd,
    (isComplexOrbibundle_conifoldObstruction hd hr w).exists_isChernClasses,
    fun c k hc hk => ((isVirtualClass_iff_hasLocalForms hd hr).1 hc).apply_eq_virtualIntegral
      (fun i => w i) fun Γ _ ht => eval_graphPullback_chernClass hd Γ w (by
        rw [Fintype.card_fin]
        omega) hk ht⟩

end GromovWitten.FixedMaps
