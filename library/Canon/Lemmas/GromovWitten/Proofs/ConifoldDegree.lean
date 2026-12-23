/-
The Gromov-Witten invariants of the resolved conifold and the virtual fundamental class.
-/
import Canon.Lemmas.GromovWitten.BehrendFantechi.VirtualClass
import Canon.Lemmas.GromovWitten.ChernClass.Frames.EulerClass
import Canon.Lemmas.GromovWitten.Proofs.VirtualInvariant

/-!
# The invariants of the resolved conifold as degrees

The number `conifoldInvariant` is the degree of the Euler class of `R¹π_* f^*(O(-1) ⊕ O(-1))` capped
with the virtual fundamental class of the space of stable maps `f` to the line.

## Main results

* `GromovWitten.FixedMaps.conifoldInvariant_eq_degree_cap`
* `GromovWitten.FixedMaps.gwInvariant_eq_degree_cap`
-/

open StableMappingClass.Recon StatementNotions.GromovWitten

namespace GromovWitten.FixedMaps

open EquivariantHomology

attribute [local instance] nonzeroSeqAction VirtualClass.scalarAction

variable {g d r : ℕ}

/-- **The Gromov–Witten invariants of the resolved conifold.**  Let `M` be the space of stable maps
`f` of genus `g` and degree `d > 0` to the line.  The number `conifoldInvariant g d` is the degree
of the Euler class of `R¹π_* f^*(O(-1) ⊕ O(-1))` capped with the virtual fundamental class of `M` in
the localised equivariant homology, which Behrend and Fantechi build from the perfect obstruction
theory of the maps.

There is exactly one virtual fundamental class `v`, and the bundle has an Euler class `e`.  The rank
`r = 2 g - 2 + 2 d` of the bundle (`isComplexOrbibundle_conifoldObstruction`) is the virtual
dimension of `M`, so the equivariant degree of `e ∩ v` is a constant.  It is the same for every
action of the multiplicative group on `O(-1) ⊕ O(-1)`, with any weights `w`.  The points of the
bundle are the algebraic stable maps `φ : C → ℙ¹` with two elements of `H¹(C, φ^* O(-1))`
(`StableMap.ObstructionBundle.exists_ofClasses_eq`). -/
theorem conifoldInvariant_eq_degree_cap (hd : 0 < d) (hr : r + 2 = 2 * g + 2 * d)
    (w : Fin 2 → ℤ) :
    (∃! v : EquivariantHomology (StableMap.SmallModuli g 0 d), IsVirtualFundamentalClass hd v) ∧
      (∃ e, IsEulerClass (conifoldObstruction g hd w) r e) ∧
        ∀ v e, IsVirtualFundamentalClass hd v → IsEulerClass (conifoldObstruction g hd w) r e →
          (cap e v).degree = LaurentPolynomial.C (conifoldInvariant g d : ℂ) := by
  obtain ⟨-, ⟨k, hk⟩, h⟩ := conifoldInvariant_eq_integral (g := g) hd hr w
  refine ⟨existsUnique_isVirtualFundamentalClass hd, ⟨_, k, hk, rfl⟩, ?_⟩
  rintro v _ hv ⟨k, hk, rfl⟩
  exact (degree_cap _ _).trans (h v.1 k ((isVirtualFundamentalClass_iff hd).1 hv) hk)

/-- **The equivariant invariants** of the resolved conifold are the same degrees. -/
theorem gwInvariant_eq_degree_cap (hd : 0 < d) (hr : r + 2 = 2 * g + 2 * d) {w : Fin 2 → ℤ} {v}
    (hv : IsVirtualFundamentalClass hd v) {e} (he : IsEulerClass (conifoldObstruction g hd w) r e) :
    ∃ N : ℚ, resolvedConifold.gwInvariant g (conifoldClass d) = N ∧
      (cap e v).degree = LaurentPolynomial.C (N : ℂ) :=
  ⟨_, gwInvariant_eq_conifoldInvariant g hd,
    (conifoldInvariant_eq_degree_cap hd hr w).2.2 v e hv he⟩

end GromovWitten.FixedMaps
