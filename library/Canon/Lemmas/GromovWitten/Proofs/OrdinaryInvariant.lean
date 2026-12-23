/-
The Gromov-Witten invariants of the resolved conifold in ordinary cohomology.
-/
import Canon.Lemmas.ComplementaryLemmas.ChernCharacter.SphereLine
import Canon.Lemmas.GromovWitten.Proofs.VirtualInvariant
import Canon.Lemmas.GromovWitten.VirtualClass.OrdinaryClass

/-!
# The invariants of the resolved conifold in ordinary cohomology

The spaces `H¹(C, f^*(O(-1) ⊕ O(-1)))` form a complex vector bundle over the space of stable maps
`f : C → ℙ¹`.  The value of the virtual class in ordinary cohomology at the Euler class of this
bundle is the number `conifoldInvariant`.

## Main results

* `GromovWitten.FixedMaps.StableMap.SmallObstruction.isComplexOrbibundle_proj`: the bundle.
* `GromovWitten.FixedMaps.isChernClasses_ordinaryRestriction`: its Chern classes.
* `GromovWitten.FixedMaps.conifoldInvariant_eq_ordinaryIntegral`: the value at its Euler class.
-/

open AlgebraicTopology StableMappingClass.Recon StatementNotions.GromovWitten

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] nonzeroSeqAction VirtualClass.scalarAction

/-- **The spaces `H¹(C, f^* O(-1)) ^ ι` form a complex vector bundle** over the small copy of the
space of stable maps `f : C → ℙ¹`. -/
theorem StableMap.SmallObstruction.isComplexOrbibundle_proj {ι : Type} [Fintype ι] {g n d r : ℕ}
    (hd : 0 < d) (w : ι → ℤ) (hr : r = Fintype.card ι * (g + d - 1)) :
    IsComplexOrbibundle (proj (w := w) (g := g) (n := n) hd) r :=
  (ObstructionBundle.isComplexOrbibundle_proj hd hr).of_homeomorph (toSmallModuli g n d).symm
    (ofBundle w).symm (fun a x => (ofBundle w).symm_apply_eq.2 (by
      rw [ofBundle_smul, Homeomorph.apply_symm_apply])) fun x =>
        ((toSmallModuli g n d).symm_apply_apply _).symm

variable {g d r : ℕ} {w : Fin 2 → ℤ} {k : ℕ → MapCohomology g d}

/-- **The Chern classes** of the bundle of the spaces `H¹(C, f^*(O(-1) ⊕ O(-1)))` are the
restrictions of the equivariant ones. -/
theorem isChernClasses_ordinaryRestriction {hd : 0 < d} (hr : r + 2 = 2 * g + 2 * d)
    (hk : IsChernClasses (conifoldObstruction g hd w) r k) :
    IsChernClasses (StableMap.SmallObstruction.proj (w := w) (g := g) (n := 0) hd) r fun j =>
      ordinaryRestriction g d (k j) := by
  refine ComplementaryLemmas.ChernCharacter.isChernClasses_pullback
    (F := atBasic (StableMap.SmallObstruction w g 0 d)) (fun _ _ => rfl) (fun x hx => ?_)
    (StableMap.SmallObstruction.isComplexOrbibundle_proj hd w (by rw [Fintype.card_fin]; omega))
    (fun _ => rfl) hk
  obtain ⟨t, ht⟩ := toOrbitSpace_eq_iff.1 hx
  have h1 : t.1 • x = (0 : ℂ) • x := congrArg Prod.fst ht
  refine smul_left_cancel t.1 (Eq.trans ?_ h1.symm)
  rw [smul_comm, h1, ← mul_smul, mul_zero]

/-- The value of the virtual class at the restriction of the equivariant Euler class of the bundle
of the spaces `H¹(C, f^*(O(-1) ⊕ O(-1)))`. -/
theorem IsOrdinaryVirtualClass.apply_eulerClass {hd : 0 < d} {c₀}
    (h : IsOrdinaryVirtualClass hd c₀) (hr : r + 2 = 2 * g + 2 * d)
    (hk : IsChernClasses (conifoldObstruction g hd w) r k) :
    c₀ (ordinaryRestriction g d (k r)) = conifoldInvariant g d := by
  obtain ⟨c, hc, h⟩ := h
  rw [h, (conifoldInvariant_eq_integral hd hr w).2.2 c k hc hk, LaurentPolynomial.C_apply,
    if_pos rfl]

variable (w) in
/-- **The invariants of the resolved conifold are degrees of an Euler class.**  The bundle of the
spaces `H¹(C, f^*(O(-1) ⊕ O(-1)))` over the space of stable maps `f : C → ℙ¹` of genus `g` and
degree `d > 0` has the virtual dimension `r = 2 g - 2 + 2 d` as its rank.  It has Chern classes `k`
such that every virtual class in ordinary cohomology has the value `conifoldInvariant g d` at the
Euler class `k r`. -/
theorem conifoldInvariant_eq_ordinaryIntegral (hd : 0 < d) (hr : r + 2 = 2 * g + 2 * d) :
    ∃ k, IsChernClasses (StableMap.SmallObstruction.proj (w := w) (g := g) (n := 0) hd) r k ∧
      ∀ c₀, IsOrdinaryVirtualClass hd c₀ → c₀ (k r) = conifoldInvariant g d := by
  obtain ⟨k, hk⟩ := (conifoldInvariant_eq_integral hd hr w).2.1
  exact ⟨_, isChernClasses_ordinaryRestriction hr hk, fun _ h => h.apply_eulerClass hr hk⟩

end GromovWitten.FixedMaps
