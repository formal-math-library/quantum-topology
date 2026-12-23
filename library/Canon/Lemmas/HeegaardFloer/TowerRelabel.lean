/-
The bottom of a tower under a bijection of the generators.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.HomologyExact
import Canon.Lemmas.HeegaardFloer.GradedTower

/-!
# Relabelling the generators of a tower

A bijection of generators that carries coefficients and degrees is an isomorphism of the complexes
of all flavours, compatible with `π`, so the bottom of the tower is the same.

## Main results

* `FloerAnalysis.GradedTower.isLevelTowerBottom_equiv_iff`: the bottom is kept.
-/

open scoped Polynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology
  FloerAnalysis.PolynomialHomology

noncomputable section

namespace FloerAnalysis

namespace GradedTower

variable {R : Type*} [CommRing R] {G G' : Type*} {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R}
  {M : G → ℤ} {M' : G' → ℤ}

/-- The relabelling commutes with the differentials. -/
theorem levelDifferential_domLCongr (E : G ≃ G') (hc : ∀ x y n, c' (E x) (E y) n = c x y n)
    (L : Set ℤ) (v : G × L →₀ R) :
    levelDifferential c' L (Finsupp.domLCongr (R := R) (M := R) (E.prodCongr (Equiv.refl L)) v) =
      Finsupp.domLCongr (R := R) (M := R) (E.prodCongr (Equiv.refl L))
        (levelDifferential c L v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    simp only [levelDifferential, Finsupp.linearCombination_single, map_smul,
      Finsupp.domLCongr_single]
    congr 1
    refine Eq.symm (((Finsupp.domLCongr (E.prodCongr (Equiv.refl L))
      (R := R) (M := R)).toAddEquiv.map_finsum _).trans ?_)
    conv_rhs => rw [← finsum_comp_equiv (E.prodCongr (Equiv.refl L))]
    simp [hc]

variable [Finite G] [Finite G']

/-- The degrees that compete for the bottom of a tower still do so after relabelling. -/
theorem towerDegrees_subset_of_equiv (E : G ≃ G') (hc : ∀ x y n, c' (E x) (E y) n = c x y n)
    (hM : ∀ x, M' (E x) = M x) (H : IsGradedBy c M) (H' : IsGradedBy c' M') (a : ℚ) :
    {q : ℚ | ∃ (k : ℤ) (g : levelHomology c Flavour.plus.levels),
      g ∈ levelPlusPiece c M k ∧ g ∈ levelInfinityImage c ∧
        (∀ r : R, r ≠ 0 → C r • g ≠ 0) ∧ q = k + a} ⊆
    {q : ℚ | ∃ (k : ℤ) (g : levelHomology c' Flavour.plus.levels),
      g ∈ levelPlusPiece c' M' k ∧ g ∈ levelInfinityImage c' ∧
        (∀ r : R, r ≠ 0 → C r • g ≠ 0) ∧ q = k + a} := by
  rintro q ⟨k, g, hg, hi, hne, rfl⟩
  obtain ⟨h, hh, hhg⟩ := exists_mem_infinityPiece H hg hi
  obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece (H.commute Flavour.infinity) hh
  obtain rfl := (mapsToPlus_iff H v hv g).1 hhg
  set Ψ : (G × Flavour.plus.levels →₀ R) ≃ₗ[R] (G' × Flavour.plus.levels →₀ R) :=
    Finsupp.domLCongr (E.prodCongr (Equiv.refl _)) with hΨ
  set v' : G' × Flavour.infinity.levels →₀ R :=
    Finsupp.domLCongr (R := R) (M := R) (E.prodCongr (Equiv.refl _)) v with hv'def
  have hv' : levelDifferential c' Flavour.infinity.levels v' = 0 := by
    rw [hv'def, levelDifferential_domLCongr E hc, hv, map_zero]
  have hproj : plusProjection R G' v' = Ψ (plusProjection R G v) :=
    Finsupp.ext fun ⟨y, i⟩ => by
      obtain ⟨x, rfl⟩ := E.surjective y
      rw [projection_apply, hΨ, hv'def]
      simp [Finsupp.domLCongr_apply, Finsupp.equivMapDomain_apply, projection_apply]
  have hw' : levelDifferential c' Flavour.plus.levels (plusProjection R G' v') = 0 := by
    rw [← projection_differential H', hv', map_zero]
  refine ⟨k, cycleClass (H'.commute Flavour.plus) (plusProjection R G' v') hw', ?_,
    Submodule.subset_span ⟨_, (mapsToPlus_iff H' v' hv' _).2 rfl⟩, fun r hr h0 => hne r hr ?_, rfl⟩
  · refine cycleClass_mem_piece (H'.commute Flavour.plus)
      ((Finsupp.mem_supported' R _).2 fun ⟨y, i⟩ hp => ?_)
    obtain ⟨x, rfl⟩ := E.surjective y
    rw [projection_apply, hv'def]
    simp only [Finsupp.domLCongr_apply]
    exact (Finsupp.mem_supported' R _).1 hs _ fun e => hp (by simpa [levelDegree, hM] using e)
  · have h1 := (cycleClass_eq_zero (H'.commute Flavour.plus)).1
      ((C_smul_cycleClass (H'.commute Flavour.plus) r _ hw').symm.trans h0)
    obtain ⟨u, hu⟩ := h1
    refine (C_smul_cycleClass (H.commute Flavour.plus) r _ _).trans
      ((cycleClass_eq_zero (H.commute Flavour.plus)).2 ?_)
    refine ⟨Ψ.symm u, Ψ.injective ?_⟩
    rw [hΨ, ← levelDifferential_domLCongr E hc, ← hΨ, Ψ.apply_symm_apply, hu, map_smul, hproj]

/-- **A bijection of generators keeps the bottom of the tower.** -/
theorem isLevelTowerBottom_equiv_iff (E : G ≃ G') (hc : ∀ x y n, c' (E x) (E y) n = c x y n)
    (hM : ∀ x, M' (E x) = M x) (H : IsGradedBy c M) (H' : IsGradedBy c' M') (a d : ℚ) :
    IsLevelTowerBottom c' M' a d ↔ IsLevelTowerBottom c M a d := by
  unfold IsLevelTowerBottom IsLeastFreeDegree
  rw [Set.Subset.antisymm (towerDegrees_subset_of_equiv E.symm
    (fun x y n => by rw [← hc, E.apply_symm_apply, E.apply_symm_apply])
    (fun x => by rw [← hM, E.apply_symm_apply]) H' H a)
    (towerDegrees_subset_of_equiv E hc hM H H' a)]

end GradedTower

end FloerAnalysis

end
