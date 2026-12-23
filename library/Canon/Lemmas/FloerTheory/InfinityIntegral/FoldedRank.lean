/-
The folded complex of one tower over a field has one class.
-/
import Canon.Lemmas.HeegaardFloer.FoldedInfinity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The folded homology of one tower

Folding forgets the levels, so it turns the action of `U` on `CF^∞` into the identity.  When `HF^∞`
over a field is the module of Laurent polynomials, every class times a power of `U` is a polynomial
times the class of one, so every folded cycle is a multiple of the fold of that one up to a
boundary, and this fold is no boundary.  So the folded homology has dimension one.

## Main results

* `FloerTheory.finrank_ker_folded_of_equiv_laurent`: the folded homology of one
  tower has dimension one.
-/

open scoped Polynomial LaurentPolynomial
open Polynomial Module HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis
  FloerAnalysis.GradedTower FloerAnalysis.PolynomialHomology FloerAnalysis.FlavourLevels

noncomputable section

namespace FloerTheory

variable {R : Type*} [CommRing R] {G : Type*} [Finite G] {c : G → G → ℤ → R} {M : G → ℤ}

omit [Finite G] in
/-- `U` does not change the fold. -/
theorem fold_lowerLevel (v : G × Flavour.infinity.levels →₀ R) :
    Finsupp.lmapDomain R R Prod.fst (lowerLevel R G Flavour.infinity.levels v) =
      Finsupp.lmapDomain R R (Prod.fst : G × Flavour.infinity.levels → G) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single x r =>
    simp only [lowerLevel, Finsupp.linearCombination_single]
    rw [dif_pos (show (x.2 : ℤ) - 1 ∈ Flavour.infinity.levels from trivial)]
    simp

omit [Finite G] in
/-- A polynomial in `U` multiplies the fold by its value at one. -/
theorem fold_aeval (P : R[X]) (v : G × Flavour.infinity.levels →₀ R) :
    Finsupp.lmapDomain R R Prod.fst (aeval (lowerLevel R G Flavour.infinity.levels) P v) =
      P.eval 1 • Finsupp.lmapDomain R R (Prod.fst : G × Flavour.infinity.levels → G) v := by
  induction P using Polynomial.induction_on generalizing v with
  | C r => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, eval_add, add_smul]
  | monomial n r ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, Module.End.mul_apply, ih, fold_lowerLevel]
    simp

/-- The fold of a cycle of the class `P • [z]` is `P(1)` times that of `z` up to a boundary. -/
theorem fold_sub_mem_range (H : IsGradedBy c M) {z w : G × Flavour.infinity.levels →₀ R}
    {hz : levelDifferential c Flavour.infinity.levels z = 0}
    {hw : levelDifferential c Flavour.infinity.levels w = 0} {P Q : R[X]}
    (h : P • cycleClass (H.commute Flavour.infinity) w hw =
      Q • cycleClass (H.commute Flavour.infinity) z hz) :
    P.eval 1 • Finsupp.lmapDomain R R Prod.fst w -
        Q.eval 1 • Finsupp.lmapDomain R R (Prod.fst : G × Flavour.infinity.levels → G) z ∈
      LinearMap.range (foldedDifferential c) := by
  have hC := H.commute (R := R) Flavour.infinity
  have hcyc : ∀ (P : R[X]) (v : G × Flavour.infinity.levels →₀ R),
      levelDifferential c Flavour.infinity.levels v = 0 →
      levelDifferential c Flavour.infinity.levels
        (aeval (lowerLevel R G Flavour.infinity.levels) P v) = 0 := fun P v hv => by
    rw [← Module.End.mul_apply, ← (aeval_commute hC P).eq, Module.End.mul_apply, hv, map_zero]
  have hsmul : ∀ (P : R[X]) (v : G × Flavour.infinity.levels →₀ R)
      (hv : levelDifferential c Flavour.infinity.levels v = 0),
      P • cycleClass hC v hv = cycleClass hC _ (hcyc P v hv) := fun P v hv =>
    congrArg Submodule.Quotient.mk (Subtype.ext ((Module.AEval'.of _).symm.injective (by
      simp [Module.AEval'.of])))
  rw [hsmul, hsmul, ← sub_eq_zero] at h
  have h' : cycleClass hC (aeval (lowerLevel R G Flavour.infinity.levels) P w -
      aeval (lowerLevel R G Flavour.infinity.levels) Q z)
      (by rw [map_sub, hcyc P w hw, hcyc Q z hz, sub_zero]) = 0 := by
    rw [← h]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (by simp))
  obtain ⟨u, hu⟩ := (cycleClass_eq_zero hC).1 h'
  refine ⟨Finsupp.lmapDomain R R Prod.fst u, ?_⟩
  rw [← mapDomain_fst_levelDifferential H, hu, map_sub, fold_aeval, fold_aeval]

/-- **One tower folds to one class**: if `HF^∞` over a field is the module of Laurent polynomials,
the folded homology has dimension one. -/
theorem finrank_ker_folded_of_equiv_laurent {K : Type*} [Field K] {c : G → G → ℤ → K}
    (H : IsGradedBy c M)
    (hsq : ∀ v, foldedDifferential c (foldedDifferential c v) = 0)
    (e : levelHomology c Flavour.infinity.levels ≃ₗ[K[X]] K[T;T⁻¹]) :
    finrank K (LinearMap.ker (foldedDifferential c)) =
      finrank K (LinearMap.range (foldedDifferential c)) + 1 := by
  classical
  have := Fintype.ofFinite G
  have hC := H.commute (R := K) Flavour.infinity
  obtain ⟨z, hz, hze⟩ := exists_cycleClass_eq hC (e.symm 1)
  set v₀ := Finsupp.lmapDomain K K (Prod.fst : G × Flavour.infinity.levels → G) z
  have hv₀ : foldedDifferential c v₀ = 0 := by
    rw [← mapDomain_fst_levelDifferential H, hz, map_zero]
  -- every folded cycle is a multiple of `v₀` up to a boundary
  have hpart : ∀ (k : ℤ) w, w ∈ Finsupp.supported K K {x | 2 ∣ k - M x} →
      foldedDifferential c w = 0 → w ∈ LinearMap.range (foldedDifferential c) ⊔ K ∙ v₀ := by
    intro k w hk hw
    obtain ⟨n, P, hP⟩ := LaurentPolynomial.exists_T_pow
      (e (cycleClass hC (liftDegree M k w) (differential_lift H hk hw)))
    have h : (X ^ n : K[X]) • cycleClass hC (liftDegree M k w) (differential_lift H hk hw) =
        P • cycleClass hC z hz := by
      refine e.injective ?_
      erw [map_smul, map_smul, hze, e.apply_symm_apply]
      rw [Algebra.smul_def, Algebra.smul_def,
        LaurentPolynomial.algebraMap_eq_toLaurent, toLaurent_X_pow, mul_one,
        LaurentPolynomial.algebraMap_eq_toLaurent, hP, mul_comm]
    have hmem := fold_sub_mem_range H h
    rw [eval_pow, eval_X, one_pow, one_smul, fold_lift] at hmem
    rw [show w = w - P.eval 1 • v₀ + P.eval 1 • v₀ by abel]
    exact add_mem (Submodule.mem_sup_left hmem)
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v₀)))
  have hker : LinearMap.ker (foldedDifferential c) =
      LinearMap.range (foldedDifferential c) ⊔ K ∙ v₀ := by
    refine le_antisymm (fun w hw => ?_) (sup_le ?_ ?_)
    · rw [LinearMap.mem_ker] at hw
      rw [← Finsupp.filter_add_filter_not w fun x => 2 ∣ (0 : ℤ) - M x]
      refine add_mem (hpart 0 _ ((Finsupp.mem_supported' K _).2 fun x hx =>
          Finsupp.filter_apply_neg _ _ hx) ?_) (hpart 1 _
          ((Finsupp.mem_supported' K _).2 fun x hx =>
          Finsupp.filter_apply_neg _ _ fun h => hx (show (2 : ℤ) ∣ 1 - M x by omega)) ?_)
      · rw [folded_filter H, hw, Finsupp.filter_zero]
      · rw [show (w.filter fun x => ¬(2 : ℤ) ∣ 0 - M x) = w.filter fun x => 2 ∣ 1 - M x by
          ext x
          simp only [Finsupp.filter_apply]
          split_ifs <;> first | rfl | omega, folded_filter H, hw, Finsupp.filter_zero]
    · exact LinearMap.range_le_ker_iff.2 (LinearMap.ext hsq)
    · exact (Submodule.span_singleton_le_iff_mem _ _).2 hv₀
  -- and `v₀` is no boundary
  have hne : v₀ ∉ LinearMap.range (foldedDifferential c) := fun hr => by
    have hall : ∀ w, foldedDifferential c w = 0 → w ∈ LinearMap.range (foldedDifferential c) :=
      fun w hw => by
        have hle : LinearMap.range (foldedDifferential c) ⊔ K ∙ v₀ ≤
            LinearMap.range (foldedDifferential c) :=
          sup_le le_rfl ((Submodule.span_singleton_le_iff_mem _ _).2 hr)
        exact hle (hker.le hw)
    have h1 : e.symm 1 = 0 := by
      obtain ⟨s, y, hy, hsum⟩ := exists_sum_homogeneous hC (H.lowersByOne _) (e.symm 1)
      rw [← hsum]
      refine Finset.sum_eq_zero fun k _ => ?_
      obtain ⟨u, hu, hus, huy⟩ := exists_of_mem_piece hC (hy k)
      rw [← huy]
      obtain ⟨a, ha⟩ := hall _
        (show foldedDifferential c (Finsupp.lmapDomain K K Prod.fst u) = 0 by
          rw [← mapDomain_fst_levelDifferential H, hu, map_zero])
      have ha' := congrArg (fun w : G →₀ K => w.filter fun x => (2 : ℤ) ∣ k - M x) ha
      rw [(Finsupp.filter_eq_self_iff (fun x => (2 : ℤ) ∣ k - M x)
        (Finsupp.lmapDomain K K _ u)).2 fun x hx =>
        fold_mem hus (Finsupp.mem_support_iff.2 hx)] at ha'
      have e₁ := folded_filter H (k + 1) a
      rw [add_sub_cancel_right, ha'] at e₁
      refine (cycleClass_eq_zero hC).2
        ⟨liftDegree M (k + 1) (a.filter fun x => 2 ∣ k + 1 - M x), eq_of_fold_eq ?_ hus ?_⟩
      · have := differential_mem H (lift_mem (M := M) (k := k + 1)
          ((Finsupp.mem_supported' K (a.filter fun x => (2 : ℤ) ∣ k + 1 - M x)).2
            fun x hx => Finsupp.filter_apply_neg _ _ hx))
        rwa [add_sub_cancel_right] at this
      · rw [mapDomain_fst_levelDifferential H, fold_lift, e₁]
    exact one_ne_zero (α := K[T;T⁻¹]) (by rw [← e.apply_symm_apply 1, h1, map_zero])
  have hv : v₀ ≠ 0 := fun h => hne (h ▸ zero_mem _)
  have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (foldedDifferential c))
    (K ∙ v₀)
  rw [← hker, finrank_span_singleton hv,
    disjoint_iff.1 ((Submodule.disjoint_span_singleton' hv).2 hne), finrank_bot, add_zero] at this
  exact this

end FloerTheory

end
