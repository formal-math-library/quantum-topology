import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Wind.Proofs.SquarePeriodic
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Wind.Proofs.TripleRankOne

/-!
# The least jumps

In a pointed triple of a two-handle Cramer's rule for both of the first two families writes the
determinant times the last circle of the third family as an integral combination of theirs, so a
periodic domain has the determinant as jump there.  The least jump at that circle then divides it,
and the jump of the least domain at the last circle of the second family divides the determinant
of the first and third families, whose absolute value is the order of the homology of the middle
manifold: so this many consecutive turns take every residue modulo it.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_periodic_det`: the domain of jump
  the determinant.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.least_jump_dvd_det`: the divisibility. -/

open scoped Manifold Matrix

open Set Function Module HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerTheory.AbsoluteGrading FloerTheory.GradingAgreement
  FurtherProofs.DInvariant.FloerTheory.GradingAgreement Bruschlinsky Matrix

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {z : S} {x y v : SymmetricProductSpace S d}

/-- **A domain whose jump is the determinant.** -/
theorem exists_periodic_det (hT : IsPointedTriple a b c z) (hd : 0 < d)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
    (hab : (intersectionMatrix a b).det ≠ 0) (l : Fin d) :
    ∃ (P : S → ℤ) (ja jb jc : Fin d → ℤ),
      HasPeriodicBoundary a b c z P ja jb jc ∧ jc l = (intersectionMatrix a b).det := by
  classical
  obtain ⟨-, ha, hb, hc, tab, tac, tbc, -⟩ := id hT
  have := hT.1.compactSpace
  have hab' : (Matrix.of fun i j => algebraicIntersection (a i) (b j)).det ≠ 0 := hab
  choose ua hua hua0 using fun i => exists_isDualClass (ha.1 i)
  choose ub hub hub0 using fun i => exists_isDualClass (hb.1 i)
  have hba := GradingAgreement.isTransversePair_comm tab
  set M := intersectionMatrix a b with hM
  set n : Fin d → ℤ := M.adjugate *ᵥ fun k => algebraicIntersection (a k) (c l) with hn
  set m : Fin d → ℤ := (fun k => algebraicIntersection (b k) (c l)) ᵥ* M.adjugate with hm
  obtain ⟨hfin, -, hrk⟩ := hT.1.finrank_H1
  obtain ⟨hfd, hle⟩ := finrank_hom_rat_le (G := H1 S)
  have hli := linearIndependent_circleClass_sum ha hb tab hab'
  have htop : systemSpan ℚ ha ⊔ systemSpan ℚ hb = ⊤ := by
    rw [systemSpan, systemSpan, ← Submodule.span_union, ← Sum.elim_range]
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
    rw [finrank_span_eq_card hli, Fintype.card_sum, Fintype.card_fin]
    have := hrk rfl
    omega
  set X : H1 S →ₗ[ℤ] ℚ := (M.det : ℚ) • circleClass ℚ (circleMap (hc.1 l)) +
    ∑ j, ((-n j : ℤ) : ℚ) • circleClass ℚ (circleMap (hb.1 j)) +
    ∑ j, ((m j : ℤ) : ℚ) • circleClass ℚ (circleMap (ha.1 j)) with hX
  -- the combination vanishes on the dual classes of both families
  have hXa : ∀ i, X (ua i) = 0 := fun i => by
    have e := congrFun (show M *ᵥ n = M.det • fun k => algebraicIntersection (a k) (c l) by
      rw [hn, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]) i
    simp only [mulVec, dotProduct, hM, intersectionMatrix_apply, Pi.smul_apply, smul_eq_mul] at e
    have e' : ∑ j, (n j : ℚ) * algebraicIntersection (a i) (b j) =
        M.det * algebraicIntersection (a i) (c l) := by
      rw [hM, ← Int.cast_mul, ← e, Int.cast_sum]
      exact Finset.sum_congr rfl fun j _ => by push_cast; ring
    simp only [hX, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      circleClass_apply, smul_eq_mul, degree_dual_system ha (hua i) (hua0 i),
      hua i _ (hb.1 _) (tab i _), hua i _ (hc.1 _) (tac i _), Int.cast_neg, neg_mul,
      Finset.sum_neg_distrib, e', Int.cast_zero, mul_zero, Finset.sum_const_zero, add_zero,
      add_neg_cancel]
  have hXb : ∀ i, X (ub i) = 0 := fun i => by
    have e := congrFun (show m ᵥ* M = M.det • fun k => algebraicIntersection (b k) (c l) by
      rw [hm, vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one]) i
    simp only [vecMul, dotProduct, hM, intersectionMatrix_apply, Pi.smul_apply, smul_eq_mul] at e
    have e' : ∑ j, (m j : ℚ) * algebraicIntersection (a j) (b i) =
        M.det * algebraicIntersection (b i) (c l) := by
      rw [hM, ← Int.cast_mul, ← e, Int.cast_sum]
      exact Finset.sum_congr rfl fun j _ => by push_cast; ring
    simp only [hX, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      circleClass_apply, smul_eq_mul, degree_dual_system hb (hub i) (hub0 i),
      hub i _ (ha.1 _) (hba i _), hub i _ (hc.1 _) (tbc i _),
      algebraicIntersection_swap (a _) (b i), Int.cast_neg, mul_neg,
      Finset.sum_neg_distrib, e', Int.cast_zero, mul_zero, Finset.sum_const_zero,
      add_zero, add_neg_cancel]
  have hX0 : X = 0 := by
    obtain ⟨A, hA, B, hB, hAB⟩ :=
      Submodule.mem_sup.1 (htop.symm ▸ (Submodule.mem_top (x := X)))
    obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hA
    obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hB
    have hdet' : (M.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
      rw [show M.map (Int.cast : ℤ → ℚ) = (Int.castRingHom ℚ).mapMatrix M from rfl,
        ← RingHom.map_det]
      exact Int.cast_ne_zero.2 hab
    have hs : s = 0 := eq_zero_of_mulVec_eq_zero hdet' (funext fun i => by
      have h := LinearMap.congr_fun hAB (ua i)
      simpa [LinearMap.sum_apply, degree_dual_system ha (hua i) (hua0 i),
        hua i _ (hb.1 _) (tab i _), hXa i, hM, mulVec, dotProduct, mul_comm] using h)
    have hr : r = 0 := eq_zero_of_vecMul_eq_zero hdet' (funext fun i => by
      have h := LinearMap.congr_fun hAB (ub i)
      simpa [LinearMap.sum_apply, degree_dual_system hb (hub i) (hub0 i),
        hub i _ (ha.1 _) (hba i _), algebraicIntersection_swap (a _) (b i), hXb i, hM, vecMul,
        dotProduct, Finset.sum_neg_distrib, mul_comm] using h)
    rw [← hAB, hr, hs]
    simp
  obtain ⟨P, -, hP, -⟩ := exists_periodicBoundary_of_forall hT hd ψ (ja := m) (jb := fun j => -n j)
    (jc := Pi.single l M.det) fun u => by
      have h := LinearMap.congr_fun hX0 u
      simp only [hX, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
        circleClass_apply, smul_eq_mul, LinearMap.zero_apply] at h
      simp only [circleSum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      refine Int.cast_injective (α := ℚ) ?_
      push_cast at h ⊢
      linarith
  exact ⟨P, _, _, _, hP, Pi.single_eq_same l _⟩

/-- **The least jumps divide the determinants.**  The jump of a domain of least jump at the
circle `l` of the third family divides the determinant of the first two families, and its jump at
that of the second family the one of the first and third. -/
theorem least_jump_dvd_det (hT : IsPointedTriple a b c z) (hd : 0 < d)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
    (hab : (intersectionMatrix a b).det ≠ 0) {l : Fin d}
    (hlike : ∀ i j, j ≠ l → algebraicIntersection (a i) (c j) = algebraicIntersection (a i) (b j))
    {P : S → ℤ} {pa pb pc : Fin d → ℤ} (hP : HasPeriodicBoundary a b c z P pa pb pc)
    (hleast : ∀ R ra rb rc, HasPeriodicBoundary a b c z R ra rb rc → pc l ∣ rc l) :
    pc l ∣ (intersectionMatrix a b).det ∧ pb l ∣ (intersectionMatrix a c).det := by
  obtain ⟨R, ra, rb, rc, hR, he⟩ := exists_periodic_det hT hd ψ hab l
  obtain ⟨k, hk⟩ := he ▸ hleast R ra rb rc hR
  refine ⟨⟨k, hk⟩, -k, ?_⟩
  have e := jump_mul_det_add hT hlike hP
  have hpc : pc l ≠ 0 := fun h0 => hab (by rw [hk, h0, zero_mul])
  refine mul_left_cancel₀ hpc ?_
  rw [hk] at e
  linear_combination e

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
