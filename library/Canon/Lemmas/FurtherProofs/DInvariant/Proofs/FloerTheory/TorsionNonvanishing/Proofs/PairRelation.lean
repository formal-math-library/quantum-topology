import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.FamilyPeriodic

/-!
# Periodic domains from relations

For two attaching systems the vectors killed by the matrix of intersection numbers from the left
extend to null combinations of the circles, so each is the vector of the jumps of a periodic domain
across the first system.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Proposition 2.15.

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.exists_periodicDomain_of_vecMul_eq_zero`:
  of a left kernel vector. -/

open scoped Manifold ContDiff Real

open Set Function Matrix HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.GenusDetection FurtherProofs.DInvariant.FloerAnalysis.GenusDetection Manifold3
  FloerTheory.GradingAgreement FurtherProofs.DInvariant.FloerTheory.GradingAgreement

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b : Fin d → Circle → S} {z : S}

/-- **The domain of a vector killed from the left** by the matrix of intersection numbers of two
attaching systems: its jumps across the first system are the entries. -/
theorem exists_periodicDomain_of_vecMul_eq_zero [CompactSpace S]
    (hS : _root_.Surface.IsOfType S d 0 0) (ha : IsAttachingFamily a z)
    (hb : IsAttachingFamily b z) (hab : IsTransversePair a b) {y : Fin d → ℤ}
    (hy : y ᵥ* intersectionMatrix a b = 0) :
    ∃ P : S → ℤ, IsPeriodicDomain univ (⋃ k, range (a k)) (⋃ k, range (b k)) {z} P ∧
      ∀ k θ, (∀ j, a k (Circle.exp θ) ∉ range (b j)) → HasJump P (a k) θ (y k) := by
  classical
  obtain ⟨μ, hμ, hdual⟩ := GradingAgreement.exists_dual_system hS hb
  choose n m hnm using fun i =>
    hdual.exists_degree_eq_sum hS hb hμ ⟨a i, (ha.1 i).isEmbedding.continuous⟩
  choose v hv using fun j => exists_isDualMap (hb.1 j)
  have hbv : ∀ j k, Circle.degree ((v j).comp ⟨b k, (hb.1 k).isEmbedding.continuous⟩) = 0 :=
    fun j k => by
      rcases eq_or_ne j k with rfl | hjk
      · exact (hv j).degree_self _
      · rw [degree_eq_algebraicIntersection (hb.1 j) (hb.1 k) (fun s t e =>
            absurd ⟨t, e.symm⟩ (disjoint_left.1 (hb.2.1 hjk) (mem_range_self s))) (hv j),
          algebraicIntersection_of_disjoint (hb.2.1 hjk)]
  have hm : ∀ j, ∑ i, y i * m i j = 0 := fun j => by
    have h : ∀ i, -intersectionMatrix a b i j = m i j * algebraicIntersection (b j) (μ j) :=
      fun i => by
        rw [intersectionMatrix_apply, ← algebraicIntersection_swap,
          ← degree_eq_algebraicIntersection (hb.1 j) (ha.1 i) (isTransversePair_comm hab j i)
            (hv j), hnm i (v j)]
        simp only [hbv, mul_zero, Finset.sum_const_zero, zero_add,
          degree_eq_algebraicIntersection (hb.1 j) (hμ.1 _) (hdual.transverse j _) (hv j)]
        refine Finset.sum_eq_single j (fun k _ hkj => ?_) (by simp)
        rw [algebraicIntersection_of_disjoint (hdual.disjoint j k hkj.symm), mul_zero]
    have h0 := congrFun hy j
    simp only [vecMul, dotProduct, Pi.zero_apply] at h0
    have : (∑ i, y i * m i j) * algebraicIntersection (b j) (μ j) = 0 := by
      rw [Finset.sum_mul]
      simp only [mul_assoc, ← h, mul_neg, Finset.sum_neg_distrib, h0, neg_zero]
    exact (mul_eq_zero.1 this).resolve_right (left_ne_zero_of_mul_eq_one
      (hdual.algebraicIntersection_mul_self (fun k => (hb.1 k).isEmbedding.injective)
        (fun k => (hμ.1 k).isEmbedding.injective) j))
  suffices h : IsNullCombination ha.isCurveFamily.continuous hb.isCurveFamily.continuous y
      fun j => -∑ i, y i * n i j by
    obtain ⟨P, hP, hj, -⟩ := exists_periodic_of_null hS ha hb h
    exact ⟨P, hP, fun k θ hθ => hj k θ fun e => let ⟨j, hj'⟩ := mem_iUnion.1 e; hθ j hj'⟩
  intro u
  have e : ∀ i, y i * Circle.degree (u.comp ⟨a i, (ha.1 i).isEmbedding.continuous⟩) =
      ∑ j, y i * n i j * Circle.degree (u.comp ⟨b j, (hb.1 j).isEmbedding.continuous⟩) +
        ∑ j, y i * m i j * Circle.degree (u.comp ⟨μ j, (hμ.1 j).isEmbedding.continuous⟩) :=
    fun i => by simp only [hnm i u, mul_add, Finset.mul_sum, mul_assoc]
  simp only [e, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i j => y i * m i j * _)]
  simp [← Finset.sum_mul, hm]

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

end
