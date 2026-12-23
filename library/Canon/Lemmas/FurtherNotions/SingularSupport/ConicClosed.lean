import Canon.Lemmas.DerivedGeometry.SingularSupport.HomogeneousLocus
import Canon.Lemmas.DerivedGeometry.SingularSupport.PrescribedSupport.Action
import Canon.Lemmas.DerivedGeometry.SingularSupport.Thick

/-!
# The singular support of a semifree module is conic and closed

The identity of a semifree module has degree zero, so a function on the singularities that kills it
does so with all its parts.  Hence the singular support is cut out by homogeneous functions.

## Main results

* `FurtherNotions.isConicClosed_sInter`, `FurtherNotions.isConicClosed_univ`,
  `FurtherNotions.isConicClosed_inter`: intersections of conic closed sets.
* `FurtherNotions.coeff_weightHom_smul_id_eq_zero`: the parts of a function that kills the identity.
* `FurtherNotions.isConicClosed_mapSupport`.
-/

universe u

open DerivedGeometry DerivedGeometry.DG DerivedGeometry.DGModule

namespace FurtherNotions

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} [Fact (IsSemifree R)]

/-- An intersection of conic closed sets is conic closed. -/
theorem isConicClosed_sInter {S : Set (Set (PrimeSpectrum (SingularityRing R)))}
    (hS : ∀ N ∈ S, IsConicClosed N) : IsConicClosed (⋂₀ S) := by
  refine ⟨isClosed_sInter fun N hN => (hS N hN).1,
    vanishingIdeal_le_span_degreePart R fun q hq N hN => ?_⟩
  rw [← (hS N hN).1.closure_eq, ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
    PrimeSpectrum.mem_zeroLocus]
  refine (hS N hN).2.trans (Ideal.span_le.2 ?_)
  rintro f ⟨hf, p, hp⟩
  refine (mem_genericScaling_iff R q f).2 fun n => ?_
  rw [weightHom_of_mem_degreePart R hp, Polynomial.coeff_C_mul]
  exact Ideal.mul_mem_right _ _ ((PrimeSpectrum.mem_vanishingIdeal _ _).1 hf q (hq N hN))

/-- The whole spectrum is conic closed. -/
theorem isConicClosed_univ :
    IsConicClosed (Set.univ : Set (PrimeSpectrum (SingularityRing R))) := by
  rw [← Set.sInter_empty]
  exact isConicClosed_sInter fun _ h => h.elim

/-- The intersection of two conic closed sets is conic closed. -/
theorem isConicClosed_inter {N N' : Set (PrimeSpectrum (SingularityRing R))}
    (hN : IsConicClosed N) (hN' : IsConicClosed N') : IsConicClosed (N ∩ N') := by
  rw [← Set.sInter_pair]
  exact isConicClosed_sInter (by simp [hN, hN'])

variable (F : SemifreeModule R.obj)

/-- If a function on the singularities kills the identity of a semifree module, so do its parts of
each weight. -/
theorem coeff_weightHom_smul_id_eq_zero {s : SingularityRing R}
    (hs : s • DirectSum.of (fun m => homHomology F.toDGModule F.toDGModule m) 0
      (homId F.toDGModule) = 0) (n : ℕ) :
    (weightHom R s).coeff n • DirectSum.of (fun m => homHomology F.toDGModule F.toDGModule m) 0
      (homId F.toDGModule) = 0 := by
  have h (i : ℕ) : ∃ θ : homHomology F.toDGModule F.toDGModule (-2 * i),
      (weightHom R s).coeff i • DirectSum.of (fun m => homHomology F.toDGModule F.toDGModule m) 0
        (homId F.toDGModule) = DirectSum.of _ (-2 * (i : ℤ)) θ := by
    obtain ⟨θ, -, hθ⟩ := exists_natural_class (coeff_weightHom_mem R s i) rfl
    exact ⟨_, hθ F F 0 _ (add_zero _) _⟩
  choose θ hθ using h
  rw [← eval_one_weightHom R s, Polynomial.eval_eq_sum, Polynomial.sum, Finset.sum_smul] at hs
  simp only [one_pow, mul_one, hθ] at hs
  by_cases hn : n ∈ (weightHom R s).support
  · have h0 := DFunLike.congr_fun hs (-2 * (n : ℤ))
    rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single_of_mem n hn fun i _ hi =>
      DirectSum.of_eq_of_ne _ _ _ (by omega), DirectSum.of_eq_same] at h0
    rw [hθ, h0]
    exact map_zero _
  · rw [Polynomial.notMem_support_iff.1 hn, zero_smul]

/-- The singular support of a coherent module is conic and closed. -/
theorem isConicClosed_mapSupport (hF : F.toDGModule.IsCoherent) :
    IsConicClosed (mapSupport F) := by
  suffices h : mapSupport F = PrimeSpectrum.zeroLocus {f | (∃ p, f ∈ degreePart R p) ∧
      f • DirectSum.of (fun m => homHomology F.toDGModule F.toDGModule m) 0
        (homId F.toDGModule) = 0} by
    rw [h]
    exact isConicClosed_zeroLocus R fun f hf => hf.1
  refine Set.Subset.antisymm (fun q hq f hf => ?_) fun q hq => ?_
  · by_contra hfq
    exact (notMem_mapSupport_iff hF).2 ⟨f, hfq, hf.2⟩ hq
  · by_contra hqF
    obtain ⟨s, hsq, hs⟩ := (notMem_mapSupport_iff hF).1 hqF
    refine hsq ?_
    rw [← eval_one_weightHom R s, Polynomial.eval_eq_sum]
    refine Submodule.sum_mem _ fun n _ => ?_
    simp only [one_pow, mul_one]
    exact hq ⟨⟨n, coeff_weightHom_mem R s n⟩, coeff_weightHom_smul_id_eq_zero F hs n⟩

end FurtherNotions
