import Canon.Lemmas.FurtherTheory.BandInsulator.Cancellation

/-!
# Gapped systems with an odd automorphism

Systems whose graded Bloch bundle has an odd automorphism are closed under direct sum, and every
gapped system is a summand of one.

## Main results

* `KTheory.GradedTwistedBundle.IsDirectSum.hasOddInvolution`: odd automorphisms add.
* `FurtherTheory.BandInsulator.exists_hasOddInvolution_sum`: every system is a summand of a
  system with an odd automorphism.
-/

noncomputable section

open KTheory Matrix Bundle AltlandZirnbauer

namespace KTheory.GradedTwistedBundle

variable {τ : EquivariantTwist} {P Q R : GradedTwistedBundle τ (.trivial τ)}

/-- Odd automorphisms of the summands give one of the sum. -/
theorem IsDirectSum.hasOddInvolution (h : P.IsDirectSum Q R) (hQ : Q.HasOddInvolution)
    (hR : R.HasOddInvolution) : P.HasOddInvolution := by
  obtain ⟨f, ⟨hf, hf', hfo⟩, hg⟩ := Supplements.isDirectSum_iff.1 h
  obtain ⟨q, hq⟩ := Supplements.hasOddInvolution_iff.1 hQ
  obtain ⟨r, hr⟩ := Supplements.hasOddInvolution_iff.1 hR
  have d := RealBundle.sum_isInducing Q.toTwistedBundle.bundle R.toTwistedBundle.bundle
  have c : Continuous fun p : TotalSpace ℂ
      (Q.toTwistedBundle.bundle.whitneySum R.toTwistedBundle.bundle).E =>
      (⟨p.proj, (q.toFun p.proj p.snd.1, r.toFun p.proj p.snd.2)⟩ : TotalSpace ℂ
        (Q.toTwistedBundle.bundle.whitneySum R.toTwistedBundle.bundle).E) :=
    d.continuous_iff.2 ((q.continuous_toFun.comp (continuous_fst.comp d.continuous)).prodMk
      (r.continuous_toFun.comp (continuous_snd.comp d.continuous)))
  refine Supplements.hasOddInvolution_of_gradation
    ⟨fun x => (f x).symm.toLinearMap ∘ₗ (q.toFun x).prodMap (r.toFun x) ∘ₗ (f x).toLinearMap,
      fun x v => (f x).injective ?_, hf'.comp (c.comp hf), fun e {x y} hxy v => (f y).injective ?_⟩
    fun x v => (f x).injective ?_
  · simp [q.toFun_toFun, r.toFun_toFun]
  · simp [hfo, q.op_toFun, r.op_toFun]
  · simp [hg, hq, hr]

end KTheory.GradedTwistedBundle

namespace FurtherTheory.BandInsulator

variable {d : ℕ} {σ : LatticeSymmetry d} {A P Q : GappedSystem σ}

/-- The graded bundle of a direct sum is the direct sum of the graded bundles. -/
theorem bandGraded_isDirectSum (h : A.IsDirectSum P Q) :
    A.bandGraded.IsDirectSum P.bandGraded Q.bandGraded := by
  obtain ⟨e, he, hH⟩ := h
  obtain ⟨s, hs⟩ := LatticeSystem.exists_splitting he
  obtain ⟨hl, hr⟩ := hs _ _ _ hH
  obtain ⟨f, hf, hfv⟩ := s.exists_sumMap
  exact Supplements.isDirectSum_iff.2 ⟨f, hf, s.sign_comm hl hr hfv⟩

/-- Homotopic systems have isomorphic graded bundles. -/
theorem bandGraded_iso_of_homotopic (h : P.Homotopic Q) : P.bandGraded.Iso Q.bandGraded := by
  obtain ⟨S, a, ha, rfl, rfl⟩ := h
  exact GradedTwistedBundle.iso_of_path _
    (fun t => S.bandFrame.gradation (a t).isSign_sign.odd (a t).isSign_sign.sq)
    (S.bandFrame.continuous_gradation_path (LatticeSystem.continuous_sign ha)
      (fun t => (a t).isSign_sign.odd) fun t => (a t).isSign_sign.sq)

/-- **Every gapped system is a summand of one with an odd automorphism.** -/
theorem exists_hasOddInvolution_sum (P : GappedSystem σ) :
    ∃ Q A : GappedSystem σ, A.IsDirectSum P Q ∧ A.bandGraded.HasOddInvolution := by
  obtain ⟨S, H⟩ := P
  have h₁ : (1 : ℝ) ^ 2 + 0 ^ 2 = 1 := by norm_num
  have h₀ : (0 : ℝ) ^ 2 + 1 ^ 2 = 1 := by norm_num
  refine ⟨_, _, isDirectSum_turned H h₁,
    (bandGraded_iso_of_homotopic (homotopic_turned H H h₁ h₀)).symm.hasOddInvolution
      (hasOddInvolution_turned_zero_one H h₀)⟩

end FurtherTheory.BandInsulator
