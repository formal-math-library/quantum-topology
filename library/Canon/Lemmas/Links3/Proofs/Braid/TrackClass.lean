import Canon.Bridge.Proofs.Braid.Closure
import Canon.Lemmas.Checks.GeometricBraid.WordLoop
import Canon.Lemmas.Links3.Proofs.Braid.TrackAppend
import Canon.Published3.Braid.LoopBraid

/-!
# The class of the track of a word

The track of a braid word sweeps out a geometric braid.  Its class is the braid that the word
spells, when the braid group is identified with the group of geometric braids by the official
homomorphisms.

## Main result

* `Published3.Links.mk_trackBraid_track`
-/

open Braid MulOpposite unitInterval

noncomputable section

namespace Published3.Links

variable {n : ℕ} {φ : BraidGroup n →* ConfigBraidGroup n}

/-- The homomorphism of Artin's theorem sends the braid of a word to the class of the loop that its
strands run through. -/
theorem artinHom_mk (hφ : ∀ j, φ (BraidGroup.σ j) = halfTwistClass j)
    (w : List (Fin (n - 1) × Bool)) : φ (BraidGroup.mk n (FreeGroup.mk w)) =
      op (FundamentalGroup.fromPath (.mk (Checks.GeometricBraid.wordLoop w))) := by
  obtain ⟨ψ, -, hψ⟩ := Checks.GeometricBraid.exists_hom_wordLoop n
  have h : φ = ψ := BraidGroup.hom_ext fun i => by
    refine (hφ i).trans (Eq.trans ?_ (hψ [(i, true)]).symm)
    rw [Path.Homotopic.Quotient.eq.2 (Checks.GeometricBraid.homotopic_wordLoop_true i)]
    rfl
  rw [h, hψ]

/-- **The class of the track of a word** is the braid of the word, under the homomorphism `φ` of
Artin's theorem, which sends the generators to the half twists, and the one that sends the loops of
configurations to their geometric braids. -/
theorem mk_trackBraid_track (hφ : ∀ j, φ (BraidGroup.σ j) = halfTwistClass j)
    (w : Canon.BraidWord n) {L : ℝ} (h : w.track.len ≤ L) :
    PlaneBraidGroup.mk (trackBraid w.track L h) =
      loopBraidHom n (φ (BraidGroup.mk n (FreeGroup.mk w))) := by
  rw [artinHom_mk hφ, mk_trackBraid_eq _ h (le_refl (w.length : ℝ))]
  have hc : ∀ k, Continuous fun p : I × I => Complex.equivRealProdCLM.symm
      (ClosedBraid.blendPoint w p.1 k (p.2 * w.length)) := fun k =>
    Complex.equivRealProdCLM.symm.continuous.comp
      ((ClosedBraid.contDiff_blendPoint w k).continuous.comp
        (by fun_prop : Continuous fun p : I × I => ((p.1 : ℝ), (p.2 : ℝ) * w.length)))
  have hbase : ∀ k : Fin n, Complex.equivRealProdCLM.symm (Canon.StrandSystem.base k) =
      ((k : ℕ) : ℂ) + 1 := fun k => by
    apply Complex.ext <;> simp [Canon.StrandSystem.base]
  refine PlaneBraidGroup.mk_eq_mk_iff.2 ⟨fun k p => Complex.equivRealProdCLM.symm
    (ClosedBraid.blendPoint w p.1 k (p.2 * w.length)), hc,
      fun s => ⟨fun k => (hc k).comp (Continuous.prodMk_right s), fun t => ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact Complex.equivRealProdCLM.symm.injective.comp
      (ClosedBraid.blendPoint_injective w s.2.1 s.2.2 _)
  · refine congrArg Set.range (funext fun k => ?_)
    simp only [Set.Icc.coe_zero, zero_mul, ClosedBraid.blendPoint_before w _ k le_rfl, hbase]
  · simp only [Set.Icc.coe_one, one_mul, ClosedBraid.blendPoint_after w _ _ le_rfl, hbase]
    exact (strandPerm w).surjective.range_comp fun k : Fin n => ((k : ℕ) : ℂ) + 1
  · refine congrArg strandGraph (funext fun k => funext fun t => ?_)
    simp [trackStrand, ClosedBraid.blendPoint, Canon.BraidWord.track]
  · ext ⟨z, t⟩
    refine exists_congr fun k => Eq.congr_left ?_
    rw [mul_comm]
    apply Complex.ext <;> simp [ClosedBraid.blendPoint, Checks.GeometricBraid.place]

end Published3.Links
