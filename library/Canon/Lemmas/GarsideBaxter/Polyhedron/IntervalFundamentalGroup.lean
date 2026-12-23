import Canon.Coxeter.ArtinTypes
import Canon.Lemmas.GarsideBaxter.Artin.Hurwitz
import Canon.Lemmas.GarsideBaxter.DualArtin.Lift
import Canon.Lemmas.GarsideBaxter.Garside.AffineGraded
import Canon.Lemmas.Topology.CompactlyNull

/-!
# The fundamental group of the interval complex

When some graded image of the interval `[1, w]` has a finitely null flag complex, so has the lift
to the dual Artin group, and the complex of its chains is the universal cover of the interval
complex. So the fundamental group of the interval complex is the dual Artin group, as for the
Coxeter elements of irreducible affine type.

* `GarsideBaxter.nonempty_fundamentalGroup_intervalComplex_equiv`: the isomorphism.
* `GarsideBaxter.nonempty_fundamentalGroup_intervalComplex_equiv_of_affine`: the affine case.
-/

open GarsideBaxter.Polyhedron Topology

namespace GarsideBaxter

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {cs : CoxeterSystem M W} {w : W}

/-- The fundamental group of the interval complex is the dual Artin group, when some graded image
of the interval has a finitely null flag complex. -/
theorem nonempty_fundamentalGroup_intervalComplex_equiv {G : Type*} [Group G] {φ : W → G}
    {deg : G → ℤ} (hφ : IsGradedMap cs w φ deg)
    (hprod : ∀ a ∈ reflectionInterval cs w, ∀ b ∈ reflectionInterval cs w,
      ∀ c ∈ reflectionInterval cs w, φ a * φ b = φ c → a * b = c)
    (h : IsFinitelyNull (flag (φ '' reflectionInterval cs w))) (x : IntervalComplex cs w) :
    Nonempty (FundamentalGroup (IntervalComplex cs w) x ≃* DualArtinGroup cs w) := by
  have hL := isGradedMap_dualLift cs w
  have hmul : ∀ a ∈ reflectionInterval cs w, ∀ b ∈ reflectionInterval cs w,
      ∀ c ∈ reflectionInterval cs w, dualLift cs w a * dualLift cs w b = dualLift cs w c →
        a * b = c := fun a ha b hb c hc e => by
    have := congrArg (dualProj cs w) e
    rwa [map_mul, dualProj_dualLift ha, dualProj_dualLift hb, dualProj_dualLift hc] at this
  have hnull := isCompactlyNull_realization
    (intervalCover_eq_flag hL hmul ▸ isFinitelyNull_flag_dualLift hφ hprod h)
  have := hnull.simplyConnectedSpace
  have hp := isQuotientCoveringMap_intervalCoverMap hL
  obtain ⟨e, rfl⟩ := hp.surjective x
  exact ⟨(hp.fundamentalGroupEquiv ⟨e, rfl⟩).trans (MulEquiv.inv' _).symm⟩

/-- For a Coxeter element of irreducible affine type the fundamental group of the interval
complex is the dual Artin group. -/
theorem nonempty_fundamentalGroup_intervalComplex_equiv_of_affine [Finite B]
    (cs : CoxeterSystem M W) (hM : M.IsIrreducibleAffine) (hw : IsCoxeterElement cs w)
    (x : IntervalComplex cs w) :
    Nonempty (FundamentalGroup (IntervalComplex cs w) x ≃* DualArtinGroup cs w) := by
  classical
  have := Fintype.ofFinite B
  obtain ⟨l, hl, hmem, rfl⟩ := hw
  have he : cs.mulEquiv (cs.wordProd l) = M.toCoxeterSystem.wordProd l := mulEquiv_wordProd cs l
  obtain ⟨G, _, φ, deg, hφ, hprod, hnull⟩ := exists_isGradedMap_coxeter hM hl hmem
  rw [← he] at hφ hprod hnull
  refine nonempty_fundamentalGroup_intervalComplex_equiv (hφ.comp_mulEquiv cs)
    (fun a ha b hb c hc h => cs.mulEquiv.injective ?_) ?_ x
  · rw [map_mul]
    exact hprod _ ((mulEquiv_mem_reflectionInterval_iff cs).2 ha) _
      ((mulEquiv_mem_reflectionInterval_iff cs).2 hb) _
      ((mulEquiv_mem_reflectionInterval_iff cs).2 hc) h
  · rwa [Set.image_comp, mulEquiv_image_reflectionInterval]

end GarsideBaxter
