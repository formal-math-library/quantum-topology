/-
Kostant's slice is a section of the invariants.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Covariants.OrbitMap
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Section.Density
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Interface

/-!
# Kostant's section of the invariants

Let `(h, e, f)` be a principal `sl₂`-triple in the Lie algebra of a connected semisimple group.  The
vectors `e + s` with `⁅f, s⁆ = 0` are pairwise not conjugate, they take all values of the invariant
functions, and their conjugates are dense in the zeros of each nonzero invariant function.

## Main results

* `FurtherTheory.KostantSection.isInvariantSection`: the statement, in coordinates of the slice.
* `FurtherTheory.KostantSection.exists_isInvariantSection`: the Kostant slice in the dual space.
-/

noncomputable section

open ComplexAlgebraicGroup HopfAlgebra Module MvPolynomial WithConv

universe u

namespace FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [LieAlgebra.IsKilling k (PointDerivation k H)] {e h f : PointDerivation k H}

/-- **Kostant's section.**  The slice of a principal triple is a section of the invariants. -/
theorem isInvariantSection {κ : Type*} [Fintype κ] (t : IsSl2Triple h e f)
    (he : finrank k (LinearMap.ker (LieAlgebra.ad k (PointDerivation k H) e)) =
      LieAlgebra.rank k (PointDerivation k H))
    (v : Basis κ k (LinearMap.ker (LieAlgebra.ad k (PointDerivation k H) f))) :
    IsInvariantSection fun c ↦ e + (v.equivFun.symm c : PointDerivation k H) where
  exists_polynomial l := ⟨C (l e) + ∑ i, C (l (v i)) * X i, fun c ↦ by
    simp [Basis.equivFun_symm_apply, mul_comm]⟩
  eq_of_conj g c c' hg := v.equivFun.symm.injective (Subtype.ext (eq_of_adjoint_eq t he
    (v.equivFun.symm c).2 (v.equivFun.symm c').2 hg))
  exists_eq y := by
    obtain ⟨s, ⟨hs, h1⟩, -⟩ := existsUnique_slice t he y
    refine ⟨v.equivFun ⟨s, hs⟩, fun P hP ↦ ?_⟩
    rw [LinearEquiv.symm_apply_apply, h1 P hP]
  dense hδ hδ0 ha H0 y := apply_eq_zero_of_forall_slice t he hδ hδ0 ha fun g s hs hs0 ↦ by
    have h1 := H0 g (v.equivFun ⟨s, hs⟩)
    rw [LinearEquiv.symm_apply_apply] at h1
    exact h1 hs0

/-- The Kostant slice in the dual space is the image of a section of the invariants. -/
theorem exists_isInvariantSection {G : ComplexAlgebraicGroup} [LieAlgebra.IsSemisimple ℂ G.LieAlg]
    [ConnectedSpace (PrimeSpectrum G.functions)] {e h f : G.LieAlg}
    (hehf : IsPrincipalSl2Triple e h f) :
    ∃ (N : ℕ) (x : (Fin N → ℂ) → G.LieAlg), IsInvariantSection x ∧
      kostantSlice hehf = Set.range fun c ↦ killingForm ℂ G.LieAlg (x c) := by
  let v := finBasis ℂ (LinearMap.ker (LieAlgebra.ad ℂ G.LieAlg f))
  refine ⟨_, _, isInvariantSection hehf.1 hehf.2 v, Set.ext fun s ↦ ?_⟩
  rw [GarsideBaxter.MooreTachikawa.mem_kostantSlice_iff hehf]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨v.equivFun ⟨u, hu⟩, by beta_reduce; rw [LinearEquiv.symm_apply_apply]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨_, (v.equivFun.symm c).2, rfl⟩

end FurtherTheory.KostantSection
