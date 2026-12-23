import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Kirby.SurgeryFilling
import Canon.Manifold.OrientedDiffeomorphic

/-!
# Examples and non-examples of surgery presentations

* `FurtherProofs.DInvariant.Kirby.IsSurgery.of_diffeomorphic`: an oriented manifold related to a
  result of surgery by an orientation-preserving diffeomorphism is a result of the same surgery. -/

open scoped Manifold ContDiff

open Metric Module

namespace FurtherProofs.DInvariant.Kirby

open _root_.Kirby

variable {n : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}
  {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- A manifold obtained by surgery on a framed link is connected. -/
theorem IsSurgery.connectedSpace (h : IsSurgery L M o) : ConnectedSpace M := by
  obtain ⟨-, T, -, e, -⟩ := h
  have := Trace.connectedSpace_boundary (attachingMap T) (continuous_attachingMap T)
    (isClosed_exterior_attachingMap T) (attachingMap_injective T)
  exact e.symm.surjective.connectedSpace e.symm.continuous

/-- In a non-empty 3-manifold, the closed tubular neighbourhood given by a tube of a link is not
everything: with no components it is empty, and otherwise the collar of the first solid torus
leaves it. -/
theorem _root_.FurtherProofs.DInvariant.Knot.Tube.exists_notMem_closedTube {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [Nonempty N] {K : Knot.Link (𝓡 3) N n}
    (T : Knot.Tube K) : ∃ x, x ∉ T.closedTube := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨x⟩ := ‹Nonempty N›
    refine ⟨x, fun hx => ?_⟩
    obtain ⟨i, -⟩ := Set.mem_iUnion.1 hx
    exact i.elim0
  · refine ⟨T ⟨0, hn⟩ (0, 2), fun hx => ?_⟩
    obtain ⟨j, ⟨t, w⟩, ⟨-, hw⟩, h⟩ := Set.mem_iUnion.1 hx
    have h2 : w = 2 := (T.injective h).2.1
    rw [h2, mem_closedBall_zero_iff] at hw
    norm_num at hw

/-- Surgery presentations pass to diffeomorphic oriented manifolds: if `(M, o)` is obtained by
surgery on a framed link and a diffeomorphism of `M` onto `M'` carries the orientation `o` to
`o'`, then `(M', o')` is obtained by surgery on the same framed link. -/
theorem IsSurgery.of_diffeomorphic [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
    {o' : Manifold.Orientation I' M'} (h : IsSurgery L M o) (hd : o.Diffeomorphic o') :
    IsSurgery L M' o' := by
  obtain ⟨-, T, hT, e, g, h1, h2, h3⟩ := h
  obtain ⟨φ, hφ⟩ := hd
  have hopen : IsOpen T.closedTubeᶜ := T.isCompact_closedTube.isClosed.isOpen_compl
  refine ⟨inferInstance, T, hT, φ.toHomeomorph.symm.trans e, φ ∘ g, fun x hx => ?_,
    φ.contMDiff.comp_contMDiffOn h2, fun x hx => ?_⟩
  · rw [← h1 x hx]
    simp
  · exact (hφ (g x)).comp (h3 x hx) (φ.contMDiff.mdifferentiableAt (by simp))
      ((h2.contMDiffAt (hopen.mem_nhds hx)).mdifferentiableAt (by simp))

end FurtherProofs.DInvariant.Kirby
