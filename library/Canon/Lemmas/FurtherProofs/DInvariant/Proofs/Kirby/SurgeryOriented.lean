import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Kirby.SurgeryExamples
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Kirby.SurgeryUnique

/-!
# Oriented uniqueness of the result of surgery

Two results `(M, o)` and `(M', o')` of surgery on the same framed link in the 3-sphere
(`Kirby.IsSurgery`) are homeomorphic
(`FurtherProofs.DInvariant.Kirby.IsSurgery.nonempty_homeomorph`). Here the orientations are
brought in. The two tubes of the link, made orientation-preserving by a reflection of the discs,
correspond on their solid tori under an orientation-preserving diffeomorphism `Ξ` of the sphere,
which extends over the new solid tori to a homeomorphism `e` of `M` onto `M'`, so that `e ∘ g = g' ∘
Ξ` on the exterior of the link, where `g` and `g'` are the orientation-preserving maps of the
exterior into `M` and `M'` (`FurtherProofs.DInvariant.Kirby.IsSurgery.exists_homeomorph_comp_eq`).

On the collar outside the solid torus of a component, `g` composed with the parametrization of the
tube preserves orientation, and so does `g' ∘ Ξ` composed with it; hence `e` carries an
orientation-preserving parametrization of an open piece of `M` to an orientation-preserving
parametrization of an open piece of `M'`
(`FurtherProofs.DInvariant.Kirby.IsSurgery.exists_homeomorph_preservesAt`). For manifolds without
boundary the inverse function theorem applies to `g`: on the open part of `M` that comes from the
sphere outside the closed solid tori, the homeomorphism `e` reads `g' ∘ Ξ` in the local inverses of
`g`, so it is smooth there and carries the orientation `o` to the orientation `o'`
(`FurtherProofs.DInvariant.Kirby.IsSurgery.exists_homeomorph_contMDiffOn_preservesAt`). -/

open scoped Manifold ContDiff Topology

open Set Metric

namespace FurtherProofs.DInvariant.Knot.Tube

open _root_.Knot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- An injective map that carries the solid tori of a tube `A` onto those of a tube `B`, as
parametrized, maps the complement of the closed solid tori of `A` into the complement of those
of `B`. -/
theorem notMem_closedTube_of_forall_eq {A B : Tube L} {Ξ : M → M} (hΞi : Function.Injective Ξ)
    (hΞ : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (A i (t, w)) = B i (t, w)) {x : M}
    (hx : x ∉ A.closedTube) : Ξ x ∉ B.closedTube := by
  intro hΞx
  obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, hxw⟩ := mem_iUnion.1 hΞx
  have hΞxA : Ξ x = Ξ (A i (t, w)) := by rw [hΞ i t w (mem_closedBall_zero_iff.1 hw), hxw]
  exact hx (mem_iUnion.2 ⟨i, (t, w), ⟨mem_univ _, hw⟩, (hΞi hΞxA).symm⟩)

end FurtherProofs.DInvariant.Knot.Tube

namespace FurtherProofs.DInvariant.Kirby

open _root_.Kirby

open FurtherProofs.DInvariant

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- **The result of surgery is unique as an oriented manifold, smoothly away from the handles.**
Two oriented manifolds without boundary `(M, o)` and `(M', o')` obtained by surgery on the same
framed link in the 3-sphere are related by a homeomorphism of `M` onto `M'` which, on a non-empty
open subset of `M`, is smooth and carries the orientation `o` to the orientation `o'`.  The open
subset is the part of `M` that comes from the sphere outside the closed solid tori. -/
theorem IsSurgery.exists_homeomorph_contMDiffOn_preservesAt [CompleteSpace E] [CompleteSpace E']
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Type*}
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    {o : Manifold.Orientation 𝓘(ℝ, E) M} {M' : Type*} [TopologicalSpace M'] [ChartedSpace E' M']
    [IsManifold 𝓘(ℝ, E') 1 M'] {o' : Manifold.Orientation 𝓘(ℝ, E') M'} (h : IsSurgery L M o)
    (h' : IsSurgery L M' o') :
    ∃ (e : M ≃ₜ M') (U : Set M), IsOpen U ∧ U.Nonempty ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ e U ∧
      ∀ x ∈ U, o.PreservesAt o' e x := by
  obtain ⟨A, B, Ξ, g, g', e, -, -, hΞo, hΞ, hg, hgo, hg', hgo', hU, he⟩ :=
    h.exists_homeomorph_comp_eq h'
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)), by simp⟩
  obtain ⟨x₀, hx₀⟩ := A.exists_notMem_closedTube
  have hopenA : IsOpen A.closedTubeᶜ := A.isClosed_closedTube.isOpen_compl
  have hopenB : IsOpen B.closedTubeᶜ := B.isClosed_closedTube.isOpen_compl
  have hΞB : ∀ x, x ∉ A.closedTube → Ξ x ∉ B.closedTube := fun x hx =>
    Knot.Tube.notMem_closedTube_of_forall_eq Ξ.injective hΞ hx
  have key : ∀ x, x ∉ A.closedTube →
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ e (g x) ∧ o.PreservesAt o' e (g x) := by
    intro x hx
    have hgx : ContMDiffAt (𝓡 3) 𝓘(ℝ, E) ∞ g x := (hg x hx).contMDiffAt (hopenA.mem_nhds hx)
    have hg'x : ContMDiffAt (𝓡 3) 𝓘(ℝ, E') ∞ g' (Ξ x) :=
      (hg' _ (hΞB x hx)).contMDiffAt (hopenB.mem_nhds (hΞB x hx))
    have hcomp : ContMDiffAt (𝓡 3) 𝓘(ℝ, E') ∞ (g' ∘ Ξ) x := hg'x.comp x (Ξ.contMDiff x)
    have hev : ∀ᶠ z in 𝓝 x, e (g z) = (g' ∘ Ξ) z := by
      filter_upwards [hopenA.mem_nhds hx] with z hz
      refine he z fun hzo => hz ?_
      rw [A.closedTube_eq]
      exact Or.inl hzo
    have hbij : Function.Bijective (mfderiv (𝓡 3) 𝓘(ℝ, E) g x) := by
      obtain ⟨D, hD, -⟩ := hgo x hx
      have hDeq : (mfderiv (𝓡 3) 𝓘(ℝ, E) g x : _ → _) = D := funext fun v => (hD v).symm
      rw [hDeq]
      exact D.bijective
    have hsm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ e (g x) :=
      Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) hgx hbij hcomp hev
    refine ⟨hsm, ?_⟩
    have h1 : (Manifold.sphereOrientation 3).PreservesAt o' (g' ∘ Ξ) x :=
      Manifold.Orientation.PreservesAt.comp (hgo' _ (hΞB x hx)) (hΞo x)
        (hg'x.mdifferentiableAt (by simp)) (Ξ.mdifferentiable (by simp) x)
    have h2 : (Manifold.sphereOrientation 3).PreservesAt o' (e ∘ g) x :=
      h1.congr_of_eventuallyEq (hev.mono fun z hz => hz.symm)
    exact Manifold.Orientation.PreservesAt.of_comp_right (hgo x hx) h2
      (hsm.mdifferentiableAt (by simp)) (hgx.mdifferentiableAt (by simp))
  refine ⟨e, g '' A.closedTubeᶜ, hU, ⟨g x₀, x₀, hx₀, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (key x hx).1.contMDiffWithinAt
  · rintro _ ⟨x, hx, rfl⟩
    exact (key x hx).2

end FurtherProofs.DInvariant.Kirby
