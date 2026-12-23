/-
The band of a window is a saddle in both directions of the time.
-/
import Canon.Bridge.Proofs.Knot.Movie.SaddleEuler
import Canon.Lemmas.FloerApplications.HaydenSundberg.WindowFrame
import Canon.Lemmas.FloerApplications.HaydenSundberg.WindowHessian
import Canon.Lemmas.Knot.Cobordism.StepReverse
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.RibbonTime
import Canon.Lemmas.FurtherProofs.ExoticSurfaces.Proofs.SaddleLike
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.ReachingBottom

/-!
# Bands in windows are saddles

On the band of a window the time has one critical point, at which it is
`1 / 2 + 2 x₁² - x₀² / (2 c²)`.  So its second derivative is positive on some vector, for both
directions of the time, and a saddle step in a window is one saddle and products.

## Main result

* `FurtherProofs.ExoticSurfaces.isSaddleLike_of_window`.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology FarFloer.HaydenSundberg Filter Knot TopologicalFour.BallSurfaces
open FurtherProofs.DiscPair FurtherProofs.HaydenSundberg

noncomputable section

namespace FurtherProofs.ExoticSurfaces

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : Knot.LinkCobordism F.link G.link} {s : Knot.MovieStep X Y} {n : ℕ}
  {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {c : ℝ}
  {e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)} {z : ℝ}

/-- **A saddle step in a window, seen forwards or backwards, is one saddle and products.** -/
theorem isSaddleLike_of_window (hL : IsBandWindow L c) (hs : IsSaddleStep F G E s)
    (hE : ∀ x t, (x, t) ∈ E.carrier ↔ ((windowPlacement e z).symm x, t) ∈ windowCarrier L c) :
    IsSaddleLike E ∧ IsSaddleLike E.reverse := by
  refine ⟨⟨fun V φ hφ q hq hcrit => ?_, exists_snd_eq_zero_of_isSaddleStep hs,
    hs.eulerCharacteristic_eq⟩, ⟨?_, exists_snd_eq_zero_of_isSaddleStep hs.reverse,
      hs.reverse.eulerCharacteristic_eq⟩⟩
  · have hV := hφ.isOpen.mem_nhds hq
    have h := ParametrisesAt.place ⟨hφ.contDiffOn.contDiffAt hV, hφ.injective_fderiv hq,
      eventually_of_mem hV hφ.mapsTo⟩ (windowPlacement e z) hE
    obtain ⟨h2, h0, h1, hev⟩ := h.eventuallyEq_time_window hL hcrit
    obtain ⟨hc, -⟩ := h.contDiffAt_coords
    obtain ⟨v, hv⟩ := (h.bijective_coords h2 hcrit).2 (0, 1)
    obtain ⟨v0, v1⟩ := Prod.mk.inj hv
    refine ⟨v, ?_⟩
    rw [fderiv_fderiv_of_eventuallyEq_squares (hc 0) (hc 1) contDiffAt_const contDiffAt_const
      h0 h1 _ hev, v0, v1]
    norm_num
  · refine hasPosHessian_reverse_of_imageWindow (A := Set.univ) (A' := Set.univ) hL isOpen_univ
      isOpen_univ (windowPlacement e z).contMDiff.contDiff.contDiffOn
      (windowPlacement e z).symm.contMDiff.contDiff.contDiffOn (Set.mapsTo_univ _ _)
      (Set.mapsTo_univ _ _) (fun x _ => (windowPlacement e z).symm_apply_apply x)
      (fun x _ => (windowPlacement e z).apply_symm_apply x) (fun _ _ => trivial) ?_
    ext ⟨x, t⟩
    rw [hE]
    refine ⟨fun h => ⟨_, h, by simp⟩, ?_⟩
    rintro ⟨⟨y, u⟩, hy, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simpa using hy

end FurtherProofs.ExoticSurfaces

end
