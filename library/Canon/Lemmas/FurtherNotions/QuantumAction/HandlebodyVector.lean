/-
The vector of a 3-manifold embedded in a closed one.
-/
import Canon.Bordism.Ends
import Canon.Lemmas.Bordism.PlanarCollar
import Canon.Lemmas.Checks.BordismB.SeamFunction
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.CollarChange
import Canon.Lemmas.FurtherNotions.QuantumAction.InvariantVectors
import Canon.Lemmas.WRT.PointStateSpace.Empty

/-!
# The vector of an embedded 3-manifold

A 3-manifold with boundary `S` that is embedded in another 3-manifold, with a framed link in it, has
a vector in `V_p(S)`.  Where diffeomorphic 3-manifolds have one vector, it depends only on the
images of the manifold and of the link, and on the identification of the boundary with `S`.

## Main results

* `FurtherNotions.QuantumAction.mk_eq_mk_of_image_eq`
-/

open scoped Manifold ContDiff
open BordismB Function Set Skein WRT

noncomputable section

namespace FurtherNotions.QuantumAction

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [T2Space X] {oX : Manifold.Orientation (𝓡 3) X}
  {p : ℕ} {A : ℂˣ} {S E : ExtendedSurface} [hE : IsEmpty E.surface.carrier]
  {H H' : ExtendedBordismB E S} {j : H.toBordismB.carrier → X} {j' : H'.toBordismB.carrier → X}

/-- **The vector of an embedded 3-manifold.**  Two 3-manifolds with boundary `S` and with framed
links, embedded in one 3-manifold with the same images and the same boundary, have one vector. -/
theorem mk_eq_mk_of_image_eq (hS : HasInvariantVectors p A S) (hw : H'.weight = H.weight)
    (hj : ContMDiff (𝓡∂ (2 + 1)) (𝓡 3) ∞ j) (hji : Injective j)
    (hjo : H.toBordismB.orientation.Preserves oX j)
    (hj' : ContMDiff (𝓡∂ (2 + 1)) (𝓡 3) ∞ j') (hji' : Injective j')
    (hjo' : H'.toBordismB.orientation.Preserves oX j') (hr : range j = range j')
    (hb : ∀ y, j (H.toBordismB.outEnd y) = j' (H'.toBordismB.outEnd y))
    {K : FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier}
    {K' : FramedLink (𝓡∂ (2 + 1)) H'.toBordismB.carrier}
    (hK : j '' (K : Set H.toBordismB.carrier) = j' '' (K' : Set H'.toBordismB.carrier)) :
    StateSpace.mk p A H K = StateSpace.mk p A H' K' := by
  obtain ⟨θ, hθ⟩ := Checks.EmbeddedPiece.exists_diffeomorph_of_range_eq hj hji
    (fun w => (hjo w).bijective_mfderiv) hj' hji' (fun w => (hjo' w).bijective_mfderiv) hr
  have hθK : θ '' (K : Set H.toBordismB.carrier) = K' := hji'.image_injective (by
    rw [image_image, ← hK]
    exact image_congr fun w _ => hθ w)
  -- carry the one collar to the other off the link
  obtain ⟨-, δ, hδ, hδK⟩ := (PointStateSpace.isTangle_empty_outCollar_iff H _).2 ⟨K, rfl⟩
  obtain ⟨Φ, hΦ, hfix, hor⟩ := Manifold.exists_diffeomorph_comp_collar_eq_rel
    (c := θ ∘ H.toBordismB.outCollar) (c' := H'.toBordismB.outCollar)
    (fun q => IsLocalDiffeomorphAt.comp _ _ (H.toBordismB.isLocalDiffeomorph_outCollar q)
      (θ.isLocalDiffeomorph _)) (θ.injective.comp H.toBordismB.injective_outCollar)
    H'.toBordismB.isLocalDiffeomorph_outCollar H'.toBordismB.injective_outCollar
    (fun y => hji' ((hθ _).trans (hb y))) (B := ∅) one_pos (fun _ h => h.elim) hδ
  have hθo : H.toBordismB.orientation.Preserves H'.toBordismB.orientation θ := fun w =>
    Manifold.Orientation.PreservesAt.of_comp_left (g := j') (hjo' _)
      ((funext hθ : j' ∘ θ = j) ▸ hjo w) (hj'.mdifferentiable (by simp) _)
      (θ.mdifferentiable (by simp) _)
  have hc : (-(halfLine.prod S.surface.orientation)).Preserves H'.toBordismB.orientation
      (θ ∘ H.toBordismB.outCollar) := fun q =>
    Manifold.Orientation.PreservesAt.comp (f := H.toBordismB.outCollar) (g := θ) (hθo _)
      (Manifold.Orientation.neg_preserves_iff.2 H.toBordismB.reverses_outCollar q)
      (θ.mdifferentiable (by simp) _)
      ((H.toBordismB.isLocalDiffeomorph_outCollar q).mdifferentiableAt (by simp))
  refine hS (φ := θ.trans Φ) ⟨hθo.diffeomorph_trans (hor _ _ hc),
    ⟨1, one_pos, fun q _ => isEmptyElim q.2⟩, hΦ⟩ hw K K' ?_
  show (K' : Set H'.toBordismB.carrier) = Φ ∘ θ '' (K : Set H.toBordismB.carrier)
  rw [image_comp, hθK]
  refine (EqOn.image_eq_self fun w hw => hfix w fun q hq hqw => ?_).symm
  obtain ⟨k, hk, rfl⟩ := hθK.ge hw
  exact BandedPoints.cableSet_empty.le ((hδK q hq).1 (θ.injective hqw ▸ hk))

end FurtherNotions.QuantumAction
