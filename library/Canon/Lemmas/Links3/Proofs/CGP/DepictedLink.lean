/-
A diagram of a framed link and a graph determines the link up to isotopy.
-/
import Canon.Bridge.Proofs.CGP.Picture.OneWord.Blend
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SigmaInvariance
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.LoopLink
import Canon.Other.Proofs.QuantumInvariant.CGP.Presentation

/-!
# The link that a diagram depicts

All framed links that one diagram of a link and a coloured graph depicts are isotopic, the numbers
of the components corresponding.

## Main results

* `Published3.Links.isIsotopicVia_of_depicts`
* `Published3.Links.sigma_eq_of_depicts`: the links have the same indices of inertia.
-/

open Set Canon
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

variable {r : ℕ} [r.AtLeastTwo] {D : SurgeryRibbonDiagram r} {L L' : SpatialFramedLink}
  {num : Fin L.numComponents ≃ Fin D.numSurgery} {num' : Fin L'.numComponents ≃ Fin D.numSurgery}
  {T T' : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
    (𝓡 3) (EuclideanSpace ℝ (Fin 3))}

/-- **A diagram determines the framed link that it depicts** up to isotopy. -/
theorem isIsotopicVia_of_depicts (h : D.Depicts L num T) (h' : D.Depicts L' num' T') :
    L.IsIsotopicVia L' (num.trans num'.symm) := by
  obtain ⟨-, G, G₁, ⟨e, -, -, hc, -, -, hl, -, -⟩, hiso, hdr⟩ := h
  obtain ⟨-, G', G₁', ⟨e', -, -, hc', -, -, hl', -, -⟩, hiso', hdr'⟩ := h'
  obtain ⟨-, σ, hσ, Φ, p, hΦ, hf⟩ := Skein.exists_isIsotopicVia_loopLink
    (hiso.trans _ _ _ (.trans _ _ _ (Skein.OneWord.isIsotopic_of_isDrawing hdr hdr')
      (hiso'.symm _ _)))
  have hi : ∀ i, σ (e (.inl i)) = e' (.inl (num'.symm (num i))) := fun i => by
    obtain ⟨j, hj⟩ := e'.surjective (σ (e (.inl i)))
    have h := (hc' j).symm.trans ((congrArg _ hj).trans ((hσ _).trans (hc (.inl i))))
    rcases j with j | j
    · rw [← hj, ← num'.symm_apply_eq.2 (Sum.inl_injective h).symm]
    · exact absurd h (by simp)
  have hL : ∀ i t, (Skein.loopLink G.1).curve (e (.inl i)) t = L.curve i t ∧
      (Skein.loopLink G.1).framing (e (.inl i)) t = L.framing i t := fun i t =>
    ⟨congrArg Bundle.TotalSpace.proj (hl (.inl i) t),
      congrArg (fun p : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) =>
        (p.2 : EuclideanSpace ℝ (Fin 3))) (hl (.inl i) t)⟩
  have hL' : ∀ i t, (Skein.loopLink G'.1).curve (σ (e (.inl i))) t =
        L'.curve (num'.symm (num i)) t ∧
      (Skein.loopLink G'.1).framing (σ (e (.inl i))) t = L'.framing (num'.symm (num i)) t :=
    fun i t => hi i ▸ ⟨congrArg Bundle.TotalSpace.proj (hl' (.inl _) t),
      congrArg (fun p : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) =>
        (p.2 : EuclideanSpace ℝ (Fin 3))) (hl' (.inl _) t)⟩
  refine ⟨Φ, fun i => p (e (.inl i)), fun i t => ?_, fun i => ?_⟩
  · exact (congrArg _ (hL i t).1.symm).trans ((hΦ _ t).trans (hL' i _).1)
  · convert hf (e (.inl i)) using 1
    · exact funext fun t => (hL' i _).1.symm
    · simp only [hL]
    · exact funext fun t => (hL' i _).2.symm

/-- The framed links that a diagram depicts have the same indices of inertia. -/
theorem sigma_eq_of_depicts (h : D.Depicts L num T) (h' : D.Depicts L' num' T') :
    L'.sigmaPos = L.sigmaPos ∧ L'.sigmaNeg = L.sigmaNeg :=
  (SpatialFramedLink.IsIsotopic.isIsotopicUnoriented ⟨_, isIsotopicVia_of_depicts h h'⟩).sigma_eq

end Published3.Links

end
