import Canon.Bridge.Proofs.BHMV.PairExistence

/-!
# The functional of a surgery presentation

A surgery presentation of a closed connected oriented three-manifold gives a linear functional on
its skein module: the proofs describe it on the skeins that come from the complement of the surgery
link.  It is the functional whose value on every framed link is the official invariant of the pair.

## Main results

* `Published2.Links.BHMV.isPresentationFunctional_iff`: the functional is the invariant of pairs.
-/

open Canon
open scoped Manifold ContDiff

namespace Published2.Links.BHMV

/-- **The functional of a surgery presentation is the invariant of pairs**: for a primitive root of
unity `a` of order `2p`, `p ≥ 3`, a linear functional on the skein module of a closed connected
oriented three-manifold is the functional of a surgery presentation in the sense of the proofs
exactly when its value on every framed link is the official value of the invariant of the manifold
with this link. -/
theorem isPresentationFunctional_iff {M : ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
    {p : ℕ} {a : ℂˣ} (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) {G : SpatialFramedLink}
    {τ : Fin G.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M.carrier}
    {σ : Fin G.numComponents → ℝ × ℂ → M.carrier}
    (ht : G.toLink.HasTubeFramings τ G.framingNumber)
    (g : G.toLink.IsSurgeryGluing M.orientation τ ψ σ)
    (Φ : SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ) :
    G.IsPresentationFunctional ψ p Φ ↔
      ∀ (L : FramedLink (𝓡 3) M.carrier) (Λ : Skein.FramedLink (𝓡 3) M.carrier),
        Skein.OtherBridge.linkClass L =
            Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) M.carrier) Λ →
          WRT.IsPairValue p a M.carrier (Manifold.Orientation.ofOther M.orientation) Λ
            (Φ (SkeinModule.mk M.orientation ℂ a L)) := by
  constructor
  · intro hΦ L Λ hL
    obtain ⟨z, hz⟩ := WRT.exists_isPairValue M p a Λ
    rwa [← ((WRT.isPairValue_ofOther_iff hp ha hL).1 hz).eq_apply hp ha ht g hΦ]
  · intro h
    obtain ⟨Φ', hΦ'⟩ := g.exists_presentationFunctional hp ha ht
    suffices Φ = Φ' from this ▸ hΦ'
    refine SkeinModule.hom_ext fun L => ?_
    obtain ⟨Λ, hΛ⟩ := Quotient.exists_rep (Skein.OtherBridge.linkClass L)
    exact ((WRT.isPairValue_ofOther_iff hp ha hΛ.symm).1 (h L Λ hΛ.symm)).eq_apply hp ha ht g hΦ'

end Published2.Links.BHMV
