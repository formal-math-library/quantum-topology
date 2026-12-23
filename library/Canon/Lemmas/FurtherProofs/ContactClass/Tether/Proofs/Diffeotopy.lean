/-
Lemmas only: diffeotopies of a Heegaard surface lead from vertices to their images.
-/
import Canon.Lemmas.FloerTheory.HFInvariance.Isotopy.Proofs.StageDiffeotopy
import Canon.Lemmas.FurtherProofs.ContactClass.Tether.Proofs.OneFrame

/-!
# Diffeotopies and vertices

A diffeotopy of a Heegaard surface that fixes the basepoint extends to the manifold.  So it leads
from every vertex over one pair of systems to its image over the carried pair, and a relation that
holds for images and between the vertices over one pair leads from the one pair to the other.

## Main results

* `FurtherProofs.ContactClass.leadsTo_of_isBasedDiffeotopy`: carried pairs of systems.
-/

open Set Function FloerAnalysis FloerAnalysis.MOV HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open FloerTheory

/-- **Carried pairs of systems**: a relation that holds for images under diffeomorphisms of the
manifold which extend a diffeotopy of the surface, and between vertices over the carried pair, leads
from a pair to the carried one. -/
theorem leadsTo_of_isBasedDiffeotopy {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}
    {A : Stage X.toClosed} {R : FloerVertex X f s → FloerVertex X f s → Prop}
    (trans : ∀ {n₁ n₂ n₃}, R n₁ n₂ → R n₂ n₃ → R n₁ n₃) (hside : IsSide A.side)
    (hw : A.map '' range A.diagram.w = {X.basepoint})
    {Φ : ℝ → A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ A.diagram.Surface}
    (hΦ : IsBasedDiffeotopy A Φ) {a b a' b' : Fin A.diagram.d → Circle → A.diagram.Surface}
    (ha : Carries (Φ 1) a a') (hb : Carries (Φ 1) b b') (same : LeadsTo A R a' b' a' b')
    (of_isImage : ∀ (g : A.IsSystemPair a b) (n n' : FloerVertex X f s)
      (d : BasedDiffeomorphism X X), g.stage.IsOver n.diagram → d.IsIsotopicToId →
      (∀ p, d (A.map p) = A.map (Φ 1 p)) → n.IsImage d n' → R n n') : LeadsTo A R a b a' b' := by
  intro g g' n n' hn hn'
  obtain ⟨F, hF, h0, hFside, hFmap⟩ :=
    exists_ambientDiffeotopy hside hΦ.contMDiff hΦ.contMDiff_symm hΦ.map_zero
  have hFw : ∀ t, F t X.basepoint = X.basepoint := fun t => by
    obtain ⟨_, ⟨m, rfl⟩, hm⟩ := hw.ge rfl
    rw [← hm, hFmap, hΦ.map_w]
  obtain ⟨d, hd, hiso, hs⟩ := exists_basedDiffeomorphism_of_family (s := s) hF h0 hFw
  have hdA : ∀ p, d (A.map p) = A.map (Φ 1 p) := fun p => (congrArg (· (A.map p)) hd).trans
    (hFmap 1 p)
  refine trans (of_isImage g n (n.push d hs) d hn hiso hdA (n.isImage_push hs))
    (same g' g' _ n' (hn.push (B := g'.stage) hs (isPointedDiffeomorphism_of_carries g g' hΦ ha hb)
      ?_ ?_) hn')
  · exact hd ▸ hFside 1
  · exact funext fun p => (hdA p).symm

end FurtherProofs.ContactClass

end
