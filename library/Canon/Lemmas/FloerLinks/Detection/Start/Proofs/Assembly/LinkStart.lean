/-
Lemmas only: sampled starts of links that are not split.
-/
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.FirstPieceExists
import Canon.Lemmas.FloerLinks.Detection.Proofs.Irreducible
import Canon.Lemmas.FloerLinks.Detection.Proofs.Layered
import Canon.Lemmas.FloerLinks.Detection.Proofs.LinkStarts

/-!
# Sampled starts of links that are not split

In the complement of a link that is not split spheres bound balls.  So an exterior of an oriented
tube of such a link has a step sheet, and this gives a signed start of the link.

## Main results

* `FloerLinks.Detection.hasLinkStarts`
-/

open Set Canon.Sutured
open scoped Manifold ContDiff

namespace FloerLinks.Detection

/-- **Links that are not split have sampled starts.** -/
theorem hasLinkStarts : HasLinkStarts := fun n L hn hs => by
  obtain ⟨T, E, φ, hT, hX⟩ := exists_isLinkExterior L
  have hW := spheresBoundBalls_complement_of_not_split (zero_lt_two.trans_le hn) hs
  obtain ⟨φ', hX', hstep⟩ := hX.exists_isLinkExterior_isStepSheet hW
  obtain ⟨W, ht, hE, hf, hne, hsub, hr, -, _, _, _, _, hst⟩ :=
    hX'.exists_isSignedStart hn hT hW hstep
  exact ⟨W, ht, hE, hf, hne, hsub, hr, hst.hasSampledStart⟩

end FloerLinks.Detection
