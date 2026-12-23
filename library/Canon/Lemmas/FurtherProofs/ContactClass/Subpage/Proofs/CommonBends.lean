/-
Two vertices with one free page whose surfaces have common bends off it are related.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.BendFollowed

/-!
# Free pages and common bends

Two surfaces with common bends off a page are followed from their vertices to one surface.  So a
relation that follows the page holds between the vertices.

## Main results

* `FurtherProofs.ContactClass.FollowsPage.exists_of_bends`: finitely many bends are followed.
* `FurtherProofs.ContactClass.FollowsPage.of_bends`: the vertices are related.
-/

open Set FloerAnalysis HeegaardFloer HandleCalculus Relation

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {s : X.SpinClass} {κ : Type*} {Q K : Set X.carrier}
  {G : κ → ℂ → X.carrier} {n n' : FloerVertex X Flavour.hat s} {A A' : MOV.Stage X.toClosed}
  {R : FloerVertex X Flavour.hat s → FloerVertex X Flavour.hat s → Prop} {V V' : Set X.carrier}

/-- **Finitely many bends** off the page are followed. -/
theorem FollowsPage.exists_of_bends (hR : FollowsPage Q G R) (h : IsPageStage Q G n A)
    (hK : closure Q ⊆ K) (hV : ReflTransGen (IsBendOff K) A.side V) :
    ∃ (n' : FloerVertex X Flavour.hat s) (B : MOV.Stage X.toClosed), IsPageStage Q G n' B ∧
      B.side = V ∧ R n n' := by
  induction hV with
  | refl => exact ⟨n, A, h, rfl, hR.surface h.hasFreePage h.hasFreePage rfl⟩
  | tail _ hs ih =>
    obtain ⟨n', B, h', rfl, hnn⟩ := ih
    obtain ⟨ψ, hψ, hd, hψ'⟩ := hs
    obtain ⟨n'', B', h'', hV, hnn'⟩ := hR.exists_of_isBendOff h' ⟨ψ, hψ, hd.mono_right hK, hψ'⟩
    exact ⟨n'', B', h'', hV, hR.trans hnn hnn'⟩

/-- **Common bends off the page** relate two vertices with this page. -/
theorem FollowsPage.of_bends (hR : FollowsPage Q G R) (h : IsPageStage Q G n A)
    (h' : IsPageStage Q G n' A') (hK : closure Q ⊆ K) (hV : ReflTransGen (IsBendOff K) A.side V)
    (hV' : ReflTransGen (IsBendOff K) A'.side V') (hm : IsFlowMovableOff 3 K V V') : R n n' := by
  obtain ⟨m, B, hm₁, rfl, hnm⟩ := hR.exists_of_bends h hK hV
  obtain ⟨m', B', hm₁', rfl, hnm'⟩ := hR.exists_of_bends h' hK hV'
  obtain ⟨m₂, B₂, hm₂, hB₂, hmm⟩ := hR.exists_of_isFlowMovableOff hm₁ (hm.mono hK)
  refine hR.trans hnm (hR.trans hmm (hR.trans (hR.surface hm₂.hasFreePage hm₁'.hasFreePage ?_)
    (hR.symm hnm')))
  rw [hm₂.isOver.lowerBody_eq, hm₁'.isOver.lowerBody_eq, hB₂]

end FurtherProofs.ContactClass

end
