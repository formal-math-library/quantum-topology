/-
Lemmas only: joined windows over the integers follow points marked in the manifold.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.EmptyWindows
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.JoinedPages
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.MarkedRelation
import Canon.Lemmas.FurtherProofs.ContactClass.Tether.Proofs.EmptyFrame
import Canon.Lemmas.FurtherProofs.FloerNaturality.CanonicalSystem.Proofs.VertexRelation

/-!
# Joined windows of marked points

Moves over the integers join the windows about the middles of the strips of a free page, at all
vertices with that page, and diffeomorphisms that are isotopic to the identity carry windows about
points along.  So windows about points marked in the manifold are joined as the marks move.  Without
points all vertices are joined.

## Main results

* `FurtherProofs.ContactClass.joinsWindows_of_isEmpty`: vertices without windows.
* `FurtherProofs.ContactClass.followsMarks_joinsWindows`: joined windows follow the marks.
-/

open Set FloerAnalysis HeegaardFloer FurtherProofs.FloerNaturality

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {s : X.SpinClass} {κ : Type*}

section IsEmpty

variable [IsEmpty κ]

/-- **Without windows** two vertices on one surface are joined. -/
theorem joinsWindows_of_lowerBody_eq (W : κ → Set X.carrier) {n n' : FloerVertex X Flavour.hat s}
    (hg : 0 < n.diagram.genus) (hb : n'.diagram.lowerBody = n.diagram.lowerBody) :
    JoinsWindows (windows W n) (windows W n') := by
  set Ψ : κ → OpenPartialHomeomorph n.diagram.Surface ℂ := isEmptyElim
  have h := followsFreely_basepoint (n := n) (n' := n) hg rfl Ψ
  have h' := followsFreely_basepoint hg hb Ψ
  simp only [range_comp, preimage_image_eq _
    n.diagram.isDiagram.complexStructure.isEmbedding.injective] at h
  have key := joinsWindows_of_followsFreely hg hb (isFrame_singleton _ Ψ) isEmptyElim rfl
    (fun V _ _ U _ hU => ⟨.refl _ _ _, fun _ _ => rfl, by simpa using hU⟩) isEmptyElim
    (fun j => isEmptyElim j) (h 1).1 (h Complex.I).2 (h' 1).1 (h' Complex.I).2
  rwa [windows_of_isEmpty, windows_of_isEmpty] at key ⊢

/-- **Without windows all vertices are joined.** -/
theorem joinsWindows_of_isEmpty (W W' : κ → Set X.carrier) (n n' : FloerVertex X Flavour.hat s) :
    JoinsWindows (windows W n) (windows W' n') := by
  have h : IsVertexRelation fun n n' : FloerVertex X Flavour.hat s =>
      JoinsWindows (windows W n) (windows W n') :=
    { symm := JoinsWindows.symm
      trans := JoinsWindows.trans
      of_lowerBody_eq := fun hg hb => joinsWindows_of_lowerBody_eq W hg hb.symm
      of_isImage := fun hd hi => joinsWindows_of_isImage hd hi fun _ _ _ _ => isEmptyElim
      exists_of_hasLongNecks := fun hg hz =>
        exists_joinsWindows_of_hasLongNecks hg hz isEmptyElim fun m' _ J _ _ _ _ _ _ _ _ j =>
          isEmptyElim (j : κ)
      exists_pos := exists_joinsWindows_of_isEmpty W }
  rw [windows_of_isEmpty W', ← windows_of_isEmpty W]
  exact h.rel n n'

end IsEmpty

/-- **Joined windows follow the marks.** -/
theorem followsMarks_joinsWindows :
    FollowsMarks fun (n : FloerVertex X Flavour.hat s) (p : κ → X.carrier) n' p' =>
      JoinsWindows (windows (fun k => {p k}) n) (windows (fun k => {p' k}) n') where
  symm := JoinsWindows.symm
  trans := JoinsWindows.trans
  followsPage := by
    rcases isEmpty_or_nonempty κ with h | h
    · exact
        { symm := JoinsWindows.symm
          trans := JoinsWindows.trans
          surface := fun _ _ _ => joinsWindows_of_isEmpty _ _ _ _
          diffeomorphism := fun _ _ _ => joinsWindows_of_isEmpty _ _ _ _
          stabilisation := fun _ _ ⟨_, _, _, _, _, _, _, hε⟩ =>
            let ⟨_, n', _, _, hn', _⟩ := hε.exists
            ⟨n', hn', joinsWindows_of_isEmpty _ _ _ _⟩ }
    · exact followsPage_joinsWindows
  push n p d hs hd := joinsWindows_of_isImage hd (n.isImage_push hs) fun _ _ _ _ _ =>
    d.toDiffeomorph.injective.eq_iff

end FurtherProofs.ContactClass

end
