import Canon.Lemmas.FloerApplications.Based.CONT.DiagramPushforward
import Canon.Lemmas.FloerAnalysis.LINK.Pushforward
import Canon.Lemmas.FloerAnalysis.MINUS.Transport.Pushforward
import Canon.Lemmas.Links2.Proofs.BasedDiagram.Basic
import Canon.Lemmas.Links2.Proofs.LinkFloer.DoublyPointed
import Canon.Published2.DiagramImage.Basic

/-!
# Images of diagrams under diffeomorphisms of their surfaces

The proofs carry pointed diagrams, with one or two kinds of basepoints, along orientation preserving
diffeomorphisms of their surfaces. The images are the official ones.

## Main results

* `Published2.Links.DiagramImage.pushforward_based`: based diagrams with the number of circles of a
  pointed Heegaard diagram.
* `Published2.Links.DiagramImage.numbered_pushforward`: diagrams with numbered pairs of basepoints.
* `Published2.Links.DiagramImage.linkDiagram_pushforward`: doubly pointed diagrams.
-/

open Set FloerAnalysis FloerAnalysis.Link HeegaardFloer
open scoped Manifold ContDiff
open Published2.DiagramImage (pointedImage linkImage)
open Published2.Links.DoublyPointedLink Published2.Links.LinkFloerDiagram

namespace Published2.Links.DiagramImage

/-- A homeomorphism carries the components of the complement of some circles to those of the
complement of their images. -/
theorem mem_component_iff {S T ι : Type*} [TopologicalSpace S] [TopologicalSpace T]
    (e : S ≃ₜ T) {c : ι → Circle → S} {p x : S} (hp : p ∉ ⋃ i, range (c i)) :
    e x ∈ connectedComponentIn (⋃ i, range (e ∘ c i))ᶜ (e p) ↔
      x ∈ connectedComponentIn (⋃ i, range (c i))ᶜ p := by
  simp only [range_comp, ← image_iUnion, ← image_compl_eq e.bijective]
  rw [← e.image_connectedComponentIn (s := (⋃ i, range (c i))ᶜ) hp, e.injective.mem_set_image]

variable {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] [Nonempty T]

/-- **Based diagrams.** The image of a based diagram with as many circles as a pointed Heegaard
diagram is the based diagram of the official image, for every orientation preserving
diffeomorphism. -/
theorem pushforward_based (D : PointedDiagram) (h : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T)
    (hh : IsOrientationPreservingOn h univ) :
    (BasedDiagram.equiv D).1.pushforward h hh = (BasedDiagram.equiv (pointedImage D h)).1 :=
  rfl

section Numbered

variable {k : ℕ} {P : LinkPointed k} {h : P.D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T}
  {hh : IsOrientationPreservingOn h univ}

/-- The further points of the image are a second family of basepoints exactly when those of the
given diagram are. -/
theorem hasSecondFamily_pushforward_iff :
    HasSecondFamily (P.pushforward h hh) ↔ HasSecondFamily P := by
  have hinj : Sum.elim (P.pushforward h hh).w (P.pushforward h hh).z = h ∘ Sum.elim P.w P.z :=
    (Sum.comp_elim h P.w P.z).symm
  have key : ∀ {n : ℕ} (c : Fin n → Circle → P.D.Surface),
      (∀ q ∉ ⋃ i, range (h ∘ c i), ∃! m, h (P.z m) ∈
        connectedComponentIn (⋃ i, range (h ∘ c i))ᶜ q) ↔
      ∀ p ∉ ⋃ i, range (c i), ∃! m, P.z m ∈ connectedComponentIn (⋃ i, range (c i))ᶜ p := by
    intro n c
    refine h.toHomeomorph.surjective.forall.trans (forall_congr' fun p => ?_)
    have hp : h p ∈ ⋃ i, range (h ∘ c i) ↔ p ∈ ⋃ i, range (c i) := by
      simp only [range_comp, ← image_iUnion]
      exact h.injective.mem_set_image
    refine (imp_congr_left (not_congr hp)).trans (imp_congr_right fun hp => ?_)
    exact existsUnique_congr fun m => mem_component_iff h.toHomeomorph hp
  exact ⟨fun H => ⟨(hinj ▸ H.injective).of_comp, (key _).1 H.lower, (key _).1 H.upper⟩,
    fun H => ⟨hinj ▸ h.injective.comp H.injective, (key _).2 H.lower, (key _).2 H.upper⟩⟩

/-- **Numbered diagrams.** When a diagram with numbered pairs of basepoints is an official diagram
of a link, its image under an orientation preserving diffeomorphism is the official image. -/
theorem numbered_pushforward (hP : HasSecondFamily P) :
    numbered (P.pushforward h hh) (hasSecondFamily_pushforward_iff.2 hP) =
      linkImage (numbered P hP) h :=
  rfl

end Numbered

/-- **Doubly pointed diagrams.** When a doubly pointed diagram is an official diagram of a knot, its
image under an orientation preserving diffeomorphism is the official image. -/
theorem linkDiagram_pushforward {P : DoublyPointed} {h : P.D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T}
    {hh : IsOrientationPreservingOn h univ} (hP : HasSecondFamily (ofDoublyPointed P)) :
    linkDiagram (P.pushforward h hh)
      ((hasSecondFamily_pushforward_iff (P := ofDoublyPointed P) (hh := hh)).2 hP) =
      linkImage (linkDiagram P hP) h :=
  rfl

end Published2.Links.DiagramImage
