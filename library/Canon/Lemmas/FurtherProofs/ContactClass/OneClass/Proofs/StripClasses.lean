/-
Strips of a contact diagram whose open book has the same classes over the integers.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.DistinguishedWindows
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.JoinedMarks
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.ReachedLoops
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.Proofs.ContactStrips

/-!
# Strips with the classes of a contact diagram

The open book of a contact diagram has strips whose own diagrams, at small heights, follow one frame
with the contact diagram.  The windows of the frame single out both distinguished generators, so both
have the same classes over the integers.

## Main result

* `FurtherProofs.ContactClass.exists_isStripBook_keepsClasses`: strips with the classes of a
  contact diagram.
-/

open Set FarFloer.Contact FloerAnalysis FloerAnalysis.Contact HeegaardFloer Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open IsContactDiagram (IsPageTurn arc)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {w : M}
  {s : Manifold.VectorFieldClass (𝓡 3) M} {v v' : FloerVertex (reversedBased o w) Flavour.hat s}
  {x : v.diagram.Generator} {x' : v'.diagram.Generator}

/-- Contact diagrams without circles have the same classes. -/
theorem keepsClasses_of_genus_eq_zero (hx : IsContactDiagram o α v.diagram x)
    (hv : v.diagram.genus = 0) (hv' : v'.diagram.genus = 0) : KeepsClasses v x v' x' := by
  have hW : ∀ {u : FloerVertex (reversedBased o w) Flavour.hat s} (y : u.diagram.Generator),
      u.diagram.genus = 0 → meeting u.diagram (isEmptyElim : Empty → Set M) = {y} := fun y hu =>
    Subset.antisymm (fun z _ => eq_of_genus_eq_zero hu z y) fun _ _ k => k.elim
  exact (joinsWindows_of_isEmpty _ _ v v').keepsClasses_of_isContactDiagram hx (hW x hv) (hW x' hv')

/-- **The strips of a contact diagram** have its classes over the integers. -/
theorem exists_isStripBook_keepsClasses (hx : IsContactDiagram o α v.diagram x) :
    ∃ (n d : ℕ) (L : Knot.Link (𝓡 3) M n) (π : M → ℂ) (T : Knot.Tube L) (δ : ℝ)
      (E : Fin d → ℝ × ℝ → M), IsSupportingOpenBook o α L π ∧ (∀ q ∈ L.carrier, π q = 0) ∧
      IsStripBook o T π δ E ∧ w ∈ openPage L π ∧ (∀ i, w ∉ E i '' (Icc 0 1 ×ˢ Icc (-1) 1)) ∧
      ∃ η > 0, ∀ c : ℝ, |c| < η → ∀ (v₁ : FloerVertex (reversedBased o w) Flavour.hat s)
        (H : ℝ → M ≃ₜ M) (x₁ : v₁.diagram.Generator), IsPageTurn L π H →
          IsBookGenerator T π δ E H c v₁.diagram x₁ →
            KeepsClasses v x v₁ x₁ ∧ KeepsClasses v₁ x₁ v x := by
  obtain ⟨n, L, π, H, F, hB, hL, h, hxF⟩ := exists_isContactBook hx
  obtain ⟨-, -, T, hT, hπ⟩ := hB.2.1
  have hw := h.basepoint_mem
  rw [v.inclusion_basepoint] at hw
  have hFw : ∀ i, arc (F i) ⊆ {w}ᶜ := by
    rintro i _ ⟨t, ht, rfl⟩ he
    exact hw.2 (mem_iUnion.2 ⟨i, (t, 0), ⟨ht, by norm_num⟩, he⟩)
  rcases Nat.eq_zero_or_pos v.diagram.genus with hg | hg
  · -- without circles there is one generator
    obtain ⟨δ, E, hE, hEw, hdisc, -⟩ :=
      h.exists_nearStrips hT hπ isOpen_compl_singleton hFw
    refine ⟨n, _, L, π, T, δ, E, hB, hL,
      isStripBook_of_disc h.pos h.isOpenBook hT hπ hE hdisc, hw.1, fun i hi => hEw i hi rfl, 1,
      one_pos, fun c _ v₁ H₁ x₁ hH₁ hx₁ => ?_⟩
    have hg₁ := hx₁.genus_eq.trans hg
    exact ⟨keepsClasses_of_genus_eq_zero hx hg hg₁,
      keepsClasses_of_genus_eq_zero (hx₁.isContactDiagram hB hH₁) hg₁ hg⟩
  · obtain ⟨δ, E, η, Z, Ψ, hE, hEw, hdisc, hη, hΨ, hd, hZ, hs, hc, hp, hxZ, hcl⟩ :=
      h.exists_isFramed hg hT hπ hxF isOpen_compl_singleton hFw
    refine ⟨n, _, L, π, T, δ, E, hB, hL,
      isStripBook_of_disc h.pos h.isOpenBook hT hπ hE hdisc, hw.1, fun i hi => hEw i hi rfl, η, hη,
      fun c hc' v₁ H₁ x₁ hH₁ hx₁ => ?_⟩
    have h1 := hcl c hc' H₁ v₁.diagram x₁ hH₁ hx₁
    have hb : v₁.diagram.lowerBody = v.diagram.lowerBody := by
      obtain ⟨e, p, hD, -⟩ := hx₁
      exact hD.lowerBody_eq.trans h.lowerBody_eq.symm
    have hpre : ∀ c : Circle → v.diagram.Surface,
        v.diagram.inclusion ⁻¹' range (v.diagram.inclusion ∘ c) = range c := fun c => by
      rw [range_comp,
        preimage_image_eq _ v.diagram.isDiagram.complexStructure.isEmbedding.injective]
    have h2 := joinsWindows_of_followsFreely hg hb hΨ hd hZ hs hc hp
      (by simpa only [hpre] using hxZ.lower) (by simpa only [hpre] using hxZ.upper) h1.lower
      h1.upper
    exact ⟨h2.keepsClasses_of_isContactDiagram hx hxZ.meeting_eq h1.meeting_eq,
      h2.symm.keepsClasses_of_isContactDiagram (hx₁.isContactDiagram hB hH₁) h1.meeting_eq
        hxZ.meeting_eq⟩

end FurtherProofs.ContactClass
