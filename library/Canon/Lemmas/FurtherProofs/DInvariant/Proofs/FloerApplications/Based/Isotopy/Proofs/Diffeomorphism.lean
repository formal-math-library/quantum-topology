import Canon.Lemmas.FloerApplications.Based.CONT.Isothermal.DeformedDiagram
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Based.Isotopy.Proofs.Biholomorphism

/-!
# Diffeomorphisms and hat groups

An orientation preserving diffeomorphism of based diagrams gives a deformation of the complex
structure with ends biholomorphic to the two diagrams.  If admissible diagrams have the same hat
groups as themselves for any two data, and at parameters near a given one those of the given one,
then, as the line is connected, the two diagrams have the same hat groups (Ozsváth and Szabó,
Holomorphic disks, p.50).

## Main results

* `FurtherProofs.DInvariant.FarFloer.Based.hasSameHatGroups_of_isPointedDiffeomorphism`: the
  diffeomorphism case of the moves.
-/

open Set Function Filter HeegaardFloer FloerAnalysis

open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Based

open _root_.FarFloer.Based

/-- **Diffeomorphic diagrams have the same hat groups**, from independence of the data on
admissible diagrams and local independence of the parameter of a deformation. -/
theorem hasSameHatGroups_of_isPointedDiffeomorphism
    (hsame : ∀ P : BasedDiagram, P.IsAdmissible → HasSameHatGroups P P)
    (hlocal : ∀ (D₀ D₁ : BasedDiagram)
      (F : FloerAnalysis.Beltrami.Deformation D₀.Surface D₁.Surface), D₀.IsAdmissible →
        ∀ t₀, ∀ᶠ t in 𝓝 t₀, HasSameHatGroups (FarFloer.Based.Beltrami.Deformation.diagramAt F t₀)
          (FarFloer.Based.Beltrami.Deformation.diagramAt F t))
    (P Q : BasedDiagram) (e : P.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface) (hP : P.IsAdmissible)
    (hQ : Q.IsAdmissible) (he : P.IsPointedDiffeomorphism Q e) : HasSameHatGroups P Q := by
  set F := FloerAnalysis.Beltrami.Deformation.ofDiffeomorph e he.1 with hF
  obtain ⟨σ₀, -, hl₀, hu₀, hw₀⟩ :=
    FarFloer.Based.Beltrami.Deformation.exists_biholomorph_diagramAt_zero F (t :=
        0) Real.smoothTransition.zero
  obtain ⟨σ₁, -, hl₁, hu₁, hw₁⟩ :=
    FarFloer.Based.Beltrami.Deformation.exists_biholomorph_diagramAt_one e he (t :=
        1) Real.smoothTransition.one
  let at_ : ℝ → BasedDiagram := FarFloer.Based.Beltrami.Deformation.diagramAt F
  have hrefl : ∀ t, HasSameHatGroups (at_ t) (at_ t) := fun t =>
    hsame _ (FarFloer.Based.Beltrami.Deformation.isAdmissible_diagramAt F hP t)
  have hsymm : ∀ {A B : BasedDiagram}, HasSameHatGroups A B → HasSameHatGroups B A :=
    fun h => h.symm
  have htrans : ∀ {A B C : BasedDiagram}, HasSameHatGroups A B → HasSameHatGroups B C →
      HasSameHatGroups A C := fun h h' => ⟨h.1.trans h'.1, h'.2.trans h.2⟩
  have h₀ : HasSameHatGroups P (at_ 0) :=
    hsymm (hasSameHatGroups_of_biholomorph hl₀ hu₀ hw₀ (hrefl 0) (hsame _ hP))
  have h₁ : HasSameHatGroups (at_ 1) Q :=
    hasSameHatGroups_of_biholomorph hl₁ hu₁ hw₁ (hrefl 1) (hsame _ hQ)
  have huniv : {s | HasSameHatGroups (at_ 0) (at_ s)} = univ :=
    IsClopen.eq_univ ⟨⟨?_⟩, ?_⟩ ⟨0, hrefl 0⟩
  · exact htrans (htrans h₀ (huniv.ge (mem_univ (1 : ℝ)))) h₁
  · refine isOpen_iff_mem_nhds.2 fun s hs => ?_
    filter_upwards [hlocal P Q F hP s] with t ht h
    exact hs (htrans h (hsymm ht))
  · exact isOpen_iff_mem_nhds.2 fun s hs =>
      (hlocal P Q F hP s).mono fun t ht => htrans hs ht

end FurtherProofs.DInvariant.FarFloer.Based

end
