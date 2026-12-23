/-
Images of families of circles under diffeomorphisms between the surfaces of two diagrams.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.NearbyMaps.Proofs.MarkedSides
import Canon.Lemmas.FurtherProofs.FloerNaturality.Potentials.Proofs.SidedFamilies
import Canon.Lemmas.FurtherProofs.FloerNaturality.References.IsReference

/-!
# Images of families of circles

A diffeomorphism between the surfaces of two diagrams with one basepoint, which carries the
basepoint to the basepoint, carries families of circles that can serve in a diagram to such
families, and related families to related ones.

## Main definition

* `FurtherProofs.FloerNaturality.imageCircles`: the images of the circles.

## Main results

* `FurtherProofs.FloerNaturality.isDiagramFamily_imageCircles`: they can serve in a diagram.
* `FurtherProofs.FloerNaturality.areEquivalentFamilies_of_image`: related families.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {P Q : PointedDiagram} {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface}
  (hd : Q.d = P.d)

variable (Φ) in
/-- The images of the circles of a family. -/
def imageCircles (a : CircleFamily P) : CircleFamily Q := fun i => Φ ∘ a (Fin.cast hd i)

/-- The images are the circles of the family. -/
theorem range_imageCircles (a : CircleFamily P) :
    (range fun i => range (Φ ∘ a i)) = range (range ∘ imageCircles Φ hd a) :=
  ((finCongr hd).surjective.range_comp fun i => range (Φ ∘ a i)).symm

variable {m : Fin P.k} {m' : Fin Q.k} (h₁ : P.k = 1) (h₂ : Q.k = 1) (hw : Φ (P.w m) = Q.w m')
include hd h₁ h₂ hw

/-- **Images of circles of diagrams** are circles of diagrams. -/
theorem isDiagramFamily_imageCircles {a : CircleFamily P} (ha : IsDiagramFamily P a) :
    IsDiagramFamily Q (imageCircles Φ hd a) := by
  have h := ((isDiagramFamily_iff_isSystem h₁).1 ha).map Φ
  rw [range_w_eq_singleton h₁ P.w m, image_singleton, hw] at h
  refine (isDiagramFamily_iff_isSystem h₂).2 (range_w_eq_singleton h₂ Q.w m' ▸ ?_)
  have key : ∀ {d : ℕ} (e : Q.d = d) {c : Fin d → Circle → Q.Surface},
      MOV.IsSystem {Q.w m'} c → MOV.IsSystem {Q.w m'} fun i => c (Fin.cast e i) := by
    rintro _ rfl c hc
    exact hc
  exact key hd h

omit h₁ in
/-- **Related families** are carried to related families. -/
theorem areEquivalentFamilies_of_image {a b : CircleFamily P} {a' b' : CircleFamily Q}
    (h : AreEquivalentFamilies (P.w m) a b) (ha' : IsDiagramFamily Q a')
    (hb' : IsDiagramFamily Q b') (ha : (range fun i => range (Φ ∘ a i)) = range (range ∘ a'))
    (hb : (range fun i => range (Φ ∘ b i)) = range (range ∘ b')) :
    AreEquivalentFamilies (Q.w m') a' b' := by
  have hs : ∀ {c : CircleFamily Q}, IsDiagramFamily Q c → MOV.IsSystem {Q.w m'} c := fun hc =>
    range_w_eq_singleton h₂ Q.w m' ▸ (isDiagramFamily_iff_isSystem h₂).1 hc
  have h' := areEquivalentFamilies_map Φ h
  rw [hw] at h'
  have key : ∀ {d : ℕ} (_ : Q.d = d) {c e : Fin d → Circle → Q.Surface},
      range (range ∘ c) = range (range ∘ a') → range (range ∘ e) = range (range ∘ b') →
      AreEquivalentFamilies (Q.w m') c e → AreEquivalentFamilies (Q.w m') a' b' := by
    rintro _ rfl c e hc he h
    exact .head (.inl ((hs ha').isSmoothCircleIsotopy hc))
      (h.tail (.inl (MOV.isSmoothCircleIsotopy_symm ((hs hb').isSmoothCircleIsotopy he))))
  exact key hd ha hb h'

end FurtherProofs.FloerNaturality
