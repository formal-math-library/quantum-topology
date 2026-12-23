/-
The constant of the orientations of a rectangle patched with a strip at an infinite end.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.SpliceInverse
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.EndBlocks

/-!
# The sign of a gluing at an infinite end

A potential of a rectangle and one of the strip are patched at the end `σ` of the rectangle, the
strip at the time `2 σ T`.  A number is the sign of this gluing for three orientations when, for
long necks and every potential of the new ends that the patching fits well, each pair of fine
blocks of framings of the pieces gives the appended border that number times the orientations of
the pieces and the sign of reordering, the rectangle first.  So the sign is one number for all
pieces, framings, necks and glued potentials (Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, proof of Theorem 8.16, with signs).

## Main definitions

* `FloerTheory.RectangleSigns.IsVertexSign`: the sign of the gluing.

## Main results

* `FloerTheory.RectangleSigns.exists_eval_of_stripForms`,
  `FloerTheory.RectangleSigns.exists_eval_of_pointForms`: the borders of both pieces evaluate, so
  they have blocks.
-/

open Set Filter Topology
open HeegaardFloer (strip stripForms StripBorder)
open SingularInstanton FloerAnalysis FloerAnalysis.Punctured FloerAnalysis.Orientation
open FarFloer.Signs
open scoped ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {h : ℝ} {hh : 1 / 5 ≤ h}

/-- `κ` is the sign of gluing at the end `σ` the potentials with the ends `φ` of a rectangle of
height `h`, oriented by `sgn`, and those with the ends `e`, `e'` of the strip, oriented by `s`, to
the potentials with the ends `φ'`, oriented by `sgn'`. -/
def IsVertexSign (σ : ℤˣ) (hh : 1 / 5 ≤ h) (φ φ' : Fin 4 → Fin d → ℝ) (e e' : Fin d → ℝ)
    (s : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ)
    (sgn sgn' : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hh → ℤ) (κ : ℤ) :
    Prop :=
  ∀ B S, IsRectanglePotential h φ B → IsPotential e e' S →
  ∀ (f : RectangleBorder d hh) (g : StripBorder d),
    f.IsFraming (rectangleModelMap hh B) ⊤ ⊤ (pointForms d 4 (isSpaced_pair hh)) →
    IsModelFraming g S →
  ∀ (ℓ : Fin f.n → RectangleW d hh →L[ℝ] ℝ)
    (ℓ' : Fin g.n → PuncturedSections d isSpaced_empty 4 →L[ℝ] ℝ),
    (∀ i u, f.Q u i = ℓ i u) →
    (∀ i, ∀ u : sectionSubmodule d, g.Q u i =
      ℓ' i ((spacedStripRealisation two_lt_four four_ne_top).emb u)) →
  ∀ c : ℝ, ∃ η > 0, ∀ᶠ T in atTop, ∀ (hT : 4 ≤ T) (hF : IsFarBelow ({0, h} : Finset ℝ) T) B',
    IsRectanglePotential h φ' B' →
    (endPatching d 4 σ (isSpaced_pair hh) le_rfl hT hF).IsPatched (rectangleModelMap hh B')
      (rectangleModelMap hh B) (spacedStripMap S) c η →
    HasValue (endPatching d 4 σ (isSpaced_pair hh) le_rfl hT hF)
      (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top)
      (spacedStripRealisation two_lt_four four_ne_top)
      (pointRealisation d (isSpaced_pair hh) two_lt_four four_ne_top)
      (sgn' B') (sgn B) (s S) f g ℓ ℓ' η κ

/-- The evaluations of the strip are read by the sections of the strip without punctures. -/
theorem exists_eval_of_stripForms (hp : 2 < (4 : ℝ≥0∞)) (hp' : (4 : ℝ≥0∞) ≠ ⊤)
    {q : (ℝ × ℝ → Fin d → ℂ) → ℝ} (hq : q ∈ stripForms d) :
    ∃ x ∈ strip, ∃ a : (Fin d → ℂ) →L[ℝ] ℝ, ∀ u : sectionSubmodule d,
      q u = a (rep ((spacedStripRealisation (p := 4) hp hp').emb u) x) := by
  obtain ⟨x, a, hx, rfl⟩ := hq
  exact ⟨x, hx, a, fun u => congrArg a (rep_spacedStrip_emb hp hp' u hx).symm⟩

/-- The evaluations on the punctured strip are read by themselves. -/
theorem exists_eval_of_pointForms (hp : 2 < (4 : ℝ≥0∞)) (hp' : (4 : ℝ≥0∞) ≠ ⊤)
    {q : RectangleW d hh → ℝ} (hq : q ∈ pointForms d 4 (isSpaced_pair hh)) :
    ∃ x ∈ puncturedStrip ({0, h} : Finset ℝ), ∃ a : (Fin d → ℂ) →L[ℝ] ℝ,
      ∀ u : (⊤ : Submodule ℝ (RectangleW d hh)),
        q u = a (rep ((pointRealisation d (isSpaced_pair hh) hp hp').emb u) x) := by
  obtain ⟨x, hx, a, rfl⟩ := hq
  exact ⟨x, hx, a, fun u => rfl⟩

end FloerTheory.RectangleSigns

end
