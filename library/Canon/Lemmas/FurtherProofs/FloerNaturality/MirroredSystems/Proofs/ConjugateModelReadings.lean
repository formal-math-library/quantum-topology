/-
The complexes at conjugate vertices, read on all surfaces from the other side.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.MirroredSystems.Proofs.ConjugateReadings
import Canon.Lemmas.FurtherProofs.FloerNaturality.MirroredSystems.Proofs.ModelMirrors
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.ModelReading
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.ReadComplexes

/-!
# Conjugate vertices on all surfaces

On every surface on which a diagram is read, the isomorphism of the complex at a vertex with that at
the conjugate vertex is the isomorphism of the complex of the pair of handlebodies with that of the
pair from the other side.

## Main results

* `FurtherProofs.FloerNaturality.homAll_mirror`: the complexes on all surfaces.
-/

noncomputable section

open CategoryTheory Canon HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis
  FurtherTheory.FloerNaturality
open scoped Manifold ContDiff ENNReal

namespace FurtherProofs.FloerNaturality

open BasedSurface

private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {X : BasedThreeManifold} {f : Flavour} {t t' : X.SpinClass}
  (ht : SmoothEulerStructure.conj t = t') {n : FloerVertex X f t}

/-- The complex at the conjugate vertex over the models. -/
private theorem hom_mirror {g g' : ℕ} (s : Diffeo (modelSurface g).reverse (modelSurface g'))
    {P : BodyPair (modelSurface g)} {P' : BodyPair (modelSurface g')}
    {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ modelSurface g}
    {d' : (conjugateVertex ht n).diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ modelSurface g'}
    (hP : BodyPair.move s P.turn = P') (h : IsDiagramPair t n.diagram d P)
    (h' : IsDiagramPair t' (conjugateVertex ht n).diagram d' P')
    (hd : ∀ x, d' (conjugateHomeomorph n.diagram x) = s (d x)) :
    (pairReading f t).hom h ≫ ((pairMirrors f).isoModels s hP).hom =
      (conjugateIso ht n).hom ≫ (pairReading f t').hom h' := by
  obtain rfl := ModelTheory.Mirrors.eq_of_diffeo_reverse (M := pairModel f) s
  match g with
  | 0 => exact (isEmpty_bodyPair.false P).elim
  | g + 1 => exact h.hom_comp_pairMirror ht _ _ hP h' hd _ _

/-- **The complex at the conjugate vertex** on all surfaces is read in that of the pair from the
other side. -/
theorem homAll_mirror {F F' : BasedSurface} (s : Diffeo F.reverse F') {P : BodyPair F}
    {P' : BodyPair F'} {d : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
    {d' : (conjugateVertex ht n).diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'}
    (hP : BodyPair.move s P.turn = P') (h : IsDiagramPair t n.diagram d P)
    (h' : IsDiagramPair t' (conjugateVertex ht n).diagram d' P')
    (hd : ∀ x, d' (conjugateHomeomorph n.diagram x) = s (d x)) :
    (pairReading f t).homAll h ≫ ((pairMirrors f).all s hP).hom =
      (conjugateIso ht n).hom ≫ (pairReading f t').homAll h' :=
  hom_mirror ht _ _ (h.map ((pairModel f).chart F)) (h'.map ((pairModel f).chart F')) fun x =>
    congrArg ((pairModel f).chart F') ((hd x).trans (congrArg s
      (((pairModel f).chart F).toDiffeomorph.symm_apply_apply (d x)).symm))

end FurtherProofs.FloerNaturality

end
