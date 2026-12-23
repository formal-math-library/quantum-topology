/-
The Floer complexes of official diagrams read over the model surfaces.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.PairModel
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.PairReadings
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.PairStabilisations
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.ComplexReading

/-!
# The reading of the Floer complexes

The chains of an official diagram are chains of its pair of handlebodies over the model surface.
The maps of diffeomorphisms and of stabilisations are there the isomorphisms of diffeomorphisms and
of bends.

## Main definitions

* `FurtherProofs.FloerNaturality.pairReading`.
-/

noncomputable section

open Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open scoped ENNReal

namespace FurtherProofs.FloerNaturality

private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- **The Floer complexes are read in the model** of pairs of handlebodies. -/
def pairReading (f : Flavour) {X : BasedThreeManifold} (s : X.SpinClass) :
    ComplexReading f s (pairModel f) where
  hom {g} _ _ P h := match g with
    | 0 => (isEmpty_bodyPair.false P).elim
    | g + 1 =>
      h.hom (modelStage g).k_eq_one (modelStage g).isReadOn_chart ((modelStage g).vertex f P)
  mono_hom {g} _ _ P h := match g with
    | 0 => (isEmpty_bodyPair.false P).elim
    | _ + 1 => h.mono_hom _ _ _
  hom_map {g} _ _ P _ _ h hP h' := match g with
    | 0 => (isEmpty_bodyPair.false P).elim
    | _ + 1 => h.hom_comp_pairMap _ _ hP h' _ _
  surface_hom {g} _ _ _ hφ h₀ _ _ P h h' hd := match g with
    | 0 => (isEmpty_bodyPair.false P).elim
    | _ + 1 => IsDiagramPair.surface_comp_hom _ _ hφ h₀ h h' hd _
  push_hom {g} _ _ hδ _ P h h' := match g with
    | 0 => (isEmpty_bodyPair.false P).elim
    | _ + 1 => IsDiagramPair.push_comp_hom _ _ hδ h h' _
  stabilisation_hom {g} _ _ _ _ _ _ hp _ hs _ hlong _ hφ h₀ _ _ P hd hd' hl hu ho := match g with
    | 0 => (isEmpty_bodyPair.false P).elim
    | g + 1 =>
      have h := (modelStage g).exists_disc.choose_spec.choose_spec
      IsPairBend.stabilisation_comp_hom _ _ _ _ _ _ h.1 h.2 _ hp hs hlong hφ h₀ hd hd' hl hu ho
        ((modelStage g).isBend_bendIso f P)

end FurtherProofs.FloerNaturality

end
