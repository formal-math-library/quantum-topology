/-
The complexes of pairs of handlebodies from the other side, over all surfaces.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.MirroredSystems.Proofs.MirroredSurgeries
import Canon.Lemmas.FurtherProofs.FloerNaturality.MirroredSystems.Proofs.TurnedModel
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.PairSurgeryModel

/-!
# The complexes of pairs from the other side

Over every surface the complex of a pair of handlebodies is isomorphic to that of the pair from the
other side.  The isomorphisms are natural, and they carry surgeries of the second handlebody to
surgeries of the first one.

## Main definitions

* `FurtherProofs.FloerNaturality.pairMirrors`: the isomorphisms over the model surfaces.

## Main results

* `FurtherProofs.FloerNaturality.upperHom_mirror`,
  `FurtherProofs.FloerNaturality.lowerHom_mirror`: surgeries.
-/

noncomputable section

open CategoryTheory Canon HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open scoped ENNReal

namespace FurtherProofs.FloerNaturality

open BasedSurface

private local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

variable (f : Flavour)

/-- **The complexes of pairs from the other side**, over the model surfaces. -/
def pairMirrors : (pairModel f).Mirrors where
  iso {g} _ P P' h := match g with
    | 0 => (isEmpty_bodyPair.false P).elim
    | g + 1 => pairMirror (modelStage g).k_eq_one (modelStage g).isReadOn_chart h
      ((modelStage g).vertex f P) ((modelStage g).vertex f P')
  iso_map {g} _ _ P _ _ h h' h'' := match g with
    | 0 => (isEmpty_bodyPair.false P).elim
    | _ + 1 => pairMirror_pairMap _ _ h h' h'' _ _ _
  map_iso {g} _ _ P _ _ h h' h'' := match g with
    | 0 => (isEmpty_bodyPair.false P).elim
    | _ + 1 => pairMap_pairMirror _ _ h h' h'' _ _ _

variable {f} {F F' : BasedSurface} {P Q : BodyPair F} {P' Q' : BodyPair F'}
  (s : Diffeo F.reverse F') (hP : BodyPair.move s P.turn = P') (hQ : BodyPair.move s Q.turn = Q')

/-- **Surgeries of the second handlebody** are surgeries of the first one from the other side. -/
theorem upperHom_mirror (h : P.IsUpperSurgery Q) (h' : P'.IsLowerSurgery Q') :
    (pairSurgeryModel f).toSurgeryTheory.upperHom h ≫ ((pairMirrors f).all s hQ).hom =
      ((pairMirrors f).all s hP).hom ≫ (pairSurgeryModel f).toSurgeryTheory.lowerHom h' :=
  (pairMirrors f).hom_all (φ := upperSurgeries f) (ψ := lowerSurgeries f)
    (fun {g} _ {P _ _ _} h h' hP hQ => match g with
      | 0 => (isEmpty_bodyPair.false P).elim
      | _ + 1 => upperSurgeryHom_comp_pairMirror _ _ hP hQ h h' _ _ _ _) s h h' hP hQ

/-- **Surgeries of the first handlebody** are surgeries of the second one from the other side. -/
theorem lowerHom_mirror (h : P.IsLowerSurgery Q) (h' : P'.IsUpperSurgery Q') :
    (pairSurgeryModel f).toSurgeryTheory.lowerHom h ≫ ((pairMirrors f).all s hQ).hom =
      ((pairMirrors f).all s hP).hom ≫ (pairSurgeryModel f).toSurgeryTheory.upperHom h' :=
  (pairMirrors f).hom_all (φ := lowerSurgeries f) (ψ := upperSurgeries f)
    (fun {g} _ {P _ _ _} h h' hP hQ => match g with
      | 0 => (isEmpty_bodyPair.false P).elim
      | _ + 1 => lowerSurgeryHom_comp_pairMirror _ _ hP hQ h h' _ _ _ _) s h h' hP hQ

end FurtherProofs.FloerNaturality

end
