/-
Bends between the complexes of pairs of handlebodies.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BentPairs
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.VertexBends

/-!
# Bends of pairs of handlebodies

The surface of a diagram with a torus in the place of a disc is read on a based surface with a
handle.  The complexes of a pair of handlebodies are compared with those of the pair that has one
more handle each.

## Main definition

* `FurtherProofs.FloerNaturality.IsPairBend`: bends of pairs of handlebodies.
-/

open CategoryTheory Set Canon HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F F' : BasedSurface} {E : PointedDiagram} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {m : Fin E.k} (L : NeckPlace E) {N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {d' : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'}
  {K : Cut F'} {e : K.Dual} {β : Diffeo F K.base} [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour}
  (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d) (hd' : F'.IsReadOn (oldMap c (E.w m)) d')
  (hK : K.curve.range = d' '' (newMap c '' range torusLower))
  (he : e.curve.range = d' '' (newMap c '' range torusUpper))
  (hβ : ∀ x ∉ (c.coord 0).source, β (d x) = K.cap.toFun (d' (oldMap c x))) {P : BodyPair F}
  {P' : BodyPair F'} (hP : BodyPair.bend K e (BodyPair.move β P) = P')

/-- **Bends of pairs of handlebodies**: the morphism `g` from the complex of the pair `P` to that of
the pair `P'` with one more handle each is the bend morphism of every vertex that is good for the
disc `L`. -/
abbrev IsPairBend (v : PairVertex d m f P) (v' : PairVertex (E := N.model hc) d' m f P')
    (g : v.complex ⟶ v'.complex) : Prop :=
  IsBend L (isSidedClass_isPairSetting hk hd) (hasReferences_isPairSetting hk hd)
    (N.bends_bodyPair hc hk hd hd' hK he hβ hP)
    (isSidedClass_isPairSetting (E := N.model hc) (m := m) hk hd')
    (hasReferences_isPairSetting (E := N.model hc) (m := m) hk hd') v v' g

end FurtherProofs.FloerNaturality
