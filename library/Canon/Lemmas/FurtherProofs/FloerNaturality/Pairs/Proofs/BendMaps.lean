/-
Bends of pairs of handlebodies commute with diffeomorphisms.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.BendMotions
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.PairBends
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.SewnMotions

/-!
# Bends of pairs and diffeomorphisms

A diffeomorphism of a based surface that keeps the circle of a handle and its dual circle acts on
the complexes of the pairs of handlebodies with one more handle each, and after surgery on those of
the pairs without it. The bends commute with the two actions.

## Main results

* `FurtherProofs.FloerNaturality.exists_pairMap_eq`: the isomorphism of a diffeomorphism depends
  only on its action on loops.
* `FurtherProofs.FloerNaturality.IsPairBend.comp_pairMap_of_actsAs`: diffeomorphisms that
  correspond on loops.
* `FurtherProofs.FloerNaturality.IsPairBend.comp_pairMap`: a diffeomorphism and the one that it
  induces.
-/

open CategoryTheory Set Canon HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F F' : BasedSurface} {E : PointedDiagram} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {m : Fin E.k} {L₀ L N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {d' : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'}
  {K : Cut F'} {e : K.Dual} {β : Diffeo F K.base} [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour}
  {P Q : BodyPair F} {P' Q' : BodyPair F'} (hk : E.k = 1) (hd : F.IsReadOn (E.w m) d)
  (hd' : F'.IsReadOn (oldMap c (E.w m)) d')
  (hK : K.curve.range = d' '' (newMap c '' range torusLower))
  (he : e.curve.range = d' '' (newMap c '' range torusUpper))
  (hβ : ∀ x ∉ (c.coord 0).source, β (d x) = K.cap.toFun (d' (oldMap c x)))

/-- Diffeomorphisms that agree on loops have the same isomorphism. -/
theorem exists_pairMap_eq {g g' : Diffeo F F} (hg : g.loops = g'.loops)
    (h' : BodyPair.move g' P = Q) (v : PairVertex d m f P) (w : PairVertex d m f Q) :
    ∃ h : BodyPair.move g P = Q, pairMap hk hd h v w = pairMap hk hd h' v w := by
  have ht := Diffeo.isTrivial_symm_trans hg.symm
  have e : g'.trans (g'.symm.trans g) = g :=
    Diffeo.ext fun x => congrArg g (g'.toDiffeomorph.symm_apply_apply x)
  have hm : BodyPair.move (g'.symm.trans g) Q = Q := bodyPairs.move_of_isTrivial _ ht Q
  have h : BodyPair.move (g'.trans (g'.symm.trans g)) P = Q :=
    (bodyPairs.move_trans _ _ P).trans ((congrArg _ h').trans hm)
  have h₁ := pairMap_trans hk hd h' hm h v w w
  rw [pairMap_of_isTrivial hk hd ht, vertexIso_self, Iso.trans_refl] at h₁
  generalize g'.trans (g'.symm.trans g) = k at e h h₁
  subst e
  exact ⟨h, h₁.symm⟩

variable (hL₀ : IsShrunkCoordinate L.coord L₀.coord (1 / 2)) {l : ℝ}
  (hL : IsShrunkCoordinate N.coord L.coord l)
include hL₀ hL

/-- **Bends and diffeomorphisms** that keep the circles of the handle. -/
theorem IsPairBend.comp_pairMap_of_actsAs {hP : BodyPair.bend K e (BodyPair.move β P) = P'}
    {hQ : BodyPair.bend K e (BodyPair.move β Q) = Q'} {g' : Diffeo F' F'} {g : Diffeo F F}
    (hg : K.ActsAs β g' g) (hge : g' '' e.curve.range = e.curve.range) (h : BodyPair.move g P = Q)
    (h' : BodyPair.move g' P' = Q') {v : PairVertex d m f P}
    {v' : PairVertex (E := N.model hc) d' m f P'} {w : PairVertex d m f Q}
    {w' : PairVertex (E := N.model hc) d' m f Q'} {b b₁}
    (hb : IsPairBend L hk hd hd' hK he hβ hP v v' b)
    (hb₁ : IsPairBend L hk hd hd' hK he hβ hQ w w' b₁) :
    b ≫ (pairMap (E := N.model hc) hk hd' h' v' w').hom = (pairMap hk hd h v w).hom ≫ b₁ := by
  obtain ⟨g₁', g₁, σ, T, hl, hA, hT, hX, hXo, hXn⟩ :=
    exists_sewn_diffeo hk hd hd' hK he hβ hL₀ hL hg.image_curve hge
  obtain ⟨h₁, e₁⟩ := exists_pairMap_eq hk hd (hA.loops_eq hg hl) h v w
  obtain ⟨h₁', e₁'⟩ := exists_pairMap_eq (E := N.model hc) hk hd' hl h' v' w'
  rw [← e₁, ← e₁']
  exact IsBend.comp_moveIso hT hXo hXn _ _ (dependsOnCircles_pairTuples (E := N.model hc) hk _) hX
    hL₀ hL (fun _ hX => carries_pair_of_isTrivial hk hd hX) hb hb₁

/-- **Bends and diffeomorphisms**: a diffeomorphism that keeps the circles of the handle, and the
one that it induces after surgery. -/
theorem IsPairBend.comp_pairMap {hP : BodyPair.bend K e (BodyPair.move β P) = P'}
    {hQ : BodyPair.bend K e (BodyPair.move β Q) = Q'} {g' : Diffeo F' F'} {g : Diffeo F F}
    (hg : K.Induces K g' (β.symm.trans (g.trans β))) (hge : g' '' e.curve.range = e.curve.range)
    (h : BodyPair.move g P = Q) (h' : BodyPair.move g' P' = Q') {v : PairVertex d m f P}
    {v' : PairVertex (E := N.model hc) d' m f P'} {w : PairVertex d m f Q}
    {w' : PairVertex (E := N.model hc) d' m f Q'} {b b₁}
    (hb : IsPairBend L hk hd hd' hK he hβ hP v v' b)
    (hb₁ : IsPairBend L hk hd hd' hK he hβ hQ w w' b₁) :
    b ≫ (pairMap (E := N.model hc) hk hd' h' v' w').hom = (pairMap hk hd h v w).hom ≫ b₁ :=
  comp_pairMap_of_actsAs hk hd hd' hK he hβ hL₀ hL hg.actsAs hge h h' hb hb₁

end FurtherProofs.FloerNaturality
