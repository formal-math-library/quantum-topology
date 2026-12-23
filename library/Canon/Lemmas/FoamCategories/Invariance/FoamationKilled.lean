/-
A foamation factors through the completed hom categories without unbounded weights.
-/
import Canon.FoamCategories.LadderComplex
import Canon.Lemmas.FoamCategories.Foamation.Rungs
import Canon.FoamCategories.Foamation
import Canon.Lemmas.FoamCategories.Invariance.KilledWeights

/-!
# A foamation kills the unbounded weights

* `FoamCat.IsFoamation.isZero_map_passesThrough`: the web of a word through an unbounded weight
  is zero.
* `FoamCat.IsFoamation.killedLift`: the induced functor on the hom categories without these
  weights.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {m n : ℕ} {k : Type u} [CommRing k]
  {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}

/-- The web of a word through a weight that is not bounded leads to the zero object. -/
theorem wordAct_rungWord_of_not_bounded (u v : List (Letter (Fin (m - 1)))) (lam : Fin m → ℤ)
    (hv : ¬ IsBounded n (wordAct (act (glRoot m)) v lam)) :
    wordAct (webAct n) (rungWord n (u ++ v) lam)
      (if IsBounded n lam then some (eraseZeros (labels lam)) else none) = none := by
  rw [rungWord_append, wordAct_append]
  rcases wordAct_rungWord n v lam with h | h
  · rw [h, wordAct_webAct_none]
  · rw [h, if_neg hv, wordAct_webAct_none]

/-- A word through a weight that is not bounded goes to zero. -/
theorem IsFoamation.isZero_map_passesThrough (h : IsFoamation n Φ)
    {w : List (Letter (Fin (m - 1)))} {lam mu : Fin m → ℤ}
    (hw : wordAct (act (glRoot m)) w lam = mu) {u v : List (Letter (Fin (m - 1)))}
    (he : w = u ++ v) (hv : ¬ IsBounded n (wordAct (act (glRoot m)) v lam)) (t : ℤ) :
    Limits.IsZero (Φ.map (glWord k w lam mu hw t)) := by
  obtain ⟨ι, -⟩ := h.images
  refine Limits.IsZero.of_iso ?_ (ι _ lam mu hw t)
  rw [webSum, dif_neg]
  · refine (Limits.IsZero.iff_id_eq_zero _).2 ?_
    funext x
    exact x.elim
  · rintro ⟨h₁, h₂⟩
    refine h₂ (h₁ ▸ ?_)
    rw [h.obj_weight, eraseObject_foamObj, he]
    exact wordAct_rungWord_of_not_bounded u v lam hv

/-- The extension of a foamation to images of idempotents kills the words through weights that
are not bounded. -/
theorem IsFoamation.id_completedFunctor_eq_zero (h : IsFoamation n Φ) {lam mu : Fin m → ℤ}
    {z : GlCompletedHom (k := k) lam mu}
    (hz : killedObjects {nu | ¬ IsBounded n nu} lam mu z) :
    𝟙 ((completedFunctor Φ lam mu).obj z) = 0 := by
  obtain ⟨f, t, ⟨u, v, he, hv⟩, rfl⟩ := hz
  refine Idempotents.Karoubi.hom_ext _ _ ?_
  exact (h.isZero_map_passesThrough f.2 he hv t).eq_of_src _ _

/-- The functor that a foamation gives on the completed hom category without the weights that
are not bounded. -/
def IsFoamation.killedLift (h : IsFoamation n Φ) (lam mu : Fin m → ℤ) :
    KilledHom (k := k) (α := glRoot m) (h := (QuantumGroup.ReductiveDatum.gl m).coroot)
      (Q := glQ k m) (c := glBubble k m) {nu | ¬ IsBounded n nu} lam mu ⥤
    (completedObj Φ lam ⟶ completedObj Φ mu) :=
  @liftObjectQuotient _ _ _ _ _ _ _ (completedFunctor Φ lam mu)
    (completedFunctor_additive Φ h.additive lam mu) fun _ hz => h.id_completedFunctor_eq_zero hz

/-- An isomorphism without the unbounded weights gives one of the images under a foamation. -/
theorem IsFoamation.nonempty_iso_of_killed (h : IsFoamation n Φ) {lam mu : Fin m → ℤ}
    {P P' : GlCompletedHom (k := k) lam mu}
    (e : Nonempty ((killedFunctor {nu | ¬ IsBounded n nu} lam mu).obj P ≅
      (killedFunctor {nu | ¬ IsBounded n nu} lam mu).obj P')) :
    Nonempty ((completedFunctor Φ lam mu).obj P ≅ (completedFunctor Φ lam mu).obj P') :=
  e.map fun f => ((h.killedLift lam mu).mapIso f :)

end FoamCat

end
