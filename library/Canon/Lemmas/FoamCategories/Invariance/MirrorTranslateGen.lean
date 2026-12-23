/-
The translated mirror image on the generating diagrams.
-/
import Canon.Lemmas.FoamCategories.Invariance.MirrorTranslate

/-!
# Values of the translated mirror image

Reading from right to left and sending `λ` to `v - λ` maps a generating diagram to a multiple of
one generating diagram (`FoamCat.translatedMirror_gen`), and the crossing `τ_ij` to `-τ_ji`
(`FoamCat.translatedMirror_gen_cross`).
-/

universe u v w

open PresentedBicategory KacMoody

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {c c' : X → I → kˣ} {t : X}

/-- The value on a generator between two words, over a named weight. -/
theorem translatedMirror_gen {g g' : X → Gen I X (LeftGen I X)} {s : X → k} {w : List (Letter I)}
    (hg : ∀ mu, translatedMirrorGen α t (g mu) = g' (t - wordAct (act α) w mu))
    (hs : ∀ mu, translatedMirrorSign α c c' t (g mu) = s mu) (lam M : X) (u u' : List (Letter I))
    (hM : t - wordAct (act α) (u ++ w ++ u') lam = M) :
    mirrorCell k (translatedMirrorGen α t) (translatedMirrorSign α c c' t)
        (gen k α lam u g u') =
      s (wordAct (act α) u' lam) • gen k α M u'.reverse g' u.reverse := by
  subst hM
  rw [gen, mirrorCell_ι, gen, hg, hs, List.append_assoc, wordAct_append, wordAct_append,
    wordAct_reverse (neg := fun z => t - z) (act_sub_mirror t)]

variable (M lam : X) (u u' : List (Letter I)) (i j : I)

/-- The crossing `τ_ij` goes to `-τ_ji`. -/
theorem translatedMirror_gen_cross
    (hM : t - wordAct (act α) (u ++ [(1, i), (1, j)] ++ u') lam = M) :
    mirrorCell k (translatedMirrorGen α t) (translatedMirrorSign α c c' t)
        (gen k α lam u (Gen.cross i j) u') = -gen k α M u'.reverse (Gen.cross j i) u.reverse := by
  rw [translatedMirror_gen (g' := Gen.cross j i) (s := fun _ => -1) (w := [(1, i), (1, j)])
    (fun mu => ?_) (fun mu => ?_) lam M u u' hM, neg_one_smul]
  · simp [translatedMirrorGen, regionGen, mirrorGen, Gen.cross, Gen.reg]
    abel
  · simp [translatedMirrorSign, translatedMirrorGen, regionGen, mirrorGen, mirrorSign, bubbleScale,
      Gen.cross]

end FoamCat
