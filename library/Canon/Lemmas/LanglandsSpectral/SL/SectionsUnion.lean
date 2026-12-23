import Canon.Lemmas.LanglandsSpectral.SL.SectionRestriction
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal

/-!
# Relative sections over a union of two parts

When the family is a pushout of two parts along their overlap, relative sections are pairs of
sections over the parts with the same restriction.  If the sections over one part are affine over
the base and restriction from the other part to the overlap is affine, the sections over the whole
are affine over the base: no colimit of algebras is needed.

## Main results

* `LanglandsSpectral.isPullback_restrictEnds`: sections over a pushout.
* `LanglandsSpectral.isAffineMorphism_endsPushforward_of_isPushout`: affineness over a union.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat SSet.ArrowRetraction DerivedGeometry

noncomputable section

namespace LanglandsSpectral

variable {K Z₀ Z₁ Z₂ Z W₀ W₁ W₂ W : SSet.{u}}
  {z₀ : Z₀ ⟶ K} {z₁ : Z₁ ⟶ K} {z₂ : Z₂ ⟶ K} {z : Z ⟶ K}
  {p₀ : W₀ ⟶ Z₀} {p₁ : W₁ ⟶ Z₁} {p₂ : W₂ ⟶ Z₂} {p : W ⟶ Z}
  {a : Z₀ ⟶ Z₁} {b : Z₀ ⟶ Z₂} {c : Z₁ ⟶ Z} {d : Z₂ ⟶ Z}
  {ia : W₀ ⟶ W₁} {ib : W₀ ⟶ W₂} {ic : W₁ ⟶ W} {iD : W₂ ⟶ W}

/-- **Sections over a pushout** are pairs of sections over the parts that agree on the overlap. -/
theorem isPullback_restrictEnds [Mono a]
    (ha : a ≫ z₁ = z₀) (hb : b ≫ z₂ = z₀) (hc : c ≫ z = z₁) (hd : d ≫ z = z₂)
    (sa : IsPullback ia p₀ p₁ a) (sb : IsPullback ib p₀ p₂ b) (sc : IsPullback ic p₁ p c)
    (sd : IsPullback iD p₂ p d) (H : IsPushout a b c d) (hi : ia ≫ ic = ib ≫ iD) :
    IsPullback (restrictEnds hc sc) (restrictEnds hd sd) (restrictEnds ha sa)
      (restrictEnds hb sb) := by
  have hP : ∀ T : Over K, IsPushout (endMap T.hom a ha) (endMap T.hom b hb) (endMap T.hom c hc)
      (endMap T.hom d hd) := fun T ↦ isPushout_endMap T.hom ha hb hc hd H
  have s₀ : IsPullback (ia ≫ ic) p₀ p (a ≫ c) := sa.paste_horiz sc
  -- values over the overlap in the whole
  have key : ∀ {T : Over K} (f₁ : T ⟶ endsPushforward z₁ p₁) (f₂ : T ⟶ endsPushforward z₂ p₂),
      f₁ ≫ restrictEnds ha sa = f₂ ≫ restrictEnds hb sb ↔
        endMap T.hom a ha ≫ endsPushforward.adjunctMap f₁ ≫ ic =
          endMap T.hom b hb ≫ endsPushforward.adjunctMap f₂ ≫ iD := by
    intro T f₁ f₂
    have e₁ := congrArg (· ≫ ic) (adjunctMap_restrictEnds ha sa f₁)
    have e₂ := congrArg (· ≫ iD) (adjunctMap_restrictEnds hb sb f₂)
    simp only [Category.assoc] at e₁ e₂
    rw [← e₁, ← e₂, ← hi]
    refine ⟨fun h ↦ by rw [h], fun h ↦ endsPushforward.hom_ext (s₀.hom_ext h ?_)⟩
    rw [endsPushforward.adjunctMap_comp, endsPushforward.adjunctMap_comp]
  have w : restrictEnds hc sc ≫ restrictEnds ha sa = restrictEnds hd sd ≫ restrictEnds hb sb := by
    refine (key _ _).2 ?_
    rw [← Category.id_comp (restrictEnds hc sc), ← Category.id_comp (restrictEnds hd sd),
      adjunctMap_restrictEnds, adjunctMap_restrictEnds, ← Category.assoc, ← Category.assoc,
      (hP _).w]
  refine IsPullback.of_isLimit (c := PullbackCone.mk _ _ w) (PullbackCone.IsLimit.mk w
    (fun s => endsPushforward.lift s.pt
      ((hP s.pt).desc (endsPushforward.adjunctMap s.fst ≫ ic)
        (endsPushforward.adjunctMap s.snd ≫ iD) ((key _ _).1 s.condition))
      ((hP s.pt).hom_ext
        (by rw [IsPushout.inl_desc_assoc, Category.assoc, sc.w, ← Category.assoc,
          endsPushforward.adjunctMap_comp, endMap_end])
        (by rw [IsPushout.inr_desc_assoc, Category.assoc, sd.w, ← Category.assoc,
          endsPushforward.adjunctMap_comp, endMap_end])))
    (fun s => ?_) (fun s => ?_) fun s m h₁ h₂ => ?_)
  · refine endsPushforward.hom_ext (sc.hom_ext ?_ ?_)
    · rw [adjunctMap_restrictEnds, endsPushforward.adjunctMap_lift]
      exact IsPushout.inl_desc _ _ _ _
    · rw [endsPushforward.adjunctMap_comp, endsPushforward.adjunctMap_comp]
  · refine endsPushforward.hom_ext (sd.hom_ext ?_ ?_)
    · rw [adjunctMap_restrictEnds, endsPushforward.adjunctMap_lift]
      exact IsPushout.inr_desc _ _ _ _
    · rw [endsPushforward.adjunctMap_comp, endsPushforward.adjunctMap_comp]
  · refine endsPushforward.hom_ext ((hP s.pt).hom_ext ?_ ?_)
    · rw [← adjunctMap_restrictEnds hc sc, h₁, endsPushforward.adjunctMap_lift]
      exact (IsPushout.inl_desc _ _ _ _).symm
    · rw [← adjunctMap_restrictEnds hd sd, h₂, endsPushforward.adjunctMap_lift]
      exact (IsPushout.inr_desc _ _ _ _).symm

/-- **Affineness over a union.**  Sections over a pushout are affine over the base when those
over the first part are and restriction from the second part to the overlap is affine. -/
theorem isAffineMorphism_endsPushforward_of_isPushout [SSet.Quasicategory K] [Mono a]
    (ha : a ≫ z₁ = z₀) (hb : b ≫ z₂ = z₀) (hc : c ≫ z = z₁) (hd : d ≫ z = z₂)
    (sa : IsPullback ia p₀ p₁ a) (sb : IsPullback ib p₀ p₂ b) (sc : IsPullback ic p₁ p c)
    (sd : IsPullback iD p₂ p d) (H : IsPushout a b c d) (hi : ia ≫ ic = ib ≫ iD)
    (hp : SSet.leftFibrations p) (h₁ : IsAffineMorphism (endsPushforward z₁ p₁).hom)
    (h₂ : IsAffineMorphism (restrictEnds hb sb).left) :
    IsAffineMorphism (endsPushforward z p).hom := by
  have hp₁ := MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sc hp
  have := quasicategory_of_leftFibrations (endsPushforward.leftFibrations_hom (z := z₁) hp₁)
  have := quasicategory_of_leftFibrations (endsPushforward.leftFibrations_hom (z := z₀)
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sa hp₁))
  have sq : IsPullback (restrictEnds hd sd).left (restrictEnds hc sc).left (restrictEnds hb sb).left
      (restrictEnds ha sa).left :=
    ((isPullback_restrictEnds ha hb hc hd sa sb sc sd H hi).map (Over.forget K)).flip
  rw [← Over.w (restrictEnds hc sc)]
  exact (h₂.of_isPullback sq (leftFibrations_restrictEnds ha sa hp₁)).comp h₁

end LanglandsSpectral

end
