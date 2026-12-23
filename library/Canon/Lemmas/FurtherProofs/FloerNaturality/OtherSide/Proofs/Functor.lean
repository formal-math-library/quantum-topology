/-
Functors of steps upside down.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.OtherSide.Proofs.Side

/-!
# Functors of steps upside down

A functor of steps of a based manifold can be read on the other sides of the splitting surfaces. A
loop of steps below a set is there a loop of steps above it. So, if the loops off a parallel copy of
a lower part are trivial for the functor and for the functor read on the other sides, then the loops
off a parallel copy of either part are trivial.

## Main definitions

* `FurtherProofs.FloerNaturality.otherSides`: the functor read on the other sides.
* `FurtherProofs.FloerNaturality.IsSimpleOffLower`: loops off a copy of the lower part.

## Main results

* `FurtherProofs.FloerNaturality.isSimpleOffParallels_of_lower`: both parts.
-/

open CategoryTheory Set FloerAnalysis FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

universe u v

noncomputable section

namespace FurtherProofs.FloerNaturality

open Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] (S : SideFunctor X C)

/-- **A functor of steps read on the other sides.** -/
def otherSides : SideFunctor X C where
  obj U := S.obj (otherSide U)
  carry d hd h := S.carry d hd (image_otherSide h)
  carry_trans d e f hd he hf _ _ h _ := S.carry_trans d e f hd he hf _ _ h _
  IsBend ψ φ := S.IsBend (turnedChart ψ) φ
  exists_isBend hψ hw := S.exists_isBend (isBendIn_turnedChart hψ) hw

/-- The loops off a parallel copy of the lower part of a splitting are trivial. -/
def IsSimpleOffLower : Prop :=
  ∀ ⦃f a : X.carrier → ℝ⦄ ⦃Z : X.carrier → E3⦄ ⦃U : BasedSide X⦄, IsMorseFunction (𝓡 3) f →
    IsSplitting f Z a → IsSplitting f Z f → a X.basepoint = 0 → f X.basepoint = 0 →
    (∀ x, x ≠ X.basepoint → a x ≤ 0 → f x < 0) → U.carrier = {x | f x < 0} →
      S.IsSimpleOff (BasedSide.IsAbove f {x | a x ≤ 0}) {x | a x ≤ 0} U

variable {S} {P P' : BasedSide X → Prop} {K : Set X.carrier} {U V W U' V' W' : BasedSide X}

/-- An isomorphism between the objects of two sides as one between those of equal sides. -/
private def recast (hU : U' = U) (hV : V' = V) (φ : S.obj U ≅ S.obj V) : S.obj U' ≅ S.obj V' :=
  eqToIso (congrArg S.obj hU) ≪≫ φ ≪≫ eqToIso (congrArg S.obj hV.symm)

private theorem recast_self (hU : U = U) (hV : V = V) (φ : S.obj U ≅ S.obj V) :
    recast hU hV φ = φ := by simp [recast]

private theorem eq_refl_of_recast_eq (hU hU' : U' = U) {φ : S.obj U ≅ S.obj U}
    (h : recast hU hU' φ = Iso.refl (S.obj U')) : φ = Iso.refl (S.obj U) := by
  subst hU
  rwa [recast_self] at h

private theorem recast_symm (hU : U' = U) (hV : V' = V) (φ : S.obj U ≅ S.obj V) :
    recast hV hU φ.symm = (recast hU hV φ).symm := by
  subst hU hV
  simp [recast]

private theorem recast_trans (hU : U' = U) (hV : V' = V) (hW : W' = W) (φ : S.obj U ≅ S.obj V)
    (φ' : S.obj V ≅ S.obj W) : recast hU hW (φ ≪≫ φ') = recast hU hV φ ≪≫ recast hV hW φ' := by
  subst hU hV hW
  simp [recast]

/-- A composite of steps is one of the functor read on the other sides. -/
private theorem isCompositeOff_otherSides (hP : ∀ W, P (otherSide W) → P' W)
    {φ : S.obj U ≅ S.obj V} (hφ : S.IsCompositeOff P K φ) (hU : otherSide U' = U)
    (hV : otherSide V' = V) :
    (otherSides S).IsCompositeOff P' K (U := U') (V := V')
      (recast hU hV φ : S.obj (otherSide U') ≅ S.obj (otherSide V')) := by
  induction hφ generalizing U' V' with
  | refl U hU' =>
    subst hU
    obtain rfl : V' = U' := by rw [← otherSide_otherSide V', hV, otherSide_otherSide]
    rw [recast_self]
    exact .refl _ (hP _ hU')
  | carry d hd hPU hPV h hK =>
    subst hU hV
    rw [recast_self]
    have h' := image_otherSide h
    rw [otherSide_otherSide, otherSide_otherSide] at h'
    exact .carry (S := otherSides S) d hd (hP _ hPU) (hP _ hPV) h' hK
  | @bend _ _ ψ φ hPU hPV hψ hw hK hφ =>
    subst hU hV
    rw [recast_self]
    have h' : IsBendIn (turnedChart ψ) (otherSide (otherSide U')).carrier
      (otherSide (otherSide V')).carrier := isBendIn_turnedChart hψ
    rw [otherSide_otherSide, otherSide_otherSide] at h'
    refine .bend (S := otherSides S) (ψ := turnedChart ψ) (hP _ hPU) (hP _ hPV) h' hw hK ?_
    show S.IsBend (turnedChart (turnedChart ψ)) φ
    rwa [turnedChart_turnedChart]
  | symm _ ih =>
    rw [recast_symm]
    exact (ih hV hU).symm
  | @trans _ V _ _ _ _ _ ih ih' =>
    rw [recast_trans hU (otherSide_otherSide V)]
    exact (ih hU (otherSide_otherSide V)).trans (ih' (otherSide_otherSide V) hV)

/-- A side is above a set when the other side is below it for the negative function. -/
theorem isAbove_neg_of_isBelow {f : X.carrier → ℝ} {B : Set X.carrier}
    (h : (otherSide U).IsBelow f B) : U.IsAbove (fun x => -f x) B := by
  obtain ⟨g, hg, hgf, hs, hB⟩ := h
  have hU : (closure (otherSide U).carrier)ᶜ = U.carrier := compl_closure_compl_closure U
  exact ⟨_, hg.neg, fun x hx => (hgf x hx).neg, hU ▸ isSplittingSet_compl_closure hg hs,
    fun x hx hxw => hU ▸ hB x hx hxw⟩

/-- **The loops off a parallel copy of either part of a splitting are trivial** when they are so for
lower parts, for the functor and for the functor read on the other sides. -/
theorem isSimpleOffParallels_of_lower (h : IsSimpleOffLower S)
    (h' : IsSimpleOffLower (otherSides S)) : S.IsSimpleOffParallels where
  low hf ha hs haw hfw hle hU := h hf ha hs haw hfw hle hU
  high {f b Z U} hf hb hs hbw hfw hle hU φ hφ := by
    have hU' : (otherSide U).carrier = {x | -f x < 0} := by
      show (closure U.carrier)ᶜ = _
      rw [hU, compl_closure_of_isSplitting hs]
    have h1 := h' hf.neg (isSplitting_neg hf hb) (isSplitting_neg hf hs) (by simp [hbw])
      (by simp [hfw]) (fun x hx hb => neg_lt_zero.2 (not_le.1 fun hfx =>
        (hle x hx hfx).not_ge (neg_nonpos.1 hb))) hU'
    simp only [neg_nonpos] at h1
    exact eq_refl_of_recast_eq _ _ (h1 _ (isCompositeOff_otherSides
      (fun _ => isAbove_neg_of_isBelow) hφ (otherSide_otherSide U) (otherSide_otherSide U)))

end FurtherProofs.FloerNaturality

end
