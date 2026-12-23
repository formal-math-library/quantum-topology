/-
Static operators and direct sums over a line whose limits are turned.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.LineSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SignedSums
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedSums

/-!
# Turned limits

Isomorphisms of the values which do not depend on the time carry static operators to static ones,
and direct sums to direct sums.  If such an isomorphism moves, then it moves the limits of the
operators over a line.  Their coherent signs are continued, and the limits which rest are kept.

## Main results

* `FurtherProofs.InstantonKnot.IsTurn.turnedOperator_greenOperator`: static operators are carried
  along.
* `FurtherProofs.InstantonKnot.IsTurn.sum_of_const`: direct sums of turns.
* `FurtherProofs.InstantonKnot.turnedOperator_greenTogether`: **direct sums** are carried along.
* `FurtherProofs.InstantonKnot.IsGreen.exists_turnedLine`: **coherent signs** for limits which
  rest and for the same limits when they are turned.
-/

open MeasureTheory
open FloerAnalysis (fibreMul)
open private isTurn_sumPath from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SumPaths

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Maps of direct sums which act part by part. -/
private theorem prodMap_comp_carried {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (a : G ≃L[ℝ] E × F) {U V : G →L[ℝ] G} {U₁ V₁ : E →L[ℝ] E} {U₂ V₂ : F →L[ℝ] F}
    (hU : ∀ f, a (U f) = U₁.prodMap U₂ (a f)) (hV : ∀ f, a (V f) = V₁.prodMap V₂ (a f))
    {p₁ q₁ p₂ q₂ : ℕ} {S S' : E × (Fin p₁ → ℝ) →L[ℝ] E × (Fin q₁ → ℝ)}
    {T T' : F × (Fin p₂ → ℝ) →L[ℝ] F × (Fin q₂ → ℝ)}
    (hS : V₁.prodMap (.id ℝ _) ∘L S = S' ∘L U₁.prodMap (.id ℝ _))
    (hT : V₂.prodMap (.id ℝ _) ∘L T = T' ∘L U₂.prodMap (.id ℝ _)) :
    V.prodMap (.id ℝ _) ∘L carried a.symm a.symm (together S T) =
      carried a.symm a.symm (together S' T') ∘L U.prodMap (.id ℝ _) := by
  refine ContinuousLinearMap.ext fun ⟨f, y⟩ => ?_
  obtain ⟨⟨y₁, y₂⟩, rfl⟩ := (append p₁ p₂).surjective y
  have h1 (w : E × F) : V (a.symm w) = a.symm (V₁ w.1, V₂ w.2) :=
    a.eq_symm_apply.2 ((hV _).trans (congrArg (V₁.prodMap V₂) (a.apply_symm_apply w)))
  have h2 : S' ((U₁.prodMap U₂ (a f)).1, y₁) = (V₁ (S ((a f).1, y₁)).1, (S ((a f).1, y₁)).2) :=
    (DFunLike.congr_fun hS ((a f).1, y₁)).symm
  have h3 : T' ((U₁.prodMap U₂ (a f)).2, y₂) = (V₂ (T ((a f).2, y₂)).1, (T ((a f).2, y₂)).2) :=
    (DFunLike.congr_fun hT ((a f).2, y₂)).symm
  change (V (a.symm (together S T (a f, append p₁ p₂ (y₁, y₂))).1),
    (together S T (a f, append p₁ p₂ (y₁, y₂))).2) =
      (a.symm (together S' T' (a (U f), append p₁ p₂ (y₁, y₂))).1,
        (together S' T' (a (U f), append p₁ p₂ (y₁, y₂))).2)
  rw [together_apply, together_apply, h1, hU, h2, h3]

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] {R : PathOperator H} {R' : PathOperator H'} {σ : ℝ}

section Turn

variable {g c β p : H →L[ℝ] H} {g' c' : H' →L[ℝ] H'}

/-- **Static operators** are carried to static ones. -/
theorem IsTurn.turnedOperator_greenOperator (h : IsTurn R (.const ℝ g) (.const ℝ c))
    (hp : g ∘L β = c + p ∘L g) :
    turnedOperator R g c (withoutBorder (greenOperator R (.const ℝ β))) =
      withoutBorder (greenOperator R (.const ℝ p)) := by
  refine h.turnedOperator_eq (ContinuousLinearMap.ext fun x => Prod.ext ?_ rfl)
  have h1 := h.comp_greenOperator (b := .const ℝ p) (b' := .const ℝ β) fun _ => hp
  exact (fibreMul_const g _).symm.trans (DFunLike.congr_fun h1 x.1)

/-- **Direct sums of turns** which do not depend on the time are such turns. -/
theorem IsTurn.sum_of_const (h : IsTurn R (.const ℝ g) (.const ℝ c))
    (h' : IsTurn R' (.const ℝ g') (.const ℝ c')) :
    IsTurn (greenSum R R') (.const ℝ (termSum g g')) (.const ℝ (termSum c c')) := by
  rw [← sumPath_const, ← sumPath_const]
  exact isTurn_sumPath h h'

/-- **Direct sums** are carried to direct sums. -/
theorem turnedOperator_greenTogether (h : IsTurn R (.const ℝ g) (.const ℝ c))
    (h' : IsTurn R' (.const ℝ g') (.const ℝ c')) {p₁ q₁ p₂ q₂ : ℕ}
    {S : SquarePaths H × (Fin p₁ → ℝ) →L[ℝ] SquarePaths H × (Fin q₁ → ℝ)}
    {T : SquarePaths H' × (Fin p₂ → ℝ) →L[ℝ] SquarePaths H' × (Fin q₂ → ℝ)} :
    turnedOperator (greenSum R R') (termSum g g') (termSum c c') (greenTogether S T) =
      greenTogether (turnedOperator R g c S) (turnedOperator R' g' c' T) := by
  refine (h.sum_of_const h').turnedOperator_eq (prodMap_comp_carried (lpProd H H' volume)
    (fun f => ?_) (lpProd_compLpL_termSum g g') (h.comp_eq_turnedOperator_comp S)
      (h'.comp_eq_turnedOperator_comp T))
  have h1 := lpProd_compLpL_termSum c c' (greenSum R R' f)
  rw [lpProd_greenSum] at h1
  rw [turnUnknowns_apply, fibreMul_const, fibreMul_const, map_add, lpProd_compLpL_termSum, h1]
  exact Prod.ext (congrArg₂ (· + ·) (fibreMul_const _ _).symm (fibreMul_const _ _).symm)
    (congrArg₂ (· + ·) (fibreMul_const _ _).symm (fibreMul_const _ _).symm)

end Turn

/-- **Coherent signs for limits which rest and for the same limits when they are turned.**  The
limit `p z (i, false)` is `β i`, and the limit `p z (i, true)` is `β i`, turned by `g z`. -/
theorem IsGreen.exists_turnedLine [CompleteSpace H] (hR : IsGreen R) (hσ : σ * σ = 1) {ι : Type*}
    {β : ι → H →L[ℝ] H} (hi : ∀ i, (greenOperator R (.const ℝ (β i))).IsInvertible)
    {g c : unitInterval → H →L[ℝ] H} (hg : Continuous g) (hc : Continuous c)
    (hgc : ∀ z, IsTurn R (.const ℝ (g z)) (.const ℝ (c z))) :
    ∃ (p : unitInterval → ι × Bool → H →L[ℝ] H)
      (ς : unitInterval → ι × Bool → ι × Bool → BorderFunction (SquarePaths H) (SquarePaths H)),
      (∀ z, IsGreenLine hσ R (p z) (ς z)) ∧
      (∀ s t, ∃ D, OrientsMoving D (fun z => greenHull σ R (p z s) (p z t)) fun z => ς z s t) ∧
      (∀ z i, p z (i, false) = β i) ∧ ∀ z i, g z ∘L β i = c z + p z (i, true) ∘L g z := by
  have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have hgi (z : unitInterval) : (g z).IsInvertible := (hgc z).isInvertible
  let p (z : unitInterval) (s : ι × Bool) : H →L[ℝ] H :=
    cond s.2 ((g z ∘L β s.1 - c z) ∘L (g z).inverse) (β s.1)
  have hp (z : unitInterval) (i : ι) : g z ∘L β i = c z + p z (i, true) ∘L g z := by
    change _ = c z + ((g z ∘L β i - c z) ∘L (g z).inverse) ∘L g z
    rw [ContinuousLinearMap.comp_assoc, (hgi z).inverse_comp_self, ContinuousLinearMap.comp_id,
      add_sub_cancel]
  have hpc : ∀ s, Continuous fun z => p z s := Prod.forall.2 fun i => Bool.forall_bool.2
    ⟨continuous_const, ((hg.clm_comp continuous_const).sub hc).clm_comp
      (continuous_iff_continuousAt.2 fun z =>
        ((hgi z).contDiffAt_map_inverse (n := 0)).continuousAt.comp hg.continuousAt)⟩
  have hpi : ∀ s z, (greenOperator R (.const ℝ (p z s))).IsInvertible :=
    Prod.forall.2 fun i => Bool.forall_bool.2 ⟨fun _ => hi i, fun z => by
      obtain ⟨e, he⟩ := (hgc z).isInvertible_turnUnknowns
      have h1 := (hgc z).comp_greenOperator (b := .const ℝ (p z (i, true))) (b' := .const ℝ (β i))
        fun _ => hp z i
      rw [← he] at h1
      exact ContinuousLinearMap.isInvertible_comp_equiv.1
        (h1 ▸ (hgc z).isInvertible_fibreMul.comp (hi i))⟩
  obtain ⟨τ, hτ⟩ := hR.exists_isGreenLine_of_isInvertible hσ (hpi · 0)
  obtain ⟨ς, hς, -, h1⟩ := hτ.exists_orientsMoving (R := fun _ => R) (β := p) continuous_const
    (fun _ => hR) hpc hpi
  exact ⟨p, ς, hς, h1, fun _ _ => rfl, hp⟩

end FurtherProofs.InstantonKnot
