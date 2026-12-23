/-
Lemmas only: all moves of diagrams from the statements about bimodules at the left end of a row.
-/
import Canon.Lemmas.FloerLinks.Webster.BoxCrossingSymmetry
import Canon.Lemmas.FloerLinks.Webster.Moves.CapSlides
import Canon.Lemmas.FloerLinks.Webster.Moves.ExchangeFunctors
import Canon.Lemmas.FloerLinks.Webster.Moves.ZigzagPosition
import Canon.Lemmas.FloerLinks.Webster.TargetReduction

/-!
# The moves of diagrams

The moves follow in this order: slides over cups, and over caps from their right; exchanges of
distant crossings, cups and caps; crossed cups; zigzags; crossed caps and slides over caps from
their left; a cup and a distant cap; curls and the reversed cup and cap.

## Main results

* `FloerLinks.Webster.hasDiagramMoves_of_inputs`
-/

universe u v

open CategoryTheory

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {w : List I} {D : ℕ}
  [NeZero D]

/-- **All moves of diagrams**, from reduced products of braiding bimodules, sliding arcs, the
exchanges and the straight zigzag at the left end of a row, crossed cups there and rigid
circles. -/
theorem hasDiagramMoves_of_inputs
    (hres : ∀ {m : ℕ} (ls : Fin m → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν)
    (hw : C.IsLongestWord w) (hequiv : HasCrossingEquivalences C k Q w D)
    (hprod : HasReducedProducts k Q) (hslides : HasSlidingArcs C Q w D)
    (hxcup₀ : HasFirstCrossingCup C k Q w D) (hxcap₀ : HasFirstCrossingCap C k Q w D)
    (hcupcap₀ : HasFirstCupCap C k Q w D) (hcups : HasCupCupExchange C Q D w)
    (hcaps : HasCapCapExchange C Q D w) (hzig₀ : HasStraightZigzags C Q w D)
    (hrev₀ : ∃ A T : (I → ℕ) × Bool → ℤ, HasOrientedReversedFirstCups C k Q w D A T)
    (hcirc : HasRigidCircles C k Q w D) : HasDiagramMoves C Q w D := by
  have hfun : HasDiagramFunctors C k Q w D := hasDiagramFunctors_of_equivalences
    (hasExactDerivedTensors_of_upperResolutions C Q D hres) hres hequiv
  -- the moves of bimodules
  have hxx : ∀ {n : ℕ} (r : Fin n → (I → ℕ) × Bool) (i j : Fin (n - 1)), (i : ℕ) + 2 ≤ j →
      FunctorsAgree C Q w D (.positive r j (.positive _ i (.nil _)))
        (.positive r i (.positive _ j (.nil _))) :=
    fun r i j hij => functorsAgree_crossing_crossing hprod hres r i j hij
  have hbraid : ∀ {n : ℕ} (r : Fin n → (I → ℕ) × Bool) (i j : Fin (n - 1)), (j : ℕ) = i + 1 →
      FunctorsAgree C Q w D (.positive r i (.positive _ j (.positive _ i (.nil _))))
        (.positive r j (.positive _ i (.positive _ j (.nil _)))) :=
    fun r i j hij => functorsAgree_braid hprod hres r i j hij
  have hscup : ∀ {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j j' : Fin (n + 1))
      (i₁ i₂ : Fin (n + 2 - 1)), (i₁ : ℕ) = j + 1 → (i₂ : ℕ) = j → (j' : ℕ) = j + 1 → ∀ h h',
      FunctorsAgree C Q w D (.cup r j h (.positive r i₁ (.positive _ i₂ (.nil _))))
        (.cup ((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) j' h' (.nil _)) :=
    fun r j j' i₁ i₂ h₁ h₂ h₃ h h' =>
      functorsAgree_slideCup hres hw r j j' hprod hslides i₁ i₂ (.inl ⟨h₁, h₂, h₃⟩) h h'
  have hscup' : HasLeftCupSlides C k Q w D := fun r j j' i₁ i₂ h₁ h₂ h₃ h h' =>
    functorsAgree_slideCup hres hw r j j' hprod hslides i₁ i₂ (.inr ⟨h₁, h₂, h₃⟩) h h'
  have hscap : HasRightCapSlides C k Q w D := fun r j j' i₁ i₂ h₁ h₂ h₃ h h' =>
    functorsAgree_slideCap hres hw r j j' hprod hslides i₁ i₂ h₁ h₂ h₃ h h'
  -- the exchanges
  have hxcup : HasCrossingCupMoves C k Q w D := fun r j i i' hij h h' e =>
    functorsAgree_crossing_cup hfun @hxx @hbraid @hscup r j i i' hij @hxcup₀ h h' e
  have hxcap : HasCrossingCapMoves C k Q w D := fun r j i i' hij h h' =>
    functorsAgree_crossing_cap hfun @hxx @hbraid @hscap r j i i' hij hequiv @hxcap₀ h h'
  have hcc : HasCapCapMoves C k Q w D := fun r i j i₀ j₀ hij hi hj h₁ h₂ h₃ h₄ =>
    functorsAgree_cap_cap hres hw hcaps r i j i₀ j₀ hij hi hj h₁ h₂ h₃ h₄
  -- crossed cups, zigzags, crossed caps
  have hl : HasLeftZigzags C k Q w D := hasLeftZigzags_of_first hfun hequiv @hxcup @hxcap @hscup
    @hscap fun r j j' hj hj' => functorsAgree_zigzag hres hw r j j' hzig₀ hj hj'
  obtain ⟨A, T, hrev₀⟩ := hrev₀
  obtain ⟨a, t, hrev₀⟩ := exists_hasReversedFirstCups_of_oriented hfun hres @hbraid @hscup @hl
    @hscap @hscup' @hxcap @hcc hcirc @hrev₀
  have hrev : HasReversedCups C k Q w D a t :=
    hasReversedCups_of_first hfun hres @hbraid @hscup @hrev₀
  have hcap : HasCrossedCaps C k Q w D a t :=
    hasCrossedCaps_of_reversedCups (a := fun x => a x.1) (t := fun x => t x.1) hfun @hl @hscap
      @hscup' @hxcap @hcc @hrev
  have hzig : HasZigzags C k Q w D :=
    hasZigzags_of_leftZigzags (a := a) (t := t) hfun @hl @hscap @hscup' @hrev @hcap
  have hscap' : HasCapSlides C k Q w D :=
    hasCapSlides_of_cupSlides hfun @hzig @hscup' @hxcup @hxcap @hcc hequiv
  exact
    { crossing_crossing := hxx
      crossing_cup := hxcup
      crossing_cap := hxcap
      cup_cup := fun r i j i₀ j₀ hij hi hj h₁ h₂ h₃ h₄ =>
        functorsAgree_cup_cup hres hw hcups r i j i₀ j₀ hij hi hj h₁ h₂ h₃ h₄
      cap_cap := hcc
      cup_cap := fun r i j i₀ j₀ hij h₁ h₂ h₃ h₄ e =>
        functorsAgree_cup_cap hfun @hxx @hxcup @hxcap @hscup @hscap' r @hcupcap₀ i j i₀ j₀ hij
          h₁ h₂ h₃ h₄ e
      braid := hbraid
      slide_cup_left := hscup
      slide_cup_right := hscup'
      slide_cap_left := hscap
      slide_cap_right := hscap'
      zigzag := fun r j j' hj _ h h' => hzig r j j' hj h h'
      curl_curlInv := fun r r' i i' j j' hi hi' hj _ _ h₁ h₂ h₃ h₄ e =>
        functorsAgree_curl_curlInv hfun hequiv @hzig @hscap' @hrev hres r r' i i' j j' hi hi' hj
          h₁ h₂ h₃ h₄ e
      curlInv_curl := fun r r' i i' j j' hi hi' hj _ _ h₁ h₂ h₃ h₄ e =>
        functorsAgree_curlInv_curl hfun hequiv @hzig @hscap' @hrev hres r r' i i' j j' hi hi' hj
          h₁ h₂ h₃ h₄ e
      cupRev_eq := fun r j i r' i' j' hi hi' hj _ _ h₀ h h₁ h₂ e =>
        functorsAgree_cupRev hfun hequiv @hzig @hscap' @hrev hres r j i r' i' j' hi hi' hj
          h₀ h h₁ h₂ e
      cupRev_eq' := fun r j i r' i' j' hi hi' hj _ _ h₀ h h₁ h₂ e =>
        functorsAgree_cupRev' hfun @hzig @hscap' @hrev hres r j i r' i' j' hi hi' hj
          h₀ h h₁ h₂ e
      capRev_eq := fun r j i r' i' j' hi hi' hj _ _ h₀ h h₁ h₂ e =>
        functorsAgree_capRev hfun @hzig @hscap' @hrev hres @hcap r j i r' i' j' hi hi' hj
          h₀ h h₁ h₂ e
      capRev_eq' := fun r j i r' i' j' hi hi' hj _ _ h₀ h h₁ h₂ e =>
        functorsAgree_capRev' hfun hequiv @hzig @hscap' @hrev hres @hcap r j i r' i' j' hi hi' hj
          h₀ h h₁ h₂ e }

end FloerLinks.Webster

end
