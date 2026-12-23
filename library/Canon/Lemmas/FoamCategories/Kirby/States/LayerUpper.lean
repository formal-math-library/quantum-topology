/-
A cabled layer with the words above it.
-/
import Canon.Lemmas.FoamCategories.Kirby.SegmentEnds
import Canon.Lemmas.FoamCategories.Kirby.States.LayerNormal

/-!
# The upper part of a block

Below straight strands a cabled layer with crossingless words above it moves to a crossingless
word followed by the crossings of the normal form of the whole block: these crossings depend only
on the strands above.  A layer with two ends of one segment on one side has no crossings.

## Main results

* `FoamCat.exists_upperPair_normal`: the layer with the words above.
* `FoamCat.normalCrossings_eq_of_tops`: the crossings depend on the strands above.
-/

open Diagram.Layered

namespace FoamCat

open PlanarPiece

variable {r : ℕ} {l : TangleLayer r} {e : ℕ → List (TangleStrand r)} {μ μ' : ℕ → ℕ}
  {lA lC lA' lC' : List (ℕ × List PlanarPiece)}

/-- Below the layer the strands may be straight. -/
theorem IsLayerSides.straight_below (h : IsLayerSides l μ lA lC) :
    IsLayerSides l μ ((sideTops lA).map fun m => (m, [])) lC := by
  refine ⟨?_, h.bottoms_eq, ?_, h.fits_above, h.planar_above, ?_⟩
  · rw [← h.tops_eq]
    simp [sideTops, Function.comp_def, wordAfter]
  all_goals
    intro p hp
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 hp
  exacts [trivial, rfl]

/-- **The crossings of a normal form depend only on the strands above.** -/
theorem normalCrossings_eq_of_tops (h : IsLayerSides l μ lA lC) (h' : IsLayerSides l μ' lA' lC')
    (htop : sideTops lC = sideTops lC') :
    normalCrossings l (layerThrough l lA lC) = normalCrossings l (layerThrough l lA' lC') := by
  rcases l with ⟨pw, (f | x | x | ⟨x, y, o⟩), qw⟩
  · exact f.elim
  · rfl
  · rfl
  have key : ∀ {ν : ℕ → ℕ} {A C : List (ℕ × List PlanarPiece)},
      IsLayerSides ((pw, .inr (.inr (.inr (x, y, o))), qw) : TangleLayer r) ν A C →
      ∃ (T₁ T₃ : List ℕ) (t₁ t₂ : ℕ), T₁.length = pw.length ∧
        sideTops C = T₁ ++ [t₁, t₂] ++ T₃ ∧
        sideTops (layerThrough ((pw, .inr (.inr (.inr (x, y, o))), qw) : TangleLayer r) A C) =
          T₁ ++ [t₂, t₁] ++ T₃ := by
    intro ν A C hs
    obtain ⟨hT, hB, -, -, -, -⟩ := hs
    simp only [bottomSlots, topSlots] at hT hB
    obtain ⟨A₁, A₂, A₃, rfl, hA₁, hA₂, hA₃⟩ := exists_three_parts (L := A) (a := pw.length)
      (b := 2) (c := qw.length) (by rw [length_eq_of_tops hT]; simp; omega)
    obtain ⟨C₁, C₂, C₃, rfl, hC₁, hC₂, hC₃⟩ := exists_three_parts (L := C) (a := pw.length)
      (b := 2) (c := qw.length) (by rw [length_eq_of_bottoms hB]; simp; omega)
    obtain ⟨⟨a, w⟩, ⟨b, w'⟩, rfl⟩ := List.length_eq_two.1 hA₂
    obtain ⟨⟨β, v⟩, ⟨α, u⟩, rfl⟩ := List.length_eq_two.1 hC₂
    simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append,
      List.nil_append, sideTops, sideBottoms] at hT hB
    obtain ⟨hT₁, hT₂⟩ := List.append_inj hT (by simp [hA₁])
    simp only [List.cons.injEq] at hT₂
    obtain ⟨hw, hw', hT₃⟩ := hT₂
    obtain ⟨hB₁, hB₂⟩ := List.append_inj hB (by simp [hC₁])
    simp only [List.cons.injEq] at hB₂
    obtain ⟨rfl, rfl, hB₃⟩ := hB₂
    have e₁ : sideBottoms C₁ = sideTops A₁ := hB₁.trans hT₁.symm
    have e₃ : sideBottoms C₃ = sideTops A₃ := hB₃.trans hT₃.symm
    refine ⟨sideTops C₁, sideTops C₃, wordAfter (ν (pw.length + 1)) v,
      wordAfter (ν pw.length) u, by simpa using hC₁, by simp [sideTops], ?_⟩
    rw [layerThrough_cross hA₁ hC₁ hA₃ hC₃, sideTops, List.map_append, List.map_append,
      show (stackPieces A₁ C₁).map (fun p => wordAfter p.1 p.2) = sideTops C₁ from
        (sideBottoms_stack e₁).2,
      show (stackPieces A₃ C₃).map (fun p => wordAfter p.1 p.2) = sideTops C₃ from
        (sideBottoms_stack e₃).2]
    simp [wordAfter_append, hw, hw']
  obtain ⟨T₁, T₃, t₁, t₂, hl₁, hC, hT⟩ := key h
  obtain ⟨S₁, S₃, s₁, s₂, hs₁, hC', hT'⟩ := key h'
  obtain ⟨e₁, e₂⟩ := List.append_inj (show T₁ ++ ([t₁, t₂] ++ T₃) = S₁ ++ ([s₁, s₂] ++ S₃) by
    rw [← List.append_assoc, ← List.append_assoc, ← hC, ← hC', htop]) (hl₁.trans hs₁.symm)
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at e₂
  obtain ⟨rfl, rfl, rfl⟩ := e₂
  subst e₁
  simp only [normalCrossings, hT, hT']

/-- **A cabled layer with the words above it** moves to a crossingless word and the crossings of
the normal form. -/
theorem exists_upperPair_normal (h : IsLayerSides l μ lA lC)
    (he : ∀ t < segmentCount l, (e t).length = μ t) :
    ∃ w, Fits (sideTops lA).sum w ∧ wordCrossings w = 0 ∧
      WordMove (sideTops lA).sum ((cableLayer e l).map PlanarPiece.ofLayer ++ sideWord lC)
        (w ++ normalCrossings l (layerThrough l lA lC)) := by
  set L := (sideTops lA).map fun m => ((m, []) : ℕ × List PlanarPiece) with hL
  have hs : IsLayerSides l μ L lC := h.straight_below
  obtain ⟨hm, hS, hN⟩ := wordMove_layerNormal hs he
  have hbot : sideBottoms L = sideTops lA := by
    simp [hL, sideBottoms, Function.comp_def]
  rw [sideBlock, hL, sideWord_straight, List.nil_append, ← hL, hbot, layerNormal,
    normalCrossings_eq_of_tops hs h rfl] at hm
  rw [normalBottom, hbot] at hN
  have hF : Fits (sideTops lA).sum (sideWord (normalPieces l (layerThrough l L lC))) := by
    rw [← hN]
    exact (fits_sideWord (isSide_normalPieces hS)).1
  rcases l with ⟨pw, (f | x | x | ⟨x, y, o⟩), qw⟩
  · exact f.elim
  all_goals simp only [normalCrossings, List.append_nil] at hm ⊢
  · refine ⟨_, hm.fits_iff.2 hF, ?_, .refl _ _⟩
    rw [wordCrossings_append, map_ofLayer_cableLayer_cap, wordCrossings_move,
      wordCrossings_of_caps (forall_cap_nestedCaps _), wordCrossings_sideWord hs.planar_above]
  · refine ⟨_, hm.fits_iff.2 hF, ?_, .refl _ _⟩
    rw [wordCrossings_append, map_ofLayer_cableLayer_cup, wordCrossings_move,
      wordCrossings_of_cups (forall_cup_nestedCups _), wordCrossings_sideWord hs.planar_above]
  · refine ⟨_, hF, wordCrossings_sideWord fun p hp => ?_, hm⟩
    obtain ⟨hT, hB, -, -, cC, cA⟩ := hs
    simp only [bottomSlots, topSlots] at hT hB
    obtain ⟨A₁, A₂, A₃, hA, hA₁, hA₂, hA₃⟩ := exists_three_parts (L := L) (a := pw.length)
      (b := 2) (c := qw.length) (by rw [length_eq_of_tops hT]; simp; omega)
    obtain ⟨C₁, C₂, C₃, rfl, hC₁, hC₂, hC₃⟩ := exists_three_parts (L := lC) (a := pw.length)
      (b := 2) (c := qw.length) (by rw [length_eq_of_bottoms hB]; simp; omega)
    obtain ⟨a₁, a₂, rfl⟩ := List.length_eq_two.1 hA₂
    obtain ⟨c₁, c₂, rfl⟩ := List.length_eq_two.1 hC₂
    rw [hA] at cA hp
    rw [normalPieces, layerThrough_cross hA₁ hC₁ hA₃ hC₃] at hp
    have zip : ∀ {A C : List (ℕ × List PlanarPiece)}, (∀ z ∈ A, wordCrossings z.2 = 0) →
        (∀ z ∈ C, wordCrossings z.2 = 0) → ∀ z ∈ stackPieces A C, wordCrossings z.2 = 0 := by
      intro A C hA hC z hz
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hz
      simp only [stackPieces, List.getElem?_zipWith] at hi
      rcases hx : A[i]? with _ | u <;> rcases hy : C[i]? with _ | v <;> simp [hx, hy] at hi
      subst hi
      simp [hA u (List.mem_of_getElem? hx), hC v (List.mem_of_getElem? hy)]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (hp | rfl | rfl) | hp
    · exact zip (fun z hz => cA z (by simp [hz])) (fun z hz => cC z (by simp [hz])) p hp
    · simp [cA a₁ (by simp), cC c₂ (by simp)]
    · simp [cA a₂ (by simp), cC c₁ (by simp)]
    · exact zip (fun z hz => cA z (by simp [hz])) (fun z hz => cC z (by simp [hz])) p hp

/-- A layer with both ends of a segment on one side is no crossing. -/
theorem not_cross_of_turn {t : ℕ} {σ : Segment r} {j : ℕ}
    (hσ : (layerSegments l j)[t]? = some σ) (h : σ.tail.1 = σ.head.1) {x y : TangleStrand r}
    {o : Bool} : l.2.1 ≠ .inr (.inr (.inr (x, y, o))) := by
  obtain ⟨hend, hne⟩ := isEnd_layerSegments hσ
  have hP : σ.tail.2 ≠ σ.head.2 := fun e => hne (Prod.ext h e)
  rcases l with ⟨pw, g, qw⟩
  rintro rfl
  rcases (hend σ.tail).1 (Or.inl rfl) with ⟨e₁, h₁⟩ | ⟨e₁, h₁⟩ <;>
    rcases (hend σ.head).1 (Or.inr rfl) with ⟨e₂, h₂⟩ | ⟨e₂, h₂⟩ <;> try omega
  · simp only [bottomSlots, getElem?_crossBottom] at h₁ h₂
    omega
  · simp only [topSlots, getElem?_crossTop] at h₁ h₂
    split_ifs at h₁ h₂ <;> omega

/-- The normal form of a layer with both ends of a segment on one side has no crossings. -/
theorem normalCrossings_of_turn {t : ℕ} {σ : Segment r} {j : ℕ}
    (hσ : (layerSegments l j)[t]? = some σ) (h : σ.tail.1 = σ.head.1)
    (T : List (ℕ × List PlanarPiece)) : normalCrossings l T = [] := by
  rcases l with ⟨pw, (f | x | x | ⟨x, y, o⟩), qw⟩
  exacts [f.elim, rfl, rfl, absurd rfl (not_cross_of_turn hσ h)]

/-- A layer with both ends of a segment on one side has no crossings. -/
theorem wordCrossings_cableLayer_of_turn {t : ℕ} {σ : Segment r} {j : ℕ}
    (hσ : (layerSegments l j)[t]? = some σ) (h : σ.tail.1 = σ.head.1) :
    wordCrossings ((cableLayer e l).map PlanarPiece.ofLayer) = 0 := by
  rcases l with ⟨pw, (f | x | x | ⟨x, y, o⟩), qw⟩
  · exact f.elim
  · rw [map_ofLayer_cableLayer_cap, wordCrossings_move,
      wordCrossings_of_caps (forall_cap_nestedCaps _)]
  · rw [map_ofLayer_cableLayer_cup, wordCrossings_move,
      wordCrossings_of_cups (forall_cup_nestedCups _)]
  · exact absurd rfl (not_cross_of_turn hσ h)

end FoamCat
