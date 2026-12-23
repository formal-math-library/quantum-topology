/-
The states of a turn read in the diagram with its component run the other way.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.ReversedComponent
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkRotation
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkStates
import Canon.Lemmas.FoamCategories.Kirby.Windows.TurnEnds

/-!
# States of a turn run the other way

A turn alone on some segments of its component, with its ends at the place `a` of `m` parallels,
is the turn that runs over the same segments the other way with its ends at the place `m - a`:
cap and cup change their roles with the direction, and the towers are the same whatever the
shifts.

## Main results

* `FoamCat.levelTower_reverseLayerOn_turnbacks`: turnbacks seen in the reversed diagram.
* `FoamCat.TangleMarking.stateTower_reverseComponent`: the states.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece

variable {r : ℕ} {u v : List Bool}

/-- **Turnbacks of one component**, with the diagram's direction there reversed, are those at the
place counted from the other side. -/
theorem levelTower_reverseLayerOn_turnbacks (i : Fin r) (T : FramedTangle r u v)
    (base : Option (Fin r) → ℕ) {μ : ℕ × ℕ → ℕ} {W : ℕ × ℕ → List PlanarPiece} {a n : ℕ}
    (ha : a ≤ n) (hW : IsConfig u T.layers base μ W)
    (hoff : ∀ (j P : ℕ) x, (levelWord u T.layers j)[P]? = some x → x.1 ≠ some i → W (j, P) = [])
    (hμ : ∀ s σ, segmentAt T.layers s = some σ → σ.strand.1 = some i → μ s = n ∨ μ s = n + 2)
    (q : ℕ → ℤ) :
    levelTower u (T.reverseComponent i).layers base μ (n - a) q =
      levelTower u T.layers base μ a q := by
  rw [levelTower, levelTower]
  simp only [FramedTangle.reverseComponent, List.length_map]
  refine List.flatMap_congr fun j hj => ?_
  have hj' : j ≤ T.layers.length := Nat.lt_succ_iff.1 (List.mem_range.1 hj)
  simp only [levelStages, List.getElem?_map]
  congr 1
  swap
  · cases T.layers[j]? <;> simp [layerStage_reverseLayerOn]
  simp only [junctionStage, junctionBalance, oddCrossings_reverseLayerOn,
    belowMultiplicities_reverseLayerOn, aboveMultiplicities_reverseLayerOn,
    levelWord_reverseLayerOn, List.zip_map_left]
  congr 2
  have key : ∀ (R : List (TangleStrand r × ℕ × ℕ)) (off : ℕ),
      (∀ z ∈ R, z.2.2 = z.2.1 ∨ z.1.1 = some i ∧ min z.2.1 z.2.2 = n) →
      junctionWord (n - a) off (R.map fun z => (reverseOn i z.1, z.2)) =
        junctionWord a off R := by
    intro R
    induction R with
    | nil => intro _ _; rfl
    | cons z R ih =>
      obtain ⟨x, A, B⟩ := z
      intro off h
      simp only [List.map_cons, junctionWord, ih _ fun z hz => h z (List.mem_cons_of_mem _ hz)]
      rcases h (x, A, B) List.mem_cons_self with e | ⟨hx, hn⟩
      · simp only at e
        simp [e]
      · simp only at hx hn
        have : turnbackPlace (n - a) (reverseOn i x) A B = turnbackPlace a x A B := by
          rw [turnbackPlace, turnbackPlace, reverseOn_of_eq i hx, hn]
          obtain ⟨x₁, x₂⟩ := x
          cases x₂ <;> simp [TangleStrand.reverse] <;> omega
        simp only [this]
  refine key _ _ fun z hz => ?_
  obtain ⟨P, hP⟩ := List.mem_iff_getElem?.1 hz
  simp only [List.getElem?_zip_eq_some] at hP
  obtain ⟨x, A, B⟩ := z
  obtain ⟨hx, hA, hB⟩ := hP
  obtain ⟨-, -, hlev⟩ := hW j hj'
  have hw := hlev P x A B hx hA hB
  by_cases hxi : x.1 = some i
  swap
  · obtain ⟨-, f, -⟩ := (hoff j P x hx hxi ▸ hw : IsPointWord x.2 A B [])
    refine Or.inl ?_
    cases hd : x.2 <;> rw [hd] at f <;> simp [wordAfter] at f ⊢ <;> omega
  rcases Nat.eq_zero_or_pos j with rfl | hpos
  · obtain ⟨b, -, e⟩ := List.mem_map.1 (List.mem_of_getElem? hx)
    obtain rfl : (none, b) = x := e
    simp at hxi
  rcases Nat.eq_or_lt_of_le hj' with rfl | hlt
  · rw [(levelWord_eq T.isPath).2] at hx
    obtain ⟨b, -, e⟩ := List.mem_map.1 (List.mem_of_getElem? hx)
    obtain rfl : (none, b) = x := e
    simp at hxi
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨t, t', σ, σ', g, g', c₁, c₂, -, -, -, -, hν⟩ := exists_pointSegments T.isPath hlt hx
  rw [(hν base μ).1] at hA
  rw [(hν base μ).2] at hB
  have e₁ : μ (j', t) = A := Option.some_injective _ hA
  have e₂ : μ (j' + 1, t') = B := Option.some_injective _ hB
  rcases hμ _ σ g (c₁.trans hxi) with f₁ | f₁ <;>
    rcases hμ _ σ' g' (c₂.trans hxi) with f₂ | f₂ <;> simp only [hxi, true_and] <;> omega

namespace TangleMarking

variable {T : FramedTangle r u v} (M : TangleMarking T) {m : Fin r → ℕ} {c : Fin r} {a : ℕ}

/-- The words of a turn alone lie on its component. -/
theorem turnWords_solo_off {n : ℕ} {j P : ℕ} {x : TangleStrand r}
    (hx : (levelWord u T.layers j)[P]? = some x) (hxc : x.1 ≠ some c) :
    M.turnWords (M.soloPairs m c a a n).1 (M.soloPairs m c a a n).2 (j, P) = [] := by
  have hne : ∀ y : ℕ, (j, P) ≠ M.pathPoint c y := by
    intro y e
    have hy := Nat.mod_lt y (show 0 < (M.path c).length by
      have := M.one_lt_length_path c; omega)
    obtain ⟨σ, hσ, hc, ht, -⟩ := M.exists_pathSegment c hy
    rw [M.pathPoint_mod, ← e] at ht
    have := strand_of_end T.isPath hσ (Or.inl ht)
    simp only [hx, Option.some.injEq] at this
    exact hxc (by rw [this, hc])
  simp [turnWords, turnCap, turnCup, leftPairs, runTurn, hne]

/-- **The states of a turn are those of the turn run the other way**: `S` lists the same segments
from the other end. -/
theorem stateTower_reverseComponent (N : TangleMarking T) (ha : a ≤ m c) {n p : ℕ}
    (hn : n < (M.path c).length) (hN : (N.path c).take n = (((M.path c).reverse).take n).reverse)
    (hp : p = m c - a) (q : ℕ → ℤ) :
    stateTower (T.reverseComponent c).layers (cableBase m)
        ((M.reverseComponent c).turnMultiplicity m
          ((M.reverseComponent c).soloPairs m c p p n).1
          ((M.reverseComponent c).soloPairs m c p p n).2)
        (configPieces u (T.reverseComponent c).layers (cableBase m)
          ((M.reverseComponent c).turnMultiplicity m
            ((M.reverseComponent c).soloPairs m c p p n).1
            ((M.reverseComponent c).soloPairs m c p p n).2)
          ((M.reverseComponent c).turnWords ((M.reverseComponent c).soloPairs m c p p n).1
            ((M.reverseComponent c).soloPairs m c p p n).2)) q =
      stateTower T.layers (cableBase m)
        (N.turnMultiplicity m (N.soloPairs m c a a n).1 (N.soloPairs m c a a n).2)
        (configPieces u T.layers (cableBase m)
          (N.turnMultiplicity m (N.soloPairs m c a a n).1 (N.soloPairs m c a a n).2)
          (N.turnWords (N.soloPairs m c a a n).1 (N.soloPairs m c a a n).2)) q := by
  subst hp
  have hlen : (N.path c).length = (M.path c).length := by
    obtain ⟨x, hx⟩ := M.exists_rotate_eq N c
    simp [hx]
  have hR : ((M.reverseComponent c).path c) = (M.path c).reverse := by
    simp [path_reverseComponent]
  have hlR : ((M.reverseComponent c).path c).length = (M.path c).length := by simp [hR]
  have h := N.isTurnOn_soloPairs (m := m) (i := c) ha ha n
  have h' := (M.reverseComponent c).isTurnOn_soloPairs (m := m) (i := c)
    (Nat.sub_le (m c) a) (Nat.sub_le (m c) a) n
  have e := N.stateTower_turnback h.1
    (show (N.soloPairs m c a a n).1.reach < (N.path c).length from
      (min_le_left _ _).trans_lt (hlen ▸ hn))
    rfl (β := (N.soloPairs m c a a n).2) rfl q
  have e' := (M.reverseComponent c).stateTower_turnback h'.1
    (show ((M.reverseComponent c).soloPairs m c (m c - a) (m c - a) n).1.reach <
        ((M.reverseComponent c).path c).length from (min_le_left _ _).trans_lt (hlR ▸ hn))
    rfl (β := ((M.reverseComponent c).soloPairs m c (m c - a) (m c - a) n).2) rfl q
  rw [e, e']
  simp only [leftPairs, runTurn, hR, List.length_reverse, hlen, min_eq_left hn.le]
  rw [show segmentBase (T.reverseComponent c).layers m = segmentBase T.layers m from
    segmentBase_reverseLayerOn c _ _,
    show (fun s => segmentBase T.layers m s + if s ∈ ((M.path c).reverse).take n then 2 else 0) =
      fun s => segmentBase T.layers m s + if s ∈ (N.path c).take n then 2 else 0 from
    funext fun s => by simp [hN]]
  refine levelTower_reverseLayerOn_turnbacks c T (cableBase m) ha
    (W := N.turnWords (N.soloPairs m c a a n).1 (N.soloPairs m c a a n).2) ?_
    (fun j P x hx hxc => N.turnWords_solo_off hx hxc) (fun s σ hs hc => ?_) q
  · have hc' := N.isConfig_turns h.1 h.2
    rwa [show N.turnMultiplicity m (N.soloPairs m c a a n).1 (N.soloPairs m c a a n).2 =
      fun s => segmentBase T.layers m s + if s ∈ (N.path c).take n then 2 else 0 from
      funext fun s => N.turnMultiplicity_solo (hlen ▸ hn.le) s] at hc'
  · simp only [segmentBase, hs, Option.elim_some, hc, cableBase]
    split_ifs <;> simp

end TangleMarking

end FoamCat

end
