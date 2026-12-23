/-
The crossing element of bent squares under a cap, in foams.
-/
import Canon.Lemmas.FoamCategories.Bending.AboveDrawing
import Canon.Lemmas.FoamCategories.Bending.BentInverses
import Canon.Lemmas.FoamCategories.Bending.MateElements

/-!
# The mate of the crossing element

Over the ladders of the bent square `E F` stands a rung of the left colour. A foam that draws the
crossing element under it, followed by the cap of the squares, equals the crossing of the two
rungs of the left colour followed by a cap and a cup and the cap.

* `FoamCat.exists_draws_crossElt`: the crossing element drawn under any word.
* `FoamCat.mate_ladders`: the equation between the ladders.
-/

universe u

open PresentedBicategory KacMoody KLRAlgebra FoamCat.Strands

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ} {L R : List ℕ}

/-- A crossing of one colour behind an empty upright. -/
theorem crossSameFoam_cons_zero (a b : ℕ) :
    crossSameFoam k L a b (0 :: R) = crossSameFoam k L a b R := by
  simp [crossSameFoam, placed, mergeCoassoc, mergeAssoc, mergeLeft, mergeRight, pieceCell,
    eraseZeros, List.filter_cons]

/-- **The crossing element drawn under any word.** -/
theorem exists_draws_crossElt {Q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) k}
    (hR : ThinRelationsHold k n L R Q) (A B : ℕ) :
    ∃ X, ∀ (ν : Multiset (Fin 2)) [Fintype (WordOf ν)] (u : List (Fin 2)) (y z : WordOf ν),
      y.1 = u ++ (splitBent A B).1 → z.1 = u ++ (backBent A B).1 →
      IsDrawnAs (bentBase A B) hR y z
        (tauWord Q (rightWord (u.length + B) A) * tauWord Q (rightWord (u.length + B + 1) A) *
          tauWord Q (rightWord u.length B))
        (whisk k (thinWord n L u (bentBase A B + wordShift (splitBent A B).1)) [] X) := by
  obtain ⟨m₁, h₁⟩ := exists_draws_right_above (bentBase A B) hR 0 1
    (1 :: List.replicate A 0) B
  obtain ⟨m₂, h₂⟩ := exists_draws_right_above (bentBase A B) hR 1 0 [] A
  obtain ⟨m₃, h₃⟩ := exists_draws_right_above (bentBase A B) hR 0 0 [1] A
  refine ⟨m₁ * (whisk k (thinWord n L (List.replicate B 1 ++ [0])
      (bentBase A B + wordShift (1 :: List.replicate A 0))) [] m₂ *
    whisk k (thinWord n L (List.replicate B 1)
      (bentBase A B + wordShift (0 :: (List.replicate A 0 ++ [1])))) [] m₃),
    fun ν _ u y z hy hz => ?_⟩
  have hperm : ∀ w : List (Fin 2), w.Perm (u ++ (splitBent A B).1) →
      (w : Multiset (Fin 2)) = ν := fun w h => by
    rw [← y.2, hy]
    exact Multiset.coe_eq_coe.2 h
  let w₁ : WordOf ν := ⟨u ++ (List.replicate B 1 ++ 0 :: 1 :: List.replicate A 0), hperm _ <| by
    refine List.Perm.append_left _ (List.perm_middle.trans ?_)
    simp [splitBent, List.replicate_succ']⟩
  let w₂ : WordOf ν := ⟨u ++ (List.replicate B 1 ++ 0 :: (List.replicate A 0 ++ [1])), hperm _ <| by
    refine List.Perm.append_left _ (List.perm_middle.trans ?_)
    simp only [splitBent, List.replicate_succ', List.append_assoc]
    exact ((List.perm_append_singleton _ _).append_left _).cons _⟩
  have d₁ := h₁ ν u y w₁ (by simp [hy, splitBent, List.replicate_succ']) rfl
  have d₂ := h₂ ν (u ++ (List.replicate B 1 ++ [0])) w₁ w₂ (by simp [w₁]) (by simp [w₂])
  have d₃ := h₃ ν (u ++ List.replicate B 1) w₂ z (by simp [w₂])
    (by simp [hz, backBent, List.replicate_succ'])
  simp only [List.length_append, List.length_replicate, List.length_singleton, List.append_nil]
    at d₂ d₃
  rw [Nat.add_assoc u.length B 1, mul_assoc]
  have e : (0 : Fin 2) :: (List.replicate B 1 ++ 1 :: List.replicate A 0) = (splitBent A B).1 := by
    simp [splitBent, List.replicate_succ']
  rw [← e]
  convert d₁.mul (d₂.mul d₃) using 1
  · rw [mul_assoc]
  · simp only [map_mul, whisk_whisk, thinWord_append, List.append_nil, wordShift_cons,
      wordShift_append, wordShift_nil, add_zero]
    abel_nf

variable [IsDomain k]

/-- **The crossing element under the cap of the squares.** -/
theorem mate_ladders {A B : ℕ} (hA : A + 2 ≤ n) (hB : B + 2 ≤ n) {Γ : Quiver.{0} (Fin 2)}
    (h₁ : Nat.card (Γ.Hom 0 1) = 1) (h₀ : Nat.card (Γ.Hom 1 0) = 0)
    {hR : ThinRelationsHold k n L R (orientedDatum (k := k) Γ)} {X : FoamCell k}
    (hX : ∀ (ν : Multiset (Fin 2)) [Fintype (WordOf ν)] (u : List (Fin 2)) (y z : WordOf ν),
      y.1 = u ++ (splitBent A B).1 → z.1 = u ++ (backBent A B).1 →
      IsDrawnAs (bentBase A B) hR y z
        (tauWord (orientedDatum Γ) (rightWord (u.length + B) A) *
            tauWord _ (rightWord (u.length + B + 1) A) * tauWord _ (rightWord u.length B))
        (whisk k (thinWord n L u (bentBase A B + wordShift (splitBent A B).1)) [] X)) :
    let E' := eRung L (A + 1) B 1
    let capB := whisk k [] (ladder L 0 (A + 1) 1) (crossUpPass k L (A + 1) R B 0) *
      whisk k (ladder (L ++ [A + 2]) 0 B 0) [] (passDown k L 0 (B :: R) (A + 1) 0)
    FoamEq k n (bentLabels L A B R) (E' ++ (eRung L A (B + 1) 1 ++ twoLadders L 1 A (B + 1)))
      (twoLadders L 0 (A + 2) B ++ E')
      (whisk k E' [] X * whisk k [] E' capB)
      (whisk k [] (twoLadders L 1 A (B + 1)) (crossSameFoam k L A B R) *
        whisk k E' [] (whisk k [] (ladder L 0 A 1) (crossUpPass k L A R (B + 1) 0) *
          whisk k (ladder (L ++ [A + 1]) 0 (B + 1) 0) []
            (passDown k L 0 ((B + 1) :: R) A 0)) *
        whisk k E' [] (whisk k (ladder (L ++ [A + 1]) 1 B 0) []
          (crossDownPass k L B R (A + 1) 0)) *
        whisk k [] E' capB) := by
  classical
  intro E' capB
  let ν : Multiset (Fin 2) := (0 :: (splitBent A B).1 : List (Fin 2))
  let y₀ : WordOf ν := ⟨0 :: (splitBent A B).1, rfl⟩
  let y₁ : WordOf ν := ⟨0 :: (backBent A B).1,
    Multiset.coe_eq_coe.2 (.cons _ (Multiset.coe_eq_coe.1
      ((backBent A B).2.trans (splitBent A B).2.symm)))⟩
  let y₂ : WordOf ν := ⟨0 :: (weightBent A B).1,
    Multiset.coe_eq_coe.2 (.cons _ (Multiset.coe_eq_coe.1
      ((weightBent A B).2.trans (splitBent A B).2.symm)))⟩
  let y₃ : WordOf ν := ⟨List.replicate B 1 ++ (List.replicate (A + 2) 0 ++ [1]), by
    refine Multiset.coe_eq_coe.2 (List.Perm.trans ?_ (Multiset.coe_eq_coe.1 y₁.2))
    rw [List.replicate_succ (n := A + 1)]
    exact List.perm_middle⟩
  have : Fintype (WordOf ν) := Fintype.ofEquiv _ seqEquivWord
  let a := bentBase A B
  have U₀ := isUprights_zero (k := k) (n := n) (L := L) (R := R) (B + 1)
  have U₁ := isUprights_one (k := k) (n := n) (L := L) (R := R) A
  have U₁' := isUprights_one (k := k) (n := n) (L := L) (R := R) (A + 1)
  -- the uprights and ladders under the crossings
  have s₀ : a + wordShift (List.replicate A 0) = ((A : ℤ), ((1 : ℕ) : ℤ), ((B + 1 + 0 : ℕ) : ℤ)) :=
    shift_zeroBlock A 1 (B + 1)
  have f₀ : WordFits n (List.replicate A 0) a :=
    U₀.wordFits_replicate (r := A) (A := 0) (f := 1) (by omega) (by omega)
  have l₀ : thinWord n L (List.replicate A 0) a = ladder L 0 A 1 :=
    U₀.thinWord_replicate (r := A) (A := 0) (f := 1) (by omega) (by omega)
  have s₁ : a + wordShift [1] = (((0 : ℕ) : ℤ), ((A + 1 + 1 : ℕ) : ℤ), (B : ℤ)) := by
    simp [a, bentBase, colourShift]
  have f₁ : WordFits n [(1 : Fin 2)] a := ⟨trivial, by simp [a, bentBase, RungFits]; omega⟩
  have l₁ : thinWord n L [1] a = E' := by
    rw [thinWord_one, show a = (((0 : ℕ) : ℤ), ((A + 1 : ℕ) : ℤ), ((B + 1 : ℕ) : ℤ)) from rfl,
      thinRung_one (x := 0) (b := A + 1) (c := B) (by simp) rfl (by simp) (by omega) (by omega),
      eRung_append_zero]
  have U₂ := isUprights_zero (k := k) (n := n) (L := L) (R := R) B
  have s₂ : a + wordShift (List.replicate (A + 1) 0 ++ [1]) =
      (((A + 1 : ℕ) : ℤ), ((1 : ℕ) : ℤ), ((B + 0 : ℕ) : ℤ)) := by
    rw [wordShift_append, add_comm (wordShift (List.replicate (A + 1) 0)), ← add_assoc, s₁]
    exact shift_zeroBlock (A + 1) 1 B
  have f₂ : WordFits n (List.replicate (A + 1) 0 ++ [(1 : Fin 2)]) a := by
    rw [wordFits_append, s₁]
    exact ⟨f₁, U₂.wordFits_replicate (r := A + 1) (A := 0) (f := 1) (by omega) (by omega)⟩
  have l₂ : thinWord n L (List.replicate (A + 1) 0 ++ [1]) a = ladder L 0 (A + 1) 1 ++ E' := by
    rw [thinWord_append, s₁, l₁,
      U₂.thinWord_replicate (r := A + 1) (A := 0) (f := 1) (by omega) (by omega)]
  have s₃ : a + wordShift (List.replicate (B + 1) 1 ++ List.replicate A 0) =
      ((A : ℤ), ((B + 1 + 1 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) := by
    rw [wordShift_append, add_comm (wordShift (List.replicate (B + 1) 1)), ← add_assoc, s₀,
      U₁.shift_replicate]
    simp [Nat.add_comm 1 (B + 1)]
  have l₃ : thinWord n L (List.replicate (B + 1) 1 ++ List.replicate A 0) a =
      twoLadders L 1 A (B + 1) := by
    rw [thinWord_append, s₀, U₁.thinWord_replicate (by omega) (by omega), l₀]
  have f₃ : WordFits n (List.replicate (B + 1) 1 ++ List.replicate A 0) a := by
    rw [wordFits_append, s₀]
    exact ⟨f₀, U₁.wordFits_replicate (by omega) (by omega)⟩
  have hu : ∀ c : ℕ, thinWord n L [0] (((A + 1 : ℕ) : ℤ), ((B + 1 : ℕ) : ℤ), (c : ℤ)) = E' :=
    fun c => by rw [thinWord_one, thinRung_zero rfl (b := B) (by simp) (by omega) (by omega)]
  -- the four factors
  have dX := hX ν [0] y₀ y₁ rfl rfl
  have hS : a + wordShift (splitBent A B).1 =
      (((A + 1 : ℕ) : ℤ), ((B + 1 : ℕ) : ℤ), ((0 : ℕ) : ℤ)) := by
    rw [show (splitBent A B).1 = [0] ++ (List.replicate (B + 1) 1 ++ List.replicate A 0) from rfl,
      wordShift_append, add_comm (wordShift [0]), ← add_assoc, s₃]
    simp [colourShift]
  rw [hS, hu] at dX
  have dT := draws_tau (a := a) (hR := hR) (y := y₀) (z := y₀) (u := []) (s := 0) (t := 0)
    (v := List.replicate (B + 1) 1 ++ List.replicate A 0) rfl rfl (p := 0) rfl
    ⟨⟨f₃, by rw [s₃, RungFits]; omega⟩, by
      rw [wordShift_cons, add_comm (colourShift 0), ← add_assoc, s₃]
      simp [colourShift, RungFits]
      omega⟩
    ⟨⟨f₃, by rw [s₃, RungFits]; omega⟩, by
      rw [wordShift_cons, add_comm (colourShift 0), ← add_assoc, s₃]
      simp [colourShift, RungFits]
      omega⟩
  rw [s₃, l₃, thinWord_nil, show ((B + 1 + 1 : ℕ) : ℤ) = (B : ℤ) + 2 by push_cast; ring] at dT
  have g : thinGenFoam L R k ((0, some 0) : HalfGen (Fin 2))
      ((A : ℤ), (B : ℤ) + 2, ((0 : ℕ) : ℤ)) = crossSameFoam k L A B R := by
    rw [← crossSameFoam_cons_zero (R := R)]
    simp [thinGenFoam, show ((B : ℤ) + 2).toNat = B + 2 by omega]
  rw [g] at dT
  have dc := draws_crossUpPass (k := k) (L := L) (R := R) (hR := hR) (a := a) f₀ (r := B + 1)
    (f := 0) (u := [0]) (y := y₀) (z := y₂) rfl
    (by simp [y₂, weightBent, List.replicate_succ]) s₀ (by omega) (by omega) (by omega)
  rw [l₀, hu] at dc
  have hblock : IsBlockAt k n L R a 0 L ((B + 1) :: R)
      (fun A g => ((A : ℤ), ((g : ℤ), ((B + 1 : ℕ) : ℤ)))) y₂.1
      (0 :: List.replicate (B + 1) 1) (A + 1) [] 0 0 :=
    ⟨U₀, by simp [y₂, weightBent], by simp [a, bentBase], trivial, by omega, by omega⟩
  have dp := hblock.draws_passDown (hR := hR)
  have lp : thinWord n L ([0] ++ List.replicate (B + 1) 1)
      (((0 + (A + 1) : ℕ) : ℤ), ((0 : ℕ) : ℤ), ((B + 1 : ℕ) : ℤ)) =
        E' ++ ladder (L ++ [A + 1]) 0 (B + 1) 0 := by
    have e₁ := U₁'.shift_replicate (B + 1) 0 0
    have e₂ := U₁'.thinWord_replicate (r := B + 1) (A := 0) (f := 0) (by omega) (by omega)
    simp only [Nat.zero_add, Nat.add_zero] at e₁ e₂ ⊢
    rw [thinWord_append, e₁, e₂, hu]
  simp only [blockFoam, thinWord_nil,
    show (0 : Fin 2) :: List.replicate (B + 1) 1 = [0] ++ List.replicate (B + 1) 1 from rfl, lp]
    at dp
  have du := draws_crossDownPass (k := k) (L := L) (R := R) (hR := hR) (a := a) (v := []) trivial
    (c := B) (r := A + 1) (q := 0) (u := [0] ++ List.replicate B 1) (y := y₂) (z := y₁)
    (by simp [y₂, weightBent, List.replicate_succ']) (by simp [y₁, backBent])
    (by simp [a, bentBase]) (by omega) (by omega)
  have lu : thinWord n L ([0] ++ List.replicate B 1)
      (((A + 1 : ℕ) : ℤ), ((0 + 1 : ℕ) : ℤ), (B : ℤ)) = E' ++ ladder (L ++ [A + 1]) 1 B 0 := by
    have e₁ := U₁'.shift_replicate B 1 0
    have e₂ := U₁'.thinWord_replicate (r := B) (A := 1) (f := 0) (by omega) (by omega)
    simp only [Nat.zero_add, Nat.add_zero] at e₁ e₂ ⊢
    rw [thinWord_append, e₁, e₂, Nat.add_comm 1 B, hu]
  rw [lu, thinWord_nil] at du
  have de := draws_crossUpPass (k := k) (L := L) (R := R) (hR := hR) (a := a) f₂ (r := B) (f := 0)
    (u := []) (y := y₁) (z := y₃) rfl (by simp [y₃, List.replicate_succ]) s₂ hA (by omega)
    (by omega)
  rw [l₂, thinWord_nil] at de
  have hblock' : IsBlockAt k n L R a 0 L (B :: R)
      (fun A g => ((A : ℤ), ((g : ℤ), (B : ℤ)))) y₃.1
      (List.replicate B 1) (A + 1 + 1) [1] 0 0 :=
    ⟨U₂, rfl, s₁, f₁, by omega, by omega⟩
  have df := hblock'.draws_passDown (hR := hR)
  have lf := (isUprights_one (k := k) (n := n) (L := L) (R := R) (A + 1 + 1)).thinWord_replicate
    (r := B) (A := 0) (f := 0) (by omega) (by omega)
  simp only [blockFoam, List.length_replicate, Nat.zero_add, Nat.add_zero] at df lf
  rw [lf, l₁] at df
  -- the elements
  have hcard : Multiset.card ν = A + B + 3 := by
    rw [card_of_word y₀.2]
    simp [y₀, splitBent]
    omega
  let col : Fin (Multiset.card ν) → Fin 2 := fun q => Seq.ofWord y₀.1 y₀.2 q
  let e : Naming ν col := ⟨Equiv.refl _, (Seq.ofWord y₀.1 y₀.2).2⟩
  let v : ℕ → Fin (Multiset.card ν) := fun q => ⟨q % Multiset.card ν, Nat.mod_lt _ (by omega)⟩
  have hcol : ∀ p (hp : p < y₀.1.length), col (v p) = y₀.1[p] := fun p hp =>
    Seq.ofWord_apply y₀.2 (u := y₀.1.take p) (v := y₀.1.drop (p + 1)) (s := y₀.1[p])
      (by rw [← List.drop_eq_getElem_cons hp, List.take_append_drop]) _
      (by
        have := card_of_word y₀.2
        simp [v, Nat.mod_eq_of_lt (show p < Multiset.card ν by omega), hp.le])
  have hlen : y₀.1.length = A + B + 3 := by rw [← card_of_word y₀.2, hcard]
  have key := mate_crossElt (k := k) (Γ := Γ) (e := e) (v := v) (0 : Fin 2) 1 (by decide) h₁ h₀
    (a := A) (b := B) hcard (fun q => Fin.ext (Nat.mod_eq_of_lt q.2).symm)
    (fun p hp hp' => by
      rw [hcol p (by omega)]
      rcases p with _ | _ | p
      · rfl
      · rfl
      · simp only [y₀, splitBent, List.getElem_cons_succ, List.getElem_append,
          List.length_replicate, List.getElem_replicate, dite_eq_ite]
        rw [if_neg (by omega)])
    fun p hp hp' => by
      obtain ⟨p, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
      rw [hcol _ (by omega)]
      simp only [y₀, splitBent, List.getElem_cons_succ, List.getElem_append,
        List.length_replicate, List.getElem_replicate, dite_eq_ite]
      rw [if_pos (by omega)]
  rw [show e.seq = Seq.ofWord y₀.1 y₀.2 from rfl, ← wordIdem_of_eq y₀.2] at key
  have dB := de.mul df
  have d := (dX.mul dB).foamEq (((dT.mul (dc.mul dp)).mul du).mul dB) (by
    simpa [mul_assoc, Nat.add_comm, Nat.add_left_comm] using key)
  have ey : thinWord n L y₀.1 a = E' ++ (eRung L A (B + 1) 1 ++ twoLadders L 1 A (B + 1)) := by
    rw [show y₀.1 = [0] ++ (splitBent A B).1 from rfl, thinWord_append,
      thinWord_splitBent (by omega) hB, hS, hu]
  have ez : thinWord n L y₃.1 a = twoLadders L 0 (A + 2) B ++ E' := by
    rw [hblock'.thinWord_eq, l₁]
    simp only [Nat.zero_add, lf, twoLadders, List.append_assoc]
  rw [ey, ez, thinLabels_bentBase] at d
  simpa [capB, E', whisk_whisk, mul_assoc] using d

end FoamCat
