/-
The zip as a rung brought up through the splitting of a thick rung.
-/
import Canon.Lemmas.FoamCategories.Bending.CapFoams
import Canon.Lemmas.FoamCategories.Bending.CrossBack
import Canon.Lemmas.FoamCategories.Bending.UnzipLift

/-!
# The zip as a returning rung

A thick rung of the right colour that fills the middle upright from an empty one stands on a rung
of the left colour. Splitting it and bringing the thin rung up through the ladder is a zip
followed by splitting the thick rung that is left. Both sides are compared after a cap, where the
difference is one identity between divided differences.

* `FoamCat.back_symmetric`, `FoamCat.long_pass_back`: the two identities between ladders.
* `FoamCat.thickSplit_mul_crossUpBack`: the zip.
-/

universe u

open CategoryTheory PresentedBicategory KacMoody KLRAlgebra FoamCat.Strands MvPolynomial

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] [IsDomain k] {n : ℕ} {L R : List ℕ} {p : ℕ}

/-- **The ladder under the returning rung is symmetric.** -/
theorem back_symmetric (b : ℕ) (hp : p + 1 ≤ n) (hb : b + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [p, 1, b] ++ R)))
      (ladder (L ++ [p + 1]) 0 b 0 ++ eRung L p 0 1) (eRung L p b 1 ++ ladder (L ++ [p]) 1 b 0)
      (whisk k [] (eRung L p 0 1) (longCross k (L ++ [p + 1]) 0 R b 0) *
          crossUpBack k L p R b 0 *
        whisk k (eRung L p b 1) []
          (ladderStair k (L ++ [p]) 1 R b 0 * longCross k (L ++ [p]) 1 R b 0))
      (whisk k [] (eRung L p 0 1) (longCross k (L ++ [p + 1]) 0 R b 0) *
        crossUpBack k L p R b 0) := by
  classical
  obtain ⟨Γ, h₁, h₀, hG⟩ := exists_thinRelationsHold k n
  let ν : Multiset (Fin 2) := (List.replicate b 1 ++ [0] : List (Fin 2))
  let y : WordOf ν := ⟨List.replicate b 1 ++ [0], rfl⟩
  let z : WordOf ν := ⟨0 :: List.replicate b 1,
    Multiset.coe_eq_coe.2 (List.perm_append_singleton 0 _).symm⟩
  have : Fintype (WordOf ν) := Fintype.ofEquiv _ seqEquivWord
  let hR := hG L R
  let a : ℤ × ℤ × ℤ := ((p : ℤ), ((1 : ℕ) : ℤ), (b : ℤ))
  have hcard : Multiset.card ν = b + 1 := by
    rw [card_of_word y.2]
    simp [y]
  let col : Fin (Multiset.card ν) → Fin 2 := fun q => Seq.ofWord y.1 y.2 q
  let e : Naming ν col := ⟨Equiv.refl _, (Seq.ofWord y.1 y.2).2⟩
  let v : ℕ → Fin (Multiset.card ν) := fun q =>
    ⟨q % Multiset.card ν, Nat.mod_lt _ (by omega)⟩
  have hev : ∀ q : Fin (Multiset.card ν), e.name q = v q := fun q =>
    Fin.ext (Nat.mod_eq_of_lt q.2).symm
  have hv : Set.InjOn v (Set.Iio (Multiset.card ν)) := fun i hi j hj h => by
    simpa [v, Nat.mod_eq_of_lt (Set.mem_Iio.1 hi), Nat.mod_eq_of_lt (Set.mem_Iio.1 hj)] using h
  have hc₁ : ∀ j < b, col (v j) = 1 := fun j hj =>
    Seq.ofWord_apply y.2 (u := List.replicate j 1) (v := List.replicate (b - 1 - j) 1 ++ [0])
      (s := 1) (by
        rw [← List.cons_append, ← List.replicate_succ, ← List.append_assoc,
          List.replicate_append_replicate]
        simp [y, show j + (b - 1 - j + 1) = b by omega]) _
      (by simp [v, Nat.mod_eq_of_lt (show j < Multiset.card ν by omega)])
  have hc₀ : col (v b) = 0 :=
    Seq.ofWord_apply y.2 (u := List.replicate b 1) (v := []) (s := 0) rfl _
      (by simp [v, Nat.mod_eq_of_lt (show b < Multiset.card ν by omega)])
  obtain ⟨e', h1u, h1v, -, h1a⟩ := acts_moveLeft_of_ne (k := k) (Γ := Γ) (c := 1) (d := 0)
    (by decide) b 0 e (by omega) (v b) v
    (by rw [hev]; simp) hc₀ (fun j hj => by rw [hev]; simp) hc₁
  let v' : ℕ → Fin (Multiset.card ν) := fun q => if q = 0 then v b else v (q - 1)
  have hev' : ∀ q : Fin (Multiset.card ν), e'.name q = v' q := fun q => by
    rcases Nat.eq_zero_or_pos q.1 with h | h
    · rw [show q = ⟨0, by omega⟩ from Fin.ext h, h1u]
      simp [v']
    · have := q.isLt
      rw [show q = ⟨0 + 1 + (q.1 - 1), by omega⟩ from Fin.ext (by simp; omega),
        h1v _ (by omega)]
      simp [v']
  have hv' : Set.InjOn v' (Set.Iio (Multiset.card ν)) := fun i hi j hj h => by
    have := e'.name_injective (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) (by rw [hev', hev']; exact h)
    simpa using congrArg Fin.val this
  have he' : e'.seq = Seq.ofWord z.1 z.2 := Subtype.ext <| funext fun q => by
    rw [Naming.seq_apply, hev']
    rcases Nat.eq_zero_or_pos q.1 with h | h
    · rw [show v' q = v b by simp [v', h], hc₀]
      exact (Seq.ofWord_apply z.2 (u := []) (v := List.replicate b 1) (s := 0) rfl q
        (by simp [h])).symm
    · have := q.isLt
      rw [show v' q = v (q.1 - 1) by simp [v', show q.1 ≠ 0 by omega], hc₁ _ (by omega)]
      refine (Seq.ofWord_apply z.2 (u := 0 :: List.replicate (q.1 - 1) 1)
        (v := List.replicate (b - q.1) 1) (s := 1) ?_ q (by simp; omega)).symm
      simp only [z, List.cons_append, ← List.replicate_succ, List.replicate_append_replicate,
        show q.1 - 1 + (b - q.1 + 1) = b by omega]
  have hfit : WordFits n [(0 : Fin 2)] a := ⟨trivial, by simp [a, RungFits]; omega⟩
  have hY : IsBlockAt k n L R a 1 (L ++ [p + 1]) R
      (fun A g => (((p + 1 : ℕ) : ℤ), ((A : ℤ), (g : ℤ)))) y.1 [] b [0] 0 0 :=
    ⟨isUprights_one (p + 1), by simp [y], by simp [a, colourShift], hfit, by omega, by omega⟩
  have hZ : IsBlockAt k n L R a 1 (L ++ [p]) R (fun A g => ((p : ℤ), ((A : ℤ), (g : ℤ)))) z.1 [0]
      b [] 1 0 :=
    ⟨isUprights_one p, by simp [z], by simp [a], trivial, by omega, by omega⟩
  have hT : thinWord n L [(0 : Fin 2)] (((p : ℤ), (((1 + b : ℕ)) : ℤ), ((0 : ℕ) : ℤ))) =
      eRung L p b 1 := by
    rw [thinWord_one, thinRung_zero rfl (b := b) (by push_cast; ring) hp (by omega)]
  have hE : thinWord n L [(0 : Fin 2)] a = eRung L p 0 1 := by
    rw [thinWord_one, thinRung_zero rfl (b := 0) (by simp) hp (by omega)]
  obtain ⟨δ, hδ, hδ'⟩ := IsBlockAt.exists_draws_stair (hR := hR) e' he' hev' hZ
  have dl := hY.draws_longCross (hR := hR)
  have dl' := hZ.draws_longCross (hR := hR)
  have dC := draws_crossUpBack (hR := hR) (p := p) (v := []) (a := a) trivial (r := b) (f := 0)
    (u := []) (y := y) (z := z) (by simp [y]) (by simp [z]) (by simp [a]) hp hb (by omega)
  have long : Acts Γ (tauWord (orientedDatum (k := k) Γ) (ν := ν) (longWord 0 b)) e e
      (wordDemazure v (longWord 0 b)) := acts_tauWord_same hev fun i hi => by
    have := mem_longWord hi
    exact ⟨by omega, (hc₁ i (by omega)).trans (hc₁ (i + 1) (by omega)).symm⟩
  have long' : Acts Γ (tauWord (orientedDatum (k := k) Γ) (ν := ν) (longWord 1 b)) e' e'
      (wordDemazure v' (longWord 1 b)) := acts_tauWord_same hev' fun i hi => by
    have := mem_longWord hi
    simp only [v', show i ≠ 0 by omega, show i + 1 ≠ 0 by omega, if_false]
    exact ⟨by omega, (hc₁ (i - 1) (by omega)).trans (hc₁ (i + 1 - 1) (by omega)).symm⟩
  simp only [blockFoam, hT, hE, thinWord_nil, List.length_nil, List.length_singleton,
    whisk_nil] at dl dl' dC hδ hδ'
  have key : tauWord (orientedDatum (k := k) Γ) (longWord 1 b) *
        (δ * (tauWord _ (leftWord 0 b) * tauWord _ (longWord 0 b))) *
        idem (orientedDatum Γ) e.seq =
      tauWord _ (leftWord 0 b) * tauWord _ (longWord 0 b) * idem (orientedDatum Γ) e.seq := by
    refine mul_idem_eq_of_acts (((long.mul h1a).mul hδ').mul long') (long.mul h1a) fun f => ?_
    simp only [crossFactor_backward (k := k) (Γ := Γ) (0 : Fin 2) 1 h₀, Finset.prod_const_one,
      one_mul]
    rw [mul_comm, wordDemazure_invariant_mul (v := v')
      (fun i hi => ne_succ hv' (by have := mem_longWord hi; omega)) (fun i hi => ?_),
      wordDemazure_long_stair hv' (by omega), mul_one]
    have := mem_longWord hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    simp only [v', Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    exact swapHom_eq_of_demazure_eq_zero
      (demazure_wordDemazure_long hv (by omega) (Nat.zero_le j) (by omega) f)
  rw [show e.seq = Seq.ofWord y.1 y.2 from rfl, ← wordIdem_of_eq y.2] at key
  have d := ((dl.mul dC).mul (hδ.mul dl')).foamEq (dl.mul dC) (by simpa [mul_assoc] using key)
  have e₁ : thinLabels L R a = some (eraseZeros (L ++ [p, 1, b] ++ R)) := by
    simp [thinLabels, a]
  rw [e₁, hY.thinWord_eq, hZ.thinWord_eq, hT] at d
  simpa [hE, mul_assoc] using d

/-- **Splitting, passing down and coming back.** On the ladder of `b + 1` rungs it is the
identity between two symmetrisations. -/
theorem long_pass_back (b : ℕ) (hp : p + 1 ≤ n) (hb : b + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [p, 0, b + 1] ++ R)))
      (eRung L p b 1 ++ ladder (L ++ [p]) 0 (b + 1) 0)
      (eRung L p b 1 ++ ladder (L ++ [p]) 0 (b + 1) 0)
      (whisk k (eRung L p b 1) [] (longCross k (L ++ [p]) 0 R (b + 1) 0) *
            whisk k [] (eRung (L ++ [p]) 0 b 1) (crossUpPass k L p R b 0) *
          whisk k [] (eRung (L ++ [p]) 0 b 1) (crossUpBack k L p R b 0) *
          whisk k (eRung L p b 1) (eRung (L ++ [p]) 0 b 1) (ladderStair k (L ++ [p]) 1 R b 0) *
        whisk k (eRung L p b 1) [] (longCross k (L ++ [p]) 0 R (b + 1) 0))
      (whisk k (eRung L p b 1) [] (longCross k (L ++ [p]) 0 R (b + 1) 0)) := by
  classical
  obtain ⟨Γ, h₁, h₀, hG⟩ := exists_thinRelationsHold k n
  let ν : Multiset (Fin 2) := (0 :: List.replicate (b + 1) 1 : List (Fin 2))
  let y : WordOf ν := ⟨0 :: List.replicate (b + 1) 1, rfl⟩
  let z : WordOf ν := ⟨List.replicate b 1 ++ [0, 1], by
    refine Multiset.coe_eq_coe.2 ?_
    rw [List.replicate_succ']
    exact List.perm_middle.trans (List.Perm.refl _)⟩
  have : Fintype (WordOf ν) := Fintype.ofEquiv _ seqEquivWord
  let hR := hG L R
  let a : ℤ × ℤ × ℤ := ((p : ℤ), ((0 : ℕ) : ℤ), ((b + 1 : ℕ) : ℤ))
  have hcard : Multiset.card ν = b + 2 := by
    rw [card_of_word y.2]
    simp [y]
  let col : Fin (Multiset.card ν) → Fin 2 := fun q => Seq.ofWord y.1 y.2 q
  let e : Naming ν col := ⟨Equiv.refl _, (Seq.ofWord y.1 y.2).2⟩
  let v : ℕ → Fin (Multiset.card ν) := fun q =>
    ⟨q % Multiset.card ν, Nat.mod_lt _ (by omega)⟩
  have hev : ∀ q : Fin (Multiset.card ν), e.name q = v q := fun q =>
    Fin.ext (Nat.mod_eq_of_lt q.2).symm
  have hv : Set.InjOn v (Set.Iio (Multiset.card ν)) := fun i hi j hj h => by
    simpa [v, Nat.mod_eq_of_lt (Set.mem_Iio.1 hi), Nat.mod_eq_of_lt (Set.mem_Iio.1 hj)] using h
  have hc₀ : col (v 0) = 0 :=
    Seq.ofWord_apply y.2 (u := []) (v := List.replicate (b + 1) 1) (s := 0) rfl _ (by simp [v])
  have hc₁ : ∀ j ≤ b, col (v (1 + j)) = 1 := fun j hj =>
    Seq.ofWord_apply y.2 (u := 0 :: List.replicate j 1) (v := List.replicate (b - j) 1)
      (s := 1) (by
        simp only [y, List.cons_append]
        rw [← List.replicate_succ, List.replicate_append_replicate,
          show j + (b - j + 1) = b + 1 by omega]) _
      (by simp [v, Nat.mod_eq_of_lt (show 1 + j < Multiset.card ν by omega)]; omega)
  obtain ⟨e₁, h1u, h1v, h1o, h1a⟩ := acts_moveRight_of_ne (k := k) (Γ := Γ) (c := 0) (d := 1)
    (by decide) b 0 e (by omega) (v 0) (fun j => v (1 + j)) (hev _) hc₀
    (fun j hj => by rw [hev]) fun j hj => hc₁ j hj.le
  obtain ⟨e₂, h2u, h2v, h2o, h2a⟩ := acts_moveLeft_of_ne (k := k) (Γ := Γ) (c := 1) (d := 0)
    (by decide) b 0 e₁ (by omega) (v 0) (fun j => v (1 + j)) h1u hc₀ h1v fun j hj => hc₁ j hj.le
  obtain rfl : e = e₂ := Eq.symm <| Naming.ext' fun q => by
    rw [hev]
    rcases Nat.eq_zero_or_pos q.1 with h | h
    · rw [show q = ⟨0, by omega⟩ from Fin.ext h, h2u]
    rcases Nat.lt_or_ge b q.1 with h' | h'
    · rw [h2o q (Or.inr (by omega)), h1o q (Or.inr (by omega)), hev]
    · rw [show q = ⟨0 + 1 + (q.1 - 1), by omega⟩ from Fin.ext (by simp; omega),
        h2v _ (by omega)]
  have hfit : WordFits n [(1 : Fin 2)] a := ⟨trivial, by simp [a, RungFits]; omega⟩
  have hY : IsBlockAt k n L R a 1 (L ++ [p]) R (fun A g => ((p : ℤ), ((A : ℤ), (g : ℤ)))) y.1 [0]
      (b + 1) [] 0 0 :=
    ⟨isUprights_one p, by simp [y], by simp [a], trivial, by omega, by omega⟩
  have hU : IsBlockAt k n L R a 1 (L ++ [p]) R (fun A g => ((p : ℤ), ((A : ℤ), (g : ℤ)))) y.1 [0]
      b [1] 1 0 :=
    ⟨isUprights_one p, by simp [y, List.replicate_succ'],
      by simp [a, wordShift_cons, colourShift], hfit, by omega, by omega⟩
  have hE : thinWord n L [(0 : Fin 2)] (((p : ℤ), (((1 + b : ℕ)) : ℤ), ((0 : ℕ) : ℤ))) =
      eRung L p b 1 := by
    rw [thinWord_one, thinRung_zero rfl (b := b) (by push_cast; ring) hp (by omega)]
  have hE₂ : thinWord n L [(0 : Fin 2)] (((p : ℤ), (((0 + (b + 1) : ℕ)) : ℤ), ((0 : ℕ) : ℤ))) =
      eRung L p b 1 := by
    rw [← hE, Nat.zero_add, Nat.add_comm b 1]
  have hbot : thinWord n L [(1 : Fin 2)] a = eRung (L ++ [p]) 0 b 1 := by
    rw [thinWord_one, thinRung_one (x := p) (b := 0) (c := b) (by simp) (by simp)
      (by simp) (by omega) (by omega)]
  obtain ⟨δ, hδ, hδ'⟩ := IsBlockAt.exists_draws_stair (hR := hR) e rfl hev hU
  have dl := hY.draws_longCross (hR := hR)
  have dP := draws_crossUpPass (hR := hR) (p := p) (v := [1]) (a := a) hfit (r := b) (f := 0)
    (u := []) (y := y) (z := z) (by simp [y, List.replicate_succ']) (by simp [z])
    (by simp [a, wordShift_cons, colourShift]) hp hb (by omega)
  have dC := draws_crossUpBack (hR := hR) (p := p) (v := [1]) (a := a) hfit (r := b) (f := 0)
    (u := []) (y := z) (z := y) (by simp [z]) (by simp [y, List.replicate_succ'])
    (by simp [a, wordShift_cons, colourShift]) hp hb (by omega)
  have long : Acts Γ (tauWord (orientedDatum (k := k) Γ) (ν := ν) (longWord 1 (b + 1))) e e
      (wordDemazure v (longWord 1 (b + 1))) := acts_tauWord_same hev fun i hi => by
    have := mem_longWord hi
    obtain ⟨j, rfl⟩ : ∃ j, i = 1 + j := ⟨i - 1, by omega⟩
    exact ⟨by omega, (hc₁ j (by omega)).trans (hc₁ (j + 1) (by omega)).symm⟩
  simp only [blockFoam, hE, hE₂, hbot, thinWord_nil, List.length_nil,
    List.length_singleton] at dl dP dC hδ hδ'
  have key : tauWord (orientedDatum (k := k) Γ) (longWord 1 (b + 1)) *
        (δ * (tauWord _ (leftWord 0 b) * (tauWord _ (rightWord 0 b) *
          tauWord _ (longWord 1 (b + 1))))) * idem (orientedDatum Γ) e.seq =
      tauWord _ (longWord 1 (b + 1)) * idem (orientedDatum Γ) e.seq := by
    refine mul_idem_eq_of_acts ((((long.mul h1a).mul h2a).mul hδ').mul long) long fun f => ?_
    simp only [crossFactor_forward (k := k) (Γ := Γ) (0 : Fin 2) 1 h₁,
      crossFactor_backward (k := k) (Γ := Γ) (0 : Fin 2) 1 h₀, Finset.prod_const_one, one_mul]
    rw [← mul_assoc, wordDemazure_long_mul_long hv (by omega),
      wordDemazure_long_stair_prod hv (by omega) (by omega) Nat.one_pos, one_mul]
  rw [show e.seq = Seq.ofWord y.1 y.2 from rfl, ← wordIdem_of_eq y.2] at key
  have d := ((((dl.mul dP).mul dC).mul hδ).mul dl).foamEq dl (by simpa [mul_assoc] using key)
  have e₁ : thinLabels L R a = some (eraseZeros (L ++ [p, 0, b + 1] ++ R)) := by
    simp [thinLabels, a]
  rw [e₁, hY.thinWord_eq, hE₂] at d
  simpa [mul_assoc] using d

/-- **Splitting a thick rung and bringing the rung below it up is a zip.** -/
theorem thickSplit_mul_crossUpBack (B : ℕ) (hp : p + 1 ≤ n) (hB : B + 2 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [p, 1, B + 1] ++ R))) (eRung L p 0 1)
      (eRung L p (B + 1) 1 ++ ladder (L ++ [p]) 1 (B + 1) 0)
      (whisk k [] (eRung L p 0 1) (thickSplit k (L ++ [p + 1]) 0 R (B + 1) 0) *
        crossUpBack k L p R (B + 1) 0)
      (whisk k (mergeWord L p 1) [] (pieceCell k (L ++ [p]) (.zip 1 (B + 1)) R) *
        whisk k (eRung L p (B + 1) 1) [] (thickSplit k (L ++ [p]) 1 R (B + 1) 0)) := by
  obtain ⟨b, hb⟩ : ∃ b, b = B + 1 := ⟨_, rfl⟩
  rw [← hb]
  set o := some (eraseZeros (L ++ [p, 1, b] ++ R)) with ho
  set o' := some (eraseZeros (L ++ [p, b + 1] ++ R)) with ho'
  set Mp := mergeWord L p 1 with hMp
  set E₀ := eRung L p 0 1 with hE₀
  set E := eRung L p b 1 with hE
  set Sb := eRung (L ++ [p]) 0 b 1 with hSb
  set Mb := eRung (L ++ [p]) 1 0 b with hMb
  set lad := ladder (L ++ [p + 1]) 0 b 0 with hlad
  set lad₁ := ladder (L ++ [p]) 1 b 0 with hlad₁
  set Y := lad₁ ++ Sb with hY
  have eY : ladder (L ++ [p]) 0 (b + 1) 0 = Y := by
    simpa [hY, hlad₁, hSb] using ladder_bottom (L := L ++ [p]) (A := 0) b 0
  have eE₀ : E₀ = Mp := by simp [hE₀, hMp, eRung, splitWord_eq_nil]
  have eSb : Sb = splitWord (L ++ [p]) 1 b := eRung_empty (L ++ [p]) b 1
  have eMb : Mb = mergeWord (L ++ [p]) 1 b := by simp [hMb, eRung, splitWord_eq_nil]
  have eE : E = Mp ++ Sb := by rw [eSb, hMp, hE, eRung]
  have eNil : ∀ (L' : List ℕ) s, eRung L' 0 0 s = [] := fun L' s => by
    simp [eRung_empty, splitWord_eq_nil]
  -- labels
  have hS : wordAct (webAct n) Sb o' = o := by
    rw [eSb, ho', ho]
    simpa [Nat.add_comm 1 b] using wordAct_splitWord (n := n) (L ++ [p]) 1 b R
  have hE₀' : wordAct (webAct n) E₀ o = some (eraseZeros (L ++ [p + 1, 0, b] ++ R)) := by
    have := wordAct_eRung (n := n) L p 0 1 (b :: R) hp
    simpa [ho, hE₀] using this
  have hEo : wordAct (webAct n) (E₀ ++ Sb) o' = some (eraseZeros (L ++ [p + 1, 0, b] ++ R)) := by
    rw [wordAct_append, hS, hE₀']
  have l₀ : wordAct (webAct n) E₀ o = ladderLabels (L ++ [p + 1]) 0 b 0 R := by
    rw [hE₀']
    simp [ladderLabels, eraseZeros]
  have l₁ : wordAct (webAct n) [] o = ladderLabels (L ++ [p]) 1 b 0 R := by
    simp [ladderLabels, ho]
  have l₂ : wordAct (webAct n) [] o' = ladderLabels (L ++ [p]) 0 (b + 1) 0 R := by
    simp [ladderLabels, ho', eraseZeros, List.filter_cons]
  -- the foams
  set C := crossUpBack k L p R b 0 with hC
  set D := crossUpPass k L p R b 0 with hD
  set s₀ := whisk k [] E₀ (thickSplit k (L ++ [p + 1]) 0 R b 0) with hs₀
  set m₀ := whisk k [] E₀ (thickMerge k (L ++ [p + 1]) 0 R b 0) with hm₀
  set t₀ := whisk k [] E₀ (ladderStair k (L ++ [p + 1]) 0 R b 0) with ht₀
  set s₁ := whisk k E [] (thickSplit k (L ++ [p]) 1 R b 0) with hs₁
  set m₁ := whisk k E [] (thickMerge k (L ++ [p]) 1 R b 0) with hm₁
  set t₁ := whisk k E [] (ladderStair k (L ++ [p]) 1 R b 0) with ht₁
  have mC : C ∈ foamCells k n o (lad ++ E₀) (E ++ lad₁) :=
    crossUpBack_mem (r := b) (f := 0) hp (by omega) (by omega)
  have mD : D ∈ foamCells k n o (E ++ lad₁) (lad ++ E₀) :=
    crossUpPass_mem (r := b) (f := 0) hp (by omega) (by omega)
  have ms₀ : s₀ ∈ foamCells k n o E₀ (lad ++ E₀) :=
    whisk_mem _ _ (thickSplit_mem (by omega) (by omega)) l₀ (by simp [eNil]) (by simp [hlad])
  have mm₀ : m₀ ∈ foamCells k n o (lad ++ E₀) E₀ :=
    whisk_mem _ _ (thickMerge_mem (by omega) (by omega)) l₀ (by simp [hlad]) (by simp [eNil])
  have mt₀ : t₀ ∈ foamCells k n o (lad ++ E₀) (lad ++ E₀) :=
    whisk_mem _ _ (ladderStair_mem (by omega)) l₀ (by simp [hlad]) (by simp [hlad])
  have ms₁ : s₁ ∈ foamCells k n o (E ++ Mb) (E ++ lad₁) :=
    whisk_mem _ _ (thickSplit_mem (by omega) (by omega)) l₁ (by simp [hMb]) (by simp [hlad₁])
  have mm₁ : m₁ ∈ foamCells k n o (E ++ lad₁) (E ++ Mb) :=
    whisk_mem _ _ (thickMerge_mem (by omega) (by omega)) l₁ (by simp [hlad₁]) (by simp [hMb])
  have mt₁ : t₁ ∈ foamCells k n o (E ++ lad₁) (E ++ lad₁) :=
    whisk_mem _ _ (ladderStair_mem (by omega)) l₁ (by simp [hlad₁]) (by simp [hlad₁])
  have id₀ : FoamEq k n o E₀ E₀ (s₀ * t₀ * m₀) 1 := by
    simpa [hs₀, ht₀, hm₀] using (thickSplit_mul_stair_mul_thickMerge (k := k) (n := n)
      (L := L ++ [p + 1]) (A := 0) (R := R) (r := b) (f := 0) (by omega) (by omega)).whisk [] E₀ l₀
        (X := E₀) (Y := E₀) (by simp [eNil]) (by simp [eNil])
  set G := s₀ * C * t₁ * m₁ with hG
  have mG : G ∈ foamCells k n o E₀ (E ++ Mb) :=
    mul_mem_cells (mul_mem_cells (mul_mem_cells ms₀ mC) mt₁) mm₁
  -- what follows the returning rung is symmetric
  have first : FoamEq k n o E₀ (E ++ lad₁) (s₀ * C) (G * s₁) := by
    have lg₀ : FoamEq k n o (lad ++ E₀) (lad ++ E₀) (m₀ * s₀)
        (whisk k [] E₀ (longCross k (L ++ [p + 1]) 0 R b 0)) := by
      rw [hm₀, hs₀, ← map_mul]
      exact (thickMerge_mul_thickSplit (by omega) (by omega)).whisk [] E₀ l₀ (by simp [hlad])
        (by simp [hlad])
    have lg₁ : FoamEq k n o (E ++ lad₁) (E ++ lad₁) (m₁ * s₁)
        (whisk k E [] (longCross k (L ++ [p]) 1 R b 0)) := by
      rw [hm₁, hs₁, ← map_mul]
      exact (thickMerge_mul_thickSplit (by omega) (by omega)).whisk E [] l₁ (by simp [hlad₁])
        (by simp [hlad₁])
    have key := back_symmetric (k := k) (n := n) (L := L) (R := R) (p := p) b hp (by omega)
    rw [map_mul, ← hE₀, ← hE, ← ht₁, ← hC, ← hlad, ← hlad₁, ← ho] at key
    have ml₀ := lg₀.mem_cells (mul_mem_cells mm₀ ms₀)
    have a₁ := FoamEq.mul_left (mul_mem_cells (mul_mem_cells ml₀ mC) mt₁) lg₁
    have a₂ := lg₀.mul_right (mul_mem_cells mC (mul_mem_cells mt₁ (mul_mem_cells mm₁ ms₁)))
    have a₃ := lg₀.mul_right mC
    simp only [mul_assoc] at a₁ a₂ a₃ key
    have a₄ : FoamEq k n o (lad ++ E₀) (E ++ lad₁) (m₀ * (G * s₁)) (m₀ * (s₀ * C)) := by
      simp only [hG, mul_assoc]
      exact (a₂.trans (a₁.trans key)).trans a₃.symm
    exact FoamEq.retract_cancel ms₀ mt₀ id₀ (mul_mem_cells ms₀ mC) (mul_mem_cells mG ms₁) a₄.symm
  -- under a cap
  set L₂ := whisk k E [] (longCross k (L ++ [p]) 0 R (b + 1) 0) with hL₂
  set S₂ := whisk k E [] (thickSplit k (L ++ [p]) 0 R (b + 1) 0) with hS₂
  set T₂ := whisk k E [] (ladderStair k (L ++ [p]) 0 R (b + 1) 0) with hT₂
  set M₂ := whisk k E [] (thickMerge k (L ++ [p]) 0 R (b + 1) 0) with hM₂
  set cap := pieceCell k (L ++ [p]) (.cap 1 b) R with hcap
  set cup := pieceCell k (L ++ [p]) (.cup 1 b) R with hcup
  have mS₂ : S₂ ∈ foamCells k n o' E (E ++ Y) :=
    whisk_mem _ _ (thickSplit_mem (by omega) (by omega)) l₂ (by simp [eNil]) (by simp [eY])
  have mT₂ : T₂ ∈ foamCells k n o' (E ++ Y) (E ++ Y) :=
    whisk_mem _ _ (ladderStair_mem (by omega)) l₂ (by simp [eY]) (by simp [eY])
  have mM₂ : M₂ ∈ foamCells k n o' (E ++ Y) E :=
    whisk_mem _ _ (thickMerge_mem (by omega) (by omega)) l₂ (by simp [eY]) (by simp [eNil])
  have id₂ : FoamEq k n o' E E (S₂ * T₂ * M₂) 1 := by
    simpa [hS₂, hT₂, hM₂] using (thickSplit_mul_stair_mul_thickMerge (k := k) (n := n)
      (L := L ++ [p]) (A := 0) (R := R) (r := b + 1) (f := 0) (by omega) (by omega)).whisk E [] l₂
        (X := E) (Y := E) (by simp [eNil]) (by simp [eNil])
  have mcap : cap ∈ foamCells k n o' (Mb ++ Sb) [] := by
    simpa [hcap, eMb, eSb, ho', eraseZeros, Nat.add_comm 1 b] using
      pieceCell_cap_mem (k := k) (n := n) (L ++ [p]) 1 b R (by omega)
  have mcup : cup ∈ foamCells k n o' [] (Mb ++ Sb) := by
    simpa [hcup, eMb, eSb, ho', eraseZeros, Nat.add_comm 1 b] using
      pieceCell_cup_mem (k := k) (n := n) (L ++ [p]) 1 b R (by omega)
  set σ : FoamCell k →ₐ[k] FoamCell k := whisk k [] Sb with hσ
  have hσm : ∀ {x y : List WebStep} {m : FoamCell k}, m ∈ foamCells k n o x y →
      σ m ∈ foamCells k n o' (x ++ Sb) (y ++ Sb) := fun hm =>
    whisk_mem _ _ hm hS (by simp) (by simp)
  have hσe : ∀ {x y : List WebStep} {m m' : FoamCell k}, FoamEq k n o x y m m' →
      FoamEq k n o' (x ++ Sb) (y ++ Sb) (σ m) (σ m') := fun hm =>
    hm.whisk _ _ hS (by simp) (by simp)
  have eYE : E ++ Y = E ++ lad₁ ++ Sb := by simp [hY]
  have eE' : E₀ ++ Sb = E := by rw [eE, eE₀]
  -- passing down undoes the cup
  have pass : FoamEq k n o' E (lad ++ E₀ ++ Sb) (S₂ * σ D) (σ s₀) := by
    have hbot := (thickSplit_bottom_cup (k := k) (n := n) (L := L) (R := R) p (B := b)
      (by omega)).whisk (o := o') E [] (by simp [ladderLabels, ho', eraseZeros, List.filter_cons])
      (X := E) (Y := E ++ Y) (by simp) (by simp [eY])
    have b₁ := hbot.mul_right (p := σ D) (z := lad ++ E₀ ++ Sb) (by rw [eYE]; exact hσm mD)
    have hc := thickSplit_mul_crossUpPass (k := k) (n := n) (L := L) (R := R) (p := p) (r := B)
      (f := 0) hp hB (by omega)
    rw [← hb] at hc
    have b₂ := FoamEq.mul_left (whisk_mem (o := o') E [] mcup rfl (X := E)
      (Y := E ++ Mb ++ Sb) (by simp) (by simp))
      (hσe (x := E ++ Mb) (y := lad ++ E₀) (by simpa [ho, hE, hMb, hlad, hE₀] using hc))
    have hz := (isWebAdjoint_split (k := k) (n := n) (L ++ [p]) 1 b R (by omega)).zigzag_left
    have hz' := (hz.whisk (o := o') Mp [] (by simp [ho', eraseZeros, Nat.add_comm 1 b])
      (X := E) (Y := E) (by simp [eE, eSb]) (by simp [eE, eSb])).mul_right
      (p := σ s₀) (z := lad ++ E₀ ++ Sb) (by simpa [eE'] using hσm ms₀)
    simp only [hS₂, hσ, hD, hs₀, hcup, thickUp_zero, placed, ← hMp, ← hSb, ← eSb, ← hE, ← hE₀,
      eE, map_mul, map_one, whisk_whisk, List.append_nil, List.nil_append, List.append_assoc,
      one_mul, mul_assoc] at b₁ b₂ hz' ⊢
    exact b₁.trans (b₂.trans hz')
  have mcap' : whisk k E [] cap ∈ foamCells k n o' (E ++ Mb ++ Sb) E :=
    whisk_mem _ _ mcap rfl (by simp) (by simp)
  set Φ := σ G * whisk k E [] cap with hΦ
  have mΦ : Φ ∈ foamCells k n o' E E := by
    refine mul_mem_cells ?_ mcap'
    have h := hσm mG
    rwa [eE'] at h
  have em : FoamEq k n o' (E ++ Y) E (σ m₁ * whisk k E [] cap) M₂ := by
    have hm := (thickMerge_bottom (k := k) (n := n) (L := L ++ [p]) (A := 0) (R := R) (r := B)
      (f := 0) (by omega) (by omega)).whisk (o := o') E []
      (by simp [ladderLabels, ho', hb, eraseZeros, List.filter_cons]) (X := E ++ Y) (Y := E)
      (by simp [← eY, hb]) (by simp [eNil])
    have hr := FoamEq.mul_left (show σ m₁ ∈ foamCells k n o' (E ++ Y) (E ++ Mb ++ Sb) by
        rw [eYE]; exact hσm mm₁)
      ((rungsMerge_empty (k := k) (n := n) (L := L ++ [p]) (R := R) b (by omega)).whisk (o := o')
        E [] (by simp [ho', eraseZeros, Nat.add_comm 1 b]) (X := E ++ Mb ++ Sb) (Y := E)
        (by simp [eMb, eSb]) (by simp))
    simp only [hσ, hm₁, hM₂, hcap, map_mul, whisk_whisk, List.append_nil, List.nil_append,
      Nat.zero_add, Nat.add_zero, show B + 2 = b + 1 by omega, ← hb, ← hSb] at hm hr ⊢
    exact hr.symm.trans hm.symm
  have capped : FoamEq k n o' E E Φ 1 := by
    set Q := σ D * σ C * σ t₁ with hQ
    have mQ : Q ∈ foamCells k n o' (E ++ Y) (E ++ Y) := by
      rw [eYE]
      exact mul_mem_cells (mul_mem_cells (hσm mD) (hσm mC)) (hσm mt₁)
    have c₁ := FoamEq.mul_left (show σ (s₀ * C * t₁) ∈ foamCells k n o' E (E ++ Y) by
        have h := hσm (mul_mem_cells (mul_mem_cells ms₀ mC) mt₁)
        rw [eE'] at h
        rwa [eYE]) em
    have c₂ := pass.symm.mul_right (p := σ C * σ t₁ * M₂) (z := E) (by
      refine mul_mem_cells ?_ mM₂
      rw [eYE]
      exact mul_mem_cells (hσm mC) (hσm mt₁))
    have lg : FoamEq k n o' (E ++ Y) (E ++ Y) (M₂ * S₂) L₂ := by
      rw [hM₂, hS₂, ← map_mul]
      exact (thickMerge_mul_thickSplit (by omega) (by omega)).whisk E [] l₂ (by simp [eY])
        (by simp [eY])
    have key : FoamEq k n o' (E ++ Y) (E ++ Y) (L₂ * Q * L₂) L₂ := by
      simpa [ho', eraseZeros, List.filter_cons, hQ, hσ, hL₂, hD, hC, ht₁, hE, eY, hSb, whisk_whisk,
        mul_assoc] using
        long_pass_back (k := k) (n := n) (L := L) (R := R) (p := p) b hp (by omega)
    have c₃ := FoamEq.retract_sandwich mS₂ mT₂ mM₂ id₂ mQ lg key
    simp only [hΦ, hG, hQ, map_mul, mul_assoc] at c₁ c₂ c₃ ⊢
    exact c₁.trans (c₂.trans c₃)
  -- a zigzag
  have mz : pieceCell k (L ++ [p]) (.zip 1 b) R ∈ foamCells k n o [] (Sb ++ Mb) := by
    simpa [ho, eSb, eMb] using pieceCell_zip_mem (k := k) (n := n) (L ++ [p]) 1 b R (by omega)
  have hMb' : wordAct (webAct n) Mb o = o' := by
    rw [eMb, ho, ho']
    simpa [eraseZeros, Nat.add_comm 1 b] using
      wordAct_mergeWord (n := n) (L ++ [p]) 1 b R (by omega)
  have ex : FoamEq k n o (E₀ ++ []) ((E ++ Mb) ++ (Sb ++ Mb))
      (whisk k [] [] G * whisk k (E ++ Mb) [] (pieceCell k (L ++ [p]) (.zip 1 b) R))
      (whisk k E₀ [] (pieceCell k (L ++ [p]) (.zip 1 b) R) * whisk k [] (Sb ++ Mb) G) :=
    FoamEq.exchange mz rfl mG
  have f₁ := ex.symm.mul_right (p := whisk k E Mb cap) (z := E ++ Mb)
    (whisk_mem _ _ mcap hMb' (by simp) (by simp))
  have f₂ := FoamEq.mul_left mG
    ((isWebAdjoint_merge (k := k) (n := n) (L ++ [p]) 1 b R (by omega)).zigzag_left.whisk
      (o := o) E [] (by simp [ho]) (X := E ++ Mb) (Y := E ++ Mb) (by simp [eMb]) (by simp [eMb]))
  have f₃ := FoamEq.mul_left
    (whisk_mem (o := o) E₀ [] mz rfl (X := E₀) (Y := E ++ Mb) (by simp) (by simp [eE, eE₀]))
    (capped.whisk (o := o) [] Mb hMb' (X := E ++ Mb) (Y := E ++ Mb) (by simp) (by simp))
  simp only [hΦ, hσ, hcap, ← eMb, map_mul, map_one, whisk_whisk, whisk_nil,
    List.append_nil, List.nil_append, mul_one, mul_assoc] at f₁ f₂ f₃
  have zip : FoamEq k n o E₀ (E ++ Mb) G
      (whisk k E₀ [] (pieceCell k (L ++ [p]) (.zip 1 b) R)) :=
    f₂.symm.trans (f₁.symm.trans f₃)
  have fin := first.trans (zip.mul_right ms₁)
  rw [← eE₀]
  exact fin

end FoamCat
