/-
The cap of `F E` without dots in the thin ladders.
-/
import Canon.Lemmas.FoamCategories.Bending.UnzipLift

/-!
# The cap of `F E` split into ladders

Around uprights `A + 1` and `B + 1` the cap of `F E`, split into ladders, is the crossings that
bring the letter of the right colour up through the left block and to the top of its own.

* `FoamCat.longCross_bottom`: a longest crossing, with the lowest rung passing last.
* `FoamCat.thickSplit_mul_passUp_empty`: the cap inside a block on empty uprights.
* `FoamCat.exists_topCap`: the cap.
-/

universe u

open CategoryTheory PresentedBicategory KacMoody KLRAlgebra FoamCat.Strands

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] [IsDomain k] {n : ℕ} {L R : List ℕ} {c : Fin 2}
  {L' R' : List ℕ} {mk : ℕ → ℕ → ℤ × ℤ × ℤ}

/-- **The crossings along a longest word, the lowest rung passing last.** -/
theorem longCross_bottom (hU : IsUprights k n L R c L' R' mk) {B : ℕ} (hB : B + 1 ≤ n) :
    FoamEq k n (ladderLabels L' 0 (B + 1) 0 R') (ladder L' 0 (B + 1) 0) (ladder L' 0 (B + 1) 0)
      (whisk k [] (eRung L' 0 B 1) (longCross k L' 1 R' B 0) * passUp k L' 0 R' B 0)
      (longCross k L' 0 R' (B + 1) 0) := by
  classical
  obtain ⟨Γ, -, -, hG⟩ := exists_thinRelationsHold k n
  let ν : Multiset (Fin 2) := (List.replicate (B + 1) c : List (Fin 2))
  have : Fintype (WordOf ν) := Fintype.ofEquiv _ seqEquivWord
  let y : WordOf ν := ⟨List.replicate (B + 1) c, rfl⟩
  have hN : Multiset.card ν = B + 1 := by simp [ν]
  let s := Seq.ofWord y.1 y.2
  let e : Naming ν s.1 := ⟨Equiv.refl _, s.2⟩
  have he : e.seq = s := rfl
  let v : ℕ → Fin (Multiset.card ν) := fun p =>
    ⟨p % Multiset.card ν, Nat.mod_lt _ (by omega)⟩
  have hev : ∀ p : Fin (Multiset.card ν), e.name p = v p := fun p =>
    Fin.ext (Nat.mod_eq_of_lt p.isLt).symm
  have hv : Set.InjOn v (Set.Iio (B + 1)) := fun i hi j hj h => by
    simpa [v, hN, Nat.mod_eq_of_lt (Set.mem_Iio.1 hi), Nat.mod_eq_of_lt (Set.mem_Iio.1 hj)] using h
  have hc : ∀ q, s.1 q = c := fun q => by simp [s, Seq.ofWord, y]
  let hR := hG L R
  let a := mk 0 (B + 1)
  have hall : IsBlockAt k n L R a c L' R' mk y.1 [] (B + 1) [] 0 0 :=
    ⟨hU, by simp [y], by simp [a], trivial, by omega, by omega⟩
  have hfits : WordFits n [c] a := by
    simpa [a, Nat.add_comm 1 B] using
      hU.wordFits_replicate (r := 1) (A := 0) (f := B) (by omega) (by omega)
  have hup : IsBlockAt k n L R a c L' R' mk y.1 [] B [c] 1 0 :=
    ⟨hU, by simp [y, List.replicate_succ'], by simp [a, wordShift_cons, hU.shift],
      hfits, by omega, by omega⟩
  have along : ∀ l : List ℕ, (∀ b ∈ l, b < B) →
      Acts Γ (tauWord (orientedDatum (k := k) Γ) (ν := ν) l) e e (wordDemazure v l) :=
    fun l hl => acts_tauWord_same hev fun b hb =>
      ⟨by rw [hN]; have := hl b hb; omega, (hc _).trans (hc _).symm⟩
  have key : tauWord (orientedDatum (k := k) Γ) (leftWord 0 B) * tauWord _ (longWord 0 B) *
        idem (orientedDatum Γ) e.seq =
      tauWord _ (longWord 0 (B + 1)) * idem (orientedDatum Γ) e.seq :=
    mul_idem_eq_of_acts
      ((along _ fun b hb => by have := mem_longWord hb; omega).mul
        (along _ fun b hb => by have := mem_leftWord hb; omega))
      (along _ fun b hb => by have := mem_longWord hb; omega)
      fun f => wordDemazure_left_long hv (by omega) f
  have d := ((hup.draws_longCross (hR := hR)).mul (hall.draws_passUp (hR := hR))).foamEq
    (hall.draws_longCross (hR := hR)) (by rw [wordIdem_of_eq y.2]; exact key)
  have hbot : thinWord n L [c] a = eRung L' 0 B 1 := by
    rw [thinWord_one, hU.rung _ _ (by omega) (by omega)]
  have hlad : thinWord n L y.1 a = ladder L' 0 (B + 1) 0 :=
    hU.thinWord_replicate (r := B + 1) (A := 0) (f := 0) (by omega) (by omega)
  have hlab : thinLabels L R a = ladderLabels L' 0 (B + 1) 0 R' := hU.labels _ _
  rw [hlab, hlad] at d
  simpa [blockFoam, hbot, whisk_nil] using d

/-- **Splitting the upper rungs, the lowest passing up through them, is a cap.** -/
theorem thickSplit_mul_passUp_empty (hU : IsUprights k n L R c L' R' mk) {B : ℕ}
    (hB : B + 1 ≤ n) :
    FoamEq k n (ladderLabels L' 0 (B + 1) 0 R') (mergeWord L' 1 B ++ splitWord L' 1 B)
      (ladder L' 0 (B + 1) 0)
      (whisk k [] (eRung L' 0 B 1) (thickSplit k L' 1 R' B 0) * passUp k L' 0 R' B 0)
      (pieceCell k L' (.cap 1 B) R' * thickSplit k L' 0 R' (B + 1) 0) := by
  rcases B with _ | r
  · rw [pieceCell_eq_one L' R' (by simp [FoamPiece.labels])]
    exact .of_eq (by simp [thickSplit, passUp])
  set bot := eRung L' 0 (r + 1) 1 with hbot
  set lad := ladder L' 0 (r + 2) 0 with hlad
  set o := ladderLabels L' 0 (r + 2) 0 R' with ho
  set dig := mergeWord L' 1 (r + 1) ++ splitWord L' 1 (r + 1) with hdig
  have hmid : eRung L' 1 0 (r + 1) = mergeWord L' 1 (r + 1) := by
    simp [eRung, splitWord_eq_nil]
  have hlad' : lad = ladder L' 1 (r + 1) 0 ++ bot := ladder_bottom (r + 1) 0
  have hdig' : dig = eRung L' 1 0 (r + 1) ++ bot := by rw [hdig, hmid, hbot, eRung_empty]
  have hact : wordAct (webAct n) bot o = ladderLabels L' 1 (r + 1) 0 R' :=
    wordAct_bottom_rung (r := r + 1) (f := 0) (by omega)
  have hod : o = some (eraseZeros (L' ++ [1 + (r + 1)] ++ R')) := by
    simp [o, ladderLabels, eraseZeros, Nat.add_left_comm]
  set p := whisk k [] bot (thickSplit k L' 1 R' (r + 1) 0) with hp
  set t := whisk k [] bot (ladderStair k L' 1 R' (r + 1) 0) with ht
  set m := whisk k [] bot (thickMerge k L' 1 R' (r + 1) 0) with hm
  set cap := pieceCell k L' (.cap 1 (r + 1)) R' with hcap
  set W := thickSplit k L' 0 R' (r + 2) 0 with hW
  have mp : p ∈ foamCells k n o dig lad :=
    whisk_mem _ _ (thickSplit_mem (by omega) (by omega)) hact (by simp [hdig'])
      (by simp [hlad'])
  have mt : t ∈ foamCells k n o lad lad :=
    whisk_mem _ _ (ladderStair_mem (by omega)) hact (by simp [hlad']) (by simp [hlad'])
  have mm : m ∈ foamCells k n o lad dig :=
    whisk_mem _ _ (thickMerge_mem (by omega) (by omega)) hact (by simp [hlad'])
      (by simp [hdig'])
  have mU : passUp k L' 0 R' (r + 1) 0 ∈ foamCells k n o lad lad := passUp_mem (by omega)
  have mcap : cap ∈ foamCells k n o dig [] := by
    rw [hod]
    exact pieceCell_cap_mem L' 1 (r + 1) R' (by omega)
  have mW : W ∈ foamCells k n o [] lad := by
    simpa [eRung_empty, splitWord_eq_nil] using
      thickSplit_mem (k := k) (n := n) (L := L') (A := 0) (R := R') (r := r + 2) (f := 0)
        (by omega) (by omega)
  have id₁ : FoamEq k n o dig dig (p * t * m) 1 := by
    simpa [p, t, m] using (thickSplit_mul_stair_mul_thickMerge (k := k) (n := n) (L := L')
      (A := 1) (R := R') (r := r + 1) (f := 0) (by omega) (by omega)).whisk [] bot hact
        (X := dig) (Y := dig) (by simp [hdig']) (by simp [hdig'])
  refine FoamEq.retract_cancel mp mt id₁ (mul_mem_cells mp mU) (mul_mem_cells mcap mW) ?_
  have lg : FoamEq k n o lad lad (m * p)
      (whisk k [] bot (longCross k L' 1 R' (r + 1) 0)) := by
    rw [hm, hp, ← map_mul]
    exact (thickMerge_mul_thickSplit (by omega) (by omega)).whisk [] bot hact (by simp [hlad'])
      (by simp [hlad'])
  have peel : FoamEq k n o lad [] (m * cap) (thickMerge k L' 0 R' (r + 2) 0) := by
    have e₁ : FoamEq k n o lad [] (thickMerge k L' 0 R' (r + 2) 0)
        (m * rungsMerge k L' 0 1 (r + 1) 0 R') := by
      simpa [m, bot, lad, o, eRung_empty, splitWord_eq_nil] using
        thickMerge_bottom (k := k) (n := n) (L := L') (A := 0) (R := R') (r := r) (f := 0)
          (by omega) (by omega)
    have e₂ := FoamEq.mul_left mm (show FoamEq k n o dig []
      (rungsMerge k L' 0 1 (r + 1) 0 R') cap by
        rw [hod]; exact rungsMerge_empty (r + 1) (by omega))
    exact e₂.symm.trans e₁.symm
  have a₁ := lg.mul_right mU
  have a₂ : FoamEq k n o lad lad
      (whisk k [] bot (longCross k L' 1 R' (r + 1) 0) * passUp k L' 0 R' (r + 1) 0)
      (longCross k L' 0 R' (r + 2) 0) := longCross_bottom hU hB
  have a₃ := (peel.mul_right mW).trans (thickMerge_mul_thickSplit (by omega) (by omega))
  simp only [mul_assoc] at a₁ a₃ ⊢
  exact (a₁.trans a₂).trans a₃.symm

/-- **The crossings of the cap between the ladders.** -/
theorem twoSplits_mul_capFE {a B : ℕ} (ha : a + 1 ≤ n) (hB : B + 1 ≤ n) :
    FoamEq k n (some (eraseZeros (L ++ [a, B + 1] ++ R))) (fRung L a B 1 ++ eRung L a B 1)
      (twoLadders L 0 a (B + 1))
      (whisk k [] (eRung L a B 1) (twoSplits k L 1 a B R) *
        (whisk k (ladder (L ++ [a]) 1 B 0) [] (risePass k L B R a 0) *
          whisk k [] (ladder L 0 a 0) (passUp k (L ++ [a]) 0 R B 0)))
      (capFEFoam k L a B R * twoSplits k L 0 a (B + 1) R) := by
  set o := some (eraseZeros (L ++ [a, B + 1] ++ R)) with ho
  set ladB := ladder (L ++ [a]) 1 B 0 with hladB
  set ladW := ladder (L ++ [a]) 0 (B + 1) 0 with hladW
  set lad₀ := ladder L 0 a 0 with hlad₀
  set bot := eRung L a B 1 with hbot
  set top := eRung (L ++ [a]) 0 B 1 with htop
  set Sc := splitWord (L ++ [a]) 1 B with hSc
  set Mn := mergeWord (L ++ [a]) 1 B with hMn
  set Sp := splitWord L a 1 with hSp
  have etop : top = Sc := eRung_empty (L ++ [a]) B 1
  have eW : ladW = ladB ++ top := by
    simpa [ladW, ladB, top] using ladder_bottom (L := L ++ [a]) (A := 0) B 0
  set P := whisk k ladB [] (risePass k L B R a 0) with hP
  set U := passUp k (L ++ [a]) 0 R B 0 with hU
  have hU₁ := isUprights_one (k := k) (n := n) (L := L) (R := R) a
  set T₁ := thickSplit k (L ++ [a]) 1 R B 0 with hT₁
  set T₀ := thickSplit k L 0 (B :: R) a 1 with hT₀
  set W₀ := thickSplit k L 0 ((B + 1) :: R) a 0 with hW₀
  set uz := whisk k [] Sc (pieceCell k L (.unzip a 1) (B :: R)) with huz
  have eMn : eRung (L ++ [a]) 1 0 B = Mn := by simp [Mn, eRung, splitWord_eq_nil]
  have eSp : eRung L 0 1 a = Sp := eRung_empty L 1 a
  have hbot' : wordAct (webAct n) bot o = some (eraseZeros (L ++ [a + 1, B] ++ R)) := by
    rw [hbot, ho, Nat.add_comm B 1]
    exact wordAct_eRung L a B 1 R (by omega)
  have hS : wordAct (webAct n) (Sp ++ bot) o = ladderLabels (L ++ [a]) 1 B 0 R := by
    rw [wordAct_append, hbot', hSp, wordAct_splitWord' L a 1 (B :: R) (by simp)]
    simp [ladderLabels]
  have htop' : wordAct (webAct n) top o = ladderLabels (L ++ [a]) 1 B 0 R := by
    have h := wordAct_bottom_rung (n := n) (L := L ++ [a]) (A := 0) (R := R) (r := B) (f := 0)
      (by omega)
    simpa [top, ho, ladderLabels, eraseZeros, List.filter_cons] using h
  have hlad₀' : wordAct (webAct n) [] o = ladderLabels (L ++ [a]) 0 (B + 1) 0 R := by
    simp [ho, ladderLabels, eraseZeros, List.filter_cons]
  have hlad₁' : wordAct (webAct n) lad₀ o = ladderLabels (L ++ [a]) 0 (B + 1) 0 R := by
    have h := wordAct_ladder (n := n) (L := L) (A := 0) (R := (B + 1) :: R) (r := a) (f := 0)
      (by omega)
    simpa [ladderLabels, ho, lad₀, eraseZeros, List.filter_cons] using h
  have mT₁ : T₁ ∈ foamCells k n (ladderLabels (L ++ [a]) 1 B 0 R) Mn ladB := by
    simpa [eMn] using thickSplit_mem (k := k) (n := n) (L := L ++ [a]) (A := 1) (R := R)
      (r := B) (f := 0) (by omega) (by omega)
  have muz : uz ∈ foamCells k n o (Sp ++ bot) top := by
    rw [etop]
    refine whisk_mem _ _ (pieceCell_unzip_mem L a 1 (B :: R) (by omega)) ?_
      (by simp [bot, Sp, Sc, eRung]) (by simp)
    rw [hSc, wordAct_splitWord' (L ++ [a]) 1 B R (by simp [ho, Nat.add_comm 1 B])]
    simp
  have mW₀ : W₀ ∈ foamCells k n o [] lad₀ := by
    simpa [W₀, ho, lad₀, ladderLabels, eRung_empty, splitWord_eq_nil, eraseZeros] using
      thickSplit_mem (k := k) (n := n) (L := L) (A := 0) (R := (B + 1) :: R) (r := a) (f := 0)
        (by omega) (by omega)
  have mU : U ∈ foamCells k n (ladderLabels (L ++ [a]) 0 (B + 1) 0 R) ladW ladW :=
    passUp_mem (by omega)
  have mU' : whisk k [] lad₀ U ∈ foamCells k n o (ladW ++ lad₀) (ladW ++ lad₀) :=
    whisk_mem _ _ mU hlad₁' (by simp) (by simp)
  have mWW : whisk k ladW [] W₀ ∈ foamCells k n o ladW (ladW ++ lad₀) :=
    whisk_mem _ _ mW₀ rfl (by simp) (by simp)
  have mT₁' : whisk k [] (Sp ++ bot) T₁ ∈
      foamCells k n o (Mn ++ (Sp ++ bot)) (ladB ++ (Sp ++ bot)) :=
    whisk_mem _ _ mT₁ hS (by simp) (by simp)
  have mMu : whisk k Mn [] uz ∈ foamCells k n o (Mn ++ (Sp ++ bot)) (Mn ++ top) :=
    whisk_mem _ _ muz rfl (by simp) (by simp)
  have mTt : whisk k [] top T₁ ∈ foamCells k n o (Mn ++ top) ladW :=
    whisk_mem _ _ mT₁ htop' (by simp) (by simp [eW])
  -- the rung rises, the unzip moves up, the cap closes the block of the right colour
  have u : FoamEq k n o (Sp ++ bot) (top ++ lad₀)
      (whisk k [] bot T₀ * risePass k L B R a 0) (uz * whisk k top [] W₀) := by
    simpa [ho, eSp, bot, top, lad₀, T₀, W₀, uz, Sc] using
      thickSplit_mul_risePass (k := k) (n := n) (L := L) (c := B) (R := R) a hB (by omega)
  have s₁ := (FoamEq.mul_left mT₁' (u.whisk ladB [] (o := o) rfl
    (X := ladB ++ (Sp ++ bot)) (Y := ladW ++ lad₀) (by simp) (by simp [eW]))).mul_right mU'
  have mWU : whisk k ladW [] W₀ * whisk k [] lad₀ U ∈
      foamCells k n o (ladB ++ top) (ladW ++ lad₀) := by
    rw [← eW]
    exact mul_mem_cells mWW mU'
  have s₂ := (FoamEq.exchange muz hS mT₁).mul_right mWU
  have ex : FoamEq k n o ladW (ladW ++ lad₀) (whisk k ladW [] W₀ * whisk k [] lad₀ U)
      (U * whisk k ladW [] W₀) := by
    simpa [whisk_nil] using (FoamEq.exchange mW₀ hlad₀' mU).symm
  have s₃ := FoamEq.mul_left (mul_mem_cells mMu mTt) ex
  have key : FoamEq k n o (Mn ++ top) ladW (whisk k [] top T₁ * U)
      (pieceCell k (L ++ [a]) (.cap 1 B) R * thickSplit k (L ++ [a]) 0 R (B + 1) 0) := by
    have h := thickSplit_mul_passUp_empty hU₁ hB
    rwa [← hlad₀', wordAct_nil, ← hMn, ← hSc, ← etop] at h
  have s₄ := FoamEq.mul_left mMu (key.mul_right mWW)
  have r₁ : whisk k [] bot (twoSplits k L 1 a B R) =
      whisk k [] (Sp ++ bot) T₁ * whisk k ladB bot T₀ := by
    simp [twoSplits, T₁, T₀, ladB, eSp, whisk_whisk]
  have r₂ : twoSplits k L 0 a (B + 1) R =
      thickSplit k (L ++ [a]) 0 R (B + 1) 0 * whisk k ladW [] W₀ := by
    simp [twoSplits, W₀, ladW, eRung_empty, splitWord_eq_nil, whisk_nil]
  have r₃ : capFEFoam k L a B R =
      whisk k Mn [] uz * pieceCell k (L ++ [a]) (.cap 1 B) R := by
    simp [capFEFoam, placed, uz, Mn, Sc, whisk_whisk, whisk_nil]
  simp only [P, r₁, r₂, r₃, etop, eW, map_mul, whisk_whisk, List.append_nil, List.append_assoc,
    mul_assoc] at s₁ s₂ s₃ s₄ ⊢
  have eq := s₁.trans (s₂.trans (s₃.trans s₄))
  simpa [fRung, twoLadders, Mn, Sp, Sc, ladB, lad₀, ladW, bot, eRung, eW, etop] using eq

/-- **The cap of `F E` split into ladders.** -/
theorem exists_topCap {A B : ℕ} (hA : A + 2 ≤ n) (hB : B + 1 ≤ n)
    {Q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) k} (hR : ThinRelationsHold k n L R Q)
    {ν : Multiset (Fin 2)} [Fintype (WordOf ν)] {y z : WordOf ν}
    (hy : y.1 = List.replicate B 1 ++ (List.replicate (A + 1) 0 ++ [1]))
    (hz : z.1 = List.replicate (B + 1) 1 ++ List.replicate (A + 1) 0) :
    ∃ X, IsDrawnAs (((0 : ℕ) : ℤ), ((A + 1 : ℕ) : ℤ), ((B + 1 : ℕ) : ℤ)) hR y z
        (tauWord Q (leftWord 0 B) * tauWord Q (leftWord B (A + 1))) X ∧
      FoamEq k n (bentLabels L A B R) (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1)
        (twoLadders L 0 (A + 1) (B + 1))
        (whisk k [] (eRung L (A + 1) B 1) (twoSplits k L 1 (A + 1) B R) * X)
        (capFEFoam k L (A + 1) B R * twoSplits k L 0 (A + 1) (B + 1) R) := by
  obtain ⟨a, ha⟩ : ∃ a, a = A + 1 := ⟨_, rfl⟩
  rw [show bentLabels L A B R = some (eraseZeros (L ++ [A + 1, B + 1] ++ R)) from rfl, ← ha]
  rw [← ha] at hy hz
  set a₀ : ℤ × ℤ × ℤ := (((0 : ℕ) : ℤ), (a : ℤ), ((B + 1 : ℕ) : ℤ)) with ha₀
  set ladB := ladder (L ++ [a]) 1 B 0 with hladB
  set lad₀ := ladder L 0 a 0 with hlad₀
  set P := whisk k ladB [] (risePass k L B R a 0) with hP
  set U := passUp k (L ++ [a]) 0 R B 0 with hU
  have hU₀ := isUprights_zero (k := k) (n := n) (L := L) (R := R) (B + 1)
  have hU₁ := isUprights_one (k := k) (n := n) (L := L) (R := R) a
  refine ⟨P * whisk k [] lad₀ U, ?_, twoSplits_mul_capFE (by omega) hB⟩
  have hz' : z.1 = List.replicate B 1 ++ 1 :: (List.replicate a 0 ++ []) := by
    rw [hz, List.replicate_succ']
    simp
  have dP := draws_risePass (k := k) (L := L) (R := R) (c := B) (a := a₀) (hR := hR)
    (v := []) trivial (r := a) (q := 0) (u := List.replicate B 1) (y := y) (z := z)
    (by rw [hy]) hz' (by simp [a₀]) hB (by omega)
  have e₁ : thinWord n L (List.replicate B 1) ((a : ℤ), ((0 + 1 : ℕ) : ℤ), (B : ℤ)) = ladB :=
    hU₁.thinWord_replicate (r := B) (A := 1) (f := 0) (by omega) (by omega)
  rw [e₁, List.length_replicate] at dP
  have hst : a₀ + wordShift (List.replicate a 0) =
      ((a : ℤ), (((0 : ℕ) : ℤ), ((B + 1 + 0 : ℕ) : ℤ))) := by
    simpa [a₀] using hU₀.shift_replicate a 0 0
  have hZ : IsBlockAt k n L R a₀ 1 (L ++ [a]) R
      (fun A g => ((a : ℤ), ((A : ℤ), (g : ℤ)))) z.1 [] (B + 1) (List.replicate a 0) 0 0 :=
    ⟨hU₁, by simp [hz], hst,
      by
        simpa [a₀] using
          hU₀.wordFits_replicate (r := a) (A := 0) (f := 0) (by omega) (by omega),
      by omega, by omega⟩
  have e₂ : thinWord n L (List.replicate a 0) a₀ = lad₀ := by
    simpa [a₀] using hU₀.thinWord_replicate (r := a) (A := 0) (f := 0) (by omega) (by omega)
  have dU := hZ.draws_passUp (hR := hR)
  simp only [blockFoam, e₂, List.length_nil] at dU
  simpa [P, U] using dP.mul dU

end FoamCat
