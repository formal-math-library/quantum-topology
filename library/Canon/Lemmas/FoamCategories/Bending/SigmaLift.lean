/-
The bent crossing lifts the crossing element of bent squares.
-/
import Canon.Lemmas.FoamCategories.Bending.SigmaMate

/-!
# The bent crossing in thin ladders

Where both bent squares fit, the bent crossing from `E F` to `F E` draws, between the ladders of
the two squares, the crossing element. The lift of that element exists by the symmetry of its
values; it is the bent crossing because the two have the same mate under the cap of the squares.

* `FoamCat.isSplitSymmetric_squareCross`: the values of the crossing are symmetric.
* `FoamCat.foamEq_bentSigma_of_mate`: a foam with the mate of the bent crossing is the crossing.
* `FoamCat.exists_drawn_bentSigma`: the crossing element is drawn by a foam that the bent
  crossing intertwines.
-/

universe u

open CategoryTheory PresentedBicategory KacMoody KLRAlgebra FoamCat.Strands

noncomputable section

namespace FoamCat

/-- The values of the crossing of squares are split symmetric. -/
theorem isSplitSymmetric_squareCross {σ : Type*} [DecidableEq σ] {k : Type*} [CommRing k]
    [Nontrivial k] {x y : ℕ → σ} {a b : ℕ} (h : IsBlockPair x y a b) (ha : 0 < a) (hb : 0 < b)
    {f : MvPolynomial σ k} (hf : IsSplitSymmetric x y a b f) :
    IsSplitSymmetric y x b a (squareCross x y a b f) := by
  obtain ⟨P, hP, rfl⟩ := exists_eval_eq x y a b ha h f hf.left hf.right
  rw [squareCross_eval h hP ha hb]
  exact ((IsSymmetricCoeff.transfer (.blockPoly_left h) (.blockPoly_right h) hP
    (monic_blockPoly x a) (monic_blockPoly y b)).symm.isSplitSymmetric_eval h.symm hb).sign_mul _

/-- Split symmetric polynomials are killed in the blocks of `d^(b-1) c^a d`. -/
theorem Strands.kill_back_of_isSplitSymmetric {I : Type*} {Λ : Type*} [DecidableEq Λ]
    {col : Λ → I} {ν : Multiset I} {k : Type*} [CommRing k] [IsDomain k] (x y : ℕ → Λ) (a b : ℕ)
    (hN : Multiset.card ν = a + b) {eB : Naming ν col} (hB : IsBackWord eB x y a b)
    {f : MvPolynomial Λ k} (hf : IsSplitSymmetric y x b a f) {p : ℕ} (hp : p ∈ backBlocks a b)
    (hp' : p + 1 < Multiset.card ν) :
    Soergel.demazure (eB.name ⟨p, by omega⟩) (eB.name ⟨p + 1, hp'⟩) f = 0 := by
  refine demazure_eq_zero_of_swapHom_eq (eB.name_ne hp') ?_
  rcases hp with h1 | ⟨h1, h2⟩
  · rw [hB.block _ (by simp; omega), hB.block _ (by simp; omega), swapHom_comm]
    simpa [show b - 1 - (p + 1) + 1 = b - 1 - p by omega] using
      hf.left (b - 1 - (p + 1)) (by omega) (by omega)
  · rw [hB.middle _ (by simp; omega) (by simp; omega),
      hB.middle _ (by simp; omega) (by simp; omega)]
    simpa [show p + 1 - b + 1 = p + 1 + 1 - b by omega] using hf.right (p + 1 - b) (by omega)

variable {k : Type u} [CommRing k] {n : ℕ} {L R : List ℕ} {A B : ℕ}

/-- A morphism before an inclusion. -/
theorem map_comp_intoWord {Q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) k}
    {ν : Multiset (Fin 2)} [Fintype (WordOf ν)] {a : ℤ × ℤ × ℤ} {hR : ThinRelationsHold k n L R Q}
    {z : WordOf ν} {W W' : WebsFrom k n (thinLabels L R a)} (f : W ⟶ W')
    (v : W' ⟶ thinObj k n L R a z) :
    (Mat_.embedding (WebsFrom k n (thinLabels L R a))).map f ≫ intoWord a hR z v =
      intoWord a hR z (f ≫ v) := by
  classical
  funext i t
  refine (Mat_.comp_apply _ _ i t).trans ((Finset.sum_eq_single PUnit.unit
    (fun b _ hb => absurd (Subsingleton.elim (α := PUnit) b _) hb)
    fun h => absurd (Finset.mem_univ _) h).trans ?_)
  by_cases ht : t = z
  · subst ht
    erw [intoWord_self, intoWord_self]
    rfl
  · erw [intoWord_of_ne ht, intoWord_of_ne ht]
    exact Limits.comp_zero

/-- An inclusion into one ladder determines its entry. -/
theorem intoWord_injective {Q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) k}
    {ν : Multiset (Fin 2)} [Fintype (WordOf ν)] {a : ℤ × ℤ × ℤ} {hR : ThinRelationsHold k n L R Q}
    {z : WordOf ν} {W : WebsFrom k n (thinLabels L R a)} {v v' : W ⟶ thinObj k n L R a z}
    (h : intoWord a hR z v = intoWord a hR z v') : v = v' :=
  (intoWord_self z v PUnit.unit).symm.trans
    ((congrFun (congrFun h PUnit.unit) z).trans (intoWord_self z v' PUnit.unit))

/-- **An equation of foams from a lift.** -/
theorem foamEq_of_lifts_word {Q : Fin 2 → Fin 2 → MvPolynomial (Fin 2) k}
    {ν : Multiset (Fin 2)} [Fintype (WordOf ν)] {a : ℤ × ℤ × ℤ} {hR : ThinRelationsHold k n L R Q}
    {y z : WordOf ν} {r : KLRAlgebra Q ν} {m vA vB g : FoamCell k}
    {W W' : WebsFrom k n (thinLabels L R a)} (h : IsDrawnAs a hR y z r m)
    (hA : vA ∈ foamCells k n (thinLabels L R a) W.word (thinWord n L y.1 a))
    (hB : vB ∈ foamCells k n (thinLabels L R a) W'.word (thinWord n L z.1 a))
    (hg : g ∈ foamCells k n (thinLabels L R a) W.word W'.word)
    (hl : Lifts (thinModel a hR ν).action (intoWord a hR y (W := W) (WebsFrom.hom vA hA))
      (intoWord a hR z (W := W') (WebsFrom.hom vB hB)) r
      ((Mat_.embedding (WebsFrom k n (thinLabels L R a))).map (WebsFrom.hom g hg))) :
    FoamEq k n (thinLabels L R a) W.word (thinWord n L z.1 a) (vA * m) (g * vB) := by
  classical
  rw [Lifts, intoWord_comp_action h, map_comp_intoWord] at hl
  exact WebsFrom.hom_eq_hom_iff.1 (intoWord_injective hl)

/-- The cap of `E F` without dots split into ladders, for any right upright. -/
theorem twoSplits_mul_capPass [IsDomain k] {A : ℕ} : ∀ {b : ℕ}, A + 1 ≤ n → b + 1 ≤ n →
    FoamEq k n (some (eraseZeros (L ++ [A + 1, b] ++ R)))
      (eRung L A b 1 ++ fRung L A b 1) (twoLadders L 0 (A + 1) b)
      (whisk k (eRung L A b 1) [] (twoSplits k L 1 A b R) *
        (whisk k [] (ladder L 0 A 1) (crossUpPass k L A R b 0) *
          whisk k (ladder (L ++ [A + 1]) 0 b 0) [] (passDown k L 0 (b :: R) A 0)))
      (capEFFoam k L A b R * twoSplits k L 0 (A + 1) b R)
  | 0, hA, _ => by
    have h := thickSplit_mul_passDown_empty (k := k) (n := n) (L := L) (R := 0 :: R) hA
    have u : pieceCell k (L ++ [A]) (.unzip 1 0) R = 1 :=
      pieceCell_eq_one (L ++ [A]) R (by simp [FoamPiece.labels])
    simpa [twoSplits, twoLadders, thickSplit, ladder, crossUpPass, capEFFoam, placed, u, fRung,
      eRung, mergeWord_eq_nil, splitWord_eq_nil, splitWord, eraseZeros, List.filter_cons,
      whisk_nil] using h
  | b + 1, hA, hb => twoSplits_mul_capCross hA hb

/-- **A foam with the mate of the bent crossing is the bent crossing.** -/
theorem foamEq_bentSigma_of_mate (hA : A + 2 ≤ n) (hB : B + 2 ≤ n) {g : FoamCell k}
    (hg : g ∈ foamCells k n (bentLabels L A B R) (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1)
      (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1))
    (h : FoamEq k n (bentLabels L A B R)
      (eRung L (A + 1) B 1 ++ (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1)) (eRung L (A + 1) B 1)
      (whisk k (eRung L (A + 1) B 1) [] g *
        whisk k [] (eRung L (A + 1) B 1) (capEFFoam k L (A + 1) B R))
      (whisk k [] (fRung L A (B + 1) 1) (crossSameFoam k L A B R) *
        whisk k (eRung L (A + 1) B 1) [] (capEFFoam k L A (B + 1) R))) :
    FoamEq k n (bentLabels L A B R) (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1)
      (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1) g (bentSigma k L A B R) := by
  have hl := isWebAdjoint_rung (k := k) (n := n) L A (B + 1) R (by omega) hB
  have hu := isWebAdjoint_rung (k := k) (n := n) L (A + 1) B R hA (by omega)
  set o := bentLabels L A B R with ho
  set E := eRung L A (B + 1) 1 with hE
  set F := fRung L A (B + 1) 1 with hF
  set E' := eRung L (A + 1) B 1 with hE'
  set F' := fRung L (A + 1) B 1 with hF'
  set η := cupFEFoam k L (A + 1) B R with hη
  set ε := capEFFoam k L (A + 1) B R with hε
  have ho' : wordAct (webAct n) (E ++ F) o = o := wordAct_append_of_eq hl.act_right hl.act_left
  have mη : η ∈ foamCells k n o [] (F' ++ E') := hu.unit_mem
  have e₁ := FoamEq.mul_left
    (whisk_mem [] (E ++ F) mη ho' (X := E ++ F) (Y := F' ++ E' ++ (E ++ F)) (by simp) rfl)
    (h.whisk F' [] (o := o) rfl (X := F' ++ E' ++ (E ++ F)) (Y := F' ++ E')
      (by simp) (by simp))
  have mε : whisk k F' E' ε ∈ foamCells k n o (F' ++ E' ++ (F' ++ E')) (F' ++ E') :=
    whisk_mem _ _ hu.counit_mem hu.act_left (by simp) (by simp)
  have e₂ := (FoamEq.exchange hg ho' mη).mul_right mε
  have hz : FoamEq k n (some (eraseZeros (L ++ [A + 1 + 1, B] ++ R))) F' F'
      (whisk k [] F' η * whisk k F' [] ε) 1 := hu.zigzag_right
  have z := hz.whisk (o := o) [] E' hu.act_left (X := F' ++ E') (Y := F' ++ E') (by simp) (by simp)
  have e₃ := FoamEq.mul_left hg z
  simp only [map_mul, map_one, whisk_whisk, whisk_nil, List.append_nil, List.nil_append,
    mul_assoc, mul_one] at e₁ e₂ e₃
  have e := (e₃.symm.trans e₂.symm).trans e₁
  simpa [bentSigma, mul_assoc] using e

variable [IsDomain k]

/-- **The crossing element has a lift to the two squares.** -/
theorem exists_lift_crossElt (hA : A + 2 ≤ n) (hB : B + 2 ≤ n) {Γ : Quiver.{0} (Fin 2)}
    (h₁ : Nat.card (Γ.Hom 0 1) = 1) (h₀ : Nat.card (Γ.Hom 1 0) = 0)
    [Fintype (WordOf (bentLetters A B))]
    {hR : ThinRelationsHold k n L R (orientedDatum (k := k) Γ)} {X : FoamCell k}
    (d : IsDrawnAs (bentBase A B) hR (splitBent A B) (backBent A B)
      (crossElt Γ (bentLetters A B) (A + 1) (B + 1)) X) :
    ∃ g ∈ foamCells k n (bentLabels L A B R) (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1)
        (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1),
      FoamEq k n (bentLabels L A B R) (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1)
        (twoLadders L 1 (A + 1) B ++ eRung L (A + 1) B 1)
        (bentSplitIn k L A B R * X) (g * bentBackIn k L A B R) := by
  classical
  obtain ⟨eS, eB, eW, wS, wB, wW, hS, hBw, -, nS, sS, cS, nB, sB, cB, -⟩ := exists_bentNamings A B
  obtain ⟨πS, PS, hrS, hPS⟩ := exists_isRetractAt_bentSplit (k := k) (n := n) (L := L) (R := R)
    (hR := hR) (by omega) hB sS nS cS
  obtain ⟨πB, PB, hrB, hPB⟩ := exists_isRetractAt_bentBack (k := k) (n := n) (L := L) (R := R)
    (hR := hR) hA (by omega) sB nB cB
  have hN : Multiset.card (bentLetters A B) = A + 1 + (B + 1) := by simp; omega
  have hx : ∀ i < A + 1, bentColour A B (bentNames A B i) = 0 := fun i hi => by
    rw [bentColour_bentNames (by omega), if_pos hi]
  have hy : ∀ j < B + 1, bentColour A B (bentNames A B (A + 1 + j)) = 1 := fun j hj => by
    rw [bentColour_bentNames (by omega), if_neg (by omega)]
  have hcut := isCut_mul (k := k) _ (backBlocks (A + 1) (B + 1))
    (acts_crossElt (Γ := Γ) 0 1 _ _ (A + 1) (B + 1) (by decide) h₁ h₀ hN hx hy hS hBw
      (Nat.succ_pos A) (Nat.succ_pos B))
    hPS.toIsCut (fun p => col_eq_of_split _ _ _ _ hN hx hy hS)
    (fun p => col_eq_of_back _ _ _ _ hN hx hy hBw) fun f hf p hp hp' => by
      have hs := isSplitSymmetric_squareCross isBlockPair_bentNames (Nat.succ_pos A)
        (Nat.succ_pos B) (isSplitSymmetric_of_kill _ _ _ _ hN (Nat.succ_pos A) hS hf)
      exact kill_back_of_isSplitSymmetric _ _ _ _ hN hBw hs hp hp'
  obtain ⟨f, hf⟩ := hrS.exists_lifts hrB (hPB.fixes _ hcut)
  obtain ⟨g, hg, rfl⟩ := WebsFrom.embedding_exists_hom f
  have hgo : g ∈ foamCells k n (bentLabels L A B R) (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1)
      (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1) := by
    rw [thinLabels_bentBase] at hg
    exact hg
  have hlift : FoamEq k n (bentLabels L A B R) (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1)
      (twoLadders L 1 (A + 1) B ++ eRung L (A + 1) B 1)
      (bentSplitIn k L A B R * X) (g * bentBackIn k L A B R) := by
    have e := foamEq_of_lifts_word d _ _ hg hf
    rwa [thinLabels_bentBase, thinWord_backBent hA (by omega)] at e
  exact ⟨g, hgo, hlift⟩

/-- **A lift of the crossing element has the mate of the bent crossing.** -/
theorem foamEq_mate_of_lift (hA : A + 2 ≤ n) (hB : B + 2 ≤ n) {Γ : Quiver.{0} (Fin 2)}
    (h₁ : Nat.card (Γ.Hom 0 1) = 1) (h₀ : Nat.card (Γ.Hom 1 0) = 0)
    {hR : ThinRelationsHold k n L R (orientedDatum (k := k) Γ)} {X g : FoamCell k}
    (hX : ∀ (ν : Multiset (Fin 2)) [Fintype (WordOf ν)] (u : List (Fin 2)) (y z : WordOf ν),
      y.1 = u ++ (splitBent A B).1 → z.1 = u ++ (backBent A B).1 →
      IsDrawnAs (bentBase A B) hR y z
        (tauWord (orientedDatum Γ) (rightWord (u.length + B) A) *
            tauWord _ (rightWord (u.length + B + 1) A) * tauWord _ (rightWord u.length B))
        (whisk k (thinWord n L u (bentBase A B + wordShift (splitBent A B).1)) [] X))
    (hgo : g ∈ foamCells k n (bentLabels L A B R) (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1)
      (fRung L (A + 1) B 1 ++ eRung L (A + 1) B 1))
    (hlift : FoamEq k n (bentLabels L A B R) (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1)
      (twoLadders L 1 (A + 1) B ++ eRung L (A + 1) B 1)
      (bentSplitIn k L A B R * X) (g * bentBackIn k L A B R)) :
    FoamEq k n (bentLabels L A B R)
      (eRung L (A + 1) B 1 ++ (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1)) (eRung L (A + 1) B 1)
      (whisk k (eRung L (A + 1) B 1) [] g *
        whisk k [] (eRung L (A + 1) B 1) (capEFFoam k L (A + 1) B R))
      (whisk k [] (fRung L A (B + 1) 1) (crossSameFoam k L A B R) *
        whisk k (eRung L (A + 1) B 1) [] (capEFFoam k L A (B + 1) R)) := by
  have hl := isWebAdjoint_rung (k := k) (n := n) L A (B + 1) R (by omega) hB
  have hu := isWebAdjoint_rung (k := k) (n := n) L (A + 1) B R hA (by omega)
  have hm := mate_ladders hA hB h₁ h₀ hX
  dsimp only at hm
  set o := bentLabels L A B R with ho
  set o₂ := some (eraseZeros (L ++ [A + 1 + 1, B] ++ R)) with ho₂
  set E := eRung L A (B + 1) 1 with hE
  set F := fRung L A (B + 1) 1 with hF
  set E' := eRung L (A + 1) B 1 with hE'
  set F' := fRung L (A + 1) B 1 with hF'
  set lad := twoLadders L 1 A (B + 1) with hlad
  set lad' := twoLadders L 1 (A + 1) B with hlad'
  set W := twoLadders L 0 (A + 1) (B + 1) with hW
  set W' := twoLadders L 0 (A + 2) B with hW'
  set T := twoSplits k L 1 A (B + 1) R with hT
  set T' := twoSplits k L 1 (A + 1) B R with hT'
  set ι' := twoSplits k L 0 (A + 2) B R with hι'
  set τ := crossSameFoam k L A B R with hτ
  set η := cupFEFoam k L (A + 1) B R with hη
  set ε := capEFFoam k L (A + 1) B R with hε
  set ε₀ := capEFFoam k L A (B + 1) R with hε₀
  set C' := whisk k [] (ladder L 0 (A + 1) 1) (crossUpPass k L (A + 1) R B 0) *
    whisk k (ladder (L ++ [A + 2]) 0 B 0) [] (passDown k L 0 (B :: R) (A + 1) 0) with hC'
  set C := whisk k [] (ladder L 0 A 1) (crossUpPass k L A R (B + 1) 0) *
    whisk k (ladder (L ++ [A + 1]) 0 (B + 1) 0) [] (passDown k L 0 ((B + 1) :: R) A 0) with hC
  set U := whisk k (ladder (L ++ [A + 1]) 1 B 0) [] (crossDownPass k L B R (A + 1) 0) with hU
  have hEo : wordAct (webAct n) E' o = o₂ := hu.act_left
  have hcap : FoamEq k n o₂ (E' ++ F') W' (whisk k E' [] T' * C') (ε * ι') :=
    twoSplits_mul_capPass (L := L) (R := R) hA (by omega)
  have hcap₀ : FoamEq k n o (E ++ F) W (whisk k E [] T * C)
      (ε₀ * twoSplits k L 0 (A + 1) (B + 1) R) :=
    twoSplits_mul_capPass (L := L) (R := R) (by omega) hB
  have hcup : FoamEq k n o [] (lad' ++ E') (twoSplits k L 0 (A + 1) (B + 1) R * U)
      (η * whisk k [] E' T') := by
    have h := twoSplits_mul_cup (k := k) (n := n) (L := L) (R := R) hA (by omega : B + 1 ≤ n) 0
    simp only [bentCup, pow_zero, mul_one] at h
    exact h
  have mι' : ι' ∈ foamCells k n o₂ [] W' := by
    have h := twoSplits_mem (k := k) (n := n) (L := L) (q := 0) (A := A + 2) (B := B) (R := R)
      (by omega) (by omega)
    simpa [ho₂, ladderLabels, twoRungsWeb, eRung, mergeWord_eq_nil, splitWord_eq_nil,
      eraseZeros, List.filter_cons] using h
  have mT : T ∈ foamCells k n o F lad := by
    have h := twoSplits_mem (k := k) (n := n) (L := L) (q := 1) (A := A) (B := B + 1) (R := R)
      (by omega) (by omega)
    simpa [ho, bentLabels, ladderLabels, twoRungsWeb_one, hF, eraseZeros] using h
  have mT' : T' ∈ foamCells k n o₂ F' lad' := by
    have h := twoSplits_mem (k := k) (n := n) (L := L) (q := 1) (A := A + 1) (B := B) (R := R)
      (by omega) (by omega)
    simpa [ho₂, ladderLabels, twoRungsWeb_one, hF', eraseZeros] using h
  have mε : ε ∈ foamCells k n o₂ (E' ++ F') [] := hu.counit_mem
  have mη : η ∈ foamCells k n o [] (F' ++ E') := hu.unit_mem
  have mε₀ : ε₀ ∈ foamCells k n o (E ++ F) [] := hl.counit_mem
  have mι'E : whisk k [] E' ι' ∈ foamCells k n o E' (W' ++ E') :=
    whisk_mem _ _ mι' hEo (by simp) rfl
  have mC' : C' ∈ foamCells k n o₂ (E' ++ lad') W' := by
    refine mul_mem_cells (y := W') (whisk_mem _ _ (crossUpPass_mem (r := B) (f := 0) hA (by omega)
        (by omega)) ?_ (by simp [hE', hlad', twoLadders]) (by simp [hW', twoLadders, ladder]))
      (whisk_mem _ _ (passDown_mem (by omega)) ?_ (by simp [hW']) (by simp [hW']))
    · have h := wordAct_ladder (n := n) (L := L) (A := 0) (R := B :: R) (r := A + 1) (f := 1)
        (by omega)
      simpa [ladderLabels, ho₂, eraseZeros] using h
    · simp [ladderLabels, ho₂, eraseZeros]
  have mC'E : whisk k [] E' C' ∈ foamCells k n o (E' ++ lad' ++ E') (W' ++ E') :=
    whisk_mem _ _ mC' hEo rfl rfl
  -- the left side
  have mgE : whisk k E' [] g ∈ foamCells k n o (E' ++ (E ++ F)) (E' ++ (F' ++ E')) :=
    whisk_mem _ _ hgo rfl (by simp) (by simp)
  have a₁ := FoamEq.mul_left mgE (hcap.whisk [] E' hEo (X := E' ++ (F' ++ E')) (Y := W' ++ E')
    (by simp) rfl).symm
  have a₂ := ((hlift.symm).whisk E' [] (o := o) rfl (X := E' ++ (E ++ F))
    (Y := E' ++ lad' ++ E') (by simp) (by simp)).mul_right mC'E
  have mSE : whisk k E' [] (whisk k E [] T) ∈ foamCells k n o (E' ++ (E ++ F))
      (E' ++ (E ++ lad)) := by
    refine whisk_mem _ _ (whisk_mem (X := E ++ F) (Y := E ++ lad) _ _ mT rfl ?_ ?_) rfl ?_ ?_
    all_goals simp
  have a₃ := FoamEq.mul_left mSE hm
  -- the crossing above
  have mτ : τ ∈ foamCells k n (some (eraseZeros (L ++ [A, B + 1 + 1] ++ R))) (E' ++ E)
      (E' ++ E) := by
    simpa [hτ, hE', hE, eeWeb, Nat.add_comm 1 B] using
      crossSameFoam_mem (k := k) (n := n) L A B R (by omega)
  have mτF : whisk k [] F τ ∈ foamCells k n o (E' ++ (E ++ F)) (E' ++ (E ++ F)) :=
    whisk_mem _ _ mτ hl.act_right (by simp) (by simp)
  have mW : C ∈ foamCells k n o (E ++ lad) W := by
    refine mul_mem_cells (y := W) (whisk_mem _ _ (crossUpPass_mem (r := B + 1) (f := 0) (by omega)
        (by omega) (by omega)) ?_ (by simp [hE, hlad, twoLadders])
        (by simp [hW, twoLadders, ladder]))
      (whisk_mem _ _ (passDown_mem (by omega)) ?_ (by simp [hW]) (by simp [hW]))
    · have h := wordAct_ladder (n := n) (L := L) (A := 0) (R := (B + 1) :: R) (r := A) (f := 1)
        (by omega)
      simpa [ladderLabels, ho, bentLabels, eraseZeros] using h
    · simp [ladderLabels, ho, bentLabels, eraseZeros]
  have mU : U ∈ foamCells k n o W (lad' ++ E') := by
    refine whisk_mem _ _ (crossDownPass_mem (by omega) (by omega)) ?_ ?_ (by simp [hlad', hE'])
    · simp [ho, bentLabels]
    · simp [hW, twoLadders, ladder_bottom, List.append_assoc]
  have a₄ := (FoamEq.exchange mT hl.act_right mτ).symm.mul_right
    (p := whisk k E' [] C * whisk k E' [] U * whisk k [] E' C') (z := W' ++ E')
    (mul_mem_cells (mul_mem_cells
      (whisk_mem (X := E' ++ E ++ lad) (Y := E' ++ W) E' [] mW rfl (by simp) (by simp))
      (whisk_mem (X := E' ++ W) (Y := E' ++ lad' ++ E') E' [] mU rfl (by simp) (by simp))) mC'E)
  have a₅ := FoamEq.mul_left mτF ((hcap₀.whisk E' [] (o := o) rfl (X := E' ++ (E ++ F))
    (Y := E' ++ W) (by simp) (by simp)).mul_right (mul_mem_cells
      (whisk_mem (X := E' ++ W) (Y := E' ++ lad' ++ E') E' [] mU rfl (by simp) (by simp)) mC'E))
  have mτε : whisk k [] F τ * whisk k E' [] ε₀ ∈ foamCells k n o (E' ++ (E ++ F)) E' :=
    mul_mem_cells mτF (whisk_mem _ _ mε₀ rfl (by simp) (by simp))
  have a₆ := FoamEq.mul_left mτε ((hcup.whisk E' [] (o := o) rfl (X := E')
    (Y := E' ++ lad' ++ E') (by simp) (by simp)).mul_right mC'E)
  have mηE : whisk k E' [] η ∈ foamCells k n o E' (E' ++ (F' ++ E')) :=
    whisk_mem _ _ mη rfl (by simp) (by simp)
  have a₇ := FoamEq.mul_left (mul_mem_cells mτε mηE) (hcap.whisk [] E' hEo
    (X := E' ++ (F' ++ E')) (Y := W' ++ E') (by simp) rfl)
  have hz : FoamEq k n o E' E' (whisk k E' [] η * whisk k [] E' ε) 1 := hu.zigzag_left
  have a₈ := FoamEq.mul_left mτε (hz.mul_right mι'E)
  simp only [bentSplitIn, bentBackIn, map_mul, whisk_whisk, List.append_nil, List.nil_append,
    List.append_assoc, one_mul, mul_assoc, ← hT, ← hT', ← hE, ← hE'] at a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈
  have key := a₁.trans (a₂.trans (a₃.trans (a₄.trans (a₅.trans (a₆.trans (a₇.trans a₈))))))
  -- cancelling the splitting
  have hM := twoMerges_mem (k := k) (n := n) (L := L) (q := 0) (A := A + 2) (B := B) (R := R)
    (by omega) (by omega)
  have hid := twoSplits_mul_twoMerges (k := k) (n := n) (L := L) (q := 0) (A := A + 2) (B := B)
    (R := R) (by omega) (by omega)
  have eW : twoRungsWeb L 0 (A + 2) B = [] := by
    simp [twoRungsWeb, eRung, mergeWord_eq_nil, splitWord_eq_nil]
  have el : ladderLabels L 0 (A + 2) 0 (B :: R) = o₂ := by
    simp [ho₂, ladderLabels, eraseZeros, List.filter_cons]
  rw [eW, el] at hM hid
  have hM' : whisk k [] E' (twoMerges k L 0 (A + 2) B R) ∈ foamCells k n o (W' ++ E') E' :=
    whisk_mem _ _ hM hEo rfl (by simp)
  have hid' := hid.whisk [] E' hEo (X := E') (Y := E') (by simp) (by simp)
  have mμ : whisk k E' [] g * whisk k [] E' ε ∈ foamCells k n o (E' ++ (E ++ F)) E' :=
    mul_mem_cells mgE (whisk_mem _ _ mε hEo (by simp) (by simp))
  have b₁ := FoamEq.mul_left mμ hid'.symm
  have b₂ := key.mul_right hM'
  have b₃ := FoamEq.mul_left mτε hid'
  simp only [map_mul, map_one, mul_one, mul_assoc, ← hι'] at b₁ b₂ b₃ ⊢
  exact b₁.trans (b₂.trans b₃)

/-- **The bent crossing draws the crossing element.** -/
theorem exists_drawn_bentSigma (hA : A + 2 ≤ n) (hB : B + 2 ≤ n) {Γ : Quiver.{0} (Fin 2)}
    (h₁ : Nat.card (Γ.Hom 0 1) = 1) (h₀ : Nat.card (Γ.Hom 1 0) = 0)
    [Fintype (WordOf (bentLetters A B))]
    {hR : ThinRelationsHold k n L R (orientedDatum (k := k) Γ)} :
    ∃ X, IsDrawnAs (bentBase A B) hR (splitBent A B) (backBent A B)
        (crossElt Γ (bentLetters A B) (A + 1) (B + 1)) X ∧
      FoamEq k n (bentLabels L A B R) (eRung L A (B + 1) 1 ++ fRung L A (B + 1) 1)
        (twoLadders L 1 (A + 1) B ++ eRung L (A + 1) B 1)
        (bentSplitIn k L A B R * X) (bentSigma k L A B R * bentBackIn k L A B R) := by
  classical
  obtain ⟨X, hX⟩ := exists_draws_crossElt hR A B
  have d : IsDrawnAs (bentBase A B) hR (splitBent A B) (backBent A B)
      (crossElt Γ (bentLetters A B) (A + 1) (B + 1)) X := by
    simpa [crossElt, whisk_nil] using
      hX (bentLetters A B) [] (splitBent A B) (backBent A B) rfl rfl
  obtain ⟨g, hg, hlift⟩ := exists_lift_crossElt hA hB h₁ h₀ d
  exact ⟨X, d, hlift.trans (FoamEq.mul_right
    (foamEq_bentSigma_of_mate hA hB hg (foamEq_mate_of_lift hA hB h₁ h₀ hX hg hlift))
    (bentBackIn_mem hA (by omega)))⟩

end FoamCat
