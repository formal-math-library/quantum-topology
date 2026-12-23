/-
Splitting a thick rung from its bottom.
-/
import Canon.Lemmas.FoamCategories.Bending.BlockValues
import Canon.Lemmas.FoamCategories.Bending.BottomPeel
import Canon.Lemmas.FoamCategories.Bending.ThinRelations

/-!
# The bottom rung split off first

On empty uprights the rung `r + 2` is a sheet. Splitting it into a ladder is the cup of the
bottom rung and the other rungs, followed by splitting the latter.

* `FoamCat.exists_thinRelationsHold`: a quiver for which the relations of thin ladders hold.
* `FoamCat.thickSplit_bottom`: the splitting.
-/

universe u

open CategoryTheory PresentedBicategory KacMoody KLRAlgebra FoamCat.Strands MvPolynomial

noncomputable section

namespace FoamCat

/-- The relations of thin ladders are those of a quiver with one arrow from `0` to `1`. -/
theorem exists_thinRelationsHold (k : Type u) [CommRing k] (n : ℕ) :
    ∃ Γ : Quiver.{0} (Fin 2), Nat.card (Γ.Hom 0 1) = 1 ∧ Nat.card (Γ.Hom 1 0) = 0 ∧
      ∀ L R, ThinRelationsHold k n L R (orientedDatum (k := k) Γ) := by
  let Γ : Quiver.{0} (Fin 2) := ⟨fun i j => PLift (i = 0 ∧ j = 1)⟩
  have h₁ : Nat.card (Γ.Hom 0 1) = 1 := by
    change Nat.card (PLift ((0 : Fin 2) = 0 ∧ (1 : Fin 2) = 1)) = 1
    have : Unique (PLift ((0 : Fin 2) = 0 ∧ (1 : Fin 2) = 1)) :=
      ⟨⟨⟨rfl, rfl⟩⟩, fun _ => rfl⟩
    exact Nat.card_unique
  have h₀ : Nat.card (Γ.Hom 1 0) = 0 := by
    change Nat.card (PLift ((1 : Fin 2) = 0 ∧ (0 : Fin 2) = 1)) = 0
    have : IsEmpty (PLift ((1 : Fin 2) = 0 ∧ (0 : Fin 2) = 1)) :=
      ⟨fun h => absurd h.down.1 (by decide)⟩
    exact Nat.card_of_isEmpty
  refine ⟨Γ, h₁, h₀, fun L R => thinFoam_halfRel ?_ ?_⟩
  · simp [orientedDatum, h₁, h₀]
  · simp [orientedDatum, h₁, h₀]

variable {k : Type u} [CommRing k] [IsDomain k] {n : ℕ} {L R : List ℕ} {c : Fin 2}
  {L' R' : List ℕ} {mk : ℕ → ℕ → ℤ × ℤ × ℤ}

/-- **The bottom rung split off first.** -/
theorem thickSplit_bottom (hU : IsUprights k n L R c L' R' mk) {r : ℕ} (hn : r + 2 ≤ n) :
    FoamEq k n (ladderLabels L' 0 (r + 2) 0 R') [] (ladder L' 0 (r + 2) 0)
      (thickSplit k L' 0 R' (r + 2) 0)
      (pieceCell k L' (.cup 1 (r + 1)) R' *
        whisk k [] (eRung L' 0 (r + 1) 1) (thickSplit k L' 1 R' (r + 1) 0)) := by
  classical
  obtain ⟨Γ, -, -, hG⟩ := exists_thinRelationsHold k n
  let ν : Multiset (Fin 2) := (List.replicate (r + 2) c : List (Fin 2))
  let y : WordOf ν := ⟨List.replicate (r + 2) c, rfl⟩
  have hcard : Multiset.card ν = r + 2 := by simp [ν]
  let col : Fin (r + 2) → Fin 2 := fun _ => c
  let e : Naming ν col := ⟨finCongr hcard, by
    rw [show col ∘ finCongr hcard = Function.const _ c from rfl, Multiset.map_const,
      ← Finset.card_def, Finset.card_univ, Fintype.card_fin, hcard]
    exact (Multiset.coe_replicate _ _).symm⟩
  let v : ℕ → Fin (r + 2) := fun p => ⟨p % (r + 2), Nat.mod_lt _ (by omega)⟩
  have hev : ∀ p : Fin (Multiset.card ν), e.name p = v p := fun p =>
    Fin.ext (Nat.mod_eq_of_lt (by have := p.isLt; omega)).symm
  have hv : Set.InjOn v (Set.Iio (r + 2)) := fun i hi j hj h => by
    simpa [v, Nat.mod_eq_of_lt (Set.mem_Iio.1 hi), Nat.mod_eq_of_lt (Set.mem_Iio.1 hj)] using h
  have he : e.seq = Seq.ofWord y.1 y.2 := Subtype.ext <| funext fun p => by
    have hp : p.1 < r + 2 := by have := p.isLt; omega
    rw [Naming.seq_apply]
    refine (Seq.ofWord_apply y.2 (u := List.replicate p.1 c)
      (v := List.replicate (r + 1 - p.1) c) (s := c) ?_ p (by simp)).symm
    simp only [y, ← List.replicate_succ, List.replicate_append_replicate]
    congr 1
    omega
  let a := mk 0 (r + 2)
  let hR := hG L R
  let bot := eRung L' 0 (r + 1) 1
  let lad := ladder L' 0 (r + 2) 0
  let o := ladderLabels L' 0 (r + 2) 0 R'
  let up : FoamCell k →ₐ[k] FoamCell k := whisk k [] bot
  let dig := mergeWord L' 1 (r + 1) ++ splitWord L' 1 (r + 1)
  -- the blocks
  have hfits : WordFits n [c] a := by
    simpa [a, Nat.add_comm 1 (r + 1)] using
      hU.wordFits_replicate (r := 1) (A := 0) (f := r + 1) (by omega) (by omega)
  have hall : IsBlockAt k n L R a c L' R' mk y.1 [] (r + 2) [] 0 0 :=
    ⟨hU, by simp [y], by simp [a], trivial, by omega, by omega⟩
  have hup : IsBlockAt k n L R a c L' R' mk y.1 [] (r + 1) [c] 1 0 :=
    ⟨hU, by simp [y, List.replicate_succ'],
      by simp [a, wordShift_cons, hU.shift],
      hfits, by omega, by omega⟩
  have hbot : thinWord n L [c] a = bot := by
    rw [thinWord_one, hU.rung _ _ (by omega) (by omega)]
  have hlad : thinWord n L y.1 a = lad := by
    simp only [y, a]
    exact hU.thinWord_replicate (r := r + 2) (A := 0) (f := 0) (by omega) (by omega)
  have hlab : thinLabels L R a = o := hU.labels _ _
  have hdig : o = some (eraseZeros (L' ++ [1 + (r + 1)] ++ R')) := by
    simp [o, ladderLabels, eraseZeros, Nat.add_left_comm]
  have hbot' : bot = splitWord L' 1 (r + 1) := eRung_empty L' (r + 1) 1
  have hmid : eRung L' 1 0 (r + 1) = mergeWord L' 1 (r + 1) := by
    simp [eRung, splitWord_eq_nil]
  have hlad' : lad = ladder L' 1 (r + 1) 0 ++ bot := ladder_bottom (r + 1) 0
  have hblock : ∀ X : FoamCell k, blockFoam k n L a mk [] (r + 1) [c] 1 0 X = up X := fun X => by
    simp [blockFoam, up, hbot]
  have hblock₀ : ∀ X : FoamCell k, blockFoam k n L a mk [] (r + 2) [] 0 0 X = X := fun X => by
    simp [blockFoam, whisk_nil]
  -- the foams
  let F := thickSplit k L' 0 R' (r + 2) 0
  let M := thickMerge k L' 0 R' (r + 2) 0
  let st := ladderStair k L' 0 R' (r + 2) 0
  let M' := thickMerge k L' 1 R' (r + 1) 0
  let S' := thickSplit k L' 1 R' (r + 1) 0
  let T := up (ladderStair k L' 1 R' (r + 1) 0)
  have hF : F ∈ foamCells k n o [] lad := by
    simpa [F, o, lad, eRung_empty, splitWord_eq_nil] using
      thickSplit_mem (k := k) (n := n) (L := L') (A := 0) (R := R') (r := r + 2) (f := 0)
        (by omega) (by omega)
  have hM : M ∈ foamCells k n o lad [] := by
    simpa [M, o, lad, eRung_empty, splitWord_eq_nil] using
      thickMerge_mem (k := k) (n := n) (L := L') (A := 0) (R := R') (r := r + 2) (f := 0)
        (by omega) (by omega)
  have hst : st ∈ foamCells k n o lad lad := ladderStair_mem (by omega)
  have hM' : up M' ∈ foamCells k n o lad dig := by
    rw [hlad']
    simpa [up, bot, o, dig, M', eRung_empty, hmid] using
      over_bottom_mem (A := 0) (r := r + 1) (f := 0) (by omega) (thickMerge_mem (k := k) (n := n)
        (L := L') (A := 1) (R := R') (r := r + 1) (f := 0) (by omega) (by omega))
  have hS' : up S' ∈ foamCells k n o dig lad := by
    rw [hlad']
    simpa [up, bot, o, dig, S', eRung_empty, hmid] using
      over_bottom_mem (A := 0) (r := r + 1) (f := 0) (by omega) (thickSplit_mem (k := k) (n := n)
        (L := L') (A := 1) (R := R') (r := r + 1) (f := 0) (by omega) (by omega))
  have hT : T ∈ foamCells k n o lad lad := by
    rw [hlad']
    simpa [T, up, bot, o] using
      over_bottom_mem (A := 0) (r := r + 1) (f := 0) (by omega) (ladderStair_mem (k := k) (n := n)
        (L := L') (A := 1) (R := R') (r := r + 1) (f := 0) (by omega))
  have hid : FoamEq k n o [] [] (F * st * M) 1 := by
    simpa [F, M, st, o, eRung_empty, splitWord_eq_nil] using
      thickSplit_mul_stair_mul_thickMerge (k := k) (n := n) (L := L') (A := 0) (R := R')
        (r := r + 2) (f := 0) (by omega) (by omega)
  have cancel : ∀ {X Y : FoamCell k}, X ∈ foamCells k n o [] lad → Y ∈ foamCells k n o [] lad →
      FoamEq k n o lad lad (M * X) (M * Y) → FoamEq k n o [] lad X Y := fun {X Y} hX hY h => by
    have e₁ := hid.mul_right hX
    have e₂ := hid.mul_right hY
    have e₃ := FoamEq.mul_left (mul_mem_cells hF hst) h
    simp only [one_mul, mul_assoc] at e₁ e₂ e₃
    exact (e₁.symm.trans e₃).trans e₂
  have hlong : FoamEq k n o lad lad (M * F) (longCross k L' 0 R' (r + 2) 0) :=
    thickMerge_mul_thickSplit (by omega) (by omega)
  -- the drawn elements
  have : Fintype (WordOf ν) := Fintype.ofEquiv _ seqEquivWord
  let Φ : KLRAlgebra (orientedDatum (k := k) Γ) ν → FoamCell k → Prop := IsDrawnAs a hR y y
  obtain ⟨δ, hδ, hδ'⟩ := IsBlockAt.exists_draws_stair (hR := hR) e he hev hup
  rw [hblock] at hδ
  simp only [List.length_nil] at hδ'
  have dlong := hall.draws_longCross (hR := hR)
  rw [hblock₀, List.length_nil] at dlong
  have dlong' := hup.draws_longCross (hR := hR)
  rw [hblock, List.length_nil] at dlong'
  have along : ∀ m ≤ r + 2, Acts Γ (tauWord (orientedDatum (k := k) Γ) (ν := ν) (longWord 0 m))
      e e (wordDemazure v (longWord 0 m)) := fun m hm =>
    acts_tauWord_same hev fun b hb => ⟨by have := mem_longWord hb; omega, rfl⟩
  have toFoamEq : ∀ {p q : KLRAlgebra (orientedDatum (k := k) Γ) ν} {P Q : FoamCell k},
      Φ p P → Φ q Q → p * idem (orientedDatum Γ) e.seq = q * idem (orientedDatum Γ) e.seq →
      FoamEq k n o lad lad P Q := fun {p q P Q} hp hq h => by
    have := hp.foamEq hq (by rwa [wordIdem_of_eq y.2, ← he])
    rwa [hlab, hlad] at this
  -- splitting, the upper staircase and the upper crossings
  have first : FoamEq k n o [] lad (F * (T * (up M' * up S'))) F := by
    refine cancel (mul_mem_cells hF (mul_mem_cells hT (mul_mem_cells hM' hS'))) hF ?_
    have hl : FoamEq k n o lad lad (up M' * up S') (up (longCross k L' 1 R' (r + 1) 0)) := by
      rw [← map_mul, hlad']
      exact (thickMerge_mul_thickSplit (k := k) (n := n) (L := L') (A := 1) (R := R')
        (r := r + 1) (f := 0) (by omega) (by omega)).whisk [] bot
          (wordAct_bottom_rung (r := r + 1) (f := 0) (by omega)) rfl rfl
    have key : FoamEq k n o lad lad
        (longCross k L' 0 R' (r + 2) 0 * T * up (longCross k L' 1 R' (r + 1) 0))
        (longCross k L' 0 R' (r + 2) 0) := by
      refine toFoamEq ((dlong.mul hδ).mul dlong') dlong (mul_idem_eq_of_acts
        (((along _ le_rfl).mul hδ').mul (along _ (Nat.le_succ _))) (along _ le_rfl) fun f => ?_)
      have hne : ∀ b ∈ longWord 0 (r + 1), v b ≠ v (b + 1) := fun b hb =>
        ne_succ hv (by have := mem_longWord hb; omega)
      rw [mul_comm, wordDemazure_invariant_mul (v := v) hne (fun b hb => ?_),
        wordDemazure_long_stair hv (by omega), mul_one]
      have h := mem_longWord hb
      exact swapHom_eq_of_demazure_eq_zero (demazure_wordDemazure_long hv (p := 0) (r := r + 2)
        (by omega) h.1 (by omega) f)
    have hU' : up (longCross k L' 1 R' (r + 1) 0) ∈ foamCells k n o lad lad := by
      rw [← hlab, ← hlad]
      exact dlong'.mem
    have e₁ := FoamEq.mul_left (mul_mem_cells (mul_mem_cells hM hF) hT) hl
    have e₂ := hlong.mul_right (mul_mem_cells hT hU')
    simp only [mul_assoc] at e₁ e₂ key ⊢
    exact e₁.trans (e₂.trans (key.trans hlong.symm))
  -- dots on the bottom rung against the cap
  let G := F * (T * up M')
  let dot := pieceCell k L' (.dot 1 0) ((r + 1) :: R')
  let W : FoamCell k →ₐ[k] FoamCell k := whisk k (mergeWord L' 1 (r + 1)) (splitWord L' 1 (r + 1))
  let cap := pieceCell k L' (.cap 1 (r + 1)) R'
  let cup := pieceCell k L' (.cup 1 (r + 1)) R'
  have hG' : G ∈ foamCells k n o [] dig := mul_mem_cells hF (mul_mem_cells hT hM')
  have hcup : cup ∈ foamCells k n o [] dig := by
    rw [hdig]
    exact pieceCell_cup_mem L' 1 (r + 1) R' (by omega)
  have hcap : cap ∈ foamCells k n o dig [] := by
    rw [hdig]
    exact pieceCell_cap_mem L' 1 (r + 1) R' (by omega)
  let D := dotFoam k L' 0 (r + 1) R'
  let B : FoamCell k := whisk k (ladder L' 1 (r + 1) 0) [] D
  have hp : r + 1 < Multiset.card ν := by omega
  have dB : Φ (KLRAlgebra.dot (orientedDatum (k := k) Γ) ⟨r + 1, hp⟩ e.seq) B := by
    have d := draws_dot (a := a) (hR := hR) (u := List.replicate (r + 1) c) (v := []) (s := c)
      (y := y) (by simp [y, List.replicate_succ']) (p := ⟨r + 1, hp⟩) (by simp) he
      hfits
    have e₁ : thinWord n L (List.replicate (r + 1) c) (a + wordShift [c]) =
        ladder L' 1 (r + 1) 0 := by
      rw [hup.start]
      exact hU.thinWord_replicate (by omega) (by omega)
    rw [e₁, wordShift_nil, add_zero, hU.dot] at d
    simpa [Φ, B, D] using d
  have hpow : ∀ j : ℕ, Acts Γ
      (KLRAlgebra.dot (orientedDatum (k := k) Γ) ⟨r + 1, hp⟩ e.seq ^ j)
      e e fun g => X (v (r + 1)) ^ j * g := by
    intro j
    induction j with
    | zero => intro g; simp [Module.End.one_apply]
    | succ j ih =>
      rw [pow_succ']
      refine (ih.mul (acts_dot e ⟨r + 1, hp⟩)).congr fun g => ?_
      rw [hev, pow_succ', mul_assoc]
  have hB : ∀ j, B ^ j ∈ foamCells k n o lad lad := fun j => by
    rw [← hlab, ← hlad]
    exact (dB.pow j).mem
  have value : ∀ j ≤ r + 1, FoamEq k n o [] [] (G * (W (dot ^ j) * cap))
      ((if j = r + 1 then (-1 : k) ^ (r + 1) else 0) • 1) := by
    intro j hj
    let z : k := if j = r + 1 then (-1) ^ (r + 1) else 0
    have hD : D ∈ foamCells k n o bot bot := by
      simpa [D, o, bot, ladderLabels, eRung, Nat.add_comm, Nat.add_left_comm] using
        dotFoam_mem (k := k) (n := n) L' 0 (r + 1) R'
    have slide : FoamEq k n o lad dig (up M' * W (dot ^ j)) (B ^ j * up M') := by
      have ex := FoamEq.exchange (pow_mem_cells hD j) (wordAct_bottom_rung (r := r + 1) (f := 0)
        (by omega)) (thickMerge_mem (k := k) (n := n) (L := L') (A := 1) (R := R') (r := r + 1)
          (f := 0) (by omega) (by omega))
      simpa [up, B, W, D, bot, M', lad, dig, hlad', dotFoam_zero, eRung_empty, hmid,
        whisk_whisk] using ex
    have peel : FoamEq k n o lad [] (up M' * cap) M := by
      have e₁ : FoamEq k n o lad [] M (up M' * rungsMerge k L' 0 1 (r + 1) 0 R') := by
        simpa [up, bot, M', M, o, lad, eRung_empty, splitWord_eq_nil] using
          thickMerge_bottom (k := k) (n := n) (L := L') (A := 0) (R := R') (r := r) (f := 0)
            (by omega) (by omega)
      have e₂ := FoamEq.mul_left hM' (show FoamEq k n o dig []
        (rungsMerge k L' 0 1 (r + 1) 0 R') cap by
          rw [hdig]; exact rungsMerge_empty (r + 1) (by omega))
      exact e₂.symm.trans e₁.symm
    have key : FoamEq k n o lad lad
        (longCross k L' 0 R' (r + 2) 0 * T * B ^ j * longCross k L' 0 R' (r + 2) 0)
        (z • longCross k L' 0 R' (r + 2) 0) := by
      refine toFoamEq (((dlong.mul hδ).mul (dB.pow j)).mul dlong) (dlong.smul z)
        (mul_idem_eq_of_acts ((((along _ le_rfl).mul hδ').mul (hpow j)).mul (along _ le_rfl))
          ((along _ le_rfl).smul z) fun f => ?_)
      rw [← mul_assoc, mul_comm (X _ ^ j), wordDemazure_long_mul_long hv (by omega)]
      have := wordDemazure_long_stair_pow (k := k) hv (p := 0) (r := r + 1) (by omega) hj
      rw [Nat.zero_add] at this
      rw [this]
      simp only [z]
      split_ifs <;> simp
    have e₁ := FoamEq.mul_left (mul_mem_cells hF hT)
      ((slide.mul_right hcap).trans (by
        simpa [mul_assoc] using FoamEq.mul_left (hB j) peel))
    have hW : W (dot ^ j) ∈ foamCells k n o dig dig := by
      refine whisk_mem _ _ (pow_mem_cells ?_ j) ?_ (by simp [dig]) (by simp [dig])
        (o' := some (eraseZeros (L' ++ [1, r + 1] ++ R'))) (x := []) (y := [])
      · simpa [dot] using pieceCell_dot_mem (k := k) (n := n) L' 1 0 ((r + 1) :: R')
      · rw [hdig]
        exact wordAct_splitWord L' 1 (r + 1) R'
    have hZ : G * (W (dot ^ j) * cap) ∈ foamCells k n o [] [] :=
      mul_mem_cells hG' (mul_mem_cells hW hcap)
    have e₂ : FoamEq k n o [] lad (G * (W (dot ^ j) * cap) * F) (z • F) := by
      refine cancel (mul_mem_cells hZ hF) (Submodule.smul_mem _ z hF) ?_
      have a₁ := (FoamEq.mul_left hM e₁).mul_right hF
      have a₂ := FoamEq.mul_left (mul_mem_cells (mul_mem_cells hM hF)
        (mul_mem_cells hT (hB j))) hlong
      have a₃ := hlong.mul_right (mul_mem_cells (mul_mem_cells hT (hB j))
        (dlong.mem |> fun h => by rwa [hlab, hlad] at h))
      simp only [G, mul_smul_comm, mul_assoc] at a₁ a₂ a₃ key ⊢
      exact a₁.trans (a₂.trans (a₃.trans (key.trans (hlong.symm.smul z))))
    have e₃ := e₂.mul_right (mul_mem_cells hst hM)
    have e₄ := FoamEq.mul_left hZ hid
    simp only [smul_mul_assoc, mul_one, mul_assoc] at e₃ e₄ ⊢
    exact e₄.symm.trans (e₃.trans (by simpa [mul_assoc, z] using hid.smul z))
  have zero : FoamEq k n o [] dig (G - cup) 0 := by
    rw [hdig] at hG' hcup ⊢
    refine eq_zero_of_dots_cap (by omega) (sub_mem hG' hcup) fun j hj => ?_
    have h := value j hj
    rw [hdig] at h
    rw [sub_mul]
    refine (h.sub ?_).trans (.of_eq (sub_self _))
    rw [← mul_assoc]
    split_ifs with hjr
    · subst hjr
      exact blister_top_right (by omega)
    · simpa [blisterFoam, W, dot, cap, cup] using
        blisterFoam_low_back (k := k) (n := n) L' (r + 1) R' j (by omega) (by omega)
  have last : FoamEq k n o [] dig G cup := by
    simpa using zero.add (FoamEq.refl (k := k) (n := n) (o := o) (x := []) (y := dig) cup)
  have := last.mul_right hS'
  simp only [G, mul_assoc] at this ⊢
  exact first.symm.trans this

end FoamCat
