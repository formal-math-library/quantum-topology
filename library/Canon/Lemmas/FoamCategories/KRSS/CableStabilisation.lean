import Canon.Lemmas.FoamCategories.KRSS.BlockTwistSlide

/-!
# Positive stabilisation in every colour

Closing the `r` strands of a last cable that crosses the one before it once leaves a full twist on
that one, and in the closure of a knot the symmetrizer absorbs it. So in Hochschild degree zero
the reduced coloured homology of a word is, moved by `(-r², r²)`, that of its positive
stabilisation, and the monomials do not change.

## Main results

* `FoamCat.htpyEquiv_kerLast_stabilised`: closing one strand.
* `FoamCat.reducedBlockHomology_stabilisation_equiv`: the stabilisation, in every colour.
* `FoamCat.colouredMonomial_stabilisation`: the monomials agree.
-/

noncomputable section

namespace FoamCat

open Soergel Soergel.BimoduleComplex Soergel.Symmetrizer KnotsQuivers Garside Braid
  Braid.BraidGroup

variable {k : Type} [CommRing k]

/-- A word `U` on `p + l + 1` strands, the crossing of their last `l + 1` with `t` further ones
and a word `G` after it, on a complex `L` of the first strands. -/
def stabilisedCrossing {r : ℕ} (L : BimoduleComplex k r) (U : List (ℕ × Bool)) (p l t : ℕ)
    (G : List (ℕ × Bool)) : BimoduleComplex k (p + l + t + 1) :=
  wordTensor (word (p + l + t + 1) (U ++ (blockCrossingWord p (l + 1) t ++ G)))
    (L.extendTo (p + l + t + 1))

/-- A run of `l` crossings inside the last block is carried through the crossing of the block
with `t` strands. -/
theorem evalWord_risingNat_blockCrossingWord (p l t : ℕ) :
    evalWord (σNat (p + l + t + 1)) (risingNat (p + t) l true ++ blockCrossingWord p (l + 1) t) =
      evalWord (σNat (p + l + t + 1)) (blockCrossingWord p (l + 1) t ++ risingNat p l true) := by
  rw [evalWord_append, evalWord_append, evalWord_risingNat_true, evalWord_risingNat_true,
    evalWord_blockCrossingWord, ascRun_eq_ascProd_shift, ascRun_eq_ascProd_shift]
  have h := ((σNat_rel (p + l + t + 1)).shifted p).ascProd_mul_blockProd
    (m := l + 1) (n := t) (k := l) (Nat.lt_succ_self l) (by omega)
  rw [_root_.ArtinFamily.shift_shift] at h
  exact h

/-- Closing the last strand moves the complex by `(-1, 1)` and leaves a run on the last block. -/
theorem htpyEquiv_kerLast_stabilised {r : ℕ} (L : BimoduleComplex k r) {p l : ℕ}
    (hrN : r ≤ p + l + 1) (U : List (ℕ × Bool)) (hU : ∀ x ∈ U, x.1 < p + l) (t : ℕ)
    (G : List (ℕ × Bool)) (hG : ∀ x ∈ G, x.1 < p + l) :
    HtpyEquiv (stabilisedCrossing L U p l (t + 1) G).kerLast
      ((stabilisedCrossing L U p l t (risingNat p l true ++ G)).shift (-1) 1) := by
  set X := L.extendTo (p + l + t + 1)
  have hext : L.extendTo (p + l + (t + 1) + 1) = X.extend := extendTo_succ L (by omega)
  rw [stabilisedCrossing, hext]
  have hword : BraidGroup.mk (p + l + t + 2) (FreeGroup.mk
      (word (p + l + t + 2) (U ++ (blockCrossingWord p (l + 1) (t + 1) ++ G)))) =
        BraidGroup.mk (p + l + t + 2) (FreeGroup.mk (word (p + l + t + 2)
          (U ++ risingNat (p + t) l true ++
            ([(p + l + t, true)] ++ (blockCrossingWord p (l + 1) t ++ G))))) := by
    refine mk_word_eq_of_evalWord_eq ?_
    simp only [evalWord_append, evalWord_risingNat_true,
      (artinFamily_σNat (p + l + t + 2)).evalWord_blockCrossingWord_succ_right
        (show p + (l + 1) + t ≤ p + l + t + 2 - 1 by omega),
      ascRun_succ, evalWord_singleton, evalLetter_true, mul_assoc]
    rw [show p + t + l = p + l + t by omega]
  refine (htpyEquiv_kerLast (htpyEquiv_wordTensor_of_mk_eq X.extend hword)).trans ?_
  rw [word_append, wordTensor_append]
  refine (htpyEquiv_kerLast_wordTensor (n := p + l + t + 1) _ (fun x hx => ?_) _).trans ?_
  · rcases List.mem_append.mp hx with hx | hx
    · have := hU x hx
      omega
    · simp only [risingNat, List.mem_map, List.mem_range] at hx
      obtain ⟨j, hj, rfl⟩ := hx
      omega
  have hin : HtpyEquiv
      (wordTensor (word (p + l + t + 2) (blockCrossingWord p (l + 1) t ++ G)) X.extend)
      (wordTensor (word (p + l + t + 1) (blockCrossingWord p (l + 1) t ++ G)) X).extend :=
    htpyEquiv_wordTensor_word_extend _ (fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · have := (mem_blockCrossingWord hx).2.1
        omega
      · have := hG x hx
        omega) X
  set Y := wordTensor (word (p + l + t + 1) (blockCrossingWord p (l + 1) t ++ G)) X
  have htop : HtpyEquiv
      (wordTensor (word (p + l + t + 2)
        ([(p + l + t, true)] ++ (blockCrossingWord p (l + 1) t ++ G))) X.extend).kerLast
      (Y.shift (-1) 1) := by
    rw [List.singleton_append, word_cons_of_lt _ _ _ _ (by omega)]
    exact ((htpyEquiv_kerLast ((HtpyEquiv.refl _).tensor hin)).trans
      (htpyEquiv_kerLast (positiveEH_tensor k (p + l + t + 2) (lastCrossing (p + l + t)) _))).trans
        (HtpyEquiv.kerLast_Fp_extend _)
  refine ((Soergel.HtpyEquiv.wordTensor _ htop).trans (htpyEquiv_wordTensor_shift _ _ _ _)).trans ?_
  refine HtpyEquiv.shift ?_ _ _
  rw [← wordTensor_append, ← word_append]
  refine htpyEquiv_wordTensor_of_mk_eq X (mk_word_eq_of_evalWord_eq ?_)
  simp only [evalWord_append, mul_assoc]
  refine congrArg (evalWord _ U * ·) ?_
  have h := evalWord_risingNat_blockCrossingWord p l t
  simp only [evalWord_append] at h
  rw [← mul_assoc, h, mul_assoc]

/-- `t` runs on the last block. -/
def runPower (p l t : ℕ) : List (ℕ × Bool) :=
  (List.replicate t (risingNat p l true)).flatten

theorem runPower_bound {p l t : ℕ} {x : ℕ × Bool} (hx : x ∈ runPower p l t) : x.1 < p + l := by
  obtain ⟨u, hu, hx⟩ := List.mem_flatten.mp hx
  rw [List.eq_of_mem_replicate hu] at hx
  simp only [risingNat, List.mem_map, List.mem_range] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  omega

/-- Closing all the new strands, in Hochschild degree zero. -/
theorem nonempty_reducedBlockHomology_stabilisedCrossing_equiv {r : ℕ} (L : BimoduleComplex k r)
    {p l : ℕ} (hrN : r ≤ p + l + 1) (U : List (ℕ × Bool)) (hU : ∀ x ∈ U, x.1 < p + l) :
    ∀ (t c : ℕ) (a b : ℤ), Nonempty
      (ReducedBlockHomology (stabilisedCrossing L U p l t (runPower p l c)) r a 0 b ≃ₗ[k]
        ReducedBlockHomology (stabilisedCrossing L U p l 0 (runPower p l (c + t))) r
          (a + t) 0 (b - t))
  | 0, c, a, b => by
    rw [show a + ((0 : ℕ) : ℤ) = a by simp, show b - ((0 : ℕ) : ℤ) = b by simp]
    exact ⟨LinearEquiv.refl _ _⟩
  | t + 1, c, a, b => by
    have hG : runPower p l (c + 1) = risingNat p l true ++ runPower p l c := by
      simp [runPower, List.replicate_succ]
    obtain ⟨e₁⟩ := nonempty_reducedBlockHomology_equiv
      (htpyEquiv_kerLast_stabilised L hrN U hU t (runPower p l c) fun x => runPower_bound)
      (p + l + t + 1) a 0 b
    obtain ⟨e₂⟩ := nonempty_reducedBlockHomology_stabilisedCrossing_equiv L hrN U hU t (c + 1)
      (a - -1) (b - 1)
    rw [← hG] at e₁
    let e₀ : ReducedBlockHomology (stabilisedCrossing L U p l (t + 1) (runPower p l c)) r a 0 b
        ≃ₗ[k] ReducedBlockHomology (stabilisedCrossing L U p l t (runPower p l (c + 1))) r
          (a - -1) 0 (b - 1) :=
      ((((zeroRowEquiv (stabilisedCrossing L U p l (t + 1) (runPower p l c)) r (p + l + t + 2)
          a b).trans
        (kerLastBlockEquiv (stabilisedCrossing L U p l (t + 1) (runPower p l c)) a 0 b).symm).trans
          e₁).trans (reducedBlockHomologyShiftEquiv (p + l + t + 1) _ _ _ a 0 b)).trans
            (zeroRowEquiv _ (p + l + t + 1) r _ _)
    rw [show a + ((t + 1 : ℕ) : ℤ) = a - -1 + t by push_cast; ring,
      show b - ((t + 1 : ℕ) : ℤ) = b - 1 - t by push_cast; ring,
      show c + (t + 1) = c + 1 + t by omega]
    exact ⟨e₀.trans e₂⟩

/-- A word is the word of the values of its letters. -/
theorem word_map_val {N : ℕ} :
    ∀ w : List (Fin (N - 1) × Bool), word N (w.map fun x => (x.1.val, x.2)) = w
  | [] => rfl
  | (i, e) :: w => by
    rw [List.map_cons, word_cons_of_lt N i.val e _ i.isLt, word_map_val w]

/-- A word on `n` strands, as one on `n + 1` strands. -/
def addStrand {n : ℕ} (w : List (Fin (n - 1) × Bool)) : List (Fin (n + 1 - 1) × Bool) :=
  w.map fun x => (x.1.castLE (by omega), x.2)

/-- The positions of the cable do not depend on the number of strands. -/
theorem map_val_cableWord_addStrand (r : ℕ) {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    (cableWord r (addStrand w)).map (fun x => (x.1.val, x.2)) =
      (cableWord r w).map fun x => (x.1.val, x.2) := by
  simp only [cableWord, addStrand, List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun x _ => ?_
  obtain ⟨i, e⟩ := x
  cases e <;> simp [cableLetter, List.map_flatMap, List.map_map, Function.comp_def]

/-- **Positive stabilisation in every colour.** For a word whose permutation is one cycle and
every family of symmetrizers, in Hochschild degree zero the reduced coloured homology of the
stabilised word is that of the word, moved by `(-r², r²)`. -/
theorem reducedBlockHomology_stabilisation_equiv {K : (l : ℕ) → BimoduleComplex ℚ l}
    (hK : IsSymmetrizerFamily K) {r : ℕ} (hr : 1 ≤ r) {n : ℕ} (hn : 1 ≤ n)
    (w : List (Fin (n - 1) × Bool)) (hw : ∀ i j : Fin n, (strandPerm w).SameCycle i j)
    (a b : ℤ) :
    Nonempty (ReducedBlockHomology (colouredComplex K r
        (addStrand w ++ [((⟨n - 1, by omega⟩ : Fin (n + 1 - 1)), true)])) r a 0 b ≃ₗ[ℚ]
      ReducedBlockHomology (colouredComplex K r w) r (a + r ^ 2) 0 (b - r ^ 2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  obtain ⟨l, rfl⟩ : ∃ l, r = l + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  obtain ⟨K', hK', hfree⟩ := exists_isSymmetrizerFamily ℚ
  obtain ⟨e₀⟩ := reducedBlockHomology_equiv_of_isSymmetrizerFamily hK hK' hr
    (n := m + 1 + 1) (by omega)
    (addStrand w ++ [((⟨m + 1 - 1, by omega⟩ : Fin (m + 1 + 1 - 1)), true)]) a 0 b
  obtain ⟨e₅⟩ := reducedBlockHomology_equiv_of_isSymmetrizerFamily hK' hK hr (n := m + 1) hn w
    (a + ((l + 1 : ℕ) : ℤ) ^ 2) 0 (b - ((l + 1 : ℕ) : ℤ) ^ 2)
  set p := m * (l + 1)
  set U := (cableWord (l + 1) w).map fun x => (x.1.val, x.2)
  have hsize : (m + 1) * (l + 1) = p + l + 1 := by rw [Nat.succ_mul]; omega
  have hU : ∀ x ∈ U, x.1 < p + l := fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    have := y.1.isLt
    show y.1.val < p + l
    omega
  have hbig : ∀ N, N = p + l + (l + 1) + 1 → Nonempty
      (ReducedBlockHomology ((rouquierEH ℚ N
          (word N (U ++ (blockCrossingWord p (l + 1) (l + 1) ++ runPower p l 0)))).tensor
        ((K' (l + 1)).extendTo N)) (l + 1) a 0 b ≃ₗ[ℚ]
      ReducedBlockHomology (stabilisedCrossing (K' (l + 1)) U p l 0 (runPower p l (l + 1)))
        (l + 1) (a + ((l + 1 : ℕ) : ℤ)) 0 (b - ((l + 1 : ℕ) : ℤ))) := by
    rintro N rfl
    obtain ⟨e₁⟩ := nonempty_reducedBlockHomology_equiv
      (htpyEquiv_wordTensor ((K' (l + 1)).extendTo (p + l + (l + 1) + 1))
        (word (p + l + (l + 1) + 1)
          (U ++ (blockCrossingWord p (l + 1) (l + 1) ++ runPower p l 0)))).symm (l + 1) a 0 b
    obtain ⟨e₂⟩ := nonempty_reducedBlockHomology_stabilisedCrossing_equiv (K' (l + 1))
      (r := l + 1) (p := p) (l := l) (by omega) U hU (l + 1) 0 a b
    rw [Nat.zero_add] at e₂
    exact ⟨e₁.trans e₂⟩
  have hsmall : ∀ N, N = p + l + 0 + 1 → ∀ a' b' : ℤ, Nonempty
      (ReducedBlockHomology (stabilisedCrossing (K' (l + 1)) U p l 0 (runPower p l (l + 1)))
        (l + 1) a' 0 b' ≃ₗ[ℚ]
      ReducedBlockHomology ((rouquierEH ℚ N (word N (U ++ runPower p l (l + 1)))).tensor
        ((K' (l + 1)).extendTo N)) (l + 1) a' 0 b') := by
    rintro N rfl a' b'
    rw [stabilisedCrossing, blockCrossingWord_zero_right, List.nil_append]
    exact nonempty_reducedBlockHomology_equiv (htpyEquiv_wordTensor _ _) (l + 1) a' 0 b'
  have hN : (m + 1 + 1) * (l + 1) = p + l + (l + 1) + 1 := by rw [Nat.succ_mul, hsize]; omega
  have hword : BraidGroup.mk ((m + 1 + 1) * (l + 1)) (FreeGroup.mk (cableWord (l + 1)
        (addStrand w ++ [((⟨m + 1 - 1, by omega⟩ : Fin (m + 1 + 1 - 1)), true)]))) =
      BraidGroup.mk ((m + 1 + 1) * (l + 1)) (FreeGroup.mk (word ((m + 1 + 1) * (l + 1))
        (U ++ (blockCrossingWord p (l + 1) (l + 1) ++ runPower p l 0)))) := by
    rw [word_append, show runPower p l 0 = [] from rfl, List.append_nil,
      show U = (cableWord (l + 1) (addStrand w)).map fun x => (x.1.val, x.2) from
        (map_val_cableWord_addStrand _ w).symm, word_map_val]
    simp only [cableWord, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, if_true, ← FreeGroup.mul_mk, map_mul, mk_cableLetter, mk_word,
      evalWord_blockCrossingWord, ArtinFamily.cableGen_def, Nat.add_sub_cancel]
    rw [Nat.mul_comm (l + 1) m]
  obtain ⟨e₁⟩ := nonempty_reducedBlockHomology_equiv
    ((rouquierEH_htpyEquiv_of_mk_eq ℚ _ _ _ hword).tensor
      (HtpyEquiv.refl ((K' (l + 1)).extendTo ((m + 1 + 1) * (l + 1))))) (l + 1) a 0 b
  obtain ⟨e₂⟩ := hbig ((m + 1 + 1) * (l + 1)) hN
  obtain ⟨e₃⟩ := hsmall ((m + 1) * (l + 1)) hsize (a + ((l + 1 : ℕ) : ℤ))
    (b - ((l + 1 : ℕ) : ℤ))
  have hg : ∀ x ∈ runPower 0 l (l + 1), x.1 + 1 < l + 1 := fun x hx => by
    have := runPower_bound hx
    omega
  have hrun : word ((m + 1) * (l + 1)) (U ++ runPower p l (l + 1)) =
      cableWord (l + 1) w ++ cableBlockWord (m + 1) (l + 1) m (runPower 0 l (l + 1)) := by
    rw [word_append, word_map_val, cableBlockWord]
    simp [runPower, shiftWord, risingNat, List.map_flatten, List.map_map, Function.comp_def,
      Nat.add_comm, p]
  rw [hrun] at e₃
  obtain ⟨t, ht⟩ := (hw (Fin.last m) 0).exists_nat_pow_eq
  obtain ⟨e₄⟩ := nonempty_reducedBlockHomology_cableBlockWord hK' (hfree _) hr w hg t (Fin.last m)
    (by rw [ht]; rfl) (a + ((l + 1 : ℕ) : ℤ)) 0 (b - ((l + 1 : ℕ) : ℤ))
  have hexp : wordExp (word (l + 1) (runPower 0 l (l + 1))) = ((l + 1 : ℕ) : ℤ) * l := by
    rw [wordExp_word_eq_sum hg]
    simp [runPower, risingNat, List.map_flatten, List.map_map, Function.comp_def]
  rw [hexp, show a + ((l + 1 : ℕ) : ℤ) + ((l + 1 : ℕ) : ℤ) * l = a + ((l + 1 : ℕ) : ℤ) ^ 2 by
      push_cast; ring,
    show b - ((l + 1 : ℕ) : ℤ) - ((l + 1 : ℕ) : ℤ) * l = b - ((l + 1 : ℕ) : ℤ) ^ 2 by
      push_cast; ring] at e₄
  exact ⟨e₀.trans (e₁.trans (e₂.trans (e₃.trans (e₄.trans e₅))))⟩

/-- The stabilisation does not change the monomial of a class. -/
theorem colouredMonomial_stabilisation {n : ℕ} (e : ℤ) (r : ℕ) (a b : ℤ) :
    colouredMonomial (n + 1) (e + 1) r a 0 b =
      colouredMonomial n e r (a + r ^ 2) 0 (b - r ^ 2) := by
  simp only [colouredMonomial]
  push_cast
  ring_nf

end FoamCat
