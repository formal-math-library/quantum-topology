import Canon.Lemmas.FoamCategories.KRSS.ZeroRow
import Canon.Lemmas.FoamCategories.KRSS.CableBraid
import Canon.Lemmas.FoamCategories.KRSS.SymmetrizerStep
import Canon.Lemmas.Soergel.Symmetrizer.HMWords

/-!
# The positive curl

The crossing of two cables whose first carries a symmetrizer, closed on the strands of the second
cable, is in Hochschild degree zero the symmetrizer moved: the strands close one after the other
by the second Markov move, and the symmetrizer absorbs what remains of each. So the unknot drawn
as the closure of the positive crossing of two strands has in every colour one class there, of
monomial one.

## Main results

* `FoamCat.htpyEquiv_kerLast_cableCrossing`: closing one strand of the second cable.
* `FoamCat.finrank_reducedBlockHomology_curl`: the class of the stabilised unknot.
* `FoamCat.colouredMonomial_curl`: its monomial is one.
-/

noncomputable section

namespace FoamCat

open Soergel Soergel.BimoduleComplex Soergel.Symmetrizer KnotsQuivers Garside Braid

variable {k : Type} [CommRing k]

/-- A word of old strands on a complex with a variable added. -/
theorem htpyEquiv_wordTensor_word_extend {n : ℕ} (u : List (ℕ × Bool))
    (hu : ∀ x ∈ u, x.1 + 1 < n) (W : BimoduleComplex k n) :
    HtpyEquiv (wordTensor (word (n + 1) u) W.extend) (wordTensor (word n u) W).extend :=
  (((htpyEquiv_wordTensor W.extend _).trans
    ((htpyEquiv_rouquierEH_word_extend n u hu).tensor (HtpyEquiv.refl _))).trans
      (HtpyEquiv.extend_tensor _ _).symm).trans (htpyEquiv_wordTensor W _).symm.extend

/-- A complex that kills the crossings of its strands still kills them when variables are
added. -/
theorem contractible_soergel_tensor_extendTo {r : ℕ} {L : BimoduleComplex k r}
    (hL : ∀ i : Fin (r - 1), Contractible ((soergel k r i).tensor L)) {N : ℕ} (hN : r ≤ N) :
    ∀ x : Fin (N - 1), x.val + 1 < r →
      Contractible ((soergel k N x).tensor (L.extendTo N)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    intro x _
    rw [extendTo_self]
    exact hL x
  | succ N hN ih =>
    intro x hx
    rw [extendTo_succ L hN]
    exact contractible_soergel_tensor_extend (⟨x.val, by omega⟩ : Fin (N - 1)) (ih _ hx)

/-- The crossing of a cable that carries `L` with a cable of `t` strands. -/
def cableCrossing {l : ℕ} (L : BimoduleComplex k (l + 1)) (t : ℕ) :
    BimoduleComplex k (l + t + 1) :=
  wordTensor (word (l + t + 1) (blockCrossingWord 0 (l + 1) t)) (L.extendTo (l + t + 1))

/-- Closing the last strand of the second cable moves the complex by `(-(l + 1), l + 1)`. -/
theorem htpyEquiv_kerLast_cableCrossing {l : ℕ} {L : BimoduleComplex k (l + 1)}
    (hL : ∀ i : Fin (l + 1 - 1), Contractible ((soergel k (l + 1) i).tensor L)) (t : ℕ) :
    HtpyEquiv (cableCrossing L (t + 1)).kerLast
      ((cableCrossing L t).shift (-((l : ℤ) + 1)) ((l : ℤ) + 1)) := by
  set X := L.extendTo (l + t + 1) with hX
  have hext : L.extendTo (l + (t + 1) + 1) = X.extend := extendTo_succ L (by omega)
  rw [cableCrossing, hext]
  have hword : BraidGroup.mk (l + t + 2) (FreeGroup.mk
      (word (l + t + 2) (blockCrossingWord 0 (l + 1) (t + 1)))) =
        BraidGroup.mk (l + t + 2) (FreeGroup.mk
          (word (l + t + 2) (risingNat t (l + 1) true ++ blockCrossingWord 0 (l + 1) t))) := by
    refine mk_word_eq_of_evalWord_eq ?_
    rw [evalWord_append, evalWord_risingNat_true,
      (artinFamily_σNat _).evalWord_blockCrossingWord_succ_right (by omega), Nat.zero_add]
  refine (htpyEquiv_kerLast (htpyEquiv_wordTensor_of_mk_eq X.extend hword)).trans ?_
  rw [word_append, wordTensor_append, word_risingNat, rising_succ _ _ _ _ (by omega),
    wordTensor_append, ← word_risingNat]
  refine (htpyEquiv_kerLast_wordTensor (n := l + t + 1) _ (fun x hx => ?_) _).trans ?_
  · simp only [risingNat, List.mem_map, List.mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    omega
  have hin : HtpyEquiv (wordTensor (word (l + t + 2) (blockCrossingWord 0 (l + 1) t)) X.extend)
      (cableCrossing L t).extend :=
    htpyEquiv_wordTensor_word_extend _ (fun x hx => by
      have := (mem_blockCrossingWord hx).2.1
      omega) X
  have htop : HtpyEquiv ((letterEH k (l + t + 2) (lastCrossing (l + t), true)).tensor
      (wordTensor (word (l + t + 2) (blockCrossingWord 0 (l + 1) t)) X.extend)).kerLast
      ((cableCrossing L t).shift (-1) 1) :=
    ((htpyEquiv_kerLast ((HtpyEquiv.refl _).tensor hin)).trans
      (htpyEquiv_kerLast (positiveEH_tensor k (l + t + 2) (lastCrossing (l + t)) _))).trans
        (HtpyEquiv.kerLast_Fp_extend _)
  have hlast : (⟨t + l, by omega⟩ : Fin (l + t + 2 - 1)) = lastCrossing (l + t) :=
    Fin.ext (Nat.add_comm t l)
  refine (HtpyEquiv.wordTensor _ (by rw [hlast]; exact htop)).trans ?_
  refine (htpyEquiv_wordTensor_shift _ _ _ _).trans ?_
  have habsorb : HtpyEquiv
      (wordTensor (word (l + t + 1) (risingNat t l true)) (cableCrossing L t))
      ((cableCrossing L t).shift (-(l : ℤ)) l) := by
    rw [cableCrossing, ← wordTensor_append, ← word_append]
    have hmk : BraidGroup.mk (l + t + 1) (FreeGroup.mk (word (l + t + 1)
        (risingNat t l true ++ blockCrossingWord 0 (l + 1) t))) =
          BraidGroup.mk (l + t + 1) (FreeGroup.mk (word (l + t + 1)
            (blockCrossingWord 0 (l + 1) t ++ risingNat 0 l true))) := by
      refine mk_word_eq_of_evalWord_eq ?_
      rw [evalWord_append, evalWord_append, evalWord_risingNat_true, evalWord_risingNat_true,
        evalWord_blockCrossingWord_zero, ascRun_eq_ascProd_shift, ascRun_eq_ascProd_shift,
        (BraidGroup.σNat_rel _).ascProd_mul_blockProd (Nat.lt_succ_self l) (by omega)]
      exact congrArg (fun s => _ * ascProd s l) (funext fun i => by simp)
    refine (htpyEquiv_wordTensor_of_mk_eq X hmk).trans ?_
    rw [word_append, wordTensor_append, word_risingNat]
    refine (Soergel.HtpyEquiv.wordTensor _ (htpyEquiv_wordTensor_of_contractible ?_)).trans ?_
    · intro x hx
      refine contractible_soergel_tensor_extendTo hL (by omega) x.1 ?_
      obtain ⟨j, hj, rfl⟩ : ∃ j < l, x.1.val = j := by
        simp only [← word_risingNat, Symmetrizer.word, risingNat, List.mem_filterMap, List.mem_map,
          List.mem_range] at hx
        obtain ⟨_, ⟨j, hj, rfl⟩, hx⟩ := hx
        split at hx
        · cases hx
          exact ⟨j, hj, (Nat.zero_add j)⟩
        · cases hx
      omega
    · rw [wordExp_rising _ _ _ _ (by omega), if_pos rfl]
      exact htpyEquiv_wordTensor_shift _ _ _ _
  exact (habsorb.shift _ _).trans (HtpyEquiv.shift_shift _ _ _ _ _ (by ring) (by ring))

/-- In Hochschild degree zero the crossing of a cable that carries `L` with a cable of `t`
strands has the reduced homology of `L` moved by `(-(l + 1) t, (l + 1) t)`. -/
theorem nonempty_reducedBlockHomology_cableCrossing_equiv {l : ℕ} {L : BimoduleComplex k (l + 1)}
    (hL : ∀ i : Fin (l + 1 - 1), Contractible ((soergel k (l + 1) i).tensor L)) :
    ∀ (t : ℕ) (a b : ℤ),
      Nonempty (ReducedBlockHomology (cableCrossing L t) (l + 1) a 0 b ≃ₗ[k]
        ReducedBlockHomology L (l + 1) (a + ((l + 1) * t : ℕ)) 0 (b - ((l + 1) * t : ℕ)))
  | 0, a, b => by
    have e : cableCrossing L 0 = L := by
      change wordTensor (word (l + 1) (blockCrossingWord 0 (l + 1) 0)) (L.extendTo (l + 1)) = L
      rw [blockCrossingWord_zero_right, word_nil, extendTo_self]
      rfl
    change Nonempty (ReducedBlockHomology (cableCrossing L 0 : BimoduleComplex k (l + 1)) (l + 1)
      a 0 b ≃ₗ[k] _)
    rw [e]
    rw [show a + (((l + 1) * 0 : ℕ) : ℤ) = a by simp, show b - (((l + 1) * 0 : ℕ) : ℤ) = b by simp]
    exact ⟨LinearEquiv.refl _ _⟩
  | t + 1, a, b => by
    obtain ⟨e₁⟩ := nonempty_reducedBlockHomology_equiv (htpyEquiv_kerLast_cableCrossing hL t)
      (l + t + 1) a 0 b
    obtain ⟨e₂⟩ := nonempty_reducedBlockHomology_cableCrossing_equiv hL t
      (a - -((l : ℤ) + 1)) (b - ((l : ℤ) + 1))
    have ha : a - -((l : ℤ) + 1) + (((l + 1) * t : ℕ) : ℤ) =
        a + (((l + 1) * (t + 1) : ℕ) : ℤ) := by
      push_cast
      ring
    have hb : b - ((l : ℤ) + 1) - (((l + 1) * t : ℕ) : ℤ) =
        b - (((l + 1) * (t + 1) : ℕ) : ℤ) := by
      push_cast
      ring
    let e₀ : ReducedBlockHomology (cableCrossing L (t + 1)) (l + 1) a 0 b ≃ₗ[k]
        ReducedBlockHomology (cableCrossing L t) (l + 1) (a - -((l : ℤ) + 1)) 0
          (b - ((l : ℤ) + 1)) :=
      ((((zeroRowEquiv (cableCrossing L (t + 1)) (l + 1) (l + t + 2) a b).trans
        (kerLastBlockEquiv (cableCrossing L (t + 1)) a 0 b).symm).trans e₁).trans
          (reducedBlockHomologyShiftEquiv (l + t + 1) _ _ _ a 0 b)).trans
            (zeroRowEquiv _ (l + t + 1) (l + 1) _ _)
    rw [← ha, ← hb]
    exact ⟨e₀.trans e₂⟩

/-- The crossing of the two cables, written as a word on any name of the number of strands. -/
theorem nonempty_reducedBlockHomology_word_blockCrossing_equiv {l : ℕ}
    {L : BimoduleComplex k (l + 1)}
    (hL : ∀ i : Fin (l + 1 - 1), Contractible ((soergel k (l + 1) i).tensor L)) (t : ℕ)
    (a b : ℤ) : ∀ N : ℕ, N = l + t + 1 → Nonempty (ReducedBlockHomology
      ((rouquierEH k N (word N (blockCrossingWord 0 (l + 1) t))).tensor (L.extendTo N))
        (l + 1) a 0 b ≃ₗ[k]
      ReducedBlockHomology L (l + 1) (a + ((l + 1) * t : ℕ)) 0 (b - ((l + 1) * t : ℕ))) := by
  rintro N rfl
  obtain ⟨e₁⟩ := nonempty_reducedBlockHomology_equiv
    (htpyEquiv_wordTensor (L.extendTo (l + t + 1)) _).symm (l + 1) a 0 b
  obtain ⟨e₂⟩ := nonempty_reducedBlockHomology_cableCrossing_equiv hL t a b
  exact ⟨e₁.trans e₂⟩

/-- The cable of the single positive crossing is the crossing of two cables. -/
theorem mk_cableWord_curl (r : ℕ) :
    BraidGroup.mk (2 * r) (FreeGroup.mk
        (cableWord r ([(0, true)] : List (Fin (2 - 1) × Bool)))) =
      BraidGroup.mk (2 * r) (FreeGroup.mk (word (2 * r) (blockCrossingWord 0 r r))) := by
  rw [show cableWord r ([(0, true)] : List (Fin (2 - 1) × Bool)) = cableLetter r 2 0 by
      simp [cableWord],
    mk_cableLetter, mk_word, evalWord_blockCrossingWord_zero, ArtinFamily.cableGen_def]
  exact congrArg (fun s => ArtinFamily.blockProd s r r) (funext fun i => by simp)

/-- The unknot, as the closure of the positive crossing of two strands, has in every colour `r`
and for every family of symmetrizers, in Hochschild degree zero, one class, in degree
`(-r (2 r - 1), 0, r (2 r - 1))`. -/
theorem finrank_reducedBlockHomology_curl {K : (l : ℕ) → BimoduleComplex ℚ l}
    (hK : IsSymmetrizerFamily K) {r : ℕ} (hr : 1 ≤ r) (a b : ℤ) :
    Module.finrank ℚ (ReducedBlockHomology (colouredComplex K r
        ([(0, true)] : List (Fin (2 - 1) × Bool))) r a 0 b) =
      if a = -((r : ℤ) * (2 * r - 1)) ∧ b = (r : ℤ) * (2 * r - 1) then 1 else 0 := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨e₁⟩ := nonempty_reducedBlockHomology_equiv
    ((rouquierEH_htpyEquiv_of_mk_eq ℚ _ _ _ (mk_cableWord_curl (l + 1))).tensor
      (HtpyEquiv.refl ((K (l + 1)).extendTo (2 * (l + 1))))) (l + 1) a 0 b
  obtain ⟨e₂⟩ := nonempty_reducedBlockHomology_word_blockCrossing_equiv
    (L := K (l + 1)) (fun i => (hK.2.1 (l + 1) i).1) (l + 1) a b (2 * (l + 1)) (by omega)
  obtain ⟨e₃⟩ := nonempty_reducedBlockHomology_symmetrizer_equiv hK l
    (a + ((l + 1) * (l + 1) : ℕ)) 0 (b - ((l + 1) * (l + 1) : ℕ))
  obtain ⟨e₄⟩ := nonempty_regularBlock_equiv (k := ℚ)
    (a + ((l + 1) * (l + 1) : ℕ) + ((l + 1) * l : ℕ)) 0
    (b - ((l + 1) * (l + 1) : ℕ) - ((l + 1) * l : ℕ))
  set p : ℤ := a + ((l + 1) * (l + 1) : ℕ) + ((l + 1) * l : ℕ) with hp
  set q : ℤ := b - ((l + 1) * (l + 1) : ℕ) - ((l + 1) * l : ℕ) with hq
  have hiff : (p = 0 ∧ (0 : ℤ) = 0 ∧ q = 0) ↔
      a = -((((l + 1 : ℕ) : ℤ)) * (2 * ((l + 1 : ℕ) : ℤ) - 1)) ∧
        b = ((l + 1 : ℕ) : ℤ) * (2 * ((l + 1 : ℕ) : ℤ) - 1) := by
    rw [hp, hq]
    push_cast
    constructor
    · rintro ⟨ha, -, hb⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨ha, hb⟩
      exact ⟨by linarith, trivial, by linarith⟩
  refine ((((e₁.trans e₂).trans e₃).trans e₄).finrank_eq).trans ?_
  by_cases h : p = 0 ∧ (0 : ℤ) = 0 ∧ q = 0
  · exact ((LinearEquiv.ofEq _ _ (if_pos h)).finrank_eq.trans (finrank_top ℚ ℚ)).trans
      ((Module.finrank_self ℚ).trans (if_pos (hiff.mp h)).symm)
  · exact ((LinearEquiv.ofEq _ _ (if_neg h)).finrank_eq.trans (finrank_bot ℚ ℚ)).trans
      (if_neg (mt hiff.mpr h)).symm

/-- The class of the stabilised unknot gives the monomial one: with the normalisation the curl
does not count. -/
theorem colouredMonomial_curl (r : ℕ) :
    colouredMonomial 2 1 r (-((r : ℤ) * (2 * r - 1))) 0 ((r : ℤ) * (2 * r - 1)) = 1 := by
  rw [colouredMonomial, show (r : ℤ) * (((2 : ℕ) : ℤ) - 1) - r * 1 - 2 * 0 = 0 by push_cast; ring,
    show -(-((r : ℤ) * (2 * r - 1)) + 2 * 0 + r * (((2 : ℕ) : ℤ) - 1) + r * (r - 1) * (1 + 1)) = 0
      by push_cast; ring,
    show -((r : ℤ) * (2 * r - 1)) + 0 + (r : ℤ) * (2 * r - 1) + r * (((2 : ℕ) : ℤ) - 1 - 1) = 0
      by push_cast; ring]
  simp

end FoamCat
