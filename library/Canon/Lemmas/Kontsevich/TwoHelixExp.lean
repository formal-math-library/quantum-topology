/-
The Kontsevich integral of the twist of two strands in every degree: the exponential of the
chord between the strands.
-/
import Canon.Lemmas.Kontsevich.PlanarStrandsProduct
import Canon.Lemmas.Kontsevich.LevelSimplex

/-!
# The Kontsevich integral of the twist of two strands

The two strands of `TangleB.twoHelix` turn about each other through the angle `a` while they
descend.  At every level there is one chord, its form is the constant `-(a i / h) dt`, and the
diagram of `d` chords at decreasing levels is the `d`-th power of the chord `t` between the
strands for the product of stacking.  The simplex of the decreasing sequences of `d` levels has
the volume `h ^ d / d!`, so the term of degree `d` of the Kontsevich integral is
`(-a / (2π)) ^ d / d! · t ^ d`: the integral is `exp (-(a / (2π)) t)`, in every degree.

## Main results

* `Kontsevich.stringLinkIntegral.ofFeet_chordsWord_snoc`: a diagram of chords times one more
  chord.
* `Kontsevich.stringLinkIntegral.ofFeet_chordsWord_const`: the diagram of `d` parallel chords
  is the `d`-th power of the chord.
* `Kontsevich.stringLinkIntegral.coefficient_twoHelix`: the coefficients of the twist in every
  degree.
* `Kontsevich.stringLinkIntegral.term_twoHelix`: the term of degree `d` of the integral of the
  twist.
-/

open Set MeasureTheory

noncomputable section

namespace Kontsevich

namespace stringLinkIntegral

open TangleB Jacobi

variable {n d : ℕ}

/-! ### One more chord -/

/-- The feet of `d + 1` chords: the feet of the first `d` chords, then the two feet of the last
chord. -/
theorem feetList_succ (d : ℕ) :
    feetList (d + 1) = (feetList d).map (Prod.map Fin.castSucc id) ++
      [(Fin.last d, false), (Fin.last d, true)] := by
  unfold feetList
  rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map, List.map_flatMap]
  simp

/-- The words of the diagram of a sequence of chords followed by one more chord: on every
strand, the feet of the sequence and then the feet of the last chord. -/
theorem chordsWord_snoc (c : Fin d → Fin n × Fin n) (a : Fin n × Fin n) (k : Fin n) :
    chordsWord (Fin.snoc c a : Fin (d + 1) → Fin n × Fin n) k =
      (chordsWord c k).map (Prod.map Fin.castSucc id) ++
        (chordsWord ![a] k).map (Prod.map (fun _ => Fin.last d) id) := by
  have h1 : feetList 1 = [(0, false), (0, true)] := by decide
  unfold chordsWord
  rw [feetList_succ, List.filter_append, List.filter_map, h1]
  congr 1
  · congr 1
    refine List.filter_congr fun f _ => ?_
    rcases f with ⟨j, b⟩
    cases b <;> simp [footStrand] <;> rfl
  · by_cases e1 : a.1 = k <;> by_cases e2 : a.2 = k <;> simp [footStrand, e1, e2]

/-- **A diagram of chords times one more chord.**  For the product of stacking, the diagram of
a sequence of chords times a chord is the diagram of the sequence followed by that chord. -/
theorem ofFeet_chordsWord_snoc {c : Fin d → Fin n × Fin n} {a : Fin n × Fin n}
    (hc : ∀ j, (c j).1 ≠ (c j).2) (ha : a.1 ≠ a.2) :
    ofFeet (chordsWord c) * ofFeet (chordsWord ![a]) =
      ofFeet (chordsWord (Fin.snoc c a : Fin (d + 1) → Fin n × Fin n)) := by
  have hC : IsFeetCode (chordsWord c) := isFeetCode_chordsWord hc
  have hA : IsFeetCode (chordsWord ![a]) := isFeetCode_chordsWord fun j => by
    fin_cases j
    exact ha
  have hCA : IsFeetCode (chordsWord (Fin.snoc c a : Fin (d + 1) → Fin n × Fin n)) :=
    isFeetCode_chordsWord fun j => by
      induction j using Fin.lastCases with
      | last => simpa using ha
      | cast j => simpa using hc j
  unfold ofFeet
  rw [dif_pos hC, dif_pos hA, dif_pos hCA]
  change TangleSpace.stack ℂ _ (fun _ => Or.inl rfl) (TangleSpace.of ℂ _ _)
    (TangleSpace.of ℂ _ _) = _
  rw [TangleSpace.stack_of_of]
  refine TangleSpace.of_iso (TangleDiagram.Iso.symm ?_)
  let g : (Fin d × Bool) ⊕ (Fin 1 × Bool) ≃ Fin (d + 1) × Bool :=
    { toFun := Sum.elim (Prod.map Fin.castSucc id) (Prod.map (fun _ => Fin.last d) id)
      invFun := fun q => Fin.lastCases (Sum.inr (0, q.2)) (fun j => Sum.inl (j, q.2)) q.1
      left_inv := by
        rintro (⟨j, b⟩ | ⟨j, b⟩)
        · simp
        · simp [Subsingleton.elim j 0]
      right_inv := by
        rintro ⟨j, b⟩
        induction j using Fin.lastCases <;> simp }
  have f : Fin 0 ⊕ Fin 0 ≃ Fin 0 := Equiv.equivOfIsEmpty _ _
  refine TangleDiagram.Iso.of_pair (κ := fun _ : Fin n => SiteKind.interval)
    (D := (feetDiagram _ hC).stack (feetDiagram _ hA)) (E := feetDiagram _ hCA) f g
    (fun x => ?_) (fun s => ?_)
  · rcases x with ⟨v, _⟩ | l
    · rcases v with v | v <;> exact v.elim0
    · rcases l with ⟨j, b⟩ | ⟨j, b⟩ <;> cases b <;> rfl
  · refine SiteKind.SameLegs.of_eq _ ?_
    change chordsWord (Fin.snoc c a : Fin (d + 1) → Fin n × Fin n) s =
      ((chordsWord c s).map Sum.inl ++ (chordsWord ![a] s).map Sum.inr).map g
    rw [chordsWord_snoc, List.map_append, List.map_map, List.map_map]
    rfl

/-- **Parallel chords are a power of the chord.**  For the product of stacking, the diagram of
`d` chords between the same two strands is the `d`-th power of the chord between them. -/
theorem ofFeet_chordsWord_const {a : Fin n × Fin n} (ha : a.1 ≠ a.2) (d : ℕ) :
    ofFeet (chordsWord fun _ : Fin d => a) = ofFeet (chordsWord ![a]) ^ d := by
  induction d with
  | zero => rw [pow_zero, ofFeet_degree_zero]
  | succ d ih =>
    rw [pow_succ, ← ih, ofFeet_chordsWord_snoc (fun _ => ha) ha]
    congr 2
    funext j
    induction j using Fin.lastCases <;> simp

/-! ### The twist of two strands -/

variable (h : ℝ) (hh : 0 < h) (a : ℝ) (ha : Real.sin a = 0)

/-- The decreasing sequences of regular levels of the twist. -/
theorem levels_twoHelix (d : ℕ) :
    {τ : Fin d → ℝ | StrictAnti τ ∧ ∀ j, IsRegularLevel (twoHelix h hh a ha) (τ j)} =
      levelSimplex d h := by
  ext τ
  simp only [Set.mem_ofPred_eq, isRegularLevel_twoHelix, levelSimplex]

/-- **The pairings of the twist.**  At decreasing levels of the twist of two strands there is
one pairing, the chords between the two strands at these levels, and its diagram is the diagram
of `d` parallel chords. -/
theorem pairing_twoHelix_iff {τ : Fin d → ℝ} (hτ : τ ∈ levelSimplex d h)
    (W : Fin 2 → List (Fin d × Bool)) (P : Fin d → (Fin 2 × ℝ) × (Fin 2 × ℝ)) :
    ((∀ j, IsChord (twoHelix h hh a ha) (τ j) (P j)) ∧ IsFeetOf P W) ↔
      W = chordsWord (fun _ : Fin d => ((0 : Fin 2), (1 : Fin 2))) ∧
        P = fun j => ((0, 1 - τ j / h), (1, 1 - τ j / h)) := by
  have hs : StrictMono fun j => 1 - τ j / h := fun i j hij => by
    have := div_lt_div_of_pos_right (hτ.1 hij) hh
    linarith
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hchord : ∀ (τ' : ℝ) (q : (Fin 2 × ℝ) × (Fin 2 × ℝ)),
      IsChord (twoHelix h hh a ha) τ' q ↔
        τ' ∈ Icc (0 : ℝ) h ∧ q = ((0, 1 - τ' / h), (1, 1 - τ' / h)) := fun τ' q =>
    TangleB.twoHelix_chord_iff h hh a ha τ' q
  constructor
  · rintro ⟨hc, hf⟩
    have hP : P = fun j => ((0, 1 - τ j / h), (1, 1 - τ j / h)) :=
      funext fun j => ((hchord _ _).1 (hc j)).2
    subst hP
    exact ⟨(isFeetOf_iff_eq_chordsWord hs (fun j => ⟨rfl, rfl⟩) (fun _ => h01) W).1 hf, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨fun j => (hchord _ _).2 ⟨⟨(hτ.2 j).1.le, (hτ.2 j).2.le⟩, rfl⟩,
      (isFeetOf_iff_eq_chordsWord hs (fun j => ⟨rfl, rfl⟩) (fun _ => h01) _).2 rfl⟩

/-- **The coefficients of the twist in every degree.**  In degree `d` the diagram of `d`
parallel chords between the two strands of the twist through the angle `a` has the coefficient
`(-a / (2π)) ^ d / d!`: the `d`-th power of the form `-(a i / h)` of a chord, times the volume
`h ^ d / d!` of the simplex of levels, times `(2πi)^(-d)`.  Every other diagram has the
coefficient zero. -/
theorem coefficient_twoHelix (d : ℕ) (W : Fin 2 → List (Fin d × Bool)) :
    coefficient (twoHelix h hh a ha) d W =
      if W = chordsWord (fun _ : Fin d => ((0 : Fin 2), (1 : Fin 2))) then
        (-(a : ℂ) / (2 * (Real.pi : ℂ))) ^ d / (d.factorial : ℂ) else 0 := by
  unfold coefficient
  rw [levels_twoHelix]
  by_cases hW : W = chordsWord (fun _ : Fin d => ((0 : Fin 2), (1 : Fin 2)))
  · have hint : ∀ τ ∈ levelSimplex d h,
        (∑ᶠ P ∈ {P : Fin d → (Fin 2 × ℝ) × (Fin 2 × ℝ) |
            (∀ j, IsChord (twoHelix h hh a ha) (τ j) (P j)) ∧ IsFeetOf P W},
          ∏ j, (sign (twoHelix h hh a ha) (P j).1 * sign (twoHelix h hh a ha) (P j).2 *
            chordForm (twoHelix h hh a ha) (P j))) =
          (-((a : ℂ) * Complex.I) / (h : ℂ)) ^ d := by
      intro τ hτ
      have hset : {P : Fin d → (Fin 2 × ℝ) × (Fin 2 × ℝ) |
          (∀ j, IsChord (twoHelix h hh a ha) (τ j) (P j)) ∧ IsFeetOf P W} =
          {fun j => ((0, 1 - τ j / h), (1, 1 - τ j / h))} := by
        ext P
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff,
          pairing_twoHelix_iff h hh a ha hτ, hW, true_and]
      rw [hset, finsum_mem_singleton]
      simp only [sign_twoHelix, chordForm_twoHelix, neg_mul_neg, one_mul, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    have hne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hval : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((h : ℂ) * (-((a : ℂ) * Complex.I) / h)) =
        -(a : ℂ) / (2 * (Real.pi : ℂ)) := by
      field_simp
    rw [if_pos hW, setIntegral_congr_fun (measurableSet_levelSimplex d h) hint,
      setIntegral_levelSimplex_const d hh.le, ← hval, mul_pow, mul_pow]
    push_cast
    ring
  · rw [if_neg hW, setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
    intro τ hτ
    have hset : {P : Fin d → (Fin 2 × ℝ) × (Fin 2 × ℝ) |
        (∀ j, IsChord (twoHelix h hh a ha) (τ j) (P j)) ∧ IsFeetOf P W} = ∅ := by
      ext P
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        pairing_twoHelix_iff h hh a ha hτ, hW, false_and]
    rw [hset, finsum_mem_empty]

/-- **The Kontsevich integral of the twist of two strands is an exponential.**  For every `d`
the term of degree `d` of the Kontsevich integral of the twist through the angle `a` is
`(-a / (2π)) ^ d / d!` times the `d`-th power, for the product of stacking, of the chord `t`
between the two strands: the integral is `exp (-(a / (2π)) t)`. -/
theorem term_twoHelix (d : ℕ) :
    term (twoHelix h hh a ha) 0 d =
      ((-(a : ℂ) / (2 * (Real.pi : ℂ))) ^ d / (d.factorial : ℂ)) •
        ofFeet (![[(0, false)], [(0, true)]] : Fin 2 → List (Fin 1 × Bool)) ^ d := by
  have hword : chordsWord ![((0 : Fin 2), (1 : Fin 2))] = ![[(0, false)], [(0, true)]] := by
    decide
  have h01 : ((0 : Fin 2), (1 : Fin 2)).1 ≠ ((0 : Fin 2), (1 : Fin 2)).2 := by decide
  rw [term_eq_unframedTerm (numMaxima_twoHelix h hh a ha),
    unframedTerm_eq_single (chordsWord fun _ : Fin d => ((0 : Fin 2), (1 : Fin 2)))
      fun W hW => by rw [coefficient_twoHelix, if_neg hW],
    coefficient_twoHelix, if_pos rfl,
    deframed_of_selfChords_eq_empty (selfChords_chordsWord fun _ => h01),
    ofFeet_chordsWord_const h01, hword]

end stringLinkIntegral

end Kontsevich

end
