/-
Split and merge of adjacent equal letters in the frames of resolutions.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidBigonLevels
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidBigonSurfaces
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidBigonWeights
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidPrefixLevel
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylFunctorSteps

/-!
# Split and merge in the frames of resolutions

Two thick edges of one letter that follow one another are the two rows of a bigon whose last row
may be smoothed.  The split and merge foams of the bigon have weight degree `-1`, and where their
colour matrices times the gauges have the values of a split or merge, they realise the maps
`splitMap` and `mergeMap` below the letters above the bigon.

* `GlFoam.BraidDrawing.exists_bigon`: every such pair of letters is a bigon of some resolutions.
* `GlFoam.BraidDrawing.IsBigon.hasWeightDegree_splitFoam`,
  `GlFoam.BraidDrawing.IsBigon.hasWeightDegree_mergeFoam`: the degrees.
* `GlFoam.BraidDrawing.IsBigon.isRealised_split`, `GlFoam.BraidDrawing.IsBigon.isRealised_merge`:
  the maps realised by the two foams, from their matrices at the gauges.
* `GlFoam.BraidDrawing.hasRealisation_split`, `GlFoam.BraidDrawing.hasRealisation_merge`: split
  and merge below any letters.
-/

open MvPolynomial

namespace GlFoam

set_option maxSynthPendingDepth 3

-- the rational structure of the rational functions with which rows are defined
attribute [local instance 2000] OreLocalization.instAlgebra

namespace Vinyl

/-- Splitting lowers the degree by one. -/
theorem split_mem_homogeneousPart {k a : ℕ} (h : a + 1 < k) (v : List ℕ) {d : ℤ}
    {x : bottSamelson k (a :: v)} (hx : x ∈ homogeneousPart (a :: v) d) :
    (consEquiv₂ v h h).symm.toLinearMap.comp
        ((splitMap _ _ _ (letter_ne h)).comp (consEquiv v h).toLinearMap) x ∈
      homogeneousPart (a :: a :: v) (d + -1) := by
  refine (mem_homogeneousPart_cons₂ h h).2 ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  exact sub_eq_add_neg d 1 ▸ splitMap_mem_thickPart (letter_ne h)
    (mem_thickPart.2 ((mem_homogeneousPart_cons h).1 hx))

/-- Merging lowers the degree by one. -/
theorem merge_mem_homogeneousPart {k a : ℕ} (h : a + 1 < k) (v : List ℕ) {d : ℤ}
    {x : bottSamelson k (a :: a :: v)} (hx : x ∈ homogeneousPart (a :: a :: v) d) :
    (consEquiv v h).symm.toLinearMap.comp
        ((mergeMap _ _ _ (letter_ne h)).comp (consEquiv₂ v h h).toLinearMap) x ∈
      homogeneousPart (a :: v) (d + -1) := by
  refine (mem_homogeneousPart_cons h).2 ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  exact mem_thickPart.1 (sub_eq_add_neg d 1 ▸ mergeMap_mem_thickPart (letter_ne h)
    ((mem_homogeneousPart_cons₂ h h).1 hx))

end Vinyl

namespace BraidDrawing

open Vinyl

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {N : ℕ} {c c' : Fin w.length}
  {r r' : (diagram w).State}

/-- **Adjacent equal letters make a bigon.** -/
theorem exists_bigon {u v : List ℕ} {a : ℕ}
    (hw : ∀ x ∈ u ++ a :: a :: v, x + 1 < m) :
    ∃ (w : List (Fin (m - 1) × Bool)) (r r' : (diagram w).State) (c c' : Fin w.length),
      IsBigon w r r' c c' ∧ c'.1 = c.1 + 1 ∧ (w.get c).1.1 = a ∧
        wideWord w r' = u ++ a :: a :: v ∧
          (((List.finRange w.length).take c).filter (wide w r)).length = u.length := by
  let w : List (Fin (m - 1) × Bool) :=
    (u ++ a :: a :: v).pmap (fun x hx => (⟨x, hx⟩, true))
      fun x hx => Nat.lt_sub_of_add_lt (hw x hx)
  have hlen : w.length = u.length + (v.length + 2) := by simp [w]
  have hget : ∀ (i : ℕ) (hi : i < w.length), w[i].1.1 =
      (u ++ a :: a :: v)[i]'(by simp [hlen] at hi ⊢; omega) := fun i hi => by
    simp only [w, List.getElem_pmap]
  let c : Fin w.length := ⟨u.length, by omega⟩
  let c' : Fin w.length := ⟨u.length + 1, by omega⟩
  have hr : ∀ ε : Fin w.length → Bool, wide w ((stateEquiv w).symm ε) = ε :=
    fun ε => (stateEquiv w).apply_symm_apply ε
  have hc : (w.get c).1.1 = a := by
    rw [List.get_eq_getElem, hget]
    simp [c]
  have hc' : (w.get c').1.1 = a := by
    rw [List.get_eq_getElem, hget]
    simp [c']
  refine ⟨w, (stateEquiv w).symm fun d => decide (d ≠ c'), (stateEquiv w).symm fun _ => true,
    c, c', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, hc, ?_, ?_⟩
  · simp [c, c', Fin.lt_def]
  · simp only [lo, hc, hc']
  · simp only [hi, hc, hc']
  · simp [hr, c, c', Fin.ext_iff]
  · simp [hr]
  · simp [hr]
  · intro d hd
    exact Fin.ext (by simp [stateEquiv, hd])
  · intro d h₁ h₂
    exact absurd (Fin.lt_def.1 h₂) (by simp [c, c', Fin.lt_def] at h₁ ⊢; omega)
  · rw [wideWord, presentLetters, hr, List.filter_true, ← List.ofFn_eq_map]
    refine List.ext_getElem (by simp [hlen]; omega) fun i h₁ h₂ => ?_
    simp only [List.getElem_ofFn, List.get_eq_getElem, hget]
  · rw [hr, List.filter_eq_self.2 fun d hd => ?_, List.length_take, List.length_finRange]
    · simp [c, hlen]
    · obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 hd
      simp [c', Fin.ext_iff]
      simp [c] at hi
      omega

namespace IsBigon

variable (h : IsBigon w r r' c c')

include h

open Classical in
/-- The Euler characteristics of the two colours of a bigon sum to one. -/
theorem sum_pair_indicator (a : LevelColouring w N r) :
    ∑ p ∈ pigmentPairs N, (if p.1 = a.1 c.succ (lo w c) ∧ p.2 = a.1 c.succ (hi w c) ∨
      p.1 = a.1 c.succ (hi w c) ∧ p.2 = a.1 c.succ (lo w c) then 1 else 0 : ℤ) = 1 := by
  have hne := h.ne_colours (.inl rfl) a
  rw [Finset.sum_boole]
  norm_cast
  rw [Finset.card_eq_one]
  generalize a.1 c.succ (lo w c) = x, a.1 c.succ (hi w c) = y at hne
  refine ⟨(min x y, max x y), Finset.ext fun p => ?_⟩
  obtain ⟨p, q⟩ := p
  simp only [pigmentPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Prod.mk.injEq]
  constructor
  · rintro ⟨hlt, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp [hlt.le]
  · rintro ⟨rfl, rfl⟩
    rcases hne.lt_or_gt with hxy | hxy <;> simp [hxy, hxy.le]

/-- **The split has weight degree `-1`.** -/
theorem hasWeightDegree_splitFoam : SlabFoam.HasWeightDegree N h.splitFoam (-1) := fun y => by
  classical
  obtain ⟨a, s, hb, ht⟩ := h.exists_ends_splitFoam y
  refine ⟨0, ?_, ?_⟩
  · rw [show h.splitFoam.numerator y = 1 from
      h.isPieceStep_move.numerator_stack_eq_one h.isPieceStep_digon_symm y]
    exact isHomogeneous_one _ _
  · rw [Finset.sum_congr rfl fun p hp => (h.eulerChar_splitFoam y hb ht).2 p.1 p.2
      (Finset.mem_filter.1 hp).2.ne, h.sum_pair_indicator a]
    norm_num

/-- **The merge has weight degree `-1`.** -/
theorem hasWeightDegree_mergeFoam : SlabFoam.HasWeightDegree N h.mergeFoam (-1) := fun y => by
  classical
  obtain ⟨a, s, hb, ht⟩ := h.exists_ends_mergeFoam y
  refine ⟨0, ?_, ?_⟩
  · rw [show h.mergeFoam.numerator y = 1 from
      h.isPieceStep_digon.numerator_stack_eq_one h.isPieceStep_move_symm y]
    exact isHomogeneous_one _ _
  · rw [Finset.sum_congr rfl fun p hp => (h.eulerChar_mergeFoam y hb ht).2 p.1 p.2
      (Finset.mem_filter.1 hp).2.ne, h.sum_pair_indicator a]
    norm_num

/-- The choices at the two ends of a bigon, with the level above it and that below its first
row. -/
theorem exists_choices (b : LevelColouring w N r') :
    ∃ (A M B : List ℕ) (eA eM eB : List Bool) (x : Bool),
      wideWord w r = A ++ (w.get c).1.1 :: (M ++ B) ∧
      wideWord w r' = A ++ (w.get c).1.1 :: (M ++ (w.get c).1.1 :: B) ∧
      A.length = (((List.finRange w.length).take c).filter (wide w r)).length ∧
      (c'.1 = c.1 + 1 → M = []) ∧ (∀ x ∈ M, x ≠ (w.get c).1.1) ∧
      eA.length = A.length ∧ eM.length = M.length ∧
      choicesOf (wide w r') b.1 = eA ++ x :: (eM ++ (h.bigonEquiv.symm b).2 :: eB) ∧
      choicesOf (wide w r) (h.bigonEquiv.symm b).1.1 =
        eA ++ xor x (h.bigonEquiv.symm b).2 :: (eM ++ eB) ∧
      bottomLevel A (b.1 0) eA = b.1 c.castSucc ∧
      b.1 c.succ = crossLevel (w.get c).1.1 x (b.1 c.castSucc) ∧
      (h.bigonEquiv.symm b).1.1 0 = b.1 0 := by
  obtain ⟨A, M, B, hA, hr, hr', hAc, hM, hB⟩ := h.exists_rows
  set a := (h.bigonEquiv.symm b).1
  set s := (h.bigonEquiv.symm b).2
  have hb : h.bigonEquiv (a, s) = b := h.bigonEquiv.apply_symm_apply b
  obtain ⟨-, hlast, hfirst⟩ := hb ▸ h.choices_bigon a s
  refine ⟨A.map fun d => (w.get d).1.1, M.map fun d => (w.get d).1.1,
    B.map fun d => (w.get d).1.1, A.map fun d => decide (b.1 d.succ ≠ b.1 d.castSucc),
    M.map fun d => decide (b.1 d.succ ≠ b.1 d.castSucc),
    B.map fun d => decide (b.1 d.succ ≠ b.1 d.castSucc),
    decide (b.1 c.succ ≠ b.1 c.castSucc), ?_, ?_, by simp [hA], ?_, ?_, by simp, by simp, ?_, ?_,
    ?_, ?_, ?_⟩
  · simp [wideWord, presentLetters, hr]
  · simp only [wideWord, presentLetters, hr', List.map_append, List.map_cons, h.letter_eq]
  · intro hadj
    rw [List.map_eq_nil_iff, List.eq_nil_iff_forall_not_mem]
    intro d hd
    obtain ⟨h₁, h₂, -⟩ := hM d hd
    rw [Fin.lt_def] at h₁ h₂
    omega
  · rintro x hx e
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
    rcases h.letter_far (hM d hd).1 (hM d hd).2.1 (hM d hd).2.2 with e' | e' <;> omega
  · simp only [choicesOf, hr', List.map_append, List.map_cons, hlast]
  · have e := fun l hl => hb ▸ h.map_choices_bigon a s (l := l) hl
    simp only [choicesOf, hr, List.map_append, List.map_cons, hfirst]
    rw [e A fun d hd => ⟨(hAc d hd).ne, ((hAc d hd).trans h.lt).ne⟩,
      e M fun d hd => ⟨(hM d hd).1.ne', (hM d hd).2.1.ne⟩,
      e B fun d hd => ⟨(h.lt.trans (hB d hd)).ne', (hB d hd).ne'⟩]
  · have e : A = ((List.finRange w.length).take c).filter (wide w r') := by
      refine hA.trans (List.filter_congr fun d hd => (h.wide_eq fun e => ?_).symm)
      obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.1 hd
      have h₁ : i < c.1 := lt_of_lt_of_le hi (min_le_left _ _)
      have h₂ : c.1 < c'.1 := h.lt
      have h₃ := congrArg Fin.val e
      rw [List.getElem_finRange, Fin.val_cast] at h₃
      exact absurd h₃ (ne_of_lt (h₁.trans h₂))
    rw [e]
    exact bottomLevel_take (wd := wide w r') (pos := fun d => (w.get d).1.1) (a := b.1)
      (letter_lt w)
      (fun d => (isStep_iff w N r' d _ _).2 (b.2.2 d)) c.1 c.isLt.le
  · exact IsStep.eq_crossLevel (pos := fun d => (w.get d).1.1) (wd := wide w r') (c := c)
      (letter_lt w c) h.first' ((isStep_iff w N r' c _ _).2 (b.2.2 c))
  · rw [← hb]
    exact (h.bigonEquiv_zero a s).symm

/-- The colouring with one thick edge is the only one with its top level and choices. -/
theorem eq_iff_choices (b : LevelColouring w N r') (a : LevelColouring w N r) :
    (h.bigonEquiv.symm b).1 = a ↔ (h.bigonEquiv.symm b).1.1 0 = a.1 0 ∧
      choicesOf (wide w r) (h.bigonEquiv.symm b).1.1 = choicesOf (wide w r) a.1 :=
  ⟨fun e => by rw [e]; exact ⟨rfl, rfl⟩,
    fun e => (toChoice_bijective w N r).1 (Subtype.ext (Prod.ext e.1 e.2))⟩

variable {u v : List ℕ} (hadj : c'.1 = c.1 + 1)
  (hr' : wideWord w r' = u ++ (w.get c).1.1 :: (w.get c).1.1 :: v)
  (hu : (((List.finRange w.length).take c).filter (wide w r)).length = u.length)

include hadj hr' hu

/-- The word with the last row smoothed has one letter for the two. -/
theorem wideWord_adjacent : wideWord w r = u ++ (w.get c).1.1 :: v := by
  obtain ⟨A, M, B, hA, hr, hr'', hAc, hM, hB⟩ := h.exists_rows
  obtain rfl : M = [] := List.eq_nil_iff_forall_not_mem.2 fun d hd => by
    obtain ⟨h₁, h₂, -⟩ := hM d hd
    rw [Fin.lt_def] at h₁ h₂
    omega
  simp only [wideWord, presentLetters, hr, hr'', List.nil_append, List.map_append, List.map_cons,
    h.letter_eq] at hr' ⊢
  obtain ⟨rfl, e⟩ := List.append_inj hr' (by simp [hA, hu])
  simp only [List.cons.injEq, true_and] at e
  rw [e]

/-- The choices of adjacent rows. -/
theorem exists_adjacent_choices (b : LevelColouring w N r') :
    ∃ (eA : List Bool) (x : Bool) (eB : List Bool), eA.length = u.length ∧
      choicesOf (wide w r') b.1 = eA ++ x :: (h.bigonEquiv.symm b).2 :: eB ∧
      choicesOf (wide w r) (h.bigonEquiv.symm b).1.1 =
        eA ++ xor x (h.bigonEquiv.symm b).2 :: eB ∧
      bottomLevel u (b.1 0) eA = b.1 c.castSucc ∧
      b.1 c.succ = crossLevel (w.get c).1.1 x (b.1 c.castSucc) ∧
      (h.bigonEquiv.symm b).1.1 0 = b.1 0 := by
  obtain ⟨A, M, B, eA, eM, eB, x, -, e', hA, hM, -, hlA, hlM, hb, ha, hbot, hcross, h0⟩ :=
    h.exists_choices b
  obtain rfl := hM hadj
  obtain rfl := List.length_eq_zero_iff.1 hlM
  obtain ⟨rfl, -⟩ := List.append_inj (e'.symm.trans hr') (hA.trans hu)
  exact ⟨eA, x, eB, hlA, hb, ha, hbot, hcross, h0⟩

open Classical in
/-- **Split.**  A split foam with the entries of a split at the gauges realises it. -/
theorem isRealised_split
    (hmat : ∀ (a : LevelColouring w N r) (b : LevelColouring w N r'),
      colouringGauge a * SlabFoam.colourMatrix N h.splitFoam
          (levelColouringEquiv w N r a).1 (levelColouringEquiv w N r' b).1 =
        colouringGauge b * if (h.bigonEquiv.symm b).1 = a then 1 else 0)
    {g : bottSamelson m (u ++ (w.get c).1.1 :: v) →ₗ[Sides m]
      bottSamelson m (u ++ (w.get c).1.1 :: (w.get c).1.1 :: v)}
    {L : (Fin m → Fin N) → List Bool → List Bool → FractionRing (MvPolynomial (Fin N) ℚ)}
    (hgL : HasLocalMatrix g L)
    (hL : ∀ y e' e t' t, e'.length = u.length → e.length = u.length →
      L y (e' ++ t') (e ++ t) = if e = e' then
        (if t = xor (t'.headD false) (t'.tail.headD false) :: t'.tail.tail then 1 else 0)
      else 0)
    (hdeg : ∀ D, ∀ x ∈ homogeneousPart (u ++ (w.get c).1.1 :: v) D, g x ∈
      homogeneousPart (u ++ (w.get c).1.1 :: (w.get c).1.1 :: v) (D + -1)) :
    (resolutionFrame w N r (h.wideWord_adjacent hadj hr' hu)).rows.IsRealised
      (resolutionFrame w N r' hr').rows g (-1) := by
  refine isRealised_of_colourMatrix _ _ hgL hdeg
    (SlabFoam.isMatrixOfDegree_colourMatrix h.hasWeightDegree_splitFoam
      (resolutionFrame w N r (h.wideWord_adjacent hadj hr' hu)).hasDualFamilies
      (resolutionFrame w N r' hr').hasDualFamilies) fun a b => ?_
  rw [mul_comm, hmat, map_mul]
  obtain ⟨eA, x, eB, hlA, hb, ha', -, -, h0⟩ := h.exists_adjacent_choices hadj hr' hu b
  have hlen : (choicesOf (wide w r) a.1).length =
      (choicesOf (wide w r) (h.bigonEquiv.symm b).1.1).length := by simp [choicesOf]
  obtain ⟨e, t, hl, het⟩ : ∃ e t, e.length = u.length ∧ choicesOf (wide w r) a.1 = e ++ t :=
    ⟨_, _, by rw [List.length_take, hlen, ha', List.length_append, hlA]; simp,
      (List.take_append_drop u.length _).symm⟩
  have key : (h.bigonEquiv.symm b).1 = a ↔
      a.1 0 = b.1 0 ∧ e = eA ∧ t = xor x (h.bigonEquiv.symm b).2 :: eB := by
    rw [h.eq_iff_choices, h0, ha', het, eq_comm (a := b.1 0),
      List.append_eq_append_iff_of_size_eq_left
      (by rw [hl, hlA]), eq_comm (a := eA), eq_comm (b := t)]
  rw [hb, het, hL _ _ _ _ _ hlA hl]
  simp only [List.headD_cons, List.tail_cons, apply_ite, map_one, map_zero, key]
  split_ifs with h₁ h₂ <;> first | rfl | simp_all

open Classical in
/-- **Merge.**  A merge foam with the entries of a merge at the gauges realises it. -/
theorem isRealised_merge (ha : (w.get c).1.1 + 1 < m)
    (hmat : ∀ (a : LevelColouring w N r) (b : LevelColouring w N r'),
      colouringGauge b * SlabFoam.colourMatrix N h.mergeFoam
          (levelColouringEquiv w N r' b).1 (levelColouringEquiv w N r a).1 =
        colouringGauge a * if (h.bigonEquiv.symm b).1 = a then
          (algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
            (X (b.1 c.succ (lo w c)) - X (b.1 c.succ (hi w c))))⁻¹
        else 0)
    {g : bottSamelson m (u ++ (w.get c).1.1 :: (w.get c).1.1 :: v) →ₗ[Sides m]
      bottSamelson m (u ++ (w.get c).1.1 :: v)}
    {L : (Fin m → Fin N) → List Bool → List Bool → FractionRing (MvPolynomial (Fin N) ℚ)}
    (hgL : HasLocalMatrix g L)
    (hL : ∀ y e' e t' t, e'.length = u.length → e.length = u.length →
      L y (e' ++ t') (e ++ t) = if e = e' then
        ((if t = false :: t' then 1 else 0) -
          (if t = true :: (!t'.headD false) :: t'.tail then 1 else 0)) /
          (levelPoint (bottomLevel u y e') ⟨(w.get c).1.1, by omega⟩ -
            levelPoint (bottomLevel u y e') ⟨(w.get c).1.1 + 1, ha⟩)
      else 0)
    (hdeg : ∀ D, ∀ x ∈ homogeneousPart (u ++ (w.get c).1.1 :: (w.get c).1.1 :: v) D, g x ∈
      homogeneousPart (u ++ (w.get c).1.1 :: v) (D + -1)) :
    (resolutionFrame w N r' hr').rows.IsRealised
      (resolutionFrame w N r (h.wideWord_adjacent hadj hr' hu)).rows g (-1) := by
  refine isRealised_of_colourMatrix _ _ hgL hdeg
    (SlabFoam.isMatrixOfDegree_colourMatrix h.hasWeightDegree_mergeFoam
      (resolutionFrame w N r' hr').hasDualFamilies
      (resolutionFrame w N r (h.wideWord_adjacent hadj hr' hu)).hasDualFamilies) fun b a => ?_
  rw [mul_comm, hmat, map_mul]
  obtain ⟨eA, x, eB, hlA, hb, ha', hbot, hcross, h0⟩ :=
    h.exists_adjacent_choices hadj hr' hu b
  have hlen : (choicesOf (wide w r) a.1).length =
      (choicesOf (wide w r) (h.bigonEquiv.symm b).1.1).length := by simp [choicesOf]
  obtain ⟨e, z, t, hl, het⟩ : ∃ e z t, e.length = u.length ∧
      choicesOf (wide w r) a.1 = e ++ z :: t := by
    obtain ⟨z, t, hzt⟩ := List.exists_cons_of_length_eq_add_one
      (l := (choicesOf (wide w r) a.1).drop u.length) (n := eB.length)
      (by rw [List.length_drop, hlen, ha', List.length_append, hlA, List.length_cons]; omega)
    refine ⟨(choicesOf (wide w r) a.1).take u.length, z, t, ?_, ?_⟩
    · rw [List.length_take, hlen, ha', List.length_append, hlA]
      simp
    · rw [← hzt, List.take_append_drop]
  have key : (h.bigonEquiv.symm b).1 = a ↔
      b.1 0 = a.1 0 ∧ eA = e ∧ xor x (h.bigonEquiv.symm b).2 = z ∧ eB = t := by
    rw [h.eq_iff_choices, h0, ha', het,
      List.append_eq_append_iff_of_size_eq_left (by rw [hl, hlA]), List.cons.injEq]
  rw [hb, het, hL _ _ _ _ _ hl hlA]
  by_cases h0' : b.1 0 = a.1 0
  swap
  · rw [if_neg h0', if_neg (fun e => h0' (key.1 e).1)]
    simp
  rw [if_pos h0', ← h0', List.headD_cons, List.tail_cons]
  by_cases he : eA = e
  swap
  · rw [if_neg he, if_neg (fun e' => he (key.1 e').2.1)]
    simp
  subst he
  rw [if_pos rfl, hbot]
  have hz : ∀ q, ratFunMap N ℚ (algebraMap _ (FractionRing (MvPolynomial (Fin N) ℤ)) (X q)) =
      algebraMap (MvPolynomial (Fin N) ℚ) (FractionRing (MvPolynomial (Fin N) ℚ)) (X q) :=
    fun q => (IsLocalization.map_eq _ _).trans (congrArg _ (MvPolynomial.map_X _ q))
  refine congrArg _ ?_
  set s := (h.bigonEquiv.symm b).2
  rw [apply_ite (ratFunMap N ℚ), map_zero, map_inv₀, map_sub, map_sub, hz, hz, hcross]
  simp only [key, h0', true_and, lo, hi, crossLevel, dif_pos ha, levelPoint, Function.comp_apply,
    List.cons.injEq]
  by_cases ht : eB = t
  swap
  · simp [ht]
  subst ht
  have flip : ∀ p q : FractionRing (MvPolynomial (Fin N) ℚ), (p - q)⁻¹ = -(q - p)⁻¹ :=
    fun p q => by rw [← neg_sub, inv_neg]
  cases x <;> cases s <;> cases z <;> simp [div_eq_mul_inv] <;> rw [flip]

end IsBigon

/-- **Split below any letters.** -/
theorem hasRealisation_split {a : ℕ} (ha : a + 1 < m) (v : List ℕ) {v₁ v₂ : List ℕ}
    {g : bottSamelson m v₁ →ₗ[Sides m] bottSamelson m v₂}
    (hg : Placed ((consEquiv₂ v ha ha).symm.toLinearMap.comp
      ((splitMap _ _ _ (letter_ne ha)).comp (consEquiv v ha).toLinearMap)) g)
    (hv₁ : ∀ x ∈ v₁, x + 1 < m) : HasRealisation (resolutionFrames N m) g := by
  obtain ⟨u, rfl, rfl, hL, hd⟩ := hg.exists_prefix (N := N)
  have hv₂ : ∀ x ∈ u ++ a :: a :: v, x + 1 < m := by
    intro x hx
    simp only [List.mem_append, List.mem_cons] at hx
    exact hv₁ x (by simp only [List.mem_append, List.mem_cons]; tauto)
  obtain ⟨w, r, r', c, c', h, hadj, rfl, hr', hu⟩ := exists_bigon hv₂
  exact ⟨_, resolutionFrame_mem w N r _, _, resolutionFrame_mem w N r' hr', -1,
    h.isRealised_split hadj hr' hu
      (fun a b => h.colourMatrix_splitFoam_gauge a b (isFillable_levelColouringEquiv w r a)
        (isFillable_levelColouringEquiv w r' b))
      (hL _ (hasLocalMatrix_split ha v))
      (fun y e' e t' t he' he => prefixMatrix_append _ u y e' e t' t he' he)
      fun _ _ hx => hd (-1) (split_mem_homogeneousPart ha v) hx⟩

/-- **Merge below any letters.** -/
theorem hasRealisation_merge {a : ℕ} (ha : a + 1 < m) (v : List ℕ) {v₁ v₂ : List ℕ}
    {g : bottSamelson m v₁ →ₗ[Sides m] bottSamelson m v₂}
    (hg : Placed ((consEquiv v ha).symm.toLinearMap.comp
      ((mergeMap _ _ _ (letter_ne ha)).comp (consEquiv₂ v ha ha).toLinearMap)) g)
    (hv₁ : ∀ x ∈ v₁, x + 1 < m) : HasRealisation (resolutionFrames N m) g := by
  obtain ⟨u, rfl, rfl, hL, hd⟩ := hg.exists_prefix (N := N)
  obtain ⟨w, r, r', c, c', h, hadj, rfl, hr', hu⟩ := exists_bigon hv₁
  exact ⟨_, resolutionFrame_mem w N r' hr', _, resolutionFrame_mem w N r _, -1,
    h.isRealised_merge hadj hr' hu ha
      (fun a b => h.colourMatrix_mergeFoam_gauge a b (isFillable_levelColouringEquiv w r a)
        (isFillable_levelColouringEquiv w r' b))
      (hL _ (hasLocalMatrix_merge ha v))
      (fun y e' e t' t he' he => prefixMatrix_append _ u y e' e t' t he' he)
      fun _ _ hx => hd (-1) (merge_mem_homogeneousPart ha v) hx⟩

end BraidDrawing

end GlFoam
