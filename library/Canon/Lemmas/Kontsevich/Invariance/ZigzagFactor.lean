/-
The model factorisation at a birth: the term of a picture with a small zigzag is the term of the
product of the series of the zigzag and the series of the picture.
-/
import Canon.Lemmas.Kontsevich.Invariance.WordSlabSum
import Canon.Lemmas.Kontsevich.Invariance.WordSlabLimit
import Canon.Lemmas.Kontsevich.Invariance.ZigzagOuter
import Canon.Lemmas.Kontsevich.Invariance.ZigzagScale
import Canon.Lemmas.Kontsevich.Invariance.ZigzagRegroup
import Canon.Lemmas.Kontsevich.Invariance.ZigzagMixed
import Canon.Lemmas.Kontsevich.Invariance.WordIntegrable
import Canon.Lemmas.ChordDiagram.Degree
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The model factorisation

Let `M` be the picture of a Morse knot, one of whose edges is a straight line near a height that
is not a critical level, and replace the edge near that height by a zigzag of size `ε`
(`Picture.zigzag`).  Cutting the heights at the two ends of the zigzag splits the integral of
every word of chords into the products of the integrals of three words: above, inside and below
the zigzag.  The products in which the chords inside are chords of the zigzag are products of an
integral of the open zigzag picture, which does not depend on `ε`, and of two integrals of `M`;
the sum of all the other products tends to `0` with `ε`.  So if the term of degree `m` of the
picture with a zigzag does not depend on `ε`, it is the term of degree `m` of the product of the
series of the open zigzag picture and the series of `M`.

## Main statements

* `Kontsevich.Invariance.Picture.zigzag_term_eq`: the term of the picture with a zigzag, as a
  Cauchy product of sums over words plus the sum of the mixed parts.
* `Kontsevich.Invariance.Picture.IsMorseLike.term_zigzag_eq`: the model factorisation.
-/

open scoped ContDiff Topology
open MeasureTheory Set Filter ChordDiagram

noncomputable section

namespace Kontsevich

namespace Invariance

/-- A property of words that holds for a word holds for the word read off the list of its
letters. -/
theorem get_ofFn_induction {α : Type*} {motive : (n : ℕ) → (Fin n → α) → Prop} {m : ℕ}
    (w : Fin m → α) (h : motive m w) : motive (List.ofFn w).length (List.ofFn w).get := by
  have key : ∀ (n : ℕ) (v : Fin n → α) (hn : n = m), v = w ∘ Fin.cast hn → motive n v := by
    rintro n v rfl rfl
    exact h
  refine key _ _ List.length_ofFn (funext fun j => ?_)
  simp
  rfl

/-- The iterated integral of the word of the list of letters of a word is that of the word. -/
theorem Picture.wordIntegral_get_ofFn (P : Picture) {m : ℕ} (w : Fin m → Fin P.c × Fin P.c) :
    P.wordIntegral (List.ofFn w).get = P.wordIntegral w :=
  P.wordIntegral_congr_ofFn _ w (List.ofFn_get _)

/-- The integrand of the word of the list of letters of a word is integrable if that of the word
is. -/
theorem Picture.integrableOn_wordIntegrand_get_ofFn (P : Picture) {m : ℕ}
    (w : Fin m → Fin P.c × Fin P.c)
    (h : IntegrableOn (P.wordIntegrand w) {τ : Fin m → ℝ | StrictAnti τ} volume) :
    IntegrableOn (P.wordIntegrand (List.ofFn w).get)
      {τ : Fin (List.ofFn w).length → ℝ | StrictAnti τ} volume :=
  get_ofFn_induction (motive := fun n v =>
    IntegrableOn (P.wordIntegrand v) {τ : Fin n → ℝ | StrictAnti τ} volume) w h

/-- The chord diagram of the word of the list of letters of a word is that of the word. -/
theorem wordDiagram_get_ofFn {c m : ℕ} (up : Fin c → Bool) (w : Fin m → Fin c × Fin c) :
    wordDiagram up (List.ofFn w).get = wordDiagram up w :=
  get_ofFn_induction (motive := fun _ v => wordDiagram up v = wordDiagram up w) w rfl

/-- A list is the concatenation of its first `i` letters, the next `k - i` letters and the
others. -/
theorem take_append_take_drop_append_drop {α : Type*} (l : List α) {i k : ℕ} (hik : i ≤ k) :
    l.take i ++ (l.drop i).take (k - i) ++ l.drop k = l := by
  have h : (l.drop i).drop (k - i) = l.drop k := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [List.append_assoc, ← h, List.take_append_drop, List.take_append_drop]

/-- The sum, over the words `w` of `m` pairs `e < f` of edges, of the sign of `w` times a
coefficient `f w` times the class of the chord diagram of `w`. -/
def wordSum {c : ℕ} (up : Fin c → Bool) (m : ℕ) (f : (Fin m → Fin c × Fin c) → ℂ) :
    ReducedSpace ℂ 1 :=
  ∑ w : Fin m → Fin c × Fin c,
    if ∀ j, (w j).1 < (w j).2 then
      (((wordSign up w : ℤ) : ℂ) * f w) • ReducedSpace.of ℂ (wordDiagram up w)
    else 0

/-- The term of degree `m` of a picture is the sum over the words of their integrals, divided by
`(2πi) ^ m`. -/
theorem Picture.term_eq_smul_wordSum (M : Picture) (m : ℕ) :
    M.term m = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m • wordSum M.up m M.wordIntegral :=
  rfl

/-- A linear functional on a sum over words. -/
theorem dual_wordSum {c : ℕ} (ℓ : Module.Dual ℂ (ReducedSpace ℂ 1)) (up : Fin c → Bool) (m : ℕ)
    (f : (Fin m → Fin c × Fin c) → ℂ) :
    ℓ (wordSum up m f) = ∑ w : Fin m → Fin c × Fin c,
      if ∀ j, (w j).1 < (w j).2 then
        ((wordSign up w : ℤ) : ℂ) * f w * ℓ (ReducedSpace.of ℂ (wordDiagram up w))
      else 0 := by
  rw [wordSum, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs
  · rw [map_smul, smul_eq_mul]
  · exact map_zero ℓ

/-- A linear functional on a sum over words is continuous in the coefficients of the words
whose chord diagram has no isolated chord: the other words do not contribute. -/
theorem tendsto_dual_wordSum {ι : Type*} {l : Filter ι} {c : ℕ}
    (ℓ : Module.Dual ℂ (ReducedSpace ℂ 1)) (up : Fin c → Bool) (m : ℕ)
    (f : ι → (Fin m → Fin c × Fin c) → ℂ) (g : (Fin m → Fin c × Fin c) → ℂ)
    (h : ∀ w : Fin m → Fin c × Fin c, (∀ j, (w j).1 < (w j).2) →
      ¬ (wordDiagram up w).HasIsolatedChord → Tendsto (fun i => f i w) l (𝓝 (g w))) :
    Tendsto (fun i => ℓ (wordSum up m (f i))) l (𝓝 (ℓ (wordSum up m g))) := by
  simp only [dual_wordSum]
  refine tendsto_finsetSum _ fun w _ => ?_
  by_cases hw : ∀ j, (w j).1 < (w j).2
  · simp only [if_pos hw]
    by_cases hD : (wordDiagram up w).HasIsolatedChord
    · simp only [ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ hD, map_zero, mul_zero]
      exact tendsto_const_nhds
    · exact ((h w hw hD).const_mul _).mul_const _
  · simp only [if_neg hw]
    exact tendsto_const_nhds

/-- The splitting at one level in the limit, for a word given as a function. -/
theorem Picture.tendsto_sum_clip_wordIntegral_ofFn (P : Picture) {n : ℕ}
    (v : Fin n → Fin P.c × Fin P.c) (h : ℝ)
    (hint : IntegrableOn (P.wordIntegrand v) {τ : Fin n → ℝ | StrictAnti τ} volume) :
    Tendsto (fun ε : ℝ => ∑ i ∈ Finset.range (n + 1),
        (P.clipBelow (h + ε)).wordIntegral ((List.ofFn v).take i).get *
          (P.clipAbove (h - ε)).wordIntegral ((List.ofFn v).drop i).get)
      (𝓝[>] 0) (𝓝 (P.wordIntegral v)) := by
  have h1 := P.tendsto_sum_clip_wordIntegral (List.ofFn v) h
    (P.integrableOn_wordIntegrand_get_ofFn v hint)
  rw [P.wordIntegral_get_ofFn v, List.length_ofFn] at h1
  exact h1

/-- Chen's splitting at two levels for a word given as a function: the integral of a word with
integrable integrand is the sum, over the ways to cut the list of its letters into three parts, of
the products of the integrals of the parts above `b`, between `a` and `b` and below `a`. -/
theorem Picture.wordIntegral_eq_sum_slab_ofFn (P : Picture) {m : ℕ} (W : Fin m → Fin P.c × Fin P.c)
    {a b : ℝ} (hab : a < b)
    (hint : IntegrableOn (P.wordIntegrand W) {τ : Fin m → ℝ | StrictAnti τ} volume) :
    P.wordIntegral W = ∑ ik ∈ slabIndex m,
      (P.clipBelow b).wordIntegral ((List.ofFn W).take ik.1).get *
        ((P.clipBelow a).clipAbove b).wordIntegral
          (((List.ofFn W).drop ik.1).take (ik.2 - ik.1)).get *
        (P.clipAbove a).wordIntegral ((List.ofFn W).drop ik.2).get := by
  have h := P.wordIntegral_eq_sum_slab (List.ofFn W) hab
    (P.integrableOn_wordIntegrand_get_ofFn W hint)
  rw [P.wordIntegral_get_ofFn W, List.length_ofFn] at h
  exact h

section zigzag

variable {M : Picture} (Z : ZigzagProfile) (e₀ : Fin M.c) {h₁ : ℝ} (z₀ : ℂ) {w : ℂ}

open Classical in
/-- The product of the integrals of the three parts of a word whose middle part consists of
chords of the zigzag: it vanishes unless the first part lies above and the last part below the
zigzag, and then it is the product of the integrals of the collapsed outer parts in the picture
without the zigzag and of the integral of the middle part in the open zigzag picture. -/
theorem Picture.zigzag_pure_eq {ε : ℝ} (hε : 0 < ε) (hw : w ≠ 0) (hlo : M.lo e₀ ≤ h₁ - ε)
    (hhi : h₁ + ε ≤ M.hi e₀) (u z v : List (Fin (M.c + 2) × Fin (M.c + 2)))
    (hz : IsZigWord e₀ z) :
    ((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ + ε)).wordIntegral u.get *
        (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove (h₁ + ε)).wordIntegral z.get *
        ((M.zigzag Z e₀ h₁ z₀ w ε).clipAbove (h₁ - ε)).wordIntegral v.get =
      if IsAboveWord M.up e₀ u ∧ IsZigWord e₀ z ∧ IsBelowWord M.up e₀ v then
        (M.clipBelow (h₁ + ε)).wordIntegral
            (u.map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get *
          (Z.picture (M.up e₀)).wordIntegral (z.map (Prod.map (zigPlace e₀) (zigPlace e₀))).get *
          (M.clipAbove (h₁ - ε)).wordIntegral
            (v.map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get
      else 0 := by
  by_cases hu : IsAboveWord M.up e₀ u
  · by_cases hv : IsBelowWord M.up e₀ v
    · rw [if_pos ⟨hu, hz, hv⟩, M.zigzag_clipBelow_wordIntegral Z e₀ h₁ z₀ w hε (by linarith) u hu,
        M.zigzag_clipAbove_wordIntegral Z e₀ h₁ z₀ w hε (by linarith) v hv,
        M.zigzag_slab_wordIntegral Z e₀ h₁ z₀ w hε hw hlo hhi z hz]
    · rw [if_neg (fun h => hv h.2.2), M.zigzag_clipAbove_wordIntegral_eq_zero Z e₀ h₁ z₀ w v hv,
        mul_zero]
  · rw [if_neg (fun h => hu h.1), M.zigzag_clipBelow_wordIntegral_eq_zero Z e₀ h₁ z₀ w u hu,
      zero_mul, zero_mul]

open Classical in
/-- The summand of a word in the term of the picture with a zigzag: its pure part, in which the
chords in the zigzag are chords of the zigzag, and its mixed part. -/
theorem Picture.zigzag_summand_eq {ε : ℝ} (hε : 0 < ε) (hw : w ≠ 0) (hlo : M.lo e₀ ≤ h₁ - ε)
    (hhi : h₁ + ε ≤ M.hi e₀) (hN : (M.zigzag Z e₀ h₁ z₀ w ε).IsMorseLike) {m : ℕ}
    (W : Fin m → Fin (M.c + 2) × Fin (M.c + 2)) (hW : ∀ j, (W j).1 < (W j).2) :
    ((((wordSign (zigUp M.up e₀) W : ℤ) : ℂ) * (M.zigzag Z e₀ h₁ z₀ w ε).wordIntegral W) •
        ReducedSpace.of ℂ (wordDiagram (zigUp M.up e₀) W) : ReducedSpace ℂ 1) =
      (∑ k ∈ slabIndex m,
        if IsAboveWord M.up e₀ ((List.ofFn W).take k.1) ∧
            IsZigWord e₀ (((List.ofFn W).drop k.1).take (k.2 - k.1)) ∧
            IsBelowWord M.up e₀ ((List.ofFn W).drop k.2) then
          (M.clipBelow (h₁ + ε)).wordIntegral
              (((List.ofFn W).take k.1).map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get *
            (Z.picture (M.up e₀)).wordIntegral
              ((((List.ofFn W).drop k.1).take (k.2 - k.1)).map
                (Prod.map (zigPlace e₀) (zigPlace e₀))).get *
            (M.clipAbove (h₁ - ε)).wordIntegral
              (((List.ofFn W).drop k.2).map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get
        else 0) •
          (((wordSign (zigUp M.up e₀) W : ℤ) : ℂ) •
            ReducedSpace.of ℂ (wordDiagram (zigUp M.up e₀) W)) +
      (if (wordDiagram (zigUp M.up e₀) W).HasIsolatedChord then 0 else
        (∑ k ∈ slabIndex m,
          if IsZigWord e₀ (((List.ofFn W).drop k.1).take (k.2 - k.1)) then 0 else
            ((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ + ε)).wordIntegral
                ((List.ofFn W).take k.1).get *
              (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove
                (h₁ + ε)).wordIntegral (((List.ofFn W).drop k.1).take (k.2 - k.1)).get *
              ((M.zigzag Z e₀ h₁ z₀ w ε).clipAbove (h₁ - ε)).wordIntegral
                ((List.ofFn W).drop k.2).get) •
          (((wordSign (zigUp M.up e₀) W : ℤ) : ℂ) •
            ReducedSpace.of ℂ (wordDiagram (zigUp M.up e₀) W))) := by
  by_cases hD : (wordDiagram (zigUp M.up e₀) W).HasIsolatedChord
  · rw [if_pos hD, ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ hD]
    simp
  · rw [if_neg hD]
    have hint := hN.integrableOn_wordIntegrand W hW hD
    have hsplit := (M.zigzag Z e₀ h₁ z₀ w ε).wordIntegral_eq_sum_slab_ofFn W
      (a := h₁ - ε) (b := h₁ + ε) (by linarith) hint
    rw [← add_smul, mul_comm, mul_smul, hsplit, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hz : IsZigWord e₀ (((List.ofFn W).drop k.1).take (k.2 - k.1))
    · rw [if_pos hz, add_zero]
      exact M.zigzag_pure_eq Z e₀ z₀ hε hw hlo hhi _ _ _ hz
    · rw [if_neg hz, if_neg (fun h => hz h.2.1), zero_add]
      rfl

open Classical in
/-- The term of degree `m` of the picture with a zigzag of size `ε`: the Cauchy product of the
sums over the words of the open zigzag picture and the sums over the words of the picture
without the zigzag, cut at the levels `h₁ ± ε`, plus the sum of the mixed parts. -/
theorem Picture.zigzag_term_eq {ε : ℝ} (hε : 0 < ε) (hw : w ≠ 0) (hlo : M.lo e₀ ≤ h₁ - ε)
    (hhi : h₁ + ε ≤ M.hi e₀) (hN : (M.zigzag Z e₀ h₁ z₀ w ε).IsMorseLike) (m : ℕ) :
    (M.zigzag Z e₀ h₁ z₀ w ε).term m = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m •
      ((∑ x ∈ Finset.antidiagonal m,
          wordSum ![M.up e₀, !M.up e₀, M.up e₀] x.1
              (fun y => (Z.picture (M.up e₀)).wordIntegral (List.ofFn y).get) *
            wordSum M.up x.2 (fun v => ∑ k ∈ Finset.range (x.2 + 1),
              (M.clipBelow (h₁ + ε)).wordIntegral ((List.ofFn v).take k).get *
                (M.clipAbove (h₁ - ε)).wordIntegral ((List.ofFn v).drop k).get)) +
        wordSum (zigUp M.up e₀) m (fun W =>
          if (wordDiagram (zigUp M.up e₀) W).HasIsolatedChord then 0 else
            ∑ k ∈ slabIndex m,
              if IsZigWord e₀ (((List.ofFn W).drop k.1).take (k.2 - k.1)) then 0 else
                ((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ + ε)).wordIntegral
                    ((List.ofFn W).take k.1).get *
                  (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove
                    (h₁ + ε)).wordIntegral (((List.ofFn W).drop k.1).take (k.2 - k.1)).get *
                  ((M.zigzag Z e₀ h₁ z₀ w ε).clipAbove (h₁ - ε)).wordIntegral
                    ((List.ofFn W).drop k.2).get)) := by
  have hreg := sum_zigzag_regroup M.up e₀ m
    (fun x => (M.clipBelow (h₁ + ε)).wordIntegral x.get)
    (fun x => (M.clipAbove (h₁ - ε)).wordIntegral x.get)
    (fun y => (Z.picture (M.up e₀)).wordIntegral y.get)
  beta_reduce at hreg
  change ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m •
    (∑ W : Fin m → Fin (M.c + 2) × Fin (M.c + 2),
      if ∀ j, (W j).1 < (W j).2 then
        (((wordSign (zigUp M.up e₀) W : ℤ) : ℂ) * (M.zigzag Z e₀ h₁ z₀ w ε).wordIntegral W) •
          ReducedSpace.of ℂ (wordDiagram (zigUp M.up e₀) W)
      else 0) = _
  congr 1
  refine Eq.trans ?_ (congrArg (· + _) hreg)
  rw [wordSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun W _ => ?_
  by_cases hW : ∀ j, (W j).1 < (W j).2
  · rw [if_pos hW, if_pos hW, if_pos hW,
      M.zigzag_summand_eq Z e₀ z₀ hε hw hlo hhi hN W hW]
    refine congrArg₂ (· + ·) rfl ?_
    by_cases hD : (wordDiagram (zigUp M.up e₀) W).HasIsolatedChord
    · rw [if_pos hD, if_pos hD, mul_zero, zero_smul]
    · rw [if_neg hD, if_neg hD, smul_smul, mul_comm]
  · rw [if_neg hW, if_neg hW, if_neg hW, add_zero]

open Classical in
/-- A mixed part of the integral of a word without isolated chord tends to `0` with the size of
the zigzag. -/
theorem Picture.IsMorseLike.tendsto_zigzag_mixed (hM : M.IsMorseLike) {d : ℝ} (hd : 0 < d)
    (hwin : ∀ e, M.lo e ∉ Icc (h₁ - d) (h₁ + d) ∧ M.hi e ∉ Icc (h₁ - d) (h₁ + d))
    (he₀ : M.Alive e₀ h₁)
    (hstr : ∀ t ∈ Icc (h₁ - d) (h₁ + d), M.pos e₀ t = z₀ + w * ((t - h₁ : ℝ) : ℂ)) {m : ℕ}
    (W : Fin m → Fin (M.c + 2) × Fin (M.c + 2)) (hW : ∀ j, (W j).1 < (W j).2)
    (hD : ¬ (wordDiagram (zigUp M.up e₀) W).HasIsolatedChord) {k : ℕ × ℕ}
    (hk : k ∈ slabIndex m)
    (hz : ¬ IsZigWord e₀ (((List.ofFn W).drop k.1).take (k.2 - k.1))) :
    Tendsto (fun ε : ℝ =>
      ((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ + ε)).wordIntegral ((List.ofFn W).take k.1).get *
        (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove (h₁ + ε)).wordIntegral
          (((List.ofFn W).drop k.1).take (k.2 - k.1)).get *
        ((M.zigzag Z e₀ h₁ z₀ w ε).clipAbove (h₁ - ε)).wordIntegral
          ((List.ofFn W).drop k.2).get) (𝓝[>] 0) (𝓝 0) := by
  have hk' : k.1 ≤ k.2 := (Finset.mem_filter.1 hk).2
  have happ := take_append_take_drop_append_drop (List.ofFn W) hk'
  have hl : ∀ q ∈ (List.ofFn W).take k.1 ++ ((List.ofFn W).drop k.1).take (k.2 - k.1) ++
      (List.ofFn W).drop k.2, q.1 < q.2 := by
    rw [happ]
    intro q hq
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' W q).1 hq
    exact hW j
  have hD' : ∀ l : List (Fin (M.c + 2) × Fin (M.c + 2)), l = List.ofFn W →
      ¬ (wordDiagram (zigUp M.up e₀) l.get).HasIsolatedChord := by
    rintro l rfl
    rwa [wordDiagram_get_ofFn]
  have hmix : ∃ q ∈ ((List.ofFn W).drop k.1).take (k.2 - k.1),
      ¬ (InZig e₀ q.1 ∧ InZig e₀ q.2) := by
    by_contra hcon
    push Not at hcon
    exact hz hcon
  obtain ⟨C, ε₀, hε₀, hC⟩ := hM.exists_norm_zigzag_mixed_le Z e₀ z₀ w hd hwin he₀ hstr _ _ _ hl
    (hD' _ happ) hmix
  refine squeeze_zero_norm' (a := fun ε : ℝ => C * ε) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    exact hC ε hε
  · have h0 : Tendsto (fun ε : ℝ => C * ε) (𝓝 0) (𝓝 (C * 0)) :=
      tendsto_const_nhds.mul tendsto_id
    rw [mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds

open Classical in
/-- A linear functional on the sum of the mixed parts tends to `0` with the size of the
zigzag. -/
theorem Picture.IsMorseLike.tendsto_dual_wordSum_mixed (hM : M.IsMorseLike) {d : ℝ} (hd : 0 < d)
    (hwin : ∀ e, M.lo e ∉ Icc (h₁ - d) (h₁ + d) ∧ M.hi e ∉ Icc (h₁ - d) (h₁ + d))
    (he₀ : M.Alive e₀ h₁)
    (hstr : ∀ t ∈ Icc (h₁ - d) (h₁ + d), M.pos e₀ t = z₀ + w * ((t - h₁ : ℝ) : ℂ))
    (ℓ : Module.Dual ℂ (ReducedSpace ℂ 1)) (m : ℕ) :
    Tendsto (fun ε : ℝ => ℓ (wordSum (zigUp M.up e₀) m (fun W =>
      if (wordDiagram (zigUp M.up e₀) W).HasIsolatedChord then 0 else
        ∑ k ∈ slabIndex m,
          if IsZigWord e₀ (((List.ofFn W).drop k.1).take (k.2 - k.1)) then 0 else
            ((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ + ε)).wordIntegral
                ((List.ofFn W).take k.1).get *
              (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove
                (h₁ + ε)).wordIntegral (((List.ofFn W).drop k.1).take (k.2 - k.1)).get *
              ((M.zigzag Z e₀ h₁ z₀ w ε).clipAbove (h₁ - ε)).wordIntegral
                ((List.ofFn W).drop k.2).get))) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_dual_wordSum (l := 𝓝[>] (0 : ℝ)) ℓ (zigUp M.up e₀) m
    (fun (ε : ℝ) (W : Fin m → Fin (M.c + 2) × Fin (M.c + 2)) =>
      if (wordDiagram (zigUp M.up e₀) W).HasIsolatedChord then 0 else
        ∑ k ∈ slabIndex m,
          if IsZigWord e₀ (((List.ofFn W).drop k.1).take (k.2 - k.1)) then 0 else
            ((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ + ε)).wordIntegral
                ((List.ofFn W).take k.1).get *
              (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove
                (h₁ + ε)).wordIntegral (((List.ofFn W).drop k.1).take (k.2 - k.1)).get *
              ((M.zigzag Z e₀ h₁ z₀ w ε).clipAbove (h₁ - ε)).wordIntegral
                ((List.ofFn W).drop k.2).get) (fun _ => 0) fun W hW hD => ?_
  · have h0 : wordSum (zigUp M.up e₀) m (fun _ => 0) = 0 := by
      simp [wordSum]
    rw [h0, map_zero] at h
    exact h
  · simp only [if_neg hD]
    have h1 := tendsto_finsetSum (x := 𝓝[>] (0 : ℝ)) (slabIndex m)
      (f := fun (k : ℕ × ℕ) (ε : ℝ) =>
        if IsZigWord e₀ (((List.ofFn W).drop k.1).take (k.2 - k.1)) then (0 : ℂ) else
          ((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ + ε)).wordIntegral
              ((List.ofFn W).take k.1).get *
            (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove
              (h₁ + ε)).wordIntegral (((List.ofFn W).drop k.1).take (k.2 - k.1)).get *
            ((M.zigzag Z e₀ h₁ z₀ w ε).clipAbove (h₁ - ε)).wordIntegral
              ((List.ofFn W).drop k.2).get) (a := fun _ => 0) fun k hk => ?_
    · rw [Finset.sum_const_zero] at h1
      exact h1
    · by_cases hz : IsZigWord e₀ (((List.ofFn W).drop k.1).take (k.2 - k.1))
      · simp only [if_pos hz]
        exact tendsto_const_nhds
      · simp only [if_neg hz]
        exact hM.tendsto_zigzag_mixed Z e₀ z₀ hd hwin he₀ hstr W hW hD hk hz

end zigzag

/-- A linear functional on the product of a fixed element and the sum over the words of a
picture of a Morse knot cut at the levels `h₁ ± ε` tends, as `ε` tends to `0`, to its value on
the product with the sum over the words of their integrals. -/
theorem Picture.IsMorseLike.tendsto_dual_mul_wordSum_clip {M : Picture} (hM : M.IsMorseLike)
    (h₁ : ℝ) (ℓ : Module.Dual ℂ (ReducedSpace ℂ 1)) (A : ReducedSpace ℂ 1) (n : ℕ) :
    Tendsto (fun ε : ℝ => ℓ (A * wordSum M.up n (fun v => ∑ k ∈ Finset.range (n + 1),
        (M.clipBelow (h₁ + ε)).wordIntegral ((List.ofFn v).take k).get *
          (M.clipAbove (h₁ - ε)).wordIntegral ((List.ofFn v).drop k).get)))
      (𝓝[>] 0) (𝓝 (ℓ (A * wordSum M.up n M.wordIntegral))) :=
  tendsto_dual_wordSum (ℓ ∘ₗ LinearMap.mulLeft ℂ A) M.up n _ _ fun v hv hD =>
    M.tendsto_sum_clip_wordIntegral_ofFn v h₁ (hM.integrableOn_wordIntegrand v hv hD)

/-- **The model factorisation.**  Let `M` be the picture of a Morse knot whose edge `e₀` is a
straight line near the height `h₁`, which is not a critical level.  If the term of degree `m` of
the pictures with a zigzag of size `ε` on the edge `e₀` at the height `h₁` does not depend on
the small size `ε`, then it is the term of degree `m` of the product of the series of the open
zigzag picture and the series of `M`. -/
theorem Picture.IsMorseLike.term_zigzag_eq {M : Picture} (hM : M.IsMorseLike)
    (Z : ZigzagProfile) (e₀ : Fin M.c) {h₁ d : ℝ} (z₀ : ℂ) {w : ℂ} (hw : w ≠ 0) (hd : 0 < d)
    (hwin : ∀ e, M.lo e ∉ Icc (h₁ - d) (h₁ + d) ∧ M.hi e ∉ Icc (h₁ - d) (h₁ + d))
    (he₀ : M.Alive e₀ h₁)
    (hstr : ∀ t ∈ Icc (h₁ - d) (h₁ + d), M.pos e₀ t = z₀ + w * ((t - h₁ : ℝ) : ℂ))
    (hN : ∀ ε ∈ Ioo 0 d, (M.zigzag Z e₀ h₁ z₀ w ε).IsMorseLike) (m : ℕ)
    (T : ReducedSpace ℂ 1) (hT : ∀ ε ∈ Ioo 0 d, (M.zigzag Z e₀ h₁ z₀ w ε).term m = T) :
    T = ∑ p ∈ Finset.antidiagonal m, (Z.picture (M.up e₀)).term p.1 * M.term p.2 := by
  classical
  have hlo : M.lo e₀ < h₁ - d := by
    by_contra hcon
    exact (hwin e₀).1 ⟨not_lt.1 hcon, by linarith [he₀.1]⟩
  have hhi : h₁ + d < M.hi e₀ := by
    by_contra hcon
    exact (hwin e₀).2 ⟨by linarith [he₀.2], not_lt.1 hcon⟩
  have key : T = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m • ∑ x ∈ Finset.antidiagonal m,
      wordSum ![M.up e₀, !M.up e₀, M.up e₀] x.1
          (fun y => (Z.picture (M.up e₀)).wordIntegral (List.ofFn y).get) *
        wordSum M.up x.2 M.wordIntegral := by
    rw [← sub_eq_zero]
    refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ℓ => ?_
    rw [map_sub, sub_eq_zero]
    have hev : (fun _ : ℝ => ℓ T) =ᶠ[𝓝[>] 0] fun ε : ℝ =>
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m *
          ((∑ x ∈ Finset.antidiagonal m,
            ℓ (wordSum ![M.up e₀, !M.up e₀, M.up e₀] x.1
                (fun y => (Z.picture (M.up e₀)).wordIntegral (List.ofFn y).get) *
              wordSum M.up x.2 (fun v => ∑ k ∈ Finset.range (x.2 + 1),
                (M.clipBelow (h₁ + ε)).wordIntegral ((List.ofFn v).take k).get *
                  (M.clipAbove (h₁ - ε)).wordIntegral ((List.ofFn v).drop k).get))) +
            ℓ (wordSum (zigUp M.up e₀) m (fun W =>
              if (wordDiagram (zigUp M.up e₀) W).HasIsolatedChord then 0 else
                ∑ k ∈ slabIndex m,
                  if IsZigWord e₀ (((List.ofFn W).drop k.1).take (k.2 - k.1)) then 0 else
                    ((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ + ε)).wordIntegral
                        ((List.ofFn W).take k.1).get *
                      (((M.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove
                        (h₁ + ε)).wordIntegral (((List.ofFn W).drop k.1).take (k.2 - k.1)).get *
                      ((M.zigzag Z e₀ h₁ z₀ w ε).clipAbove (h₁ - ε)).wordIntegral
                        ((List.ofFn W).drop k.2).get))) := by
      filter_upwards [Ioo_mem_nhdsGT hd] with ε hε
      rw [← hT ε hε, M.zigzag_term_eq Z e₀ z₀ hε.1 hw (by linarith [hε.2]) (by linarith [hε.2])
        (hN ε hε) m, map_smul, map_add, map_sum, smul_eq_mul]
    have hlim := ((tendsto_finsetSum (Finset.antidiagonal m) fun x _ =>
      hM.tendsto_dual_mul_wordSum_clip h₁ ℓ (wordSum ![M.up e₀, !M.up e₀, M.up e₀] x.1
        (fun y => (Z.picture (M.up e₀)).wordIntegral (List.ofFn y).get)) x.2).add
      (hM.tendsto_dual_wordSum_mixed Z e₀ z₀ hd hwin he₀ hstr ℓ m)).const_mul
        (((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m)
    have h := tendsto_nhds_unique (tendsto_const_nhds.congr' hev) hlim
    rw [h, add_zero, map_smul, map_sum, smul_eq_mul]
  rw [key, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hG : (fun y : Fin p.1 → Fin 3 × Fin 3 =>
      (Z.picture (M.up e₀)).wordIntegral (List.ofFn y).get) =
        (Z.picture (M.up e₀)).wordIntegral :=
    funext fun y => (Z.picture (M.up e₀)).wordIntegral_get_ofFn y
  rw [Picture.term_eq_smul_wordSum, Picture.term_eq_smul_wordSum, smul_mul_smul_comm, ← pow_add,
    Finset.mem_antidiagonal.1 hp, hG]
  rfl

end Invariance

end Kontsevich

end
