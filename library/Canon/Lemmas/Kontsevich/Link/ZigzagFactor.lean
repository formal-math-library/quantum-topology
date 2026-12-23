/-
The model factorisation at a birth on a link: the term of a link picture with a small zigzag is
the term of the connected sum of the series of the zigzag and the series of the link picture.
-/
import Canon.Lemmas.Kontsevich.Link.ZigzagRegroup
import Canon.Lemmas.Kontsevich.Link.ZigzagMixed
import Canon.Lemmas.Kontsevich.Link.WordIntegrable
import Canon.Lemmas.Kontsevich.Invariance.ZigzagFactor

/-!
# The model factorisation for links

Let `M` be the picture of a Morse link, one of whose edges is a straight line near a height that
is not a critical level, and replace the edge near that height by a zigzag of size `ε`
(`LinkPicture.zigzag`).  Cutting the heights at the two ends of the zigzag splits the integral
of every word of chords into the products of the integrals of three words: above, inside and
below the zigzag.  The products in which the chords inside are chords of the zigzag are products
of an integral of the open zigzag picture, which does not depend on `ε`, and of two integrals of
`M`; the sum of all the other products tends to `0` with `ε`.  So if the term of degree `m` of
the link picture with a zigzag does not depend on `ε`, it is the term of degree `m` of the
connected sum, along the circle of the component of the edge, of the series of the open zigzag
picture and the series of `M`.

## Main statements

* `Kontsevich.LinkInvariance.LinkPicture.zigzag_term_eq`: the term of the link picture with a
  zigzag, as a Cauchy product of sums over words plus the sum of the mixed parts.
* `Kontsevich.LinkInvariance.LinkPicture.IsMorseLike.term_zigzag_eq`: the model factorisation.
-/

open scoped ContDiff Topology
open MeasureTheory Set Filter ChordDiagram

noncomputable section

namespace Kontsevich

namespace LinkInvariance

open Invariance

variable {k : ℕ}

/-- The chord diagram of the word of the list of letters of a word on a link is that of the
word. -/
theorem wordDiagram_get_ofFn {c m : ℕ} (up : Fin c → Bool) (comp : Fin c → Fin k)
    (rank : Fin c → ℕ) (w : Fin m → Fin c × Fin c) :
    wordDiagram up comp rank (List.ofFn w).get = wordDiagram up comp rank w :=
  get_ofFn_induction
    (motive := fun _ v => wordDiagram up comp rank v = wordDiagram up comp rank w) w rfl

/-- The sum, over the words `w` of `m` pairs `e < f` of edges of a link, of the sign of `w`
times a coefficient `f w` times the class of the chord diagram of `w` on the circles of the
components. -/
def wordSum {c : ℕ} (up : Fin c → Bool) (comp : Fin c → Fin k) (rank : Fin c → ℕ) (m : ℕ)
    (f : (Fin m → Fin c × Fin c) → ℂ) : ReducedSpace ℂ k :=
  ∑ w : Fin m → Fin c × Fin c,
    if ∀ j, (w j).1 < (w j).2 then
      (((wordSign up w : ℤ) : ℂ) * f w) • ReducedSpace.of ℂ (wordDiagram up comp rank w)
    else 0

/-- The term of degree `m` of a link picture is the sum over the words of their integrals,
divided by `(2πi) ^ m`. -/
theorem LinkPicture.term_eq_smul_wordSum (M : LinkPicture k) (m : ℕ) :
    M.term m = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m •
      wordSum M.up M.comp M.rank m M.toPicture.wordIntegral :=
  rfl

/-- A linear functional on a sum over the words of a link. -/
theorem dual_wordSum {c : ℕ} (ℓ : Module.Dual ℂ (ReducedSpace ℂ k)) (up : Fin c → Bool)
    (comp : Fin c → Fin k) (rank : Fin c → ℕ) (m : ℕ) (f : (Fin m → Fin c × Fin c) → ℂ) :
    ℓ (wordSum up comp rank m f) = ∑ w : Fin m → Fin c × Fin c,
      if ∀ j, (w j).1 < (w j).2 then
        ((wordSign up w : ℤ) : ℂ) * f w * ℓ (ReducedSpace.of ℂ (wordDiagram up comp rank w))
      else 0 := by
  rw [wordSum, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs
  · rw [map_smul, smul_eq_mul]
  · exact map_zero ℓ

/-- A linear functional on a sum over the words of a link is continuous in the coefficients of
the words whose chord diagram has no isolated chord: the other words do not contribute. -/
theorem tendsto_dual_wordSum {ι : Type*} {l : Filter ι} {c : ℕ}
    (ℓ : Module.Dual ℂ (ReducedSpace ℂ k)) (up : Fin c → Bool) (comp : Fin c → Fin k)
    (rank : Fin c → ℕ) (m : ℕ) (f : ι → (Fin m → Fin c × Fin c) → ℂ)
    (g : (Fin m → Fin c × Fin c) → ℂ)
    (h : ∀ w : Fin m → Fin c × Fin c, (∀ j, (w j).1 < (w j).2) →
      ¬ (wordDiagram up comp rank w).HasIsolatedChord → Tendsto (fun i => f i w) l (𝓝 (g w))) :
    Tendsto (fun i => ℓ (wordSum up comp rank m (f i))) l
      (𝓝 (ℓ (wordSum up comp rank m g))) := by
  simp only [dual_wordSum]
  refine tendsto_finsetSum _ fun w _ => ?_
  by_cases hw : ∀ j, (w j).1 < (w j).2
  · simp only [if_pos hw]
    by_cases hD : (wordDiagram up comp rank w).HasIsolatedChord
    · simp only [ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ hD, map_zero, mul_zero]
      exact tendsto_const_nhds
    · exact ((h w hw hD).const_mul _).mul_const _
  · simp only [if_neg hw]
    exact tendsto_const_nhds

section zigzag

variable {M : LinkPicture k} (Z : ZigzagProfile) (e₀ : Fin M.c) {h₁ : ℝ} (z₀ : ℂ) {w : ℂ}

open Classical in
/-- The summand of a word in the term of the link picture with a zigzag: its pure part, in which
the chords in the zigzag are chords of the zigzag, and its mixed part. -/
theorem LinkPicture.zigzag_summand_eq {ε : ℝ} (hε : 0 < ε) (hw : w ≠ 0)
    (hlo : M.lo e₀ ≤ h₁ - ε) (hhi : h₁ + ε ≤ M.hi e₀)
    (hN : (M.zigzag Z e₀ h₁ z₀ w ε).IsMorseLike) {m : ℕ}
    (W : Fin m → Fin (M.c + 2) × Fin (M.c + 2)) (hW : ∀ j, (W j).1 < (W j).2) :
    ((((wordSign (zigUp M.up e₀) W : ℤ) : ℂ) *
          (M.toPicture.zigzag Z e₀ h₁ z₀ w ε).wordIntegral W) •
        ReducedSpace.of ℂ (wordDiagram (zigUp M.up e₀) (M.zigComp e₀) (M.zigRank e₀) W) :
          ReducedSpace ℂ k) =
      (∑ p ∈ slabIndex m,
        if IsAboveWord M.up e₀ ((List.ofFn W).take p.1) ∧
            IsZigWord e₀ (((List.ofFn W).drop p.1).take (p.2 - p.1)) ∧
            IsBelowWord M.up e₀ ((List.ofFn W).drop p.2) then
          (M.toPicture.clipBelow (h₁ + ε)).wordIntegral
              (((List.ofFn W).take p.1).map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get *
            (Z.picture (M.up e₀)).wordIntegral
              ((((List.ofFn W).drop p.1).take (p.2 - p.1)).map
                (Prod.map (zigPlace e₀) (zigPlace e₀))).get *
            (M.toPicture.clipAbove (h₁ - ε)).wordIntegral
              (((List.ofFn W).drop p.2).map (Prod.map (zigCollapse e₀) (zigCollapse e₀))).get
        else 0) •
          (((wordSign (zigUp M.up e₀) W : ℤ) : ℂ) •
            ReducedSpace.of ℂ
              (wordDiagram (zigUp M.up e₀) (M.zigComp e₀) (M.zigRank e₀) W)) +
      (if (wordDiagram (zigUp M.up e₀) (M.zigComp e₀) (M.zigRank e₀) W).HasIsolatedChord
        then 0 else
        (∑ p ∈ slabIndex m,
          if IsZigWord e₀ (((List.ofFn W).drop p.1).take (p.2 - p.1)) then 0 else
            ((M.toPicture.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ + ε)).wordIntegral
                ((List.ofFn W).take p.1).get *
              (((M.toPicture.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove
                (h₁ + ε)).wordIntegral (((List.ofFn W).drop p.1).take (p.2 - p.1)).get *
              ((M.toPicture.zigzag Z e₀ h₁ z₀ w ε).clipAbove (h₁ - ε)).wordIntegral
                ((List.ofFn W).drop p.2).get) •
          (((wordSign (zigUp M.up e₀) W : ℤ) : ℂ) •
            ReducedSpace.of ℂ
              (wordDiagram (zigUp M.up e₀) (M.zigComp e₀) (M.zigRank e₀) W))) := by
  by_cases hD : (wordDiagram (zigUp M.up e₀) (M.zigComp e₀) (M.zigRank e₀) W).HasIsolatedChord
  · rw [if_pos hD, ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ hD]
    simp
  · rw [if_neg hD]
    have hint : IntegrableOn ((M.toPicture.zigzag Z e₀ h₁ z₀ w ε).wordIntegrand W)
        {τ : Fin m → ℝ | StrictAnti τ} volume := hN.integrableOn_wordIntegrand W hW hD
    have hsplit := (M.toPicture.zigzag Z e₀ h₁ z₀ w ε).wordIntegral_eq_sum_slab_ofFn W
      (a := h₁ - ε) (b := h₁ + ε) (by linarith) hint
    rw [← add_smul, mul_comm, mul_smul, hsplit, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hz : IsZigWord e₀ (((List.ofFn W).drop p.1).take (p.2 - p.1))
    · rw [if_pos hz, add_zero]
      exact Picture.zigzag_pure_eq (M := M.toPicture) Z e₀ z₀ hε hw hlo hhi _ _ _ hz
    · rw [if_neg hz, if_neg (fun h => hz h.2.1), zero_add]
      rfl

open Classical in
/-- The term of degree `m` of the link picture with a zigzag of size `ε`: the sum of the
connected sums, along the circle of the component of the zigzag, of the sums over the words of
the open zigzag picture and the sums over the words of the link picture without the zigzag, cut
at the levels `h₁ ± ε`, plus the sum of the mixed parts. -/
theorem LinkPicture.zigzag_term_eq (hmem : ∀ e i, e ∈ M.order i ↔ M.comp e = i)
    (hnd : ∀ i, (M.order i).Nodup) {ε : ℝ} (hε : 0 < ε) (hw : w ≠ 0)
    (hlo : M.lo e₀ ≤ h₁ - ε) (hhi : h₁ + ε ≤ M.hi e₀)
    (hN : (M.zigzag Z e₀ h₁ z₀ w ε).IsMorseLike) (m : ℕ) :
    (M.zigzag Z e₀ h₁ z₀ w ε).term m = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m •
      ((∑ x ∈ Finset.antidiagonal m,
          ReducedSpace.connectedSum (M.comp e₀)
            (Invariance.wordSum ![M.up e₀, !M.up e₀, M.up e₀] x.1
              (fun y => (Z.picture (M.up e₀)).wordIntegral (List.ofFn y).get))
            (wordSum M.up M.comp M.rank x.2 (fun v => ∑ p ∈ Finset.range (x.2 + 1),
              (M.toPicture.clipBelow (h₁ + ε)).wordIntegral ((List.ofFn v).take p).get *
                (M.toPicture.clipAbove (h₁ - ε)).wordIntegral ((List.ofFn v).drop p).get))) +
        wordSum (zigUp M.up e₀) (M.zigComp e₀) (M.zigRank e₀) m (fun W =>
          if (wordDiagram (zigUp M.up e₀) (M.zigComp e₀) (M.zigRank e₀) W).HasIsolatedChord
            then 0 else
            ∑ p ∈ slabIndex m,
              if IsZigWord e₀ (((List.ofFn W).drop p.1).take (p.2 - p.1)) then 0 else
                ((M.toPicture.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ + ε)).wordIntegral
                    ((List.ofFn W).take p.1).get *
                  (((M.toPicture.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove
                    (h₁ + ε)).wordIntegral (((List.ofFn W).drop p.1).take (p.2 - p.1)).get *
                  ((M.toPicture.zigzag Z e₀ h₁ z₀ w ε).clipAbove (h₁ - ε)).wordIntegral
                    ((List.ofFn W).drop p.2).get)) := by
  have hreg := sum_zigzag_regroup (R := ℂ) hmem hnd e₀ m
    (fun x => (M.toPicture.clipBelow (h₁ + ε)).wordIntegral x.get)
    (fun x => (M.toPicture.clipAbove (h₁ - ε)).wordIntegral x.get)
    (fun y => (Z.picture (M.up e₀)).wordIntegral y.get)
  beta_reduce at hreg
  change ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m •
    (∑ W : Fin m → Fin (M.c + 2) × Fin (M.c + 2),
      if ∀ j, (W j).1 < (W j).2 then
        (((wordSign (zigUp M.up e₀) W : ℤ) : ℂ) *
            (M.toPicture.zigzag Z e₀ h₁ z₀ w ε).wordIntegral W) •
          ReducedSpace.of ℂ (wordDiagram (zigUp M.up e₀) (M.zigComp e₀) (M.zigRank e₀) W)
      else 0) = _
  congr 1
  refine Eq.trans ?_ (congrArg (· + _) hreg)
  rw [wordSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun W _ => ?_
  by_cases hW : ∀ j, (W j).1 < (W j).2
  · rw [if_pos hW, if_pos hW, if_pos hW,
      LinkPicture.zigzag_summand_eq Z e₀ z₀ hε hw hlo hhi hN W hW]
    refine congrArg₂ (· + ·) rfl ?_
    by_cases hD :
        (wordDiagram (zigUp M.up e₀) (M.zigComp e₀) (M.zigRank e₀) W).HasIsolatedChord
    · rw [if_pos hD, if_pos hD, mul_zero, zero_smul]
    · rw [if_neg hD, if_neg hD, smul_smul, mul_comm]
  · rw [if_neg hW, if_neg hW, if_neg hW, add_zero]

open Classical in
/-- A mixed part of the integral of a word without isolated chord tends to `0` with the size of
the zigzag. -/
theorem LinkPicture.IsMorseLike.tendsto_zigzag_mixed (hM : M.IsMorseLike) {d : ℝ} (hd : 0 < d)
    (hwin : ∀ e, M.lo e ∉ Icc (h₁ - d) (h₁ + d) ∧ M.hi e ∉ Icc (h₁ - d) (h₁ + d))
    (he₀ : M.Alive e₀ h₁)
    (hstr : ∀ t ∈ Icc (h₁ - d) (h₁ + d), M.pos e₀ t = z₀ + w * ((t - h₁ : ℝ) : ℂ)) {m : ℕ}
    (W : Fin m → Fin (M.c + 2) × Fin (M.c + 2)) (hW : ∀ j, (W j).1 < (W j).2)
    (hD : ¬ (wordDiagram (zigUp M.up e₀) (M.zigComp e₀) (M.zigRank e₀) W).HasIsolatedChord)
    {p : ℕ × ℕ} (hp : p ∈ slabIndex m)
    (hz : ¬ IsZigWord e₀ (((List.ofFn W).drop p.1).take (p.2 - p.1))) :
    Tendsto (fun ε : ℝ =>
      ((M.toPicture.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ + ε)).wordIntegral
          ((List.ofFn W).take p.1).get *
        (((M.toPicture.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove
          (h₁ + ε)).wordIntegral (((List.ofFn W).drop p.1).take (p.2 - p.1)).get *
        ((M.toPicture.zigzag Z e₀ h₁ z₀ w ε).clipAbove (h₁ - ε)).wordIntegral
          ((List.ofFn W).drop p.2).get) (𝓝[>] 0) (𝓝 0) := by
  have hp' : p.1 ≤ p.2 := (Finset.mem_filter.1 hp).2
  have happ := take_append_take_drop_append_drop (List.ofFn W) hp'
  have hl : ∀ q ∈ (List.ofFn W).take p.1 ++ ((List.ofFn W).drop p.1).take (p.2 - p.1) ++
      (List.ofFn W).drop p.2, q.1 < q.2 := by
    rw [happ]
    intro q hq
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' W q).1 hq
    exact hW j
  have hD' : ∀ l : List (Fin (M.c + 2) × Fin (M.c + 2)), l = List.ofFn W →
      ¬ (wordDiagram (zigUp M.up e₀) (M.zigComp e₀) (M.zigRank e₀) l.get).HasIsolatedChord := by
    rintro l rfl
    rwa [wordDiagram_get_ofFn]
  have hmix : ∃ q ∈ ((List.ofFn W).drop p.1).take (p.2 - p.1),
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
theorem LinkPicture.IsMorseLike.tendsto_dual_wordSum_mixed (hM : M.IsMorseLike) {d : ℝ}
    (hd : 0 < d)
    (hwin : ∀ e, M.lo e ∉ Icc (h₁ - d) (h₁ + d) ∧ M.hi e ∉ Icc (h₁ - d) (h₁ + d))
    (he₀ : M.Alive e₀ h₁)
    (hstr : ∀ t ∈ Icc (h₁ - d) (h₁ + d), M.pos e₀ t = z₀ + w * ((t - h₁ : ℝ) : ℂ))
    (ℓ : Module.Dual ℂ (ReducedSpace ℂ k)) (m : ℕ) :
    Tendsto (fun ε : ℝ => ℓ (wordSum (zigUp M.up e₀) (M.zigComp e₀) (M.zigRank e₀) m (fun W =>
      if (wordDiagram (zigUp M.up e₀) (M.zigComp e₀) (M.zigRank e₀) W).HasIsolatedChord
        then 0 else
        ∑ p ∈ slabIndex m,
          if IsZigWord e₀ (((List.ofFn W).drop p.1).take (p.2 - p.1)) then 0 else
            ((M.toPicture.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ + ε)).wordIntegral
                ((List.ofFn W).take p.1).get *
              (((M.toPicture.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove
                (h₁ + ε)).wordIntegral (((List.ofFn W).drop p.1).take (p.2 - p.1)).get *
              ((M.toPicture.zigzag Z e₀ h₁ z₀ w ε).clipAbove (h₁ - ε)).wordIntegral
                ((List.ofFn W).drop p.2).get))) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_dual_wordSum (l := 𝓝[>] (0 : ℝ)) ℓ (zigUp M.up e₀) (M.zigComp e₀)
    (M.zigRank e₀) m
    (fun (ε : ℝ) (W : Fin m → Fin (M.c + 2) × Fin (M.c + 2)) =>
      if (wordDiagram (zigUp M.up e₀) (M.zigComp e₀) (M.zigRank e₀) W).HasIsolatedChord
        then 0 else
        ∑ p ∈ slabIndex m,
          if IsZigWord e₀ (((List.ofFn W).drop p.1).take (p.2 - p.1)) then 0 else
            ((M.toPicture.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ + ε)).wordIntegral
                ((List.ofFn W).take p.1).get *
              (((M.toPicture.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove
                (h₁ + ε)).wordIntegral (((List.ofFn W).drop p.1).take (p.2 - p.1)).get *
              ((M.toPicture.zigzag Z e₀ h₁ z₀ w ε).clipAbove (h₁ - ε)).wordIntegral
                ((List.ofFn W).drop p.2).get) (fun _ => 0) fun W hW hD => ?_
  · have h0 : wordSum (zigUp M.up e₀) (M.zigComp e₀) (M.zigRank e₀) m (fun _ => 0) = 0 := by
      simp [wordSum]
    rw [h0, map_zero] at h
    exact h
  · simp only [if_neg hD]
    have h1 := tendsto_finsetSum (x := 𝓝[>] (0 : ℝ)) (slabIndex m)
      (f := fun (p : ℕ × ℕ) (ε : ℝ) =>
        if IsZigWord e₀ (((List.ofFn W).drop p.1).take (p.2 - p.1)) then (0 : ℂ) else
          ((M.toPicture.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ + ε)).wordIntegral
              ((List.ofFn W).take p.1).get *
            (((M.toPicture.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove
              (h₁ + ε)).wordIntegral (((List.ofFn W).drop p.1).take (p.2 - p.1)).get *
            ((M.toPicture.zigzag Z e₀ h₁ z₀ w ε).clipAbove (h₁ - ε)).wordIntegral
              ((List.ofFn W).drop p.2).get) (a := fun _ => 0) fun p hp => ?_
    · rw [Finset.sum_const_zero] at h1
      exact h1
    · by_cases hz : IsZigWord e₀ (((List.ofFn W).drop p.1).take (p.2 - p.1))
      · simp only [if_pos hz]
        exact tendsto_const_nhds
      · simp only [if_neg hz]
        exact hM.tendsto_zigzag_mixed Z e₀ z₀ hd hwin he₀ hstr W hW hD hp hz

end zigzag

/-- A linear functional on the connected sum of a fixed element and the sum over the words of
the picture of a Morse link cut at the levels `h₁ ± ε` tends, as `ε` tends to `0`, to its value
on the connected sum with the sum over the words of their integrals. -/
theorem LinkPicture.IsMorseLike.tendsto_dual_connectedSum_wordSum_clip {M : LinkPicture k}
    (hM : M.IsMorseLike) (h₁ : ℝ) (ℓ : Module.Dual ℂ (ReducedSpace ℂ k)) (i : Fin k)
    (A : ReducedSpace ℂ 1) (n : ℕ) :
    Tendsto (fun ε : ℝ => ℓ (ReducedSpace.connectedSum i A
        (wordSum M.up M.comp M.rank n (fun v => ∑ p ∈ Finset.range (n + 1),
          (M.toPicture.clipBelow (h₁ + ε)).wordIntegral ((List.ofFn v).take p).get *
            (M.toPicture.clipAbove (h₁ - ε)).wordIntegral ((List.ofFn v).drop p).get))))
      (𝓝[>] 0) (𝓝 (ℓ (ReducedSpace.connectedSum i A
        (wordSum M.up M.comp M.rank n M.toPicture.wordIntegral)))) :=
  tendsto_dual_wordSum (ℓ ∘ₗ ReducedSpace.connectedSum i A) M.up M.comp M.rank n _ _
    fun v hv hD =>
      M.toPicture.tendsto_sum_clip_wordIntegral_ofFn v h₁ (hM.integrableOn_wordIntegrand v hv hD)

/-- **The model factorisation for links.**  Let `M` be the picture of a Morse link whose edge
`e₀` is a straight line near the height `h₁`, which is not a critical level.  If the term of
degree `m` of the link pictures with a zigzag of size `ε` on the edge `e₀` at the height `h₁`
does not depend on the small size `ε`, then it is the term of degree `m` of the connected sum,
along the circle of the component of `e₀`, of the series of the open zigzag picture and the
series of `M`. -/
theorem LinkPicture.IsMorseLike.term_zigzag_eq {M : LinkPicture k} (hM : M.IsMorseLike)
    (Z : ZigzagProfile) (e₀ : Fin M.c) {h₁ d : ℝ} (z₀ : ℂ) {w : ℂ} (hw : w ≠ 0) (hd : 0 < d)
    (hwin : ∀ e, M.lo e ∉ Icc (h₁ - d) (h₁ + d) ∧ M.hi e ∉ Icc (h₁ - d) (h₁ + d))
    (he₀ : M.Alive e₀ h₁)
    (hstr : ∀ t ∈ Icc (h₁ - d) (h₁ + d), M.pos e₀ t = z₀ + w * ((t - h₁ : ℝ) : ℂ))
    (hN : ∀ ε ∈ Ioo 0 d, (M.zigzag Z e₀ h₁ z₀ w ε).IsMorseLike) (m : ℕ)
    (T : ReducedSpace ℂ k) (hT : ∀ ε ∈ Ioo 0 d, (M.zigzag Z e₀ h₁ z₀ w ε).term m = T) :
    T = ∑ p ∈ Finset.antidiagonal m,
      ReducedSpace.connectedSum (M.comp e₀) ((Z.picture (M.up e₀)).term p.1) (M.term p.2) := by
  classical
  have hlo : M.lo e₀ < h₁ - d := by
    by_contra hcon
    exact (hwin e₀).1 ⟨not_lt.1 hcon, by linarith [he₀.1]⟩
  have hhi : h₁ + d < M.hi e₀ := by
    by_contra hcon
    exact (hwin e₀).2 ⟨by linarith [he₀.2], not_lt.1 hcon⟩
  have key : T = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m • ∑ x ∈ Finset.antidiagonal m,
      ReducedSpace.connectedSum (M.comp e₀)
        (Invariance.wordSum ![M.up e₀, !M.up e₀, M.up e₀] x.1
          (fun y => (Z.picture (M.up e₀)).wordIntegral (List.ofFn y).get))
        (wordSum M.up M.comp M.rank x.2 M.toPicture.wordIntegral) := by
    rw [← sub_eq_zero]
    refine (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ℓ => ?_
    rw [map_sub, sub_eq_zero]
    have hev : (fun _ : ℝ => ℓ T) =ᶠ[𝓝[>] 0] fun ε : ℝ =>
        ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m *
          ((∑ x ∈ Finset.antidiagonal m,
            ℓ (ReducedSpace.connectedSum (M.comp e₀)
              (Invariance.wordSum ![M.up e₀, !M.up e₀, M.up e₀] x.1
                (fun y => (Z.picture (M.up e₀)).wordIntegral (List.ofFn y).get))
              (wordSum M.up M.comp M.rank x.2 (fun v => ∑ p ∈ Finset.range (x.2 + 1),
                (M.toPicture.clipBelow (h₁ + ε)).wordIntegral ((List.ofFn v).take p).get *
                  (M.toPicture.clipAbove (h₁ - ε)).wordIntegral ((List.ofFn v).drop p).get)))) +
            ℓ (wordSum (zigUp M.up e₀) (M.zigComp e₀) (M.zigRank e₀) m (fun W =>
              if (wordDiagram (zigUp M.up e₀) (M.zigComp e₀) (M.zigRank e₀) W).HasIsolatedChord
                then 0 else
                ∑ p ∈ slabIndex m,
                  if IsZigWord e₀ (((List.ofFn W).drop p.1).take (p.2 - p.1)) then 0 else
                    ((M.toPicture.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ + ε)).wordIntegral
                        ((List.ofFn W).take p.1).get *
                      (((M.toPicture.zigzag Z e₀ h₁ z₀ w ε).clipBelow (h₁ - ε)).clipAbove
                        (h₁ + ε)).wordIntegral
                          (((List.ofFn W).drop p.1).take (p.2 - p.1)).get *
                      ((M.toPicture.zigzag Z e₀ h₁ z₀ w ε).clipAbove (h₁ - ε)).wordIntegral
                        ((List.ofFn W).drop p.2).get))) := by
      filter_upwards [Ioo_mem_nhdsGT hd] with ε hε
      rw [← hT ε hε, LinkPicture.zigzag_term_eq Z e₀ z₀ hM.mem_order hM.nodup_order hε.1 hw
        (by linarith [hε.2]) (by linarith [hε.2]) (hN ε hε) m, map_smul, map_add, map_sum,
        smul_eq_mul]
    have hlim := ((tendsto_finsetSum (Finset.antidiagonal m) fun x _ =>
      hM.tendsto_dual_connectedSum_wordSum_clip h₁ ℓ (M.comp e₀)
        (Invariance.wordSum ![M.up e₀, !M.up e₀, M.up e₀] x.1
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
  rw [Picture.term_eq_smul_wordSum, LinkPicture.term_eq_smul_wordSum,
    map_smul (ReducedSpace.connectedSum (M.comp e₀)), LinearMap.smul_apply, map_smul, smul_smul,
    ← pow_add, Finset.mem_antidiagonal.1 hp, hG]
  rfl

end LinkInvariance

end Kontsevich

end
