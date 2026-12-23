/-
The limit of the integral of a framed knot and its push-offs, from the limits of the words.
-/
import Canon.Lemmas.Kontsevich.Invariance.BridgeMorse
import Canon.Lemmas.Kontsevich.Pushoff.Family
import Canon.Lemmas.Kontsevich.Pushoff.Transversal
import Canon.Lemmas.Kontsevich.Pushoff.WordSum

/-!
# The limit of the integral of a framed knot and its push-offs

A chord between a knot `K` and its push-off starts on `K` and ends on the push-off, so every pair of
different edges occurs twice, in its two orders.  The signs, the iterated integrals and the diagrams
of words do not depend on these orders.  So the sum over the words of pairs of different edges is
`2 ^ m` times the sum over the words of pairs `e < f`, and the factor `(4πi)⁻ᵐ` turns into the
factor `(2πi)⁻ᵐ` of the Kontsevich integral.

## Main results

* `Kontsevich.Pushoff.sum_words_ne`: the sum over the words of pairs of different edges.
* `Kontsevich.Pushoff.tendsto_term_of_words`: the limit of the integral, from the limits of the
  words.
-/

open scoped Topology

open ChordDiagram MeasureTheory Set Filter

noncomputable section

namespace Kontsevich

namespace Pushoff

open Invariance

/-! ### The two orders of the edges of a pair -/

/-- A function of words of pairs that does not depend on the orders of the pairs has over the words
of pairs of different entries `2 ^ m` times the sum over the words of increasing pairs. -/
theorem sum_words_ne {c m : ℕ} (a : (Fin m → Fin c × Fin c) → ℂ)
    (ha : ∀ w w' : Fin m → Fin c × Fin c, (∀ j, (w j).1 < (w j).2) →
      (∀ j, w' j = w j ∨ w' j = (w j).swap) → a w' = a w) :
    ∑ w : Fin m → Fin c × Fin c, (if ∀ j, (w j).1 ≠ (w j).2 then a w else 0) =
      2 ^ m * ∑ w : Fin m → Fin c × Fin c, if ∀ j, (w j).1 < (w j).2 then a w else 0 := by
  classical
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  -- the increasing word of a word
  obtain ⟨σ, hσ⟩ : ∃ σ : (Fin m → Fin c × Fin c) → Fin m → Fin c × Fin c,
      ∀ w j, σ w j = if (w j).1 < (w j).2 then w j else (w j).swap := ⟨_, fun _ _ => rfl⟩
  have hmaps : ∀ w ∈ Finset.univ.filter fun w : Fin m → Fin c × Fin c => ∀ j, (w j).1 ≠ (w j).2,
      σ w ∈ Finset.univ.filter fun w : Fin m → Fin c × Fin c => ∀ j, (w j).1 < (w j).2 := by
    intro w hw
    rw [Finset.mem_filter] at hw ⊢
    refine ⟨Finset.mem_univ _, fun j => ?_⟩
    rw [hσ]
    split_ifs with h
    · exact h
    · exact lt_of_le_of_ne (not_lt.1 h) (hw.2 j).symm
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hv' := (Finset.mem_filter.1 hv).2
  have hfib : (Finset.univ.filter fun w : Fin m → Fin c × Fin c => ∀ j, (w j).1 ≠ (w j).2).filter
      (fun w => σ w = v) = Fintype.piFinset fun j => {v j, (v j).swap} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨-, rfl⟩ j
      rw [hσ]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr (Prod.swap_swap _).symm
    · intro hw
      refine ⟨fun j => ?_, funext fun j => ?_⟩
      · rcases hw j with h | h <;> rw [h]
        · exact (hv' j).ne
        · exact (hv' j).ne'
      · rw [hσ]
        rcases hw j with h | h <;> rw [h]
        · exact if_pos (hv' j)
        · exact (if_neg (hv' j).not_gt).trans (Prod.swap_swap _)
  have hcard : (Fintype.piFinset fun j => ({v j, (v j).swap} : Finset (Fin c × Fin c))).card =
      2 ^ m := by
    rw [Fintype.card_piFinset, Finset.prod_congr rfl fun j _ => Finset.card_pair
      fun h => (hv' j).ne (congrArg Prod.fst h), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [hfib, Finset.sum_congr rfl fun w hw => ha v w hv' fun j => ?_, Finset.sum_const, hcard,
    nsmul_eq_mul]
  · push_cast
    rfl
  · simpa using Fintype.mem_piFinset.1 hw j

variable {m : ℕ}

/-- The sign of a word does not depend on the orders of its pairs. -/
theorem wordSign_congr {c : ℕ} (up : Fin c → Bool) {w w' : Fin m → Fin c × Fin c}
    (h : ∀ j, w' j = w j ∨ w' j = (w j).swap) : wordSign up w' = wordSign up w := by
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases h j with h | h <;> rw [h]
  exact mul_comm _ _

/-- The iterated integral of a word does not depend on the orders of its pairs. -/
theorem wordIntegral_congr (M : Picture) {w w' : Fin m → Fin M.c × Fin M.c}
    (h : ∀ j, w' j = w j ∨ w' j = (w j).swap) : M.wordIntegral w' = M.wordIntegral w := by
  classical
  refine congrArg (fun f : (Fin m → ℝ) → ℂ => ∫ τ in {τ : Fin m → ℝ | StrictAnti τ}, f τ)
    (funext fun τ => Finset.prod_congr rfl fun j _ => ?_)
  rcases h j with h | h <;> rw [h]
  refine if_congr and_comm ?_ rfl
  change (deriv (M.pos (w j).2) (τ j) - deriv (M.pos (w j).1) (τ j)) /
      (M.pos (w j).2 (τ j) - M.pos (w j).1 (τ j)) =
    (deriv (M.pos (w j).1) (τ j) - deriv (M.pos (w j).2) (τ j)) /
      (M.pos (w j).1 (τ j) - M.pos (w j).2 (τ j))
  rw [← neg_sub (deriv (M.pos (w j).1) (τ j)), ← neg_sub (M.pos (w j).1 (τ j)), neg_div_neg_eq]

/-- The diagram of a word of pairs of different edges does not depend on the orders of the
pairs. -/
theorem wordDiagram_congr {c : ℕ} (up : Fin c → Bool) {w w' : Fin m → Fin c × Fin c}
    (hw : ∀ j, (w j).1 ≠ (w j).2) (h : ∀ j, w' j = w j ∨ w' j = (w j).swap) :
    wordDiagram up w' = wordDiagram up w := by
  classical
  have hinj : ∀ (j : Fin m) (b : Bool) (j' : Fin m) (b' : Bool),
      ((0 : Fin 1), footCoord up m j (bif b then (w j).2 else (w j).1)) =
        ((0 : Fin 1), footCoord up m j' (bif b' then (w j').2 else (w j').1)) →
          j = j' ∧ b = b' := by
    intro j b j' b' hjb
    obtain ⟨he, hj⟩ := footCoord_injective up j.2 j'.2 (Prod.ext_iff.1 hjb).2
    obtain rfl : j = j' := Fin.ext hj
    refine ⟨rfl, ?_⟩
    cases b <;> cases b'
    · rfl
    · exact absurd he (hw j)
    · exact absurd he (hw j).symm
    · rfl
  have hflip := ofEndpoints_relabel
    (fun j b => ((0 : Fin 1), footCoord up m j (bif b then (w j).2 else (w j).1))) hinj 1
    fun j => decide (w' j ≠ w j)
  refine Eq.trans ?_ hflip
  unfold wordDiagram
  congr 1
  funext j b
  rw [Equiv.Perm.one_apply]
  by_cases hj : w' j = w j
  · simp [hj]
  · have hs := (h j).resolve_left hj
    have hd : decide (w' j ≠ w j) = true := decide_eq_true hj
    rw [hd, hs]
    cases b <;> rfl

/-! ### The limit -/

variable {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {G : ℝ → Knot3} {c : ℕ}
  {s : Fin (c + 1) → ℝ} {up : Fin c → Bool} {ξ : Fin c → ℝ → ℝ → ℝ} {ε η : ℝ}

/-- **The limit of the integral of a framed knot and its push-offs, from the limits of the words.**
Let the value at the diagram of a word `w` of a function that vanishes on the diagrams with an
isolated chord have, integrated against the form of the word, for the push-offs at the distances
`u → 0` the limit known from the knot if the edges of every pair of `w` are different, and the
limit `0` otherwise.  Then the integral of `K` and its push-offs tends to the Kontsevich integral of
`K` among unframed chord diagrams. -/
theorem tendsto_term_of_words (h : IsArcs K G s up ξ ε η)
    (hwords : ∀ (w : Fin m → Fin c × Fin c) (g : OnCircles 1 → ℂ),
      (∀ D : OnCircles 1, D.HasIsolatedChord → g D = 0) →
      Tendsto (fun u => ∫ τ in {τ : Fin m → ℝ | StrictAnti τ},
          mixedIntegrand ((family G s up ξ).pic 0) (fun f => (family G s up ξ).pos f u) w τ *
            g (mixedDiagram (G 0) (G u) s w τ)) (𝓝[>] 0)
        (𝓝 (if ∀ j, (w j).1 ≠ (w j).2 then
          ((family G s up ξ).pic 0).wordIntegral w * g (wordDiagram up w) else 0)))
    (ψ : ReducedSpace ℂ 1 →ₗ[ℂ] ℂ) :
    Tendsto (fun u => ψ (Space.toReduced ℂ 1 (preliminaryFramedIntegral.term K u m))) (𝓝[>] 0)
      (𝓝 (ψ (integral.term K.toLink m))) := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : OnCircles 1 → ℂ, ∀ D, g D = ψ (ReducedSpace.of ℂ D) := ⟨_, fun _ => rfl⟩
  have hg0 : ∀ D : OnCircles 1, D.HasIsolatedChord → g D = 0 := by
    intro D hD
    rw [hg, ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ hD, map_zero]
  -- the integral as a sum over the words
  obtain ⟨d, hd, hdist⟩ := exists_mul_abs_le_norm_shiftPoint_sub K
  have hΛ : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds h.zero_mem
  have hsum : ∀ᶠ u in 𝓝[>] (0 : ℝ),
      ψ (Space.toReduced ℂ 1 (preliminaryFramedIntegral.term K u m)) =
        ((4 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m * ∑ w : Fin m → Fin c × Fin c,
          (wordSign up w : ℂ) * ∫ τ in {τ : Fin m → ℝ | StrictAnti τ},
            mixedIntegrand ((family G s up ξ).pic 0) (fun f => (family G s up ξ).pos f u) w τ *
              g (mixedDiagram (G 0) (G u) s w τ) := by
    filter_upwards [nhdsWithin_le_nhds hdist, nhdsWithin_le_nhds hΛ, self_mem_nhdsWithin]
      with u hu huΛ hu0
    have hP : ((family G s up ξ).pic 0).PresentsBy K.toLink s := by
      rw [← h.apply_zero]
      exact h.arcs.presentsBy h.zero_mem
    have hP' : Picture.PresentsBy { (family G s up ξ).pic 0 with
        pos := fun f => (family G s up ξ).pos f u } (G u) s :=
      { h.arcs.presentsBy huΛ with
        lo := fun e => (h.lo_eq huΛ e).symm.trans ((h.arcs.presentsBy huΛ).lo e)
        hi := fun e => (h.hi_eq huΛ e).symm.trans ((h.arcs.presentsBy huΛ).hi e) }
    have hu0' : 0 < d * |u| := mul_pos hd (abs_pos.2 (ne_of_gt hu0))
    have hterm := apply_term_eq (m := m) hP hP' (funext (h.apply u huΛ)) hu0'
      (fun x y => by
        rw [h.apply u huΛ, norm_sub_rev]
        exact hu x y) (ψ.comp (Space.toReduced ℂ 1))
    rw [LinearMap.comp_apply] at hterm
    rw [hterm]
    simp only [LinearMap.comp_apply, Space.toReduced_of, ← hg, h.apply_zero]
    rfl
  refine Tendsto.congr' (hsum.mono fun u hu => hu.symm) ?_
  have hlim := (tendsto_finsetSum Finset.univ fun (w : Fin m → Fin c × Fin c) _ =>
    (hwords w g hg0).const_mul (wordSign up w : ℂ)).const_mul
      (((4 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m)
  refine hlim.trans (le_of_eq (congrArg 𝓝 ?_))
  -- the Kontsevich integral as a sum over the words
  have hP : ((family G s up ξ).pic 0).Presents K.toLink := by
    rw [← h.apply_zero]
    exact h.arcs.presents h.zero_mem
  have hpow : ((4 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m * 2 ^ m =
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m := by
    rw [← mul_pow]
    congr 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp
    norm_num
  have hterm : ψ (integral.term K.toLink m) = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m *
      ∑ w : Fin m → Fin c × Fin c, if ∀ j, (w j).1 < (w j).2 then (wordSign up w : ℂ) *
        (((family G s up ξ).pic 0).wordIntegral w * g (wordDiagram up w)) else 0 := by
    rw [integral_term_eq_of_presents hP (h.morse.pic isOpen_Ioo h.zero_mem) m, Picture.term,
      map_smul, smul_eq_mul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : ∀ j, (w j).1 < (w j).2
    · rw [if_pos hw, map_smul, smul_eq_mul, ← hg, mul_assoc]
      exact (if_pos hw).symm
    · rw [if_neg hw, map_zero]
      exact (if_neg hw).symm
  have hsymm := sum_words_ne (c := c) (m := m) (fun w => (wordSign up w : ℂ) *
    (((family G s up ξ).pic 0).wordIntegral w * g (wordDiagram up w))) fun w w' hw hww' => by
      rw [wordSign_congr up hww', wordDiagram_congr up (fun j => (hw j).ne) hww',
        wordIntegral_congr ((family G s up ξ).pic 0) hww']
  rw [hterm, ← hpow, mul_assoc (((4 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m), ← hsymm]
  simp only [mul_ite, mul_zero]

end Pushoff

end Kontsevich

end
