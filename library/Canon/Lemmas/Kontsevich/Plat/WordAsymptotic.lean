/-
The holonomy of a braid word in hierarchical position is asymptotically the model of the word
between the regularising factors of the Knizhnik–Zamolodchikov associator.
-/
import Canon.Lemmas.Kontsevich.Plat.WordModelBraid
import Canon.Lemmas.KZAssociator.AsymptoticMaps

/-!
# The asymptotic holonomy of a letter and of a braid word

Families depend on a parameter `ε → 0⁺` and are compared up to negligible families
(`KZAssociator.AsympEq`).

## Main results

* `Kontsevich.Plat.asympEq_letter`: a slide, a half turn and a slide back, each asymptotically
  equal to its model, compose to the model of a letter between two exponentials of `log u`.
* `Kontsevich.Plat.asympEq_wordModel`: the letters of a word compose to
  `Kontsevich.Plat.wordModel` between the regularising factors.
-/

open Filter Topology
open StrandChord StrandChord.ChordAlgebra StrandChord.CompletedChordAlgebra KZAssociator Braid

noncomputable section

namespace Kontsevich

namespace Plat

section Letter

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  [∀ d, FiniteDimensional ℂ (𝒜 d)]

/-- The negative of a tempered function is tempered. -/
theorem neg_mem_tempered {c : ℝ → ℂ} (hc : c ∈ tempered) : (fun ε => -c ε) ∈ tempered :=
  tempered.neg_mem hc

/-- **The holonomy of a letter.**  If the holonomies of the three slabs of a letter, from the
bottom up a slide, a half turn and a slide back, are asymptotically equal to their models, the
holonomy of the letter is asymptotically equal to `exp (log u a') Φ(b, a') exp (s b) Φ(a, b)
exp (-log u a)`: the exponentials of the logarithm of the small distance `v` of the pair
cancel. -/
theorem asympEq_letter (a a' b : 𝒜 1) (s : ℂ) {H₁ H₂ H₃ : ℝ → GradedCompletion 𝒜} {u v : ℝ → ℂ}
    (hu : (fun ε => Complex.log (u ε)) ∈ tempered) (hv : (fun ε => Complex.log (v ε)) ∈ tempered)
    (h₁ : AsympEq 𝒜 H₁ fun ε => expS b (Complex.log (v ε)) * kzPhi a b *
      expS a (-Complex.log (u ε)))
    (h₂ : AsympEq 𝒜 H₂ fun _ => expS b s)
    (h₃ : AsympEq 𝒜 H₃ fun ε => expS a' (Complex.log (u ε)) * kzPhi b a' *
      expS b (-Complex.log (v ε))) :
    AsympEq 𝒜 (fun ε => H₃ ε * H₂ ε * H₁ ε) fun ε =>
      expS a' (Complex.log (u ε)) * (kzPhi b a' * expS b s * kzPhi a b) *
        expS a (-Complex.log (u ε)) := by
  have hT₁ : IsTempered 𝒜 fun ε => expS b (Complex.log (v ε)) * kzPhi a b *
      expS a (-Complex.log (u ε)) :=
    ((isTempered_expS b hv).mul (isTempered_const _)).mul (isTempered_expS a (neg_mem_tempered hu))
  have hT₂ : IsTempered 𝒜 fun _ : ℝ => expS b s := isTempered_const _
  have hT₃ : IsTempered 𝒜 fun ε => expS a' (Complex.log (u ε)) * kzPhi b a' *
      expS b (-Complex.log (v ε)) :=
    ((isTempered_expS a' hu).mul (isTempered_const _)).mul (isTempered_expS b (neg_mem_tempered hv))
  have h := ((h₃.mul h₂ hT₃ hT₂).mul h₁ (hT₃.mul hT₂) hT₁)
  have e : (fun ε => expS a' (Complex.log (u ε)) * kzPhi b a' * expS b (-Complex.log (v ε)) *
      expS b s * (expS b (Complex.log (v ε)) * kzPhi a b * expS a (-Complex.log (u ε)))) =
      fun ε => expS a' (Complex.log (u ε)) * (kzPhi b a' * expS b s * kzPhi a b) *
        expS a (-Complex.log (u ε)) := funext fun ε => by
    have hb : expS b (-Complex.log (v ε)) * expS b s * expS b (Complex.log (v ε)) = expS b s := by
      rw [← expS_add, ← expS_add]
      congr 1
      ring
    calc expS a' (Complex.log (u ε)) * kzPhi b a' * expS b (-Complex.log (v ε)) *
          expS b s * (expS b (Complex.log (v ε)) * kzPhi a b * expS a (-Complex.log (u ε)))
        = expS a' (Complex.log (u ε)) * kzPhi b a' *
            (expS b (-Complex.log (v ε)) * expS b s * expS b (Complex.log (v ε))) * kzPhi a b *
            expS a (-Complex.log (u ε)) := by simp only [mul_assoc]
      _ = expS a' (Complex.log (u ε)) * (kzPhi b a' * expS b s * kzPhi a b) *
            expS a (-Complex.log (u ε)) := by rw [hb]; simp only [mul_assoc]
  rw [e] at h
  exact h

end Letter

variable {N : ℕ}

/-- The regularising factors at `log ε` and at `-log ε` are tempered. -/
theorem isTempered_expS_log (a : degreePart ℂ (Fin N) 1) :
    IsTempered (degreePart ℂ (Fin N)) (fun ε : ℝ => expS a (Real.log ε)) ∧
      IsTempered (degreePart ℂ (Fin N)) fun ε : ℝ => expS a (-(Real.log ε : ℂ)) :=
  ⟨isTempered_expS a log_mem_tempered, isTempered_expS a (neg_mem_tempered log_mem_tempered)⟩

/-- **The holonomy of a braid word in hierarchical position.**  Let `H i` be the holonomy of the
letter number `i` of the word `W`, the first letter on top.  If every `H i` is asymptotically
equal to the model of its letter between the exponentials at `log ε` and `-log ε` of the sums
`C_p` of the placements above and below the letter, the holonomy of the word, the product of the
`H i`, is asymptotically equal to the model of the word between the regularising factors of the
placements above and below the word. -/
theorem asympEq_wordModel (W : List (Fin (N - 1) × Bool))
    (H : ℕ → ℝ → CompletedChordAlgebra ℂ (Fin N))
    (hH : ∀ (i : ℕ) (hi : i < W.length), AsympEq (degreePart ℂ (Fin N)) (H i) fun ε =>
      expS (edgeChordSum (strandPerm (W.drop i)) (lowerPlace W[i].1)) (Real.log ε) *
        letterModel (strandPerm (W.drop (i + 1))) W[i].1 W[i].2 *
        expS (edgeChordSum (strandPerm (W.drop (i + 1))) (lowerPlace W[i].1))
          (-(Real.log ε : ℂ))) :
    AsympEq (degreePart ℂ (Fin N)) (fun ε => ((List.range W.length).map fun i => H i ε).prod)
      fun ε => expS (regGen (strandPerm W)) (Real.log ε) * wordModel W *
        expS (regGen (1 : Equiv.Perm (Fin N))) (-(Real.log ε : ℂ)) := by
  induction W generalizing H with
  | nil =>
    have e : (fun ε : ℝ => expS (regGen (strandPerm ([] : List (Fin (N - 1) × Bool))))
        (Real.log ε) * wordModel ([] : List (Fin (N - 1) × Bool)) *
        expS (regGen (1 : Equiv.Perm (Fin N))) (-(Real.log ε : ℂ))) =
        fun ε => ((List.range ([] : List (Fin (N - 1) × Bool)).length).map fun i => H i ε).prod :=
      funext fun ε => by
        show expS (regGen 1) (Real.log ε) * 1 * expS (regGen 1) (-(Real.log ε : ℂ)) = 1
        rw [mul_one, expS_mul_neg]
    rw [e]
    exact AsympEq.refl _
  | cons a W ih =>
    obtain ⟨p, b⟩ := a
    have h0 := hH 0 (Nat.succ_pos _)
    have hrest := ih (fun i => H (i + 1)) fun i hi => hH (i + 1) (Nat.succ_lt_succ hi)
    have hT0 := ((isTempered_expS_log (edgeChordSum (strandPerm ((p, b) :: W))
        (lowerPlace p))).1.mul (isTempered_const (letterModel (strandPerm W) p b))).mul
      (isTempered_expS_log (edgeChordSum (strandPerm W) (lowerPlace p))).2
    have hTrest := ((isTempered_expS_log (regGen (strandPerm W))).1.mul
        (isTempered_const (wordModel W))).mul
      (isTempered_expS_log (regGen (1 : Equiv.Perm (Fin N)))).2
    have h := h0.mul hrest hT0 hTrest
    have eL : (fun ε => H 0 ε * ((List.range W.length).map fun i => H (i + 1) ε).prod) =
        fun ε => ((List.range ((p, b) :: W).length).map fun i => H i ε).prod :=
      funext fun ε => by
        rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.prod_cons,
          List.map_map]
        rfl
    have eR : (fun ε : ℝ => expS (edgeChordSum (strandPerm ((p, b) :: W)) (lowerPlace p))
          (Real.log ε) * letterModel (strandPerm W) p b *
          expS (edgeChordSum (strandPerm W) (lowerPlace p)) (-(Real.log ε : ℂ)) *
        (expS (regGen (strandPerm W)) (Real.log ε) * wordModel W *
          expS (regGen (1 : Equiv.Perm (Fin N))) (-(Real.log ε : ℂ)))) =
        fun ε => expS (regGen (strandPerm ((p, b) :: W))) (Real.log ε) *
          wordModel ((p, b) :: W) * expS (regGen (1 : Equiv.Perm (Fin N))) (-(Real.log ε : ℂ)) :=
      funext fun ε => by
        have hreg := regGen_letter (strandPerm W) p b (Real.log ε)
        have hinv : expS (regGen (strandPerm W)) (-(Real.log ε : ℂ)) *
            expS (regGen (strandPerm W)) (Real.log ε) = 1 := expS_neg_mul _ _
        show expS (edgeChordSum (strandPerm W * BraidGroup.adjSwap N p) (lowerPlace p))
            (Real.log ε) * letterModel (strandPerm W) p b *
            expS (edgeChordSum (strandPerm W) (lowerPlace p)) (-(Real.log ε : ℂ)) *
          (expS (regGen (strandPerm W)) (Real.log ε) * wordModel W *
            expS (regGen (1 : Equiv.Perm (Fin N))) (-(Real.log ε : ℂ))) =
          expS (regGen (strandPerm W * BraidGroup.adjSwap N p)) (Real.log ε) *
            (letterModel (strandPerm W) p b * wordModel W) *
            expS (regGen (1 : Equiv.Perm (Fin N))) (-(Real.log ε : ℂ))
        rw [← hreg]
        calc expS (regGen (strandPerm W * BraidGroup.adjSwap N p)) (Real.log ε) *
              letterModel (strandPerm W) p b *
              expS (regGen (strandPerm W)) (-(Real.log ε : ℂ)) *
            (expS (regGen (strandPerm W)) (Real.log ε) * wordModel W *
              expS (regGen (1 : Equiv.Perm (Fin N))) (-(Real.log ε : ℂ)))
            = expS (regGen (strandPerm W * BraidGroup.adjSwap N p)) (Real.log ε) *
              letterModel (strandPerm W) p b *
              (expS (regGen (strandPerm W)) (-(Real.log ε : ℂ)) *
                expS (regGen (strandPerm W)) (Real.log ε)) * wordModel W *
              expS (regGen (1 : Equiv.Perm (Fin N))) (-(Real.log ε : ℂ)) := by
              simp only [mul_assoc]
          _ = expS (regGen (strandPerm W * BraidGroup.adjSwap N p)) (Real.log ε) *
              (letterModel (strandPerm W) p b * wordModel W) *
              expS (regGen (1 : Equiv.Perm (Fin N))) (-(Real.log ε : ℂ)) := by
              rw [hinv, mul_one]
              simp only [mul_assoc]
    rw [eL] at h
    rw [← eR]
    exact h

end Plat

end Kontsevich
