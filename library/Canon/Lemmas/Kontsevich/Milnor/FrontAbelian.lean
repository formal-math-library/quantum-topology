/-
The transport of the connection of a Wirtinger–KZ family down the front edge of the box of a
Morse string link is trivial when the variables are made to commute.
-/
import Canon.Lemmas.Kontsevich.Milnor.FrontPhase
import Canon.Lemmas.Kontsevich.Milnor.Holonomy
import Canon.Lemmas.Kontsevich.Milnor.WirtingerKZConservation

/-!
# The front edge, with commuting variables

Along the front edge of the box of a Morse string link the connection of a solution `Θ` of the
Wirtinger–KZ system is `StringPicture.frontRate`.  The coefficients of every `Θ_f` on the words
of a length `d` add up to `1` for `d = 1` and to `0` otherwise, as for a variable; so the
coefficients of the connection on the words of length `d` add up to zero for `d ≠ 1`, and for
`d = 1` to the derivative of the potential of `Canon.Lemmas.Kontsevich.Milnor.FrontPhase` along
the edge.  That potential has the same value at both ends of the edge.  Hence the coefficients
of a transport of the connection down the front edge add up to zero on the words of each
positive length: after the substitution of one variable for all the variables, the holonomy of
the front edge is `1`.

## Main results

* `StringPicture.IsWirtingerKZ.wordSum_frontRate`: the sums of the coefficients of the
  connection along the front edge.
* `exists_frontPhase_frontRate`: the potential along the front edge, in the parameter of the
  edge.
* `IsWordTransport.wordSum_front_eq_zero`: the sums of the coefficients of a transport down the
  front edge vanish in positive degrees.
-/

open Set
open scoped Real

noncomputable section

namespace Kontsevich

namespace Milnor

variable {m : ℕ} {M : StringPicture m} {Θ : Fin M.c → ℝ → List (Fin m) → ℂ}

open Classical in
/-- The coefficients of the connection of a solution of the Wirtinger–KZ system along the front
edge of a box add up, on the words of length `d`, to zero for `d ≠ 1`, and for `d = 1` to
`(2πi)⁻¹` times the sum over the edges `f` that live at the height of the sign of `f` times the
value of `dlog (z - z_f(t))` on the velocity of the front edge. -/
theorem StringPicture.IsWirtingerKZ.wordSum_frontRate {h : ℝ} {p : Fin m → ℂ}
    (hΘ : M.IsWirtingerKZ Θ) (hM : M.IsMorseLike h p) (width height s : ℝ) (d : ℕ) :
    wordSum d (M.frontRate Θ width height s) =
      if d = 1 then (2 * (π : ℂ) * Complex.I)⁻¹ *
        ∑ f : Fin M.c, if M.Alive f (height * (1 - s)) then
          M.dir f * ((0 - deriv (M.pos f) (height * (1 - s)) * ((-height : ℝ) : ℂ)) /
            ((((width / 2 : ℝ) : ℂ) - Complex.I) - M.pos f (height * (1 - s)))) else 0
      else 0 := by
  have hsum : ∀ x : List (Fin m) → ℂ, wordSum d x = ∑ v : Fin d → Fin m, x (List.ofFn v) := by
    intro x
    symm
    refine Finset.sum_nbij (fun v => List.ofFn v) (fun v _ => ?_) ?_ ?_ (fun _ _ => rfl)
    · rw [mem_wordsOfLength, List.length_ofFn]
    · exact fun v _ v' _ hv => List.ofFn_injective hv
    · intro w hw
      have hlen : w.length = d := mem_wordsOfLength.1 (Finset.mem_coe.1 hw)
      subst hlen
      exact ⟨w.get, Finset.mem_coe.2 (Finset.mem_univ _), List.ofFn_get w⟩
  have hΘsum : ∀ f, M.Alive f (height * (1 - s)) →
      ∑ w ∈ wordsOfLength m d, Θ f (height * (1 - s)) w = if d = 1 then 1 else 0 := by
    intro f hf
    have h1 := hsum (Θ f (height * (1 - s)))
    rw [wordSum] at h1
    rw [h1]
    exact hΘ.sum_ofFn hM f ⟨hf.1.le, hf.2.le⟩ d
  have key : wordSum d (M.frontRate Θ width height s) = (2 * (π : ℂ) * Complex.I)⁻¹ *
      ∑ f : Fin M.c, if M.Alive f (height * (1 - s)) then
        M.dir f * (if d = 1 then 1 else 0) *
          ((0 - deriv (M.pos f) (height * (1 - s)) * ((-height : ℝ) : ℂ)) /
            ((((width / 2 : ℝ) : ℂ) - Complex.I) - M.pos f (height * (1 - s)))) else 0 := by
    simp only [wordSum, StringPicture.frontRate, StringPicture.connection_apply]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : M.Alive f (height * (1 - s))
    · simp only [if_pos hf]
      rw [← hΘsum f hf, Finset.mul_sum, Finset.sum_mul]
    · simp only [if_neg hf]
      exact Finset.sum_const_zero
  rw [key]
  split_ifs with hd
  · simp
  · simp

/-- **The potential along the front edge.**  Let the string picture `M` present the Morse string
link `T`, and let `Θ` solve the Wirtinger–KZ system of `M`.  There are a function `C` on the
parameters of the front edge of the box and a countable set `S` of parameters such that `C` is
continuous on `[0, 1]`, takes the same value at both ends, and has at every parameter `s` of
`(0, 1)` off `S` the derivative given by the sum of the coefficients of the connection along the
front edge on the words of length `1`; the coefficients on the words of every other length add
up to zero. -/
theorem exists_frontPhase_frontRate {T : TangleB m 0} {p : Fin m → ℝ} (hT : T.IsStringLink p)
    (hMT : M.Presents T) (hML : M.IsMorseLike T.height (fun i => ((p i : ℝ) : ℂ)))
    (hΘ : M.IsWirtingerKZ Θ) :
    ∃ (C : ℝ → ℂ) (S : Set ℝ), S.Countable ∧ ContinuousOn C (Icc 0 1) ∧ C 1 = C 0 ∧
      (∀ s ∈ Ioo (0 : ℝ) 1 \ S,
        HasDerivAt C (wordSum 1 (M.frontRate Θ T.width T.height s)) s) ∧
      ∀ s ∈ Ioo (0 : ℝ) 1 \ S, ∀ d, d ≠ 1 → wordSum d (M.frontRate Θ T.width T.height s) = 0 := by
  classical
  obtain ⟨C₀, hC₀c, hC₀d, hC₀e⟩ := exists_frontPhase hT hMT hML
  have hh := T.height_pos
  have hginj : Function.Injective fun s : ℝ => T.height * (1 - s) := fun s s' hss => by
    have h2 : 1 - s = 1 - s' := mul_left_cancel₀ hh.ne' hss
    linarith
  have hgc : Continuous fun s : ℝ => T.height * (1 - s) := by fun_prop
  have hgmem : ∀ s ∈ Icc (0 : ℝ) 1, T.height * (1 - s) ∈ Icc 0 T.height := fun s hs =>
    ⟨mul_nonneg hh.le (by linarith [hs.2]), by
      have : T.height * (1 - s) ≤ T.height * 1 :=
        mul_le_mul_of_nonneg_left (by linarith [hs.1]) hh.le
      simpa using this⟩
  have hSc : (⋃ f : Fin M.c,
      (fun s : ℝ => T.height * (1 - s)) ⁻¹' {M.lo f, M.hi f}).Countable :=
    countable_iUnion fun f => ((Set.toFinite {M.lo f, M.hi f}).preimage
      hginj.injOn).countable
  refine ⟨fun s => C₀ (T.height * (1 - s)), _, hSc, hC₀c.comp hgc.continuousOn hgmem, ?_, ?_, ?_⟩
  · change C₀ (T.height * (1 - 1)) = C₀ (T.height * (1 - 0))
    rw [sub_self, mul_zero, sub_zero, mul_one]
    exact hC₀e
  · intro s hs
    have hreg : ∀ f, T.height * (1 - s) ≠ M.lo f ∧ T.height * (1 - s) ≠ M.hi f := by
      intro f
      have hnot : s ∉ (fun s : ℝ => T.height * (1 - s)) ⁻¹' {M.lo f, M.hi f} :=
        fun hmem => hs.2 (mem_iUnion.2 ⟨f, hmem⟩)
      rw [mem_preimage, mem_insert_iff, mem_singleton_iff, not_or] at hnot
      exact hnot
    have hIoo : T.height * (1 - s) ∈ Ioo 0 T.height :=
      ⟨mul_pos hh (by linarith [hs.1.2]), by
        have : T.height * (1 - s) < T.height * 1 :=
          mul_lt_mul_of_pos_left (by linarith [hs.1.1]) hh
        simpa using this⟩
    have h1 := hC₀d (T.height * (1 - s)) hIoo hreg
    have h2 : HasDerivAt (fun s : ℝ => T.height * (1 - s)) (-T.height) s := by
      have h3 : HasDerivAt (fun s : ℝ => T.height * (1 - s)) (T.height * (0 - 1)) s :=
        ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).const_mul T.height
      simpa using h3
    have h4 := h1.scomp s h2
    rw [hΘ.wordSum_frontRate hML, if_pos rfl]
    refine h4.congr_deriv ?_
    rw [Complex.real_smul, mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : M.Alive f (T.height * (1 - s))
    · simp only [if_pos hf]
      rw [← neg_sub (((T.width / 2 : ℝ) : ℂ) - Complex.I) (M.pos f (T.height * (1 - s))),
        div_neg]
      ring
    · simp only [if_neg hf, mul_zero]
  · intro s _ d hd
    rw [hΘ.wordSum_frontRate hML, if_neg hd]

/-- **The front edge with commuting variables.**  Let the string picture `M` present the Morse
string link `T`, and let `Θ` solve the Wirtinger–KZ system of `M`.  The coefficients of the end
value of a transport of the connection of `Θ` down the front edge of the box add up to zero on
the words of each positive length. -/
theorem IsWordTransport.wordSum_front_eq_zero {T : TangleB m 0} {p : Fin m → ℝ}
    (hT : T.IsStringLink p) (hMT : M.Presents T)
    (hML : M.IsMorseLike T.height (fun i => ((p i : ℝ) : ℂ))) (hΘ : M.IsWirtingerKZ Θ)
    {G : ℝ → List (Fin m) → ℂ} {S : Set ℝ} (hS : S.Countable)
    (hG : IsWordTransport (M.frontRate Θ T.width T.height) G 0 1 S) {d : ℕ} (hd : 1 ≤ d) :
    wordSum d (G 1) = 0 := by
  obtain ⟨C, S', hS', hCc, hC1, hCd, hC0⟩ := exists_frontPhase_frontRate hT hMT hML hΘ
  have h := (hG.mono (subset_union_left (t := S'))).wordSum_eq_pow (hS.union hS') hCc
    (fun s hs => hCd s ⟨hs.1, fun hmem => hs.2 (Or.inr hmem)⟩)
    (fun s hs => hC0 s ⟨hs.1, fun hmem => hs.2 (Or.inr hmem)⟩) d 1
    ⟨zero_le_one, le_refl _⟩
  rw [h, hC1, sub_self, zero_pow (by omega), zero_div]

end Milnor

end Kontsevich

end
