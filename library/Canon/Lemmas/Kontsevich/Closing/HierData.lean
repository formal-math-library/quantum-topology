/-
The hierarchical plat data that carry a string picture.
-/
import Canon.Lemmas.Kontsevich.Closing.InsertFamily
import Canon.Lemmas.Kontsevich.Closing.NestPath
import Canon.Lemmas.Kontsevich.Plat.DatumMoves
import Canon.Lemmas.Kontsevich.Plat.HierParameters
import Canon.Lemmas.StrandChord.ClosedPlat.Middle
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# The hierarchical data around a string picture

At the scale `u` the tips of the data stand over the hierarchical base points.  Coming down from
the height `1` to `1/2` the strands follow the word of the nesting, so that the ascending strands
come to the first places; from `1/2` to `1/4` these move along the real axis to the scaled ends
`u ^ m • p` of the string picture.  The lower half is the mirror image.

* `Kontsevich.Closing.nestTop`: the permutation of the nesting.
* `Kontsevich.Closing.hierClosing`: the family of data.
* `Kontsevich.Closing.isCarrier_hierClosing`: it carries the string picture.
-/

open Set Filter

open scoped ContDiff Topology

noncomputable section

namespace Kontsevich

namespace Closing

open Plat Braid StrandChord.Plat StrandChord.SlicedPlat StrandChord.ClosedPlat

variable {m : ℕ}

/-- The permutation of a slide is that of its braid. -/
theorem toPerm_slideBraid {N : ℕ} (i k : ℕ) :
    BraidGroup.toPerm N (slideBraid N i k) = slidePerm N i k := by
  induction k generalizing i with
  | zero => exact map_one _
  | succ k ih =>
    have hletter : ∀ i, BraidGroup.toPerm N (letterBraid N i) = sw N i := by
      intro i
      unfold letterBraid sw
      split_ifs
      · exact BraidGroup.toPerm_σ _
      · exact map_one _
    rw [slideBraid, slidePerm, map_mul, map_mul, ih, hletter, hletter, mul_assoc]

variable (m) in
/-- The place on top of the strand of the nesting from a place below. -/
def nestTop : Equiv.Perm (Fin (2 * m)) :=
  BraidGroup.toPerm (2 * m) (BraidGroup.mk (2 * m) (FreeGroup.mk (nestWord (2 * m) m)))

/-- The permutation of the nesting is that of the nested position. -/
theorem nestTop_eq : nestTop m = nestPerm (2 * m) m := by
  have h : ∀ q, BraidGroup.toPerm (2 * m) (nestBraid (2 * m) q) = nestPerm (2 * m) q := by
    intro q
    induction q with
    | zero => exact map_one _
    | succ q ih => rw [nestBraid, nestPerm, map_mul, ih, toPerm_slideBraid]
  rw [nestTop, mk_nestWord, h]

/-- The first places of the nesting are the even places on top. -/
theorem nestTop_symm_even (k : Fin m) : ((nestTop m).symm (even k)).val = k.val := by
  have h : nestTop m ⟨k.val, by omega⟩ = even k := Fin.ext (by
    rw [nestTop_eq, nestPerm_val le_rfl, val_even, if_pos k.isLt])
  rw [← h, Equiv.symm_apply_apply]

/-- The last places of the nesting are the odd places on top. -/
theorem le_nestTop_symm_odd (k : Fin m) : m ≤ ((nestTop m).symm (odd k)).val := by
  by_contra hlt
  have h := congrArg Fin.val ((nestTop m).apply_symm_apply (odd k))
  rw [nestTop_eq] at h hlt
  rw [nestPerm_val le_rfl, if_pos (not_le.1 hlt), val_odd] at h
  omega

/-- The move of a strand from the place of the nesting to the window. -/
def adapterShift (r : Fin m → ℝ) (π : Equiv.Perm (Fin m)) (u : ℝ) (j : Fin (2 * m)) : ℝ :=
  if isUp j then u ^ m * r (π.symm (slot j)) - hierBase (2 * m) u ((nestTop m).symm j) else 0

/-- A strand of the upper half of the data. -/
def upperStrand (r : Fin m → ℝ) (π : Equiv.Perm (Fin m)) (u : ℝ) (j : Fin (2 * m)) (t : ℝ) : ℂ :=
  wordPath (hierBase (2 * m) u) (hierRadius (2 * m) u) (nestWord (2 * m) m) ((nestTop m).symm j)
      (4 * t - 3) + (((1 - Real.smoothTransition (4 * t - 1)) * adapterShift r π u j : ℝ) : ℂ)

/-- **The hierarchical data that carry a string picture** with real ends `r`, the string `i` at
the pair `π i`. -/
def hierClosing (r : Fin m → ℝ) (π : Equiv.Perm (Fin m)) : DatumFamily m where
  x := fun j u => (hierBase (2 * m) u j : ℂ)
  H := fun s _ => 2 + (s : ℕ)
  Z := fun j u t => upperStrand r π u j |t|
  τ := 1

variable {r : Fin m → ℝ} {π : Equiv.Perm (Fin m)}

/-- From the height `1` on a strand stands at its top place. -/
theorem upperStrand_of_one_le (u : ℝ) (j : Fin (2 * m)) {t : ℝ} (ht : 1 ≤ t) :
    upperStrand r π u j t = (hierBase (2 * m) u j : ℂ) := by
  rw [upperStrand, wordPath_of_one_le _ _ _ _ (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]
  simp [nestTop]

/-- From the height `1/2` on a strand follows the word of the nesting. -/
theorem upperStrand_of_half_le (u : ℝ) (j : Fin (2 * m)) {t : ℝ} (ht : 1 / 2 ≤ t) :
    upperStrand r π u j t = wordPath (hierBase (2 * m) u) (hierRadius (2 * m) u)
      (nestWord (2 * m) m) ((nestTop m).symm j) (4 * t - 3) := by
  rw [upperStrand, Real.smoothTransition.one_of_one_le (by linarith)]
  simp

/-- Up to the height `1/2` a strand is on the real axis. -/
theorem upperStrand_of_le_half (u : ℝ) (j : Fin (2 * m)) {t : ℝ} (ht : t ≤ 1 / 2) :
    upperStrand r π u j t = ((hierBase (2 * m) u ((nestTop m).symm j) +
      (1 - Real.smoothTransition (4 * t - 1)) * adapterShift r π u j : ℝ) : ℂ) := by
  rw [upperStrand, wordPath_of_le_neg_one _ _ _ _ (by linarith)]
  push_cast
  ring

/-- Up to the height `1/4` a strand stands still. -/
theorem upperStrand_of_le_quarter (u : ℝ) (j : Fin (2 * m)) {t : ℝ} (ht : t ≤ 1 / 4) :
    upperStrand r π u j t = if isUp j then ((u ^ m * r (π.symm (slot j)) : ℝ) : ℂ)
      else (hierBase (2 * m) u ((nestTop m).symm j) : ℂ) := by
  rw [upperStrand_of_le_half u j (by linarith), Real.smoothTransition.zero_of_nonpos (by linarith),
    adapterShift]
  split_ifs <;> simp

/-- The strands of the upper half are smooth in the scale and the height. -/
theorem contDiff_upperStrand (j : Fin (2 * m)) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => upperStrand r π q.1 j q.2 := by
  have hx : ContDiff ℝ ∞ fun q : ℝ × ℝ => hierBase (2 * m) q.1 :=
    contDiff_pi.2 fun k => contDiff_fst.pow _
  have hr : ContDiff ℝ ∞ fun q : ℝ × ℝ => hierRadius (2 * m) q.1 :=
    contDiff_pi.2 fun k => contDiff_fst.pow _
  have hS : ContDiff ℝ ∞ fun q : ℝ × ℝ => adapterShift r π q.1 j := by
    unfold adapterShift
    split_ifs
    · exact ((contDiff_fst.pow _).mul contDiff_const).sub (contDiff_fst.pow _)
    · exact contDiff_const
  exact (contDiff_wordPath hx hr ((contDiff_const.mul contDiff_snd).sub contDiff_const) _ _).add
    (Complex.ofRealCLM.contDiff.comp ((contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_snd).sub contDiff_const))).mul hS))

/-- A function of the absolute value that is constant near `0` is smooth. -/
theorem contDiff_comp_abs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} (hf : ContDiff ℝ ∞ f) {c : ℝ} (hc : 0 < c)
    (hconst : ∀ u t, t ≤ c → f (u, t) = f (u, 0)) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => f (q.1, |q.2|) := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  by_cases h0 : q.2 = 0
  · have hev : (fun q : ℝ × ℝ => f (q.1, |q.2|)) =ᶠ[𝓝 q] fun q => f (q.1, 0) := by
      filter_upwards [continuous_snd.continuousAt.eventually_mem
        (Ioo_mem_nhds (show -c < q.2 by linarith) (show q.2 < c by linarith))] with z hz
      exact hconst _ _ (abs_lt.2 hz).le
    exact (hf.comp (contDiff_fst.prodMk contDiff_const)).contDiffAt.congr_of_eventuallyEq hev
  · exact hf.contDiffAt.comp q (contDiffAt_fst.prodMk ((contDiffAt_abs h0).comp q contDiffAt_snd))

/-- The even place of a pair is the pair. -/
theorem isUp_iff_even {j : Fin (2 * m)} : isUp j = true ↔ ∃ k, j = even k :=
  ⟨fun h => ⟨slot j, (even_slot (of_decide_eq_true h)).symm⟩, by rintro ⟨k, rfl⟩; simp⟩

variable (hπ : StrictMono fun k => r (π.symm k))

include hπ in
/-- The strands of the data do not meet. -/
theorem upperStrand_injective {u B : ℝ} (hu : 0 < u) (hu2 : u < 1 / 2) (hB : ∀ i, |r i| ≤ B)
    (huB : u * B < 1) (t : ℝ) : Function.Injective fun j => upperStrand r π u j t := by
  rcases le_or_gt (1 / 2 : ℝ) t with ht | ht
  · intro a b hab
    simp only [upperStrand_of_half_le u _ ht] at hab
    exact (nestTop m).symm.injective ((isAdmissible_hier hu hu2).wordPath_injective _ _ hab)
  intro a b hab
  simp only [upperStrand_of_le_half u _ ht.le, Complex.ofReal_inj] at hab
  set s := Real.smoothTransition (4 * t - 1)
  have hs0 : 0 ≤ s := Real.smoothTransition.nonneg _
  have hs1 : s ≤ 1 := Real.smoothTransition.le_one _
  have hmono := strictMono_hierBase (n := 2 * m) hu (by linarith)
  have hval : ∀ k, hierBase (2 * m) u ((nestTop m).symm (even k)) +
      (1 - s) * adapterShift r π u (even k) =
        s * hierBase (2 * m) u ((nestTop m).symm (even k)) + (1 - s) * (u ^ m * r (π.symm k)) := by
    intro k
    simp [adapterShift]
    ring
  have hlow : ∀ k, s * hierBase (2 * m) u ((nestTop m).symm (even k)) +
      (1 - s) * (u ^ m * r (π.symm k)) < u ^ (m - 1) := by
    intro k
    have hm : m - 1 + 1 = m := by
      have := k.isLt
      omega
    have h1 : hierBase (2 * m) u ((nestTop m).symm (even k)) ≤ u ^ m :=
      pow_le_pow_of_le_one hu.le (by linarith) (by have := nestTop_symm_even k; omega)
    have h2 : u ^ m = u ^ (m - 1) * u := by rw [← pow_succ, hm]
    have h3 : r (π.symm k) ≤ B := le_of_abs_le (hB _)
    have h4 : 0 < u ^ (m - 1) := pow_pos hu _
    have h5 : u ^ m * r (π.symm k) < u ^ (m - 1) :=
      calc u ^ m * r (π.symm k) ≤ u ^ m * B := mul_le_mul_of_nonneg_left h3 (pow_pos hu m).le
        _ = u ^ (m - 1) * (u * B) := by rw [h2]; ring
        _ < u ^ (m - 1) * 1 := mul_lt_mul_of_pos_left huB h4
        _ = u ^ (m - 1) := mul_one _
    have h6 : hierBase (2 * m) u ((nestTop m).symm (even k)) < u ^ (m - 1) := h1.trans_lt (by
      rw [h2]
      exact mul_lt_of_lt_one_right h4 (by linarith))
    rcases hs0.eq_or_lt with h0 | h0
    · rw [← h0]
      linarith
    · nlinarith
  have hhigh : ∀ k, u ^ (m - 1) ≤ hierBase (2 * m) u ((nestTop m).symm (odd k)) +
      (1 - s) * adapterShift r π u (odd k) := by
    intro k
    have h := le_nestTop_symm_odd k
    have hlt := ((nestTop m).symm (odd k)).isLt
    simp only [adapterShift, isUp_odd, Bool.false_eq_true, if_false, mul_zero, add_zero]
    exact pow_le_pow_of_le_one hu.le (by linarith) (by omega)
  rcases Nat.mod_two_eq_zero_or_one a.val with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b.val with hb | hb
  · rw [← even_slot ha, ← even_slot hb] at hab ⊢
    rw [hval, hval] at hab
    refine congrArg even (StrictMono.injective (f := fun k : Fin m =>
      s * hierBase (2 * m) u ((nestTop m).symm (even k)) + (1 - s) * (u ^ m * r (π.symm k)))
      (fun k l hkl => ?_) hab)
    have h1 := hmono (show (nestTop m).symm (even k) < (nestTop m).symm (even l) from
      Fin.lt_def.2 (by rw [nestTop_symm_even, nestTop_symm_even]; exact hkl))
    have h2 := mul_lt_mul_of_pos_left (hπ hkl) (pow_pos hu m)
    rcases hs0.eq_or_lt with h0 | h0
    · rw [← h0]
      simpa using h2
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 h0)
        (mul_le_mul_of_nonneg_left h2.le (by linarith))
  · rw [← even_slot ha, ← odd_slot hb, hval] at hab
    exact absurd (hab ▸ hlow _) (hhigh _).not_gt
  · rw [← odd_slot ha, ← even_slot hb, hval] at hab
    exact absurd (hab ▸ hhigh _) (hlow _).not_ge
  · rw [← odd_slot ha, ← odd_slot hb] at hab ⊢
    simp only [adapterShift, isUp_odd, Bool.false_eq_true, if_false, mul_zero, add_zero] at hab
    exact (nestTop m).symm.injective (hmono.injective hab)

include hπ in
/-- **The hierarchical data carry the string picture.** -/
theorem isCarrier_hierClosing {B : ℝ} (hB : ∀ i, |r i| ≤ B) {ε₀ : ℝ} (hε : ε₀ ≤ 1 / 2)
    (hεB : ε₀ * B < 1) (hB0 : 0 ≤ B) :
    IsCarrier (hierClosing r π) π (fun i => (r i : ℂ)) B (fun u => u ^ m) (Ioo 0 ε₀) where
  plat u hu :=
    have hu2 : u < 1 / 2 := hu.2.trans_le hε
    have huB : u * B < 1 := (mul_le_mul_of_nonneg_right hu.2.le hB0).trans_lt hεB
    { two_le_H := fun s => le_add_of_nonneg_right (Nat.cast_nonneg _)
      smooth := fun j => (contDiff_comp_abs (contDiff_upperStrand (r := r) (π := π) j)
        (by norm_num : (0 : ℝ) < 1 / 4) fun v t ht => by
          show upperStrand r π v j t = upperStrand r π v j 0
          rw [upperStrand_of_le_quarter v j ht, upperStrand_of_le_quarter v j (by norm_num)]).comp
        (contDiff_const.prodMk contDiff_id)
      bot := fun j t ht => upperStrand_of_one_le u j ((le_neg.2 ht).trans (neg_le_abs t))
      top := fun j t ht => upperStrand_of_one_le u j (ht.trans (le_abs_self t))
      injective := fun t => upperStrand_injective hπ hu.1 hu2 hB huB |t|
      parity := fun j => rfl
      cap_ne := fun a b hab t _ _ _ => legPos_ne_of_lt Complex.reLm (fun c d hcd => by
        simp only [DatumFamily.datum, hierClosing, Complex.reLm_coe, Complex.ofReal_re]
        refine strictMono_hierBase hu.1 (by linarith) (Fin.lt_def.2 ?_)
        have := Fin.lt_def.1 hcd
        simp only [StrandChord.Plat.val_slot] at this
        omega) hab _ _ }
  perm := rfl
  smooth_x j := (Complex.ofRealCLM.contDiff.comp (contDiff_id.pow _)).contDiffOn
  smooth_H _ := contDiffOn_const
  smooth_Z j := (contDiff_comp_abs (contDiff_upperStrand (r := r) (π := π) j)
    (by norm_num : (0 : ℝ) < 1 / 4) fun v t ht => by
      show upperStrand r π v j t = upperStrand r π v j 0
      rw [upperStrand_of_le_quarter v j ht,
        upperStrand_of_le_quarter v j (by norm_num)]).contDiffOn
  smooth_δ := (contDiff_id.pow m).contDiffOn
  δ_pos u hu := pow_pos hu.1 m
  inner u hu i t ht := by
    show upperStrand r π u (even (π i)) |t| = _
    rw [upperStrand_of_le_quarter u _ (abs_le.2 ⟨by linarith [ht.1], ht.2⟩)]
    simp
  outer u hu i t ht := by
    show u ^ m * B < ‖upperStrand r π u (odd (π i)) |t|‖
    rw [upperStrand_of_le_quarter u _ (abs_le.2 ⟨by linarith [ht.1], ht.2⟩)]
    simp only [isUp_odd, Bool.false_eq_true, if_false, Complex.norm_real]
    rw [Real.norm_of_nonneg (hierBase_pos hu.1 _).le]
    have hlt := ((nestTop m).symm (odd (π i))).isLt
    have h := le_nestTop_symm_odd (π i)
    have huB : u * B < 1 := (mul_le_mul_of_nonneg_right hu.2.le hB0).trans_lt hεB
    refine lt_of_lt_of_le ?_ (pow_le_pow_of_le_one hu.1.le (by linarith [hu.2])
      (show 2 * m - 1 - ((nestTop m).symm (odd (π i))).val ≤ m - 1 by omega))
    have hm : m - 1 + 1 = m := by omega
    calc u ^ m * B = u ^ (m - 1) * (u * B) := by rw [← mul_assoc, ← pow_succ, hm]
      _ < u ^ (m - 1) * 1 := mul_lt_mul_of_pos_left huB (pow_pos hu.1 _)
      _ = u ^ (m - 1) := mul_one _

end Closing

end Kontsevich

end
