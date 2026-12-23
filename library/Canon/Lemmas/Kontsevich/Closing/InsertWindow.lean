/-
The window of a closed string picture is the string picture with vertical strands beside it.
-/
import Canon.Lemmas.Kontsevich.Closing.InsertCaps
import Canon.Lemmas.Kontsevich.Milnor.FormBound
import Canon.Lemmas.Kontsevich.Milnor.WordIntegrable
import Canon.Lemmas.KZAssociator.Asymptotic

/-!
# The window of a closed string picture

Undoing the squashing and the scaling turns the window of a closed string picture into the string
picture with vertical strands over the returning edges, moved away by the inverse of the scale.
So the coefficient of a guarded word of the strings is its integral in the string picture, and
the other coefficients are negligible when the scale is small.

* `Kontsevich.Closing.betweenCoeff_window`: the change of height and scale.
* `Kontsevich.Closing.windowLimit`: the limits of the coefficients of the window.
* `Kontsevich.Closing.mem_negligible_windowCoeff_sub`: the window tends to the string picture.
-/

open MeasureTheory Set Filter Topology KZAssociator

noncomputable section

namespace Kontsevich

namespace Closing

open Invariance LinkInvariance Milnor Plat StrandChord.Plat StrandChord.ClosedPlat

variable {m : ℕ} {M : StringPicture m} {h : ℝ} {π : Equiv.Perm (Fin m)} {p : Fin m → ℂ} {B : ℝ}
  {F : DatumFamily m} {δ : ℝ → ℝ} {Λ : Set ℝ}

/-- A word of the closed picture that has edges of the strings only. -/
def IsStringWord (M : StringPicture m) (v : List (Fin (M.c + m) × Fin (M.c + m))) : Prop :=
  ∀ q ∈ v, (q.1 : ℕ) < M.c ∧ (q.2 : ℕ) < M.c

open Classical in
/-- The limits of the coefficients of the window: the integrals of the guarded words of the
strings. -/
def windowLimit (M : StringPicture m) (h : ℝ) (v : List (Fin (M.c + m) × Fin (M.c + m))) : ℂ :=
  if (augment M h fun _ => 0).IsGuarded v.get ∧ IsStringWord M v then
    (augment M h fun _ => 0).wordIntegral v.get
  else 0

/-- A word of the strings does not see the vertical strands. -/
theorem wordIntegral_augment_congr {v : List (Fin (M.c + m) × Fin (M.c + m))}
    (hv : IsStringWord M v) (q q' : Fin m → ℂ) :
    (augment M h q).wordIntegral v.get = (augment M h q').wordIntegral v.get := by
  have hex : ∀ j : Fin v.length, ∃ w : Fin M.c × Fin M.c,
      v.get j = (Fin.castAdd m w.1, Fin.castAdd m w.2) := fun j =>
    ⟨(⟨_, (hv _ (List.get_mem v j)).1⟩, ⟨_, (hv _ (List.get_mem v j)).2⟩), rfl⟩
  choose w hw using hex
  have hwe : v.get = fun j => (Fin.castAdd m (w j).1, Fin.castAdd m (w j).2) := funext hw
  rw [hwe, wordIntegral_augment_castAdd, wordIntegral_augment_castAdd]

variable (hM : M.IsMorseLike h p) (hh : 0 < h) (hF : IsCarrier F π p B δ Λ)
  (hB : ∀ e t, M.Alive e t → ‖M.pos e t‖ ≤ B)

/-- An edge of the closed picture in the window is an edge of the string picture with vertical
strands, squashed and scaled. -/
theorem pos_insert_eq_smul {u : ℝ} (hu : δ u ≠ 0) {q : Fin m → ℂ}
    (hq : ∀ i, ∀ s ∈ Ioo (-1 / 6 : ℝ) (1 / 6), (F.datum u).pos (odd (π i)) s = q i)
    (e : Fin (M.c + m)) {s : ℝ} (hs : s ∈ Ioo (-1 / 6 : ℝ) (1 / 6)) :
    (insertFamily M h π F δ).pos e u s =
      δ u • (augment M h fun i => (δ u)⁻¹ • q i).pos e (squash h s) := by
  induction e using Fin.addCases with
  | left x => simp only [insertFamily, Fin.addCases_left, if_pos hs]
  | right i =>
    simp only [insertFamily, Fin.addCases_right]
    rw [hq i s hs, smul_inv_smul₀ hu]

include hM hh hF in
/-- **The window by a change of height and scale.** -/
theorem betweenCoeff_window {u : ℝ} (hu : u ∈ Λ) {q : Fin m → ℂ}
    (hq : ∀ i, ∀ s ∈ Ioo (-1 / 6 : ℝ) (1 / 6), (F.datum u).pos (odd (π i)) s = q i)
    (v : List (Fin (M.c + m) × Fin (M.c + m))) :
    betweenCoeff ((insertFamily M h π F δ).pic u).toPicture (1 / 6) (-1 / 6) v =
      (augment M h fun i => (δ u)⁻¹ • q i).wordIntegral v.get := by
  set A := augment M h fun i => (δ u)⁻¹ • q i with hA
  set P := ((insertFamily M h π F δ).pic u).toPicture with hP
  have hδ := hF.δ_pos u hu
  have hAal : ∀ e t, A.Alive e t → t ∈ Ioo 0 h := by
    intro e t ha
    induction e using Fin.addCases with
    | left x =>
      rw [augment_alive_castAdd] at ha
      exact ⟨(hM.lo_nonneg_and_hi_le x).1.trans_lt ha.1,
        ha.2.trans_le (hM.lo_nonneg_and_hi_le x).2⟩
    | right r => exact (augment_alive_natAdd r t).1 ha
  have hal : ∀ e, ∀ t ∈ Ioo (-1 / 6 : ℝ) (1 / 6), P.Alive e t ↔ A.Alive e (squash h t) := by
    intro e t ht
    induction e using Fin.addCases with
    | left x => rw [augment_alive_castAdd]; exact alive_insert_iff hM hh hF hu x ht
    | right i =>
      rw [augment_alive_natAdd]
      refine iff_of_true ?_ (squash_mem hh ht)
      have hH := hF.two_le u hu (π i)
      show (insertFamily M h π F δ).lo (Fin.natAdd M.c i) u < t ∧
        t < (insertFamily M h π F δ).hi (Fin.natAdd M.c i) u
      simp only [insertFamily, Fin.addCases_right]
      constructor <;> linarith [ht.1, ht.2]
  have hdiff : ∀ e t, A.Alive e t → DifferentiableAt ℝ (A.pos e) t := by
    intro e t ha
    induction e using Fin.addCases with
    | left x =>
      rw [augment_alive_castAdd] at ha
      simp only [A, Fin.addCases_left]
      exact ((hM.smooth x).contDiffAt (isOpen_Ioo.mem_nhds ha)).differentiableAt (by simp)
    | right r =>
      simp only [A, Fin.addCases_right]
      exact differentiableAt_const _
  have hderiv : ∀ e, ∀ t ∈ Ioo (-1 / 6 : ℝ) (1 / 6), A.Alive e (squash h t) →
      deriv (P.pos e) t = δ u • (deriv (squash h) t • deriv (A.pos e) (squash h t)) := by
    intro e t ht ha
    have hev : P.pos e =ᶠ[𝓝 t] fun s => δ u • A.pos e (squash h s) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact pos_insert_eq_smul hδ.ne' hq e hs
    rw [hev.deriv_eq]
    exact (((hdiff e _ ha).hasDerivAt.scomp t
      ((contDiff_squash h).differentiable (by simp) t).hasDerivAt).const_smul (δ u)).deriv
  have hform : ∀ w, ∀ t ∈ Ioo (-1 / 6 : ℝ) (1 / 6), A.Alive w.1 (squash h t) →
      A.Alive w.2 (squash h t) → P.form w t = deriv (squash h) t • A.form w (squash h t) := by
    intro w t ht ha hb
    show (deriv (P.pos w.1) t - deriv (P.pos w.2) t) / (P.pos w.1 t - P.pos w.2 t) =
      deriv (squash h) t • ((deriv (A.pos w.1) (squash h t) - deriv (A.pos w.2) (squash h t)) /
        (A.pos w.1 (squash h t) - A.pos w.2 (squash h t)))
    rw [hderiv _ t ht ha, hderiv _ t ht hb, show P.pos w.1 t = _ from
      pos_insert_eq_smul hδ.ne' hq w.1 ht, show P.pos w.2 t = _ from
      pos_insert_eq_smul hδ.ne' hq w.2 ht, ← smul_sub, ← smul_sub, ← smul_sub,
      Complex.real_smul, Complex.real_smul, Complex.real_smul, Complex.real_smul,
      mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hδ.ne'), mul_div_assoc]
  show ((P.clipBelow (-1 / 6)).clipAbove (1 / 6)).wordIntegral v.get = A.wordIntegral v.get
  unfold Invariance.Picture.wordIntegral
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := decreasing v.length (-1 / 6) (1 / 6))
      (measurableSet_strictAnti _) (fun τ hτ => hτ.1) (fun τ hτ => ?_),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := decreasing v.length 0 h)
      (measurableSet_strictAnti _) (fun τ hτ => hτ.1) (fun τ hτ => ?_),
    setIntegral_decreasing_comp ((strictMonoOn_squash hh).mono Ioo_subset_Icc_self)
      (fun t _ => ((contDiff_squash h).differentiable (by simp) t).hasDerivAt) (image_squash hh)
      fun t ht => (deriv_squash_pos hh ht).le]
  rotate_left
  · obtain ⟨j, hj⟩ := not_forall.1 fun hall => hτ.2 ⟨hτ.1, hall⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg fun ha => hj (hAal _ _ ha.1))
  · obtain ⟨j, hj⟩ := not_forall.1 fun hall => hτ.2 ⟨hτ.1, hall⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j) (if_neg fun ha => hj ?_)
    obtain ⟨-, h1, h2⟩ := (alive_clip_iff P (-1 / 6) (1 / 6) _ _).1 ha.1
    exact ⟨h1, h2⟩
  refine setIntegral_congr_fun (measurableSet_decreasing _ _) fun τ hτ => ?_
  show ((P.clipBelow (-1 / 6)).clipAbove (1 / 6)).wordIntegrand v.get τ = _
  unfold Invariance.Picture.wordIntegrand
  rw [Complex.real_smul, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : A.Alive (v.get j).1 (squash h (τ j)) ∧ A.Alive (v.get j).2 (squash h (τ j))
  · rw [if_pos hj, if_pos ⟨(alive_clip_iff P _ _ _ _).2 ⟨(hal _ _ (hτ.2 j)).2 hj.1, hτ.2 j⟩,
      (alive_clip_iff P _ _ _ _).2 ⟨(hal _ _ (hτ.2 j)).2 hj.2, hτ.2 j⟩⟩, ← Complex.real_smul]
    exact hform _ _ (hτ.2 j) hj.1 hj.2
  · rw [if_neg hj, if_neg fun hc => hj ⟨(hal _ _ (hτ.2 j)).1 ((alive_clip_iff P _ _ _ _).1 hc.1).1,
      (hal _ _ (hτ.2 j)).1 ((alive_clip_iff P _ _ _ _).1 hc.2).1⟩, mul_zero]

/-- A word with two vertical strands in one letter has integral `0`. -/
theorem wordIntegral_augment_eq_zero {q : Fin m → ℂ}
    {v : List (Fin (M.c + m) × Fin (M.c + m))} {j : Fin v.length} {r s : Fin m}
    (hj : v.get j = (Fin.natAdd M.c r, Fin.natAdd M.c s)) :
    (augment M h q).wordIntegral v.get = 0 := by
  unfold Invariance.Picture.wordIntegral
  refine (setIntegral_congr_fun (measurableSet_strictAnti _) fun τ _ => ?_).trans
    (integral_zero _ _)
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  rw [hj, form_augment_natAdd]
  exact ite_self _

include hM hh hF hB in
/-- **The window tends to the string picture.**  If the returning edges stand still in the window
over points whose norms times `C ε ^ α` are at least the scale, then every coefficient of the
window differs from its limit by a negligible function. -/
theorem mem_negligible_windowCoeff_sub (hp : Function.Injective p)
    (hΛ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Λ) {q : ℝ → Fin m → ℂ}
    (hq : ∀ ε ∈ Λ, ∀ i, ∀ s ∈ Ioo (-1 / 6 : ℝ) (1 / 6), (F.datum ε).pos (odd (π i)) s = q ε i)
    {C α : ℝ} (hC : 0 < C) (hα : 0 < α)
    (hfar : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, δ ε ≤ C * ε ^ α * ‖q ε i‖)
    {v : List (Fin (M.c + m) × Fin (M.c + m))} (hlt : ∀ w ∈ v, w.1 < w.2) :
    (fun ε => windowCoeff M h π F δ ε v - windowLimit M h v) ∈ negligible := by
  classical
  have hval : ∀ᶠ ε in 𝓝[>] (0 : ℝ), windowCoeff M h π F δ ε v =
      if (augment M h fun _ => 0).IsGuarded v.get then
        (augment M h fun i => (δ ε)⁻¹ • q ε i).wordIntegral v.get else 0 := by
    filter_upwards [hΛ] with ε hε
    rw [windowCoeff, betweenCoeff_window hM hh hF hε (hq ε hε) v]
  by_cases hs : IsStringWord M v
  · refine mem_negligible_congr negligible.zero_mem ?_
    filter_upwards [hval] with ε hε
    rw [hε, windowLimit]
    by_cases hg : (augment M h fun _ => 0).IsGuarded v.get
    · rw [if_pos hg, if_pos ⟨hg, hs⟩, wordIntegral_augment_congr hs, sub_self]
      rfl
    · rw [if_neg hg, if_neg fun hc => hg hc.1, sub_zero]
      rfl
  rw [show windowLimit M h v = 0 from if_neg fun hc => hs hc.2]
  simp only [sub_zero]
  by_cases hg : (augment M h fun _ => 0).IsGuarded v.get
  swap
  · refine mem_negligible_congr negligible.zero_mem ?_
    filter_upwards [hval] with ε hε
    rw [hε, if_neg hg]
    rfl
  obtain ⟨w, hw, hwv⟩ : ∃ w ∈ v, ¬ ((w.1 : ℕ) < M.c ∧ (w.2 : ℕ) < M.c) := by
    by_contra hc
    exact hs fun w hw => by_contra fun hn => hc ⟨w, hw, hn⟩
  obtain ⟨j, hj⟩ := List.mem_iff_get.1 hw
  obtain ⟨a, b⟩ := w
  have hab : a < b := hlt _ hw
  induction b using Fin.addCases with
  | left y =>
    exfalso
    refine hwv ⟨?_, y.isLt⟩
    exact lt_trans (Fin.lt_def.1 hab) y.isLt
  | right r =>
    induction a using Fin.addCases with
    | right s =>
      refine mem_negligible_congr negligible.zero_mem ?_
      filter_upwards [hval] with ε hε
      rw [hε, if_pos hg, wordIntegral_augment_eq_zero hj]
      rfl
    | left x =>
      -- one fixed position of the vertical strands
      set B' : ℝ := max (max B 0) (∑ i, ‖p i‖) with hB'
      set q' : Fin m → ℂ := fun i => ((B' + 1 + (i : ℕ) : ℝ) : ℂ) with hq'
      have hB'0 : 0 ≤ B' := (le_max_right B 0).trans (le_max_left _ _)
      have hq'n : ∀ i, ‖q' i‖ = B' + 1 + (i : ℕ) := fun i => by
        rw [hq', Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hB'M : ∀ e t, M.Alive e t → ‖M.pos e t‖ ≤ B' := fun e t ha =>
        (hB e t ha).trans ((le_max_left B 0).trans (le_max_left _ _))
      have hq'i : Function.Injective q' := fun i k hik => Fin.ext (by
        have := Complex.ofReal_inj.1 hik
        exact_mod_cast (by linarith : ((i : ℕ) : ℝ) = (k : ℕ)))
      have hq'B : ∀ i, B' < ‖q' i‖ := fun i => by
        rw [hq'n]
        linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
      have hinj : Function.Injective (Fin.addCases p q') := by
        intro a b hab
        induction a using Fin.addCases with
        | left a =>
          induction b using Fin.addCases with
          | left b => simp only [Fin.addCases_left] at hab; rw [hp hab]
          | right b =>
            simp only [Fin.addCases_left, Fin.addCases_right] at hab
            have h1 : ‖p a‖ ≤ B' := (Finset.single_le_sum (f := fun i => ‖p i‖)
              (fun i _ => norm_nonneg _) (Finset.mem_univ a)).trans (le_max_right _ _)
            exact absurd (hab ▸ hq'B b) h1.not_gt
        | right a =>
          induction b using Fin.addCases with
          | left b =>
            simp only [Fin.addCases_left, Fin.addCases_right] at hab
            have h1 : ‖p b‖ ≤ B' := (Finset.single_le_sum (f := fun i => ‖p i‖)
              (fun i _ => norm_nonneg _) (Finset.mem_univ b)).trans (le_max_right _ _)
            exact absurd (hab ▸ hq'B a) h1.not_gt
          | right b => simp only [Fin.addCases_right] at hab; rw [hq'i hab]
      have hA := isMorseLike_augment hM hh hB'M hq'B hq'i
      obtain ⟨K, hK, hform⟩ := hA.exists_hasFormBound hinj
      have hgq : (augment M h q').IsGuarded v.get := hg
      have hint := hA.integrableOn_wordIntegrand hK.le hform v.get
        (fun i => hlt _ (List.get_mem v i)) hgq
      set I := ∫ τ in {τ : Fin v.length → ℝ | StrictAnti τ},
        ‖(augment M h q').wordIntegrand v.get τ‖ with hI
      have hI0 : 0 ≤ I := integral_nonneg fun τ => norm_nonneg _
      set R : ℝ := 2 * C * (B' + (B' + 1 + (m : ℕ))) with hR
      refine mem_negligible_of_le hα (C := R * I) ?_
      filter_upwards [hval, hΛ, hfar, eventually_mul_rpow_le_one (2 * C * (B' + 1)) hα,
        eventually_mul_rpow_le_one R hα, self_mem_nhdsWithin] with ε hε hεΛ hf h1 h2 hpos
      rw [hε, if_pos hg]
      have hδ := hF.δ_pos ε hεΛ
      have hεα : 0 < ε ^ α := Real.rpow_pos_of_pos hpos α
      set Q : ℝ := (C * ε ^ α)⁻¹ with hQdef
      have hQ : ∀ i, Q ≤ ‖(δ ε)⁻¹ • q ε i‖ := fun i => by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hδ.le, hQdef, inv_mul_eq_div,
          le_div_iff₀ hδ, inv_mul_le_iff₀ (mul_pos hC hεα)]
        exact hf i
      have hQB : B' < Q / 2 := by
        rw [hQdef, lt_div_iff₀ two_pos, ← one_div, lt_div_iff₀ (mul_pos hC hεα)]
        nlinarith
      have hρ : (B' + (B' + 1 + (m : ℕ))) / (Q - B') ≤ R * ε ^ α := by
        calc _ ≤ (B' + (B' + 1 + (m : ℕ))) / (Q / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
          _ = R * ε ^ α := by
              rw [hR, hQdef]
              field_simp
      have hbound := norm_wordIntegral_augment_le (h := h) hB'M (by linarith : B' < Q) hQ
        (Q' := B' + 1 + (m : ℕ)) (fun i => by
          rw [hq'n]
          have : ((i : ℕ) : ℝ) ≤ (m : ℕ) := by exact_mod_cast i.isLt.le
          linarith) hq'B (hρ.trans h2) v.get ⟨j, x, r, hj⟩ hint
      refine hbound.trans ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right hρ hI0

end Closing

end Kontsevich

end
