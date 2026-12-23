/-
Joining sheets of fibres in the product of a surface and a circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Fibred.Proofs.Seam
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ListedSheets
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PhaseStack
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.CrossingMaps
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.QuickPhaseMoves

/-!
# Joining sheets in a product

In the product of a surface and a circle let `z` be the angle of the circle, and `u` a map of the
surface to the circle.  The holes along the fibres of `z` and of `u * z ^ k` can be replaced by the
hole along the fibre of `u * z ^ (k + 1)`.  For this the hole along a fibre which turns `k` times
and is folded once has to make all numbers zero.  If `k` is one, there is no room for the fold, and
a third sheet beside it helps: after the two are joined, the fibre turns twice.

## Main results

* `FurtherProofs.PropertyP.IsCircleProduct.isSheetPair`: two sheets in a product.
* `FurtherProofs.PropertyP.IsCircleProduct.hidesHoles_fold`,
  `FurtherProofs.PropertyP.IsCircleProduct.hidesHoles_third`: folds make all numbers zero.
* `FurtherProofs.PropertyP.IsCircleProduct.replacesHoles`: sheets are joined.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Manifold Real

noncomputable section

namespace FurtherProofs.PropertyP

private theorem neg_exp_mul (z : ℂ) (α β : ℝ) :
    -(Complex.exp (α * Complex.I) * (z * Complex.exp (β * Complex.I))) =
      z * Complex.exp ((π + α + β : ℝ) * Complex.I) := by
  push_cast
  rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

private theorem neg_conj_mul_exp (z : ℂ) (α β : ℝ) :
    -(conj (Complex.exp (α * Complex.I)) * (z * Complex.exp (β * Complex.I))) =
      z * Complex.exp ((π - α + β : ℝ) * Complex.I) := by
  have h1 : conj (Complex.exp (α * Complex.I)) = Complex.exp ((-α : ℝ) * Complex.I) := by
    simp [← Complex.exp_conj]
  rw [h1, neg_exp_mul, ← sub_eq_add_neg]

private theorem IsPhaseMove.comp_sub_const {θ θ' : ℝ → ℝ} (h : IsPhaseMove θ θ') (x : ℝ) :
    IsPhaseMove (fun t => θ (t - x)) fun t => θ' (t - x) := fun t => by
  rw [deriv_comp_sub_const, deriv_comp_sub_const]
  exact h (t - x)

private theorem deriv_nat_mul (k : ℕ) (t : ℝ) : deriv (fun t : ℝ => k * t) t = k := by simp

private theorem isPhaseMove_sub_pi {k : ℕ} (hk : 1 ≤ k) :
    IsPhaseMove (fun t => k * t) fun t => k * t - π := fun t => by
  have h1 : (0 : ℝ) < k := by exact_mod_cast hk
  left
  rw [deriv_sub_const, deriv_nat_mul]
  positivity

private theorem isPhaseMove_add_quickPhase {k : ℕ} (hk : 1 ≤ k) :
    IsPhaseMove (fun t => k * t + quickPhase k t) fun t => (k + 1 : ℕ) * t := by
  have h1 : (0 : ℝ) < k := by exact_mod_cast hk
  refine .of_Ico (-1) (k + 1) (fun t => ?_) (fun t => ?_) fun t ht => .inl ?_
  · rw [quickPhase_add]
    push_cast
    ring
  · push_cast
    ring
  have h2 : |t| < 2 * π - 1 :=
    abs_lt.2 ⟨by linarith [ht.1, pi_gt_three], by linarith [ht.2, pi_gt_three]⟩
  have h3 := ((hasDerivAt_id' t).const_mul (k : ℝ)).fun_add (hasDerivAt_quickPhase hk h2)
  have h4 := deriv_quickAngle_nonneg (k * t)
  rw [h3.deriv, deriv_nat_mul]
  positivity

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- Other maps in the middle of a list. -/
theorem isCircleMap_of_mem_append {l l' w w' : List (N → ℂ)} (hw' : ∀ E ∈ w', IsCircleMap E) :
    ∀ F ∈ l ++ (w' ++ l'), F ∉ l ++ (w ++ l') → IsCircleMap F := fun F hF hF' => by
  simp only [List.mem_append, not_or] at hF hF'
  rcases hF with hF | hF | hF
  exacts [(hF'.1 hF).elim, hw' F hF, (hF'.2.2 hF).elim]

namespace IsCircleProduct

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {J : S × ℝ → N}

/-- **Two sheets in a product**: one map turns quickly at the height `c`, and the other one slowly
around this height. -/
theorem isSheetPair (hJ : IsCircleProduct J) {k : ℕ} (hk : 1 ≤ k) {ρ : ℝ} (h1 : 1 < ρ)
    (hρ : ρ ≤ k * π) {c : ℝ} {g : S → ℂ} {B E : N → ℂ} (hB : IsCircleMap B) (hE : IsCircleMap E)
    (hEJ : ∀ s t, E (J (s, t)) = Complex.exp (quickPhase k (t - c) * Complex.I))
    (hBJ : ∀ s t, |k * (t - c)| < ρ →
      B (J (s, t)) = -(g s * Complex.exp ((k * (t - c) : ℝ) * Complex.I))) :
    IsSheetPair ρ g (fun p => J (p.1, c + p.2 / k)) B E := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hπ := pi_gt_three
  have e1 : ∀ t : ℝ, k * (c + t / k - c) = t := fun t => by field_simp; ring
  have e2 : ∀ {t : ℝ}, t ∈ Ioo (-ρ) ρ → |c + t / k - c| ≤ 2 * π - 1 := fun {t} ht => by
    rw [add_sub_cancel_left, abs_div, abs_of_pos hk0, div_le_iff₀ hk0]
    nlinarith [abs_lt.2 ht]
  refine ⟨h1, ?_, ?_, fun s t ht => ?_, hE, hB, fun s t ht => ?_, fun s t ht => ?_, fun y => ?_⟩
  · exact hJ.isLocalDiffeomorph.contMDiff.comp (contMDiff_fst.prodMk
      (contDiff_const.add (contDiff_id.div_const _) |>.contMDiff.comp contMDiff_snd))
  · rintro ⟨s, t⟩ ⟨-, ht⟩ ⟨s', t'⟩ ⟨-, ht'⟩ h
    obtain ⟨rfl, m, hm⟩ := hJ.eq_iff.1 h
    have h2 : t' - t = m * (k * (2 * π)) := by
      have h3 : k * (c + t' / k) = k * (c + t / k + m * (2 * π)) := congrArg _ hm
      field_simp at h3
      linarith
    have h3 : |(m : ℝ)| < 1 := by
      have h4 : |t' - t| < 2 * (k * π) := by
        rw [abs_lt]
        constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2]
      rw [h2, abs_mul, abs_of_pos (show 0 < k * (2 * π) by positivity)] at h4
      by_contra! h5
      nlinarith [mul_pos hk0 pi_pos]
    have h4 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
    rw [h4, Int.cast_zero, zero_mul, sub_eq_zero] at h2
    rw [h2]
  · let e : ℝ ≃ₘ^∞⟮𝓘(ℝ, ℝ), 𝓘(ℝ, ℝ)⟯ ℝ :=
      { toFun := fun t => c + t / k
        invFun := fun t => k * (t - c)
        left_inv := fun t => e1 t
        right_inv := fun t => by
          show c + k * (t - c) / k = t
          field_simp
          ring
        contMDiff_toFun := (contDiff_const.add (contDiff_id.div_const _)).contMDiff
        contMDiff_invFun := (contDiff_const.mul (contDiff_id.sub contDiff_const)).contMDiff }
    exact IsLocalDiffeomorphAt.comp (𝓡 3) N
      (((Diffeomorph.refl (𝓡 2) S ∞).prodCongr e).isLocalDiffeomorph (s, t))
      (hJ.isLocalDiffeomorph _)
  · rw [hEJ, quickPhase_eq hk (e2 ht), e1]
  · rw [hBJ _ _ (by rw [e1]; exact abs_lt.2 ht), e1]
  · obtain ⟨⟨s, t⟩, rfl⟩ := hJ.surjective y
    obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ioc two_pi_pos t (c - π)
    rw [zsmul_eq_mul] at hm
    rw [show J (s, t) = J (s, t + m * (2 * π)) from hJ.eq_iff.2 ⟨rfl, m, rfl⟩]
    generalize t + m * (2 * π) = t at hm
    have h2 : |t - c| ≤ π := abs_le.2 ⟨by linarith [hm.1], by linarith [hm.2]⟩
    by_cases h3 : |k * (t - c)| < 1
    · refine .inr ⟨s, k * (t - c), abs_lt.1 h3, ?_⟩
      show J (s, c + k * (t - c) / k) = _
      rw [mul_div_cancel_left₀ _ hk0.ne', add_sub_cancel]
    · left
      rw [hEJ, quickPhase_eq hk (by linarith)]
      rcases le_abs.1 (not_lt.1 h3) with h4 | h4
      · rw [quickAngle_eq_pi h4, Complex.exp_pi_mul_I]
      · rw [← neg_neg (k * (t - c)), quickAngle_neg, quickAngle_eq_pi h4, Complex.ofReal_neg,
          neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [IsManifold (𝓡 2) ∞ S] [T2Space S]
  [CompactSpace S] [ConnectedSpace S] {n : Counting} {a b : N → ℂ} {l l' w : List (N → ℂ)}
  {g : S → ℂ}

omit [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S] in
/-- Holes which make all numbers zero after the phase of one map is moved. -/
private theorem hidesHoles_of_isPhaseMove (hJ : IsCircleProduct J) (hn : IsInvariant n)
    (hgs : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ g) (hg1 : ∀ s, ‖g s‖ = 1)
    (hg : ∀ s, g s ≠ 1 → mfderiv (𝓡 2) 𝓘(ℝ, ℂ) g s ≠ 0) {θ θ' : ℝ → ℝ} {d : ℤ}
    (h : IsPhaseMove θ θ') (hθ : ContDiff ℝ ∞ θ) (hθ' : ContDiff ℝ ∞ θ')
    (hd : ∀ t, θ (t + 2 * π) = θ t + d * (2 * π)) (hd' : ∀ t, θ' (t + 2 * π) = θ' t + d * (2 * π))
    (h' : ∀ E : N → ℂ, IsCircleMap E →
      (∀ s t, E (J (s, t)) = g s * Complex.exp (θ' t * Complex.I)) →
      HidesHoles n a b (l ++ E :: l')) {E : N → ℂ}
    (hE : ∀ s t, E (J (s, t)) = g s * Complex.exp (θ t * Complex.I)) :
    HidesHoles n a b (l ++ E :: l') := by
  obtain ⟨E', hE', hEJ'⟩ := hJ.exists_map hgs hg1 hθ' hd'
  refine (hJ.replacesHoles_of_isPhaseMove hn hgs hg1 hg hθ hθ' hd hd' h hE hEJ').1.hidesHoles
    (h' E' hE' hEJ') (isCircleMap_of_mem_append (w := [E]) (w' := [E']) (by simpa using hE'))

/-- **The hole along a fibre which turns at least twice and is folded once** makes all numbers
zero. -/
theorem hidesHoles_fold (hJ : IsCircleProduct J) (hn : IsInvariant n) (hn' : HidesFolds n)
    (o : Manifold.Orientation (𝓡 2) S) (hg : IsCrossing g fun s => b (J (s, 0))) {k : ℕ}
    (hk : 2 ≤ k) {c : ℝ} {F : N → ℂ} (hF : ∀ s t, F (J (s, t)) =
      g s * Complex.exp ((k * (t - c) - quickPhase k (t - c) : ℝ) * Complex.I)) :
    HidesHoles n a b (l ++ F :: l') := by
  intro L H h1 hL
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hπ := pi_gt_three
  obtain ⟨E, hE, hEJ⟩ := hJ.exists_map (g := fun _ => 1) contMDiff_const (fun _ => norm_one)
    (θ := fun t => quickPhase k (t - c)) (d := 1) ((contDiff_quickPhase (by lia)).comp
      (contDiff_id.sub contDiff_const)) fun t => by
    rw [show t + 2 * π - c = t - c + 2 * π by ring, quickPhase_add, Int.cast_one, one_mul]
  obtain ⟨B, hB, hBJ⟩ := hJ.exists_map hg.contMDiff hg.norm_eq_one
    (θ := fun t => k * (t - c) - π) (d := k) (by fun_prop) fun t => by
    push_cast
    ring
  have h2 := hJ.isSheetPair (k := k) (ρ := k * π) (c := c) (g := g) (by lia) (by nlinarith) le_rfl
    hB hE (fun s t => by rw [hEJ, one_mul]) fun s t _ => by
      rw [hBJ, Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one,
        mul_neg]
  have h3 : F = fun y => -(conj (E y) * B y) := funext fun y => by
    obtain ⟨⟨s, t⟩, rfl⟩ := hJ.surjective y
    rw [hF, hEJ, hBJ, one_mul, neg_conj_mul_exp]
    ring_nf
  have h4 : 2 * π ≤ k * π := by nlinarith
  rw [h3] at h1
  exact h2.hidesHoles (b := b) hn hn' o h4 (hJ.isCrossing H.right hg (c + 0 / k)) H h1 hL

/-- **A fold beside a third sheet** makes all numbers zero. -/
theorem hidesHoles_third (hJ : IsCircleProduct J) (hn : IsInvariant n) (hn' : ResolvesCrossings n)
    (hn'' : HidesFolds n) (o : Manifold.Orientation (𝓡 2) S)
    (hg : IsCrossing g fun s => b (J (s, 0))) {Q z : N → ℂ} (hQ : ∀ s t, Q (J (s, t)) =
      g s * Complex.exp ((t - quickPhase 1 t : ℝ) * Complex.I))
    (hz : ∀ s t, z (J (s, t)) = Complex.exp (t * Complex.I)) (hw : w = [z, Q] ∨ w = [Q, z]) :
    HidesHoles n a b (l ++ (w ++ l')) := by
  suffices h : IsCircleMap b → HidesHoles n a b (l ++ (w ++ l')) from fun _ H => h H.right H
  intro hb
  obtain ⟨x, hx, hx'⟩ : ∃ x : ℝ, 2 < x ∧ x < π - 1 := ⟨21 / 10, by norm_num, by linarith [pi_gt_d2]⟩
  have q1 := contDiff_quickPhase (le_refl 1)
  have q2 := contDiff_quickPhase one_le_two
  have q1' : ContDiff ℝ ∞ fun t => quickPhase 1 (t - x) := q1.comp (contDiff_id.sub contDiff_const)
  have e1 : ∀ t, quickPhase 1 (t + 2 * π - x) = quickPhase 1 (t - x) + 2 * π := fun t => by
    rw [show t + 2 * π - x = t - x + 2 * π by ring, quickPhase_add]
  have h1 : ∀ s : S, (1 : ℂ) ≠ 1 → mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun _ : S => (1 : ℂ)) s ≠ 0 :=
    fun _ h => (h rfl).elim
  have c1 : ContDiff ℝ ∞ fun t => π + t - quickPhase 1 t + quickPhase 1 (t - x) :=
    ((contDiff_const.add contDiff_id).sub q1).add q1'
  have c2 : ContDiff ℝ ∞ fun t => π + t - quickPhase 1 t - quickPhase 1 (t - x) :=
    ((contDiff_const.add contDiff_id).sub q1).sub q1'
  -- the sheet is joined to the fold
  have k1 : ∀ F : N → ℂ, (∀ s t, F (J (s, t)) = g s * Complex.exp
      ((π + t - quickPhase 1 t + quickPhase 1 (t - x) - x : ℝ) * Complex.I)) →
      HidesHoles n a b (l ++ F :: l') := fun F hF => by
    refine hJ.hidesHoles_of_isPhaseMove hn hg.contMDiff hg.norm_eq_one hg.mfderiv_ne_zero (d := 1)
      (isPhaseMove_joined hx hx') (c1.sub contDiff_const) c1 (fun t => ?_) (fun t => ?_)
      (fun F _ hF => hJ.hidesHoles_of_isPhaseMove hn hg.contMDiff hg.norm_eq_one hg.mfderiv_ne_zero
        (d := 1) (isPhaseMove_joined_two hx hx') c1 ((contDiff_const.mul contDiff_id).sub q2)
        (fun t => ?_) (fun t => ?_) (fun F _ hF => hJ.hidesHoles_fold hn hn'' o hg (k := 2) le_rfl
          (c := 0) fun s t => ?_) hF) hF
    · rw [e1, quickPhase_add]; push_cast; ring
    · rw [e1, quickPhase_add]; push_cast; ring
    · rw [e1, quickPhase_add]; push_cast; ring
    · rw [quickPhase_add]; push_cast; ring
    · rw [hF, sub_zero, Nat.cast_ofNat]
  -- the fold is joined to the sheet in the other way
  have k2 : ∀ F : N → ℂ, (∀ s t, F (J (s, t)) = g s * Complex.exp
      ((π + t - quickPhase 1 t - quickPhase 1 (t - x) - x : ℝ) * Complex.I)) →
      HidesHoles n a b (l ++ F :: l') := fun F hF => by
    refine hJ.hidesHoles_of_isPhaseMove hn hg.contMDiff hg.norm_eq_one hg.mfderiv_ne_zero (d := -1)
      (isPhaseMove_folded hx hx') (c2.sub contDiff_const) (c2.sub contDiff_const) (fun t => ?_)
      (fun t => ?_) (fun F _ hF => hJ.hidesHoles_of_isPhaseMove hn hg.contMDiff hg.norm_eq_one
        hg.mfderiv_ne_zero (d := -1) (isPhaseMove_folded_two hx hx') (c2.sub contDiff_const)
        ((q2.comp (contDiff_id.sub contDiff_const)).sub (contDiff_const.mul
          (contDiff_id.sub contDiff_const))) (fun t => ?_) (fun t => ?_) (fun F hF hFJ => ?_) hF) hF
    · rw [e1, quickPhase_add]; push_cast; ring
    · rw [e1, quickPhase_add]; push_cast; ring
    · rw [e1, quickPhase_add]; push_cast; ring
    · rw [show t + 2 * π - (π + x / 2) = t - (π + x / 2) + 2 * π by ring, quickPhase_add]
      push_cast
      ring
    · refine (replacesHoles_star hn (E := F) (E' := fun y => conj (F y)) fun _ => rfl).1.hidesHoles
        (hJ.hidesHoles_fold hn hn'' o hg.star (k := 2) le_rfl (c := π + x / 2) fun s t => ?_) ?_
      · rw [hFJ, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
          ← neg_mul, ← Complex.ofReal_neg, neg_sub, Nat.cast_ofNat]
      · exact isCircleMap_of_mem_append (w := [F]) (w' := [fun y => conj (F y)])
          (by simpa using hF.star)
  -- the sheet and the fold
  have k3 : ∀ E B : N → ℂ, IsCircleMap E → IsCircleMap B →
      (∀ s t, E (J (s, t)) = 1 * Complex.exp (quickPhase 1 (t - x) * Complex.I)) →
      (∀ s t, B (J (s, t)) = g s * Complex.exp ((t - quickPhase 1 t - x : ℝ) * Complex.I)) →
      ∀ w, w = [E, B] ∨ w = [B, E] → HidesHoles n a b (l ++ (w ++ l')) :=
    fun E B hE hB hEJ hBJ w hw => by
    have k4 := hJ.isSheetPair (k := 1) (ρ := x - 1) (c := x) (g := g) le_rfl (by linarith)
      (by push_cast; linarith [pi_pos]) hB hE (fun s t => by rw [hEJ, one_mul]) fun s t ht => by
        rw [Nat.cast_one, one_mul] at ht ⊢
        obtain ⟨h2, h3⟩ := abs_lt.1 ht
        rw [hBJ, quickPhase_eq le_rfl (abs_le.2 ⟨by linarith, by linarith⟩), Nat.cast_one, one_mul,
          quickAngle_eq_pi (by linarith), sub_right_comm, Complex.ofReal_sub _ π, sub_mul,
          Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one, mul_neg]
    refine (k4.replacesHoles (b := b) hn hn' (hJ.isCrossing hb hg (x + 0 / (1 : ℕ))) hw
      (k2 _ fun s t => ?_)).1.hidesHoles (k1 _ fun s t => ?_)
        (isCircleMap_of_mem_append (w' := [fun y => -(E y * B y)]) ?_)
    · rw [hEJ, hBJ, one_mul, neg_conj_mul_exp]
      ring_nf
    · rw [hEJ, hBJ, one_mul, neg_exp_mul]
      ring_nf
    · simpa using ⟨(hE.mul hB).contMDiff.neg, fun y => by rw [norm_neg, (hE.mul hB).norm_eq_one]⟩
  -- the two maps are moved
  have k4 : ∀ {l l' : List (N → ℂ)}, (∀ E : N → ℂ, IsCircleMap E →
      (∀ s t, E (J (s, t)) = 1 * Complex.exp (quickPhase 1 (t - x) * Complex.I)) →
      HidesHoles n a b (l ++ E :: l')) → HidesHoles n a b (l ++ z :: l') := fun h => by
    have k : ContDiff ℝ ∞ fun t : ℝ => t - x := by fun_prop
    refine hJ.hidesHoles_of_isPhaseMove (g := fun _ => 1) hn contMDiff_const (fun _ => norm_one) h1
      (θ := fun t => t) (θ' := fun t => t - x) (d := 1) (fun t => .inl (by simp)) (by fun_prop) k
      (fun t => by push_cast; ring) (fun t => by push_cast; ring)
      (fun F _ hF => hJ.hidesHoles_of_isPhaseMove (g := fun _ => 1) hn contMDiff_const
        (fun _ => norm_one) h1 (θ' := fun t => quickPhase 1 (t - x)) (d := 1)
        ((isPhaseMove_id le_rfl).comp_sub_const x) k q1' (fun t => by push_cast; ring) (fun t => by
          rw [e1, Int.cast_one, one_mul]) h hF) fun s t => by rw [hz, one_mul]
  have k5 : ∀ {l l' : List (N → ℂ)}, (∀ B : N → ℂ, IsCircleMap B →
      (∀ s t, B (J (s, t)) = g s * Complex.exp ((t - quickPhase 1 t - x : ℝ) * Complex.I)) →
      HidesHoles n a b (l ++ B :: l')) → HidesHoles n a b (l ++ Q :: l') := fun h =>
    hJ.hidesHoles_of_isPhaseMove hn hg.contMDiff hg.norm_eq_one hg.mfderiv_ne_zero (d := 0)
      (isPhaseMove_fold hx hx') (contDiff_id.sub q1) ((contDiff_id.sub q1).sub contDiff_const)
      (fun t => by rw [quickPhase_add]; push_cast; ring)
      (fun t => by rw [quickPhase_add]; push_cast; ring) h hQ
  rcases hw with rfl | rfl
  · refine k4 fun E hE hEJ => ?_
    rw [List.append_cons]
    refine k5 fun B hB hBJ => ?_
    rw [← List.append_cons]
    exact k3 E B hE hB hEJ hBJ _ (.inl rfl)
  · refine k5 fun B hB hBJ => ?_
    rw [List.append_cons]
    refine k4 fun E hE hEJ => ?_
    rw [← List.append_cons]
    exact k3 E B hE hB hEJ hBJ _ (.inr rfl)

omit [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S] [IsManifold (𝓡 3) ∞ N]
  [T2Space N] [CompactSpace N] in
private theorem isCircleMap_of_phase (hJ : IsCircleProduct J) (hgs : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ g)
    (hg1 : ∀ s, ‖g s‖ = 1) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {d : ℤ}
    (hd : ∀ t, θ (t + 2 * π) = θ t + d * (2 * π)) {E : N → ℂ}
    (hE : ∀ s t, E (J (s, t)) = g s * Complex.exp (θ t * Complex.I)) : IsCircleMap E := by
  obtain ⟨F, hF, hFJ⟩ := hJ.exists_map hgs hg1 hθ hd
  convert hF
  ext y
  obtain ⟨⟨s, t⟩, rfl⟩ := hJ.surjective y
  rw [hE, hFJ]

section

variable {z u : N → ℂ} (hz : ∀ s t, z (J (s, t)) = Complex.exp (t * Complex.I))
  (hu : ∀ s t, u (J (s, t)) = g s)
include hz hu

omit [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S] [IsManifold (𝓡 3) ∞ N]
  [T2Space N] [CompactSpace N] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] in
private theorem mul_pow_apply (k : ℕ) (s : S) (t : ℝ) :
    (u * z ^ k) (J (s, t)) = g s * Complex.exp ((k * t : ℝ) * Complex.I) := by
  rw [Pi.mul_apply, Pi.pow_apply, hu, hz, ← Complex.exp_nat_mul]
  push_cast
  rw [mul_assoc]

omit [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S] [IsManifold (𝓡 3) ∞ N]
  [T2Space N] [CompactSpace N] in
theorem isCircleMap_mul_pow (hJ : IsCircleProduct J) (hgs : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ g)
    (hg1 : ∀ s, ‖g s‖ = 1) (k : ℕ) : IsCircleMap (u * z ^ k) :=
  hJ.isCircleMap_of_phase hgs hg1 (d := k) (by fun_prop) (fun t => by push_cast; ring)
    (mul_pow_apply hz hu k)

end

/-- **Sheets in a product are joined.** -/
theorem replacesHoles (hn : IsInvariant n) (hn' : ResolvesCrossings n) (hn'' : HidesFolds n)
    (o : Manifold.Orientation (𝓡 2) S) (hJ : IsCircleProduct J) {z u : N → ℂ} {k : ℕ}
    (hz : ∀ s t, z (J (s, t)) = Complex.exp (t * Complex.I)) (hu : ∀ s t, u (J (s, t)) = g s)
    (hg : IsCrossing g fun s => b (J (s, 0))) (hw : w = [z, u * z ^ k] ∨ w = [u * z ^ k, z])
    (hk : 2 ≤ k ∨ k = 1 ∧ ((∃ m, l' = z :: m) ∨ ∃ m, l = m ++ [z])) :
    ReplacesHoles n a b (l ++ w ++ l') (l ++ [u * z ^ (k + 1)] ++ l') ∧
      ReplacesHoles n a b (l ++ [u * z ^ (k + 1)] ++ l') (l ++ w ++ l') := by
  rw [List.append_assoc, List.append_assoc, List.singleton_append]
  suffices h : IsCircleMap b →
      ReplacesHoles n a b (l ++ (w ++ l')) (l ++ u * z ^ (k + 1) :: l') ∧
        ReplacesHoles n a b (l ++ u * z ^ (k + 1) :: l') (l ++ (w ++ l')) from
    ⟨fun _ _ H => (h H.right).1 H, fun _ _ H => (h H.right).2 H⟩
  intro hb
  have hk1 : 1 ≤ k := by lia
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hπ := pi_gt_three
  have q := contDiff_quickPhase hk1
  have h1 : ∀ s : S, (1 : ℂ) ≠ 1 → mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun _ : S => (1 : ℂ)) s ≠ 0 :=
    fun _ h => (h rfl).elim
  have hzJ : ∀ s t, z (J (s, t)) = 1 * Complex.exp (t * Complex.I) := fun s t => by
    rw [hz, one_mul]
  have huJ := mul_pow_apply hz hu
  have hd : ∀ (k : ℕ) (t : ℝ), k * (t + 2 * π) = k * t + (k : ℤ) * (2 * π) := fun k t => by
    push_cast
    ring
  obtain ⟨E, hE, hEJ⟩ := hJ.exists_map (g := fun _ => 1) contMDiff_const (fun _ => norm_one)
    (θ := quickPhase k) (d := 1) q fun t => by rw [quickPhase_add, Int.cast_one, one_mul]
  obtain ⟨B, hB, hBJ⟩ := hJ.exists_map hg.contMDiff hg.norm_eq_one
    (θ := fun t => k * t - π) (d := k) (by fun_prop) fun t => by rw [hd]; ring
  have hP : ∀ s t, (fun y => -(E y * B y)) (J (s, t)) =
      g s * Complex.exp ((k * t + quickPhase k t : ℝ) * Complex.I) := fun s t => by
    simp only [hEJ, hBJ, one_mul, neg_exp_mul]
    ring_nf
  have hzc : IsCircleMap z :=
    hJ.isCircleMap_of_phase (g := fun _ => 1) contMDiff_const (fun _ => norm_one) (θ := fun t => t)
      (d := 1) (by fun_prop) (fun t => by rw [Int.cast_one, one_mul]) hzJ
  have huc := hJ.isCircleMap_mul_pow hz hu hg.contMDiff hg.norm_eq_one
  -- the fold
  have h2 : HidesHoles n a b (l ++ (fun y => -(conj (E y) * B y)) :: l') := by
    have h3 : ∀ s t, (fun y => -(conj (E y) * B y)) (J (s, t)) =
        g s * Complex.exp ((k * t - quickPhase k t : ℝ) * Complex.I) := fun s t => by
      simp only [hEJ, hBJ, one_mul, neg_conj_mul_exp]
      ring_nf
    generalize (fun y => -(conj (E y) * B y)) = Q at h3
    rcases hk with hk | ⟨rfl, ⟨m, rfl⟩ | ⟨m, rfl⟩⟩
    · exact hJ.hidesHoles_fold hn hn'' o hg hk (c := 0) (by simpa using h3)
    · exact hJ.hidesHoles_third hn hn' hn'' o hg (by simpa using h3) hz (.inr rfl)
    · simpa using hJ.hidesHoles_third (l := m) (l' := l') (a := a) hn hn' hn'' o hg
        (by simpa using h3) hz (.inl rfl)
  -- the two sheets
  have h3 : ∀ w, w = [E, B] ∨ w = [B, E] → _ := fun w hw =>
    (hJ.isSheetPair (k := k) (ρ := k * π) (c := 0) (g := g) hk1 (by nlinarith) le_rfl hB hE
      (fun s t => by rw [hEJ, one_mul, sub_zero]) fun s t _ => by
        rw [hBJ, sub_zero, Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I,
          div_neg, div_one, mul_neg]).replacesHoles (b := b) hn hn'
            (hJ.isCrossing hb hg (0 + 0 / k)) hw h2
  -- they are moved
  have k1 := fun l l' : List (N → ℂ) => hJ.replacesHoles_of_isPhaseMove (a := a) (b := b) (l := l)
    (l' := l') hn contMDiff_const (fun _ => norm_one) h1 (by fun_prop) q
    (fun t => by rw [Int.cast_one, one_mul])
    (fun t => by rw [quickPhase_add, Int.cast_one, one_mul]) (isPhaseMove_id hk1) hzJ hEJ
  have k2 := fun l l' : List (N → ℂ) => hJ.replacesHoles_of_isPhaseMove (a := a) (b := b) (l := l)
    (l' := l') hn hg.contMDiff hg.norm_eq_one hg.mfderiv_ne_zero (by fun_prop) (by fun_prop) (hd k)
    (fun t => by rw [hd]; ring) (isPhaseMove_sub_pi hk1) (huJ k) hBJ
  have k3 := hJ.replacesHoles_of_isPhaseMove (a := a) (b := b) (l := l) (l' := l') hn hg.contMDiff
    hg.norm_eq_one hg.mfderiv_ne_zero (d := k + 1) (by fun_prop) (by fun_prop)
    (fun t => by rw [quickPhase_add]; push_cast; ring) (fun t => by push_cast; ring)
    (isPhaseMove_add_quickPhase hk1) (E := fun y => -(E y * B y)) hP (huJ (k + 1))
  have hPc : IsCircleMap fun y => -(E y * B y) :=
    hJ.isCircleMap_of_phase hg.contMDiff hg.norm_eq_one (d := k + 1) (by fun_prop)
      (fun t => by rw [quickPhase_add]; push_cast; ring) hP
  have T : ∀ {w₁ : List (N → ℂ)} (w₂ : List (N → ℂ)) {w₃ : List (N → ℂ)},
      (∀ F ∈ w₂, IsCircleMap F) →
      ReplacesHoles n a b (l ++ (w₁ ++ l')) (l ++ (w₂ ++ l')) ∧
        ReplacesHoles n a b (l ++ (w₂ ++ l')) (l ++ (w₁ ++ l')) →
      ReplacesHoles n a b (l ++ (w₂ ++ l')) (l ++ (w₃ ++ l')) ∧
        ReplacesHoles n a b (l ++ (w₃ ++ l')) (l ++ (w₂ ++ l')) →
      ReplacesHoles n a b (l ++ (w₁ ++ l')) (l ++ (w₃ ++ l')) ∧
        ReplacesHoles n a b (l ++ (w₃ ++ l')) (l ++ (w₁ ++ l')) := fun _ _ h h1 h2 =>
    ⟨h1.1.trans h2.1 (isCircleMap_of_mem_append h), h2.2.trans h1.2 (isCircleMap_of_mem_append h)⟩
  rcases hw with rfl | rfl
  · have k4 := k2 (l ++ [E]) l'
    rw [← List.append_cons, ← List.append_cons] at k4
    exact T [E, u * z ^ k] (w₃ := [u * z ^ (k + 1)]) (by simp [hE, huc]) (k1 l (u * z ^ k :: l'))
      (T [E, B] (by simp [hE, hB]) k4 (T [_] (by simpa using hPc) (h3 _ (.inl rfl)) k3))
  · have k4 := k1 (l ++ [B]) l'
    rw [← List.append_cons, ← List.append_cons] at k4
    exact T [B, z] (w₃ := [u * z ^ (k + 1)]) (by simp [hB, hzc]) (k2 l (z :: l'))
      (T [B, E] (by simp [hE, hB]) k4 (T [_] (by simpa using hPc) (h3 _ (.inr rfl)) k3))

end IsCircleProduct

end FurtherProofs.PropertyP
