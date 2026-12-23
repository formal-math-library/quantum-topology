/-
The sign of a rigid disc when the variations at one puncture are dropped.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.MotionFields
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.SymmetrySolutions
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.DroppedEnd
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.SignedDisc

/-!
# A dropped end of a rigid disc

The symmetries of a rigid disc give the variations at each of its punctures.  So its linearised
equation may do without the variations at one puncture.

## Main results

* `KnotContact.FramedTarget.HasEndSpeeds.sub_sum_mem`: solutions and the variations at the
  punctures.
* `KnotContact.FramedTarget.HasSign.dropEnd_two`, `KnotContact.FramedTarget.HasSign.dropEnd_three`:
  the signs, when the domain has two or three symmetries.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact.FramedTarget

section

variable {T : FramedTarget} {L : Set Phase} {k : ℕ} {x : Fin k → ℝ} {u U : ℂ → Phase}
  {ends : Fin k → ℂ → Phase} {r : Vec} {κ : Option (Fin k) → ℝ}

/-- A solution that is known at the punctures is a combination of the variations there, up to an
admitted section. -/
theorem HasEndSpeeds.sub_sum_mem (h : T.HasEndSpeeds x u r κ) (hu : IsDisc L T.acs x u U ends)
    (hT : T.IsComplex) {v : ℂ → Vec} (hv : T.IsSolution x u r v) {a b : Fin k → ℝ}
    (hab : ∀ i, IsExpDecaying (-1) fun w => v (x i + Complex.exp w) -
      (a i • T.radialField x u (x i + Complex.exp w) +
        b i • T.translationField x u (x i + Complex.exp w))) :
    v - ∑ j, (if (j.modNat : ℕ) = 0 then a j.divNat else b j.divNat) • T.endVariation x u j ∈
      (T.problem x u r).sections := by
  set γ : Fin (k * 2) → ℝ := fun j => if (j.modNat : ℕ) = 0 then a j.divNat else b j.divNat with hγ
  change v - ∑ j, γ j • T.endVariation x u j ∈ _
  have hx := hu.strictMono.injective
  have hr := cutoffRadius_pos hx
  have hs := hv.contDiffOn (hu.contDiffOn_endVariation hT)
  obtain ⟨-, c, h0, -, h2, -, d, h4⟩ := hv
  have hfield {W : ℂ → Phase} {z : ℂ} (hz : z ∉ puncturedHalf x) : T.field x u W z = 0 := if_neg hz
  have he {j} {z : ℂ} (hz : z ∉ puncturedHalf x) : T.endVariation x u j z = 0 := by
    simp only [endVariation, radialField, translationField, hfield hz, ite_self, smul_zero]
  have hmem (j) {s : ℝ} (hs : ∀ i, s ≠ x i) :
      T.endVariation x u j s ∈ (T.boundaryFrame u s).range := by
    have hs' : (s : ℂ) ∈ puncturedHalf x := ⟨by simp, fun i h => hs i (Complex.ofReal_injective h)⟩
    have h1 {W : ℂ → Phase} (hW : W s ∈ range (T.boundary (u s))) :
        T.field x u W s ∈ (T.boundaryFrame u s).range := by
      obtain ⟨e, he⟩ := hW
      exact ⟨e, (congrArg (T.frame (u s)).inverse he).trans (if_pos hs').symm⟩
    refine Submodule.smul_mem _ _ ?_
    split_ifs
    exacts [h1 (h.radial_mem s hs), h1 (h.deriv_mem s hs)]
  refine ⟨fun z hz => ?_, ?_, fun s hs => ?_, fun i => ?_, d, ?_⟩
  · have h1 := h0 z hz
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, he hz, smul_zero,
      Finset.sum_const_zero, sub_zero] at h1 ⊢
    exact h1
  · rw [Finset.sum_fn]
    exact hs.sub (ContDiffOn.sum fun j _ => (hu.contDiffOn_endVariation hT j).const_smul (γ j))
  · have h5 : v s ∈ (T.boundaryFrame u s).range := by
      have h1 := Submodule.add_mem (T.boundaryFrame u s).range (h2 s hs)
        (Submodule.sum_mem _ fun j (_ : j ∈ Finset.univ) => Submodule.smul_mem _ (c j) (hmem j hs))
      simpa using h1
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
    exact Submodule.sub_mem (T.boundaryFrame u s).range h5
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hmem j hs))
  · refine (hab i).congr (R := -Real.log (cutoffRadius x)) fun w _ hw => ?_
    have h1 : ‖(x i + Complex.exp w : ℂ) - x i‖ ≤ cutoffRadius x := by
      rw [add_sub_cancel_left, Complex.norm_exp, ← Real.le_log_iff_exp_le hr]
      linarith
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
    exact congrArg (_ - ·) (sum_endVariation hx a b h1)
  · obtain ⟨N, hN⟩ := exists_forall_exp_top (eventually_all.2 fun j : Fin k =>
      tendsto_norm_cobounded_atTop.eventually_ge_atTop (|x j| + 2 * cutoffRadius x))
    refine h4.congr (R := N) fun w hw hw' => ?_
    have h1 (j) : T.endVariation x u j (Complex.exp w) = 0 := by
      refine endVariation_eq_zero hx ?_
      have h2 := norm_sub_norm_le (Complex.exp w) (x j.divNat : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at h2
      linarith [hN w hw' j.divNat]
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, h1, smul_zero, Finset.sum_const_zero]

/-- The expansions of the velocities of the symmetries at the punctures. -/
private theorem HasEndSpeeds.isExpDecaying_symmetry (h : T.HasEndSpeeds x u r κ)
    (hu : IsDisc L T.acs x u U ends) (hT : T.IsComplex) (i : Fin k) (a b c : ℝ) :
    IsExpDecaying (-1) fun w =>
      (a • T.translationField x u + b • T.scalingField x u + c • T.radialField x u)
        (x i + Complex.exp w) -
          ((b * κ (some i) + c) • T.radialField x u (x i + Complex.exp w) +
            (a + b * x i) • T.translationField x u (x i + Complex.exp w)) := by
  have h1 : T.field x u (fun z => fderivWithin ℝ u upperHalf z (z - x i)) =
      T.scalingField x u - x i • T.translationField x u := by
    rw [scalingField, translationField, field_sub_smul]
    congr 1
    funext z
    rw [map_sub, ← map_smul]
    simp
  obtain ⟨R, hR⟩ := exists_contDiffOn_end ((hu.contDiffOn_field_fderivWithin hT (contDiff_id.sub
    contDiff_const)).sub ((hu.contDiffOn_radialField hT).const_smul (κ (some i)))) i
  refine ((h.decay i).const_smul hR b).congr (R := 0) fun w _ _ => ?_
  rw [Pi.smul_apply, h1]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  module

end

section

variable {T : FramedTarget} {L : Set Phase} {k : ℕ} {x : Fin (k + 1) → ℝ} {u U : ℂ → Phase}
  {ends : Fin (k + 1) → ℂ → Phase} {r : Vec} {κ : Option (Fin (k + 1)) → ℝ} {top : EndOperator}
  {E : Fin (k + 1) → EndOperator} {r' : Fin (k + 1) → Vec} {σ τ : ℤˣ} {d : Fin (k + 1)}
  {e : Fin (k * 2) → ℂ → Vec} {M : Matrix (Fin (k * 2)) (Fin (k * 2)) ℝ}

/-- The coefficients of the variations at a puncture in the velocity of a symmetry. -/
private def coefficient (x : Fin (k + 1) → ℝ) (κ : Option (Fin (k + 1)) → ℝ) (a b c : ℝ)
    (i : Fin (k + 1)) : Fin 2 → ℝ :=
  ![b * κ (some i) + c, a + b * x i]

/-- The velocities of symmetries and the variations at one puncture. -/
private theorem HasEndSpeeds.sub_sum_succAbove_mem (h : T.HasEndSpeeds x u r κ)
    (hu : IsDisc L T.acs x u U ends) (hT : T.IsComplex) (d : Fin (k + 1)) {a b c : ℝ}
    (hs : T.IsSolution x u r
      (a • T.translationField x u + b • T.scalingField x u + c • T.radialField x u)) :
    a • T.translationField x u + b • T.scalingField x u + c • T.radialField x u -
      ∑ j : Fin (k * 2), coefficient x κ a b c (d.succAbove j.divNat) j.modNat •
        T.endVariation x u (finProdFinEquiv (d.succAbove j.divNat, j.modNat)) -
      ∑ m, coefficient x κ a b c d m • T.endVariation x u (finProdFinEquiv (d, m)) ∈
        (T.problem x u r).sections := by
  convert h.sub_sum_mem hu hT hs fun i => h.isExpDecaying_symmetry hu hT i a b c using 1
  rw [sub_sub]
  congr 1
  have h0 {n : ℕ} (q : Fin n × Fin 2) : (finProdFinEquiv q).divNat = q.1 ∧
      (finProdFinEquiv q).modNat = q.2 := by
    have h := finProdFinEquiv.symm_apply_apply q
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  rw [← finProdFinEquiv.sum_comp, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Fin.sum_univ_succAbove _ d, add_comm]
  simp [h0, Fin.sum_univ_two, coefficient]

/-- **The variations at one puncture are dropped**, for a disc whose domain has two symmetries. -/
theorem HasSign.dropEnd_two (hσ : T.HasSign x u r (T.symmetries x u 2) top E σ)
    (hu : IsDisc L T.acs x u U ends) (hT : T.IsComplex) (h : T.HasEndSpeeds x u r κ)
    (hs : ∀ i, T.IsSolution x u r (T.symmetries x u 2 i)) {i : ℤ}
    (hP : (T.problem x u r).HasIndex i) (htop : top.IsCap r) (hE : ∀ i, (E i).IsCap (r' i))
    (hends : (T.problem x u r).HasEnds top E)
    (he0 : ∃ η > 0, ∀ j, ∀ z : ℂ, (1 ≤ η * ‖z‖ ∨ ∃ i, ‖z - x i‖ ≤ η) →
      dbarOperator x (T.potential u) (e j) z = 0)
    (heT : ∀ j, dbarOperator x (T.potential u) (e j) ∈ discTargets x)
    (hes : ∀ j, ContDiffOn ℝ ∞ (e j) (puncturedHalf x)) (hM : 0 < M.det)
    (he : ∀ j : Fin (k * 2), T.endVariation x u (finProdFinEquiv (d.succAbove j.divNat, j.modNat)) -
      ∑ i, M i j • e i ∈ (T.problem x u r).sections)
    (hτ : 0 < ((τ : ℤ) : ℝ) * κ (some d)) :
    let P : DiscProblem := { T.problem x u r with
      unknowns := k * 2
      image := fun j => dbarOperator x (T.potential u) (e j) }
    P.HasEnds top E ∧ P.IsFramedBy (Fin.elim0 : Fin 0 → (ℂ → Vec) → ℝ) ∧
      P.HasSign top E (Fin.elim0 : Fin 0 → (ℂ → Vec) → ℝ) (τ * σ) := by
  have key (l : Fin 2) : T.symmetries x u 2 l =
      (![0, 1] l : ℝ) • T.translationField x u + (![1, 0] l : ℝ) • T.scalingField x u +
        (0 : ℝ) • T.radialField x u := by
    fin_cases l <;> simp [symmetries]
  refine HasSign.dropEnd (n := 0) (v := Fin.elim0) (w := T.symmetries x u 2) (B := 0) (G := 1)
    (A := .of fun m l => coefficient x κ (![0, 1] l) (![1, 0] l) 0 d m)
    (B' := .of fun j l => coefficient x κ (![0, 1] l) (![1, 0] l) 0 (d.succAbove j.divNat) j.modNat)
    hσ hs (hu.contDiffOn_endVariation hT) hP htop hE hends d he0 heT hes hM he (fun i => i.elim0)
      (fun l => ?_) (fun b => ?_) (fun i => i.elim0) (fun i => i.elim0) ?_
  · have h1 := h.sub_sum_succAbove_mem hu hT d (key l ▸ hs l)
    rwa [← key] at h1
  · simp [Matrix.one_apply, Fin.elim0_append]
  · simpa [Matrix.det_fin_two, coefficient] using hτ

/-- **The variations at one puncture are dropped**, for a disc with three symmetries. -/
theorem HasSign.dropEnd_three (hσ : T.HasSign x u r (T.symmetries x u 3) top E σ)
    (hu : IsDisc L T.acs x u U ends) (hT : T.IsComplex) (h : T.HasEndSpeeds x u r κ)
    (hs : ∀ i, T.IsSolution x u r (T.symmetries x u 3 i)) {i : ℤ}
    (hP : (T.problem x u r).HasIndex i) (htop : top.IsCap r) (hE : ∀ i, (E i).IsCap (r' i))
    (hends : (T.problem x u r).HasEnds top E)
    (he0 : ∃ η > 0, ∀ j, ∀ z : ℂ, (1 ≤ η * ‖z‖ ∨ ∃ i, ‖z - x i‖ ≤ η) →
      dbarOperator x (T.potential u) (e j) z = 0)
    (heT : ∀ j, dbarOperator x (T.potential u) (e j) ∈ discTargets x)
    (hes : ∀ j, ContDiffOn ℝ ∞ (e j) (puncturedHalf x)) (hM : 0 < M.det)
    (he : ∀ j : Fin (k * 2), T.endVariation x u (finProdFinEquiv (d.succAbove j.divNat, j.modNat)) -
      ∑ i, M i j • e i ∈ (T.problem x u r).sections)
    {q : (ℂ → Vec) → ℝ} (hq : q ∈ discForms x) (hqe : ∀ j, q (e j) = 0)
    (hτ : 0 < ((τ : ℤ) : ℝ) * q (T.scalingField x u - x d • T.translationField x u -
      κ (some d) • T.radialField x u)) :
    let P : DiscProblem := { T.problem x u r with
      unknowns := k * 2
      image := fun j => dbarOperator x (T.potential u) (e j) }
    P.HasEnds top E ∧ P.IsFramedBy (fun _ : Fin 1 => q) ∧
      P.HasSign top E (fun _ : Fin 1 => q) (τ * σ) := by
  have hev := hu.contDiffOn_endVariation hT
  have hsol (a b c : ℝ) : T.IsSolution x u r
      (a • T.translationField x u + b • T.scalingField x u + c • T.radialField x u) :=
    (((hs 0).smul hev a).add hev ((hs 1).smul hev b)).add hev ((hs 2).smul hev c)
  have key (a b c : ℝ) := h.sub_sum_succAbove_mem hu hT d (hsol a b c)
  refine HasSign.dropEnd (n := 1) (v := fun _ => T.scalingField x u - x d • T.translationField x u -
      κ (some d) • T.radialField x u)
    (w := fun l => (![0, 1] l : ℝ) • T.translationField x u + (0 : ℝ) • T.scalingField x u +
      (![1, 0] l : ℝ) • T.radialField x u)
    (B := .of fun j _ => coefficient x κ (-x d) 1 (-κ (some d)) (d.succAbove j.divNat) j.modNat)
    (A := .of fun m l => coefficient x κ (![0, 1] l) 0 (![1, 0] l) d m)
    (B' := .of fun j l => coefficient x κ (![0, 1] l) 0 (![1, 0] l) (d.succAbove j.divNat) j.modNat)
    (G := !![-x d, 0, 1; 1, 0, 0; -κ (some d), 1, 0]) hσ hs hev hP htop hE hends d he0 heT hes hM he
    (fun _ => (congrArg (· ∈ _) ?_).mp (key (-x d) 1 (-κ (some d))))
      (fun l => key (![0, 1] l) 0 (![1, 0] l)) (fun b => ?_) (fun _ => hq) (fun _ => hqe) ?_
  · have h1 : ∑ m, coefficient x κ (-x d) 1 (-κ (some d)) d m •
        T.endVariation x u (finProdFinEquiv (d, m)) = 0 := by simp [Fin.sum_univ_two, coefficient]
    rw [h1, sub_zero]
    refine congrArg (· - _) ?_
    module
  · refine Eq.trans ?_ (Fin.sum_univ_three _).symm
    fin_cases b
    · change T.scalingField x u - x d • T.translationField x u - κ (some d) • T.radialField x u =
        -x d • T.translationField x u + (1 : ℝ) • T.scalingField x u +
          -κ (some d) • T.radialField x u
      module
    · rfl
    · rfl
  · simpa [Matrix.det_fin_two, Matrix.det_fin_three, coefficient] using hτ

end

end KnotContact.FramedTarget

end
