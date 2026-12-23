/-
Forms along the paths of a family: their derivatives are bounded by those of the form.
-/
import Canon.Lemmas.InstantonFloer.Closed.HolonomyFrameBounds
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PathMajorant

/-!
# Estimates along the paths

The derivatives of a form, evaluated along the paths of a family, are bounded by the derivatives of
the form along the frame.

## Main results

* `FurtherProofs.PropertyP.PathFamily.exists_enorm_iteratedFDeriv_along_le`,
  `FurtherProofs.PropertyP.PathFamily.exists_familySize_le`: the estimates.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

section Order

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {ι κ : Type*} [Fintype ι] [Fintype κ]
  {e : ι → (x : M) → TangentSpace I x}

theorem orderSize_one (a : ι → M → ℍ[ℝ]) : orderSize e 1 a = jetSize e a := rfl

theorem orderSize_le_succ (k : ℕ) (a : κ → M → ℍ[ℝ]) : orderSize e k a ≤ orderSize e (k + 1) a :=
  fun _ => le_self_add

theorem enorm_foldr_le_orderSize (k : ℕ) (a : κ → M → ℍ[ℝ]) (x : M) (w : List ι)
    (hw : w.length ≤ k) (j : κ) :
    ‖w.foldr (frameDeriv e) (a j) x‖ₑ ≤ orderSize e k a x := by
  induction k generalizing a w with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hw)]
    exact Finset.single_le_sum (f := fun j => ‖a j x‖ₑ) (fun _ _ => zero_le) (Finset.mem_univ j)
  | succ k ih =>
    rcases w.eq_nil_or_concat with rfl | ⟨w, i, rfl⟩
    · exact (ih a [] (Nat.zero_le _)).trans le_self_add
    · rw [List.concat_eq_append, List.foldr_append]
      rw [List.concat_eq_append, List.length_append, List.length_singleton] at hw
      refine (ih (fun j => frameDeriv e i (a j)) w (by omega)).trans ?_
      exact (Finset.single_le_sum (f := fun i => orderSize e k (fun j => frameDeriv e i (a j)) x)
        (fun _ _ => zero_le) (Finset.mem_univ i)).trans le_add_self

theorem orderSize_ne_top (k : ℕ) (a : κ → M → ℍ[ℝ]) (x : M) : orderSize e k a x ≠ ⊤ := by
  induction k generalizing a with
  | zero => exact (ENNReal.sum_lt_top.2 fun j _ => enorm_lt_top).ne
  | succ k ih =>
    exact ENNReal.add_ne_top.2 ⟨ih a, (ENNReal.sum_lt_top.2 fun i _ => (ih _).lt_top).ne⟩

end Order

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]

namespace PathFamily

variable (γ : PathFamily e G)

/-- **The derivatives of a form along the paths** are bounded by those of the form. -/
theorem exists_enorm_iteratedFDeriv_along_le (he : IsLocalFrameOn I E ∞ e univ) (k : ℕ) :
    ∃ C : ℝ≥0, ∀ A : Fin 4 → M → ℍ[ℝ], (∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A j)) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ γ.box,
        ‖iteratedFDeriv ℝ k (γ.along A) (s, p)‖ₑ ≤ C * orderSize e k A (γ.point (s, p)) := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ closure γ.box) :=
    isCompact_Icc.prod γ.isBounded_box.isCompact_closure
  choose D hD0 hD using fun i => exists_norm_iteratedFDeriv_comp_le (V := ℍ[ℝ]) he
    γ.contMDiff_point hK i
  choose B hB using fun (j : Fin 4) (i : ℕ) => hK.exists_bound_of_continuousOn
    ((γ.contDiff_velocity j).continuous_iteratedFDeriv (m := i) (mod_cast le_top)).continuousOn
  refine ⟨Real.toNNReal (∑ j : Fin 4, ∑ i ∈ Finset.range (k + 1),
    (k.choose i : ℝ) * max (B j i) 0 * D (k - i)), fun A hA s hs p hp => ?_⟩
  set R : ℝ := (orderSize e k A (γ.point (s, p))).toReal with hR
  have hmem : (s, p) ∈ Icc (0 : ℝ) 1 ×ˢ closure γ.box := ⟨hs, subset_closure hp⟩
  have hA' : ∀ j, ContDiff ℝ ∞ (A j ∘ γ.point) := fun j => ((hA j).comp γ.contMDiff_point).contDiff
  have hw : ∀ (j : Fin 4) (w : List (Fin 4)), w.length ≤ k →
      ‖w.foldr (frameDeriv e) (A j) (γ.point (s, p))‖ ≤ R := fun j w hw => by
    rw [hR, ← toReal_enorm]
    exact ENNReal.toReal_mono (orderSize_ne_top k A _) (enorm_foldr_le_orderSize k A _ w hw j)
  have h : ‖iteratedFDeriv ℝ k (γ.along A) (s, p)‖ ≤ (∑ j : Fin 4, ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * max (B j i) 0 * D (k - i)) * R := by
    have h1 : γ.along A = fun z => ∑ j, γ.velocity j z • (A j ∘ γ.point) z := rfl
    have h2 : ∀ j, ContDiff ℝ ∞ fun z => γ.velocity j z • (A j ∘ γ.point) z := fun j =>
      (γ.contDiff_velocity j).smul (hA' j)
    rw [h1, iteratedFDeriv_fun_sum_apply fun j _ => ((h2 j).of_le (mod_cast le_top)).contDiffAt,
      Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine (norm_iteratedFDeriv_smul_le (γ.contDiff_velocity j) (hA' j) (s, p)
      (mod_cast le_top)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [mul_assoc, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ((hB j i _ hmem).trans (le_max_left _ _))
      (hD (k - i) (A j) (hA j) _ hmem R fun w h => hw j w (h.trans (Nat.sub_le k i)))
      (norm_nonneg _) (le_max_right _ _)) (Nat.cast_nonneg _)
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal (orderSize_ne_top k A (γ.point (s, p))),
    ← hR, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (h.trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg))
  exact Real.le_coe_toNNReal _

/-- **The integrals over the paths** of the derivatives of a form are bounded by the averages. -/
theorem exists_familySize_le (he : IsLocalFrameOn I E ∞ e univ) (k : ℕ) :
    ∃ C : ℝ≥0, ∀ A : Fin 4 → M → ℍ[ℝ], (∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A j)) → ∀ p ∈ γ.box,
      ENNReal.ofReal (familySize k (γ.along A) p) ≤
        C * γ.sweep (orderSize e k A) (γ.coord p) := by
  obtain ⟨C, hC⟩ := γ.exists_enorm_iteratedFDeriv_along_le he k
  refine ⟨C, fun A hA p hp => ?_⟩
  have hc : Continuous fun s : ℝ => iteratedFDeriv ℝ k (γ.along A) (s, p) :=
    ((ContDiff.sum fun j _ => (γ.contDiff_velocity j).smul
      ((hA j).comp γ.contMDiff_point).contDiff).continuous_iteratedFDeriv
        (mod_cast le_top)).comp (by fun_prop)
  have hi : IntegrableOn (fun s : ℝ => iteratedFDeriv ℝ k (γ.along A) (s, p)) (Icc 0 1) :=
    hc.continuousOn.integrableOn_Icc
  rw [familySize, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_norm_eq_lintegral_enorm hi, γ.sweep_coord _ hp]
  refine (setLIntegral_mono' measurableSet_Icc fun s hs => hC A hA s hs p hp).trans ?_
  exact (lintegral_const_mul' _ _ ENNReal.coe_ne_top).le

end PathFamily

end FurtherProofs.PropertyP
