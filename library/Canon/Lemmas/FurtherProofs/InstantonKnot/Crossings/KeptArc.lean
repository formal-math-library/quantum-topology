/-
Embedded closed curves near a loop that keep an embedded part of it.
-/
import Canon.Lemmas.Skein.Homotopy.Dense

/-!
# Embedded closed curves that keep a part of a loop

Where a loop in a three-manifold is smooth and embedded already, it need not be changed to become a
smooth embedded curve.

## Main results

* `FurtherProofs.InstantonKnot.exists_isCoreSystem_eqOn`
-/

open Set Filter Topology Function Metric Skein Skein.Homotopy
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The circle is run through with speed `2π`. -/
private theorem dist_turn_le (s t : ℝ) :
    dist (Circle.exp (2 * Real.pi * s)) (Circle.exp (2 * Real.pi * t)) ≤ 2 * Real.pi * |s - t| := by
  have h1 : ((Circle.exp (2 * Real.pi * s) : Circle) : ℂ) - Circle.exp (2 * Real.pi * t) =
      Circle.exp (2 * Real.pi * t) * (Complex.exp (.I * (2 * Real.pi * (s - t) : ℝ)) - 1) := by
    rw [mul_sub, mul_one, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  change dist ((Circle.exp (2 * Real.pi * s) : Circle) : ℂ) (Circle.exp (2 * Real.pi * t)) ≤ _
  rw [dist_eq_norm, h1, norm_mul, Circle.norm_coe, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
  rw [norm_mul, Real.norm_of_nonneg Real.two_pi_pos.le, Real.norm_eq_abs]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A curve of period one is smooth and immersed at the parameters that differ by an integer from
one where it is. -/
private theorem contMDiffAt_add_int {c : ℝ → M} (hc : ∀ t, c (t + 1) = c t) {s : ℝ} (k : ℤ)
    (h : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ c s ∧ Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c s)) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ c (s + k) ∧
      Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c (s + k)) := by
  have e : c ∘ (fun t => t - k) = c := funext fun t => by
    simpa using (show Periodic c 1 from hc).sub_int_mul_eq k (x := t)
  have h1 : HasFDerivAt (fun t : ℝ => t - k) (.id ℝ ℝ) (s + k) := (hasFDerivAt_id _).sub_const _
  rw [← add_sub_cancel_right s (k : ℝ)] at h
  have h2 := mfderiv_comp (s + k) (h.1.mdifferentiableAt (by simp))
    h1.differentiableAt.mdifferentiableAt
  rw [e, mfderiv_eq_fderiv, h1.fderiv] at h2
  refine ⟨?_, fun v w hvw => h.2 ?_⟩
  · rw [← e]
    exact h.1.comp (s + k) (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt
  · rwa [h2] at hvw

variable [IsManifold (𝓡 3) ∞ M]

/-- **Embedded closed curves near a loop that keep a part of it.** A loop that is smooth and
embedded over an open part `U` of the circle and misses some curves there is near an embedded
closed curve that misses them and agrees with the loop on a closed part of `U`. -/
theorem exists_isCoreSystem_eqOn (γ : C(Circle, M)) {N : Set C(Circle, M)} (hN : IsOpen N)
    (hγN : γ ∈ N) {U C : Set Circle} (hU : IsOpen U) (hC : IsClosed C) (hCU : C ⊆ U) {n : ℕ}
    (f : Fin n → ℝ → M) (hf : ∀ j, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (f j))
    (hsm : ∀ z ∈ U, ∃ t, Circle.exp (2 * Real.pi * t) = z ∧
      ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun s => γ (Circle.exp (2 * Real.pi * s))) t ∧
      Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => γ (Circle.exp (2 * Real.pi * s))) t))
    (hinj : InjOn γ U) (hmiss : ∀ z ∈ U, ∀ j t, γ z ≠ f j t) :
    ∃ κ ∈ N, Fibred.IsCoreSystem (𝓡 3) (fun (_ : Fin 1) t => κ (Circle.exp (2 * Real.pi * t))) ∧
      EqOn κ γ C ∧ ∀ j s t, κ (Circle.exp (2 * Real.pi * t)) ≠ f j s := by
  classical
  obtain ⟨ε, hε, hεU⟩ := hC.isCompact.exists_thickening_subset_open hU hCU
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (12 * Real.pi / ε)
  obtain ⟨m, e, hm3, hmm, hem, hechart, hγe, hNe⟩ := exists_chart_chain (I := 𝓡 3)
    (.refl ℝ (EuclideanSpace ℝ (Fin 3))) γ (fun _ => BoundarylessManifold.isInteriorPoint)
    (hN.mem_nhds hγN) m₀
  have hm3' : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hm0 : (0 : ℝ) < m := by linarith
  have hd {s t : ℝ} (h : |t - s| ≤ 2 / m) :
      dist (Circle.exp (2 * Real.pi * t)) (Circle.exp (2 * Real.pi * s)) < ε / 3 := by
    have h1 : 2 * Real.pi * (2 / m) < ε / 3 := by
      rw [div_lt_iff₀ hε] at hm₀
      have h2 : (m₀ : ℝ) ≤ m := by exact_mod_cast hmm
      rw [← mul_div_assoc, div_lt_iff₀ hm0]
      nlinarith
    linarith [dist_turn_le t s, mul_le_mul_of_nonneg_left h Real.two_pi_pos.le]
  have hper (t : ℝ) : Circle.exp (2 * Real.pi * (t + 1)) = Circle.exp (2 * Real.pi * t) := by
    simpa using exp_two_pi_mul_add_intCast t 1
  have hint {s t : ℝ} (h : Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t)) :
      ∃ k : ℤ, t = s + k := by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h.symm
    exact ⟨k, mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)⟩
  replace hsm (t : ℝ) (ht : Circle.exp (2 * Real.pi * t) ∈ U) :
      ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun s => γ (Circle.exp (2 * Real.pi * s))) t ∧
        Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => γ (Circle.exp (2 * Real.pi * s))) t) := by
    obtain ⟨s, hs, h⟩ := hsm _ ht
    obtain ⟨k, rfl⟩ := hint hs
    exact contMDiffAt_add_int (fun t => congrArg γ (hper t)) k h
  -- parameters near the part that is kept
  let W (r : ℝ) : Set ℝ := {t | Circle.exp (2 * Real.pi * t) ∈ thickening r C}
  have hW {r s t : ℝ} (hs : s ∈ W r) (h : |t - s| ≤ 2 / m) : t ∈ W (r + ε / 3) := by
    obtain ⟨z, hz, hz'⟩ := mem_thickening_iff.1 hs
    exact mem_thickening_iff.2 ⟨z, hz,
      (dist_triangle _ (Circle.exp (2 * Real.pi * s)) _).trans_lt (by linarith [hd h])⟩
  have hWU {t : ℝ} (ht : t ∈ W (ε / 3)) : Circle.exp (2 * Real.pi * t) ∈ U :=
    hεU (thickening_mono (by linarith) C ht)
  have hq {x t : ℝ} (h : |m * t - x| ≤ 2) : |t - x / m| ≤ 2 / m := by
    rw [show t - x / m = (m * t - x) / m by field_simp, abs_div, abs_of_pos hm0]
    gcongr
  have hI {j : ℤ} {x : ℝ} (h : j - 1 / 4 ≤ x) (h' : x ≤ j + 5 / 4) :
      γ (Circle.exp (2 * Real.pi * (x / m))) ∈ (e j).source := hγe j _ ⟨by gcongr, by gcongr⟩
  have hmt (t : ℝ) : m * t / m = t := mul_div_cancel_left₀ t hm0.ne'
  -- a smooth closed curve that agrees with the loop there
  let kept (j : ℤ) : Prop := (j / m : ℝ) ∈ W (ε / 3 + ε / 3)
  let J (j : ℤ) (t : ℝ) : M :=
    if kept j then γ (Circle.exp (2 * Real.pi * t)) else γ (Circle.exp (2 * Real.pi * (j / m)))
  have hjm (j : ℤ) : ((j + (m : ℤ) : ℤ) : ℝ) / m = j / m + 1 := by
    push_cast
    field_simp
  obtain ⟨c₀, hc₀, hc₀1, hc₀e, -, hc₀K⟩ := exists_start_loop (I := 𝓡 3) (J := J)
    (by omega) hem (fun j => (hechart j).1) (fun j => (hechart j).2.1)
    (fun j => (hechart j).2.2.1) (fun j t => by
      simp only [J, kept, W, mem_ofPred_eq, hjm, hper]) (fun j t h1 h2 => by
      by_cases hj : kept j
      · simp only [J, if_pos hj]
        have h3 := hW hj (hq (abs_le.2 ⟨by linarith, by linarith⟩))
        exact (hsm t (hεU (by rwa [show ε / 3 + ε / 3 + ε / 3 = ε by ring] at h3))).1
      · simp only [J, if_neg hj]
        exact contMDiffAt_const) (fun j t h1 h2 => by
      by_cases hj : kept j
      · simp only [J, if_pos hj]
        exact hmt t ▸ hI h1 (by linarith)
      · simp only [J, if_neg hj]
        exact hI (by linarith) (by linarith)) (fun j t h1 h2 => by
      by_cases hj : kept (j + 1)
      · simp only [J, if_pos hj]
        exact hmt t ▸ hI (by linarith) h2
      · simp only [J, if_neg hj]
        exact hI (by push_cast; linarith) (by push_cast; linarith))
  have hG {t : ℝ} (ht : t ∈ W (ε / 3)) : c₀ t = γ (Circle.exp (2 * Real.pi * t)) := by
    have h1 := Int.floor_le ((m : ℝ) * t)
    have h2 := Int.lt_floor_add_one ((m : ℝ) * t)
    have h3 : kept ⌊(m : ℝ) * t⌋ := hW ht <| by
      rw [abs_sub_comm]
      exact hq (abs_le.2 ⟨by linarith, by linarith⟩)
    have h4 : kept (⌊(m : ℝ) * t⌋ + 1) := hW ht <| by
      rw [abs_sub_comm]
      exact hq (abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩)
    rw [hc₀K _ t h1 h2 (by simp only [J, if_pos h3, if_pos h4])]
    exact if_pos h3
  -- only the windows off that part are perturbed
  let A (a : Fin m) : Prop := ∀ s ∈ Icc ((((a : ℕ) : ℝ) - 1 / 4) / m) ((((a : ℕ) : ℝ) + 5 / 4) / m),
    Circle.exp (2 * Real.pi * s) ∉ C
  obtain ⟨k, hk, hk1, hke, hkg, hkk⟩ := exists_perturb_windows (I := 𝓡 3) (by simp)
    hm3 (fun j => ⟨(hechart j).1, (hechart j).2.1, (hechart j).2.2.1⟩) hc₀ hc₀1
    (fun a t ht => hc₀e (a : ℕ) t (by simpa only [Int.cast_natCast] using ht)) f hf A
  obtain ⟨κ, hκ⟩ := exists_loop_of_periodic hk.continuous hk1
  let b (a : Fin m) : ℝ → ℝ := CoreTube.windowBump ((((a : ℕ) : ℝ) + 1 / 2) / m) (3 / (4 * m))
  have hb {a t} (h : b a t ≠ 0) {S : Set Circle} (hS : ∀ s ∈ Icc ((((a : ℕ) : ℝ) - 1 / 4) / m)
      ((((a : ℕ) : ℝ) + 5 / 4) / m), Circle.exp (2 * Real.pi * s) ∈ S) :
      Circle.exp (2 * Real.pi * t) ∈ S :=
    mem_of_cos_le hm3 (c := fun t => Circle.exp (2 * Real.pi * t)) hper a hS
      (windowBump_ne_zero_iff.1 h).le
  have hcase (t : ℝ) : (∃ a, A a ∧ b a t ≠ 0) ∨ t ∈ W (ε / 3) ∧ ∀ a, A a → b a t = 0 := by
    by_cases h : ∃ a, A a ∧ b a t ≠ 0
    · exact Or.inl h
    refine Or.inr ⟨?_, fun a ha => by_contra fun h1 => h ⟨a, ha, h1⟩⟩
    obtain ⟨a, ha⟩ := exists_windowBump_ne_zero hm3 t
    have h1 : ¬ A a := fun h2 => h ⟨a, h2, ha⟩
    simp only [A, not_forall, not_not] at h1
    obtain ⟨s, hs, hsC⟩ := h1
    refine hb ha fun r hr => mem_thickening_iff.2 ⟨_, hsC, hd (abs_le.2 ?_)⟩
    rw [mem_Icc, div_le_iff₀ hm0, le_div_iff₀ hm0] at hs hr
    rw [← neg_div, div_le_iff₀ hm0, le_div_iff₀ hm0]
    constructor <;> linarith
  have hkγ {t : ℝ} (h : t ∈ W (ε / 3) ∧ ∀ a, A a → b a t = 0) :
      k t = γ (Circle.exp (2 * Real.pi * t)) :=
    (hkk t h.2).1.trans (hG h.1)
  have hκk : (fun t => κ (Circle.exp (2 * Real.pi * t))) = k := funext hκ
  refine ⟨κ, hNe κ fun j h0 h1 t ht => ?_, ?_, fun z hz => ?_, fun j s t => ?_⟩
  · lift j to ℕ using h0
    rw [hκ]
    rw [mem_Icc, div_le_iff₀ hm0, le_div_iff₀ hm0, Int.cast_natCast] at ht
    exact hke ⟨j, by exact_mod_cast h1⟩ t ⟨(div_le_iff₀ hm0).2 (by simp only; linarith),
      (le_div_iff₀ hm0).2 (by simp only; linarith)⟩
  · rw [hκk]
    refine ⟨fun _ => hk, fun _ => hk1, fun _ t => ?_, fun i j s t h => ⟨Subsingleton.elim i j, ?_⟩,
      fun _ _ => BoundarylessManifold.isInteriorPoint⟩
    · rcases hcase t with ⟨a, hA, ha⟩ | h
      · exact (hkg a hA t ha).1
      · refine (hkk t h.2).2 ?_
        have h1 : c₀ =ᶠ[𝓝 t] fun s => γ (Circle.exp (2 * Real.pi * s)) := eventuallyEq_of_mem
          ((isOpen_thickening.preimage (by fun_prop :
            Continuous fun s : ℝ => Circle.exp (2 * Real.pi * s))).mem_nhds h.1)
          fun s hs => hG hs
        rw [h1.mfderiv_eq]
        exact (hsm t (hWU h.1)).2
    · rcases hcase s with ⟨a, hA, ha⟩ | h1
      · exact (hkg a hA s ha).2.2 t h
      rcases hcase t with ⟨a, hA, ha⟩ | h2
      · obtain ⟨K, hK⟩ := (hkg a hA t ha).2.2 s h.symm
        exact ⟨-K, by push_cast; linarith⟩
      · exact hint (hinj (hWU h1.1) (hWU h2.1) ((hkγ h1).symm.trans (h.trans (hkγ h2))))
  · obtain ⟨t, rfl⟩ := Circle.exists_exp_two_pi_mul z
    rw [hκ]
    refine hkγ ⟨mem_thickening_iff.2 ⟨_, hz, by simpa using hε⟩, fun a hA => by_contra fun ha => ?_⟩
    exact hb ha (S := Cᶜ) hA hz
  · rw [hκ]
    rcases hcase t with ⟨a, hA, ha⟩ | h
    · exact (hkg a hA t ha).2.1 j s
    · rw [hkγ h]
      exact hmiss _ (hWU h.1) j s

end FurtherProofs.InstantonKnot

end
