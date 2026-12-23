import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Skein.Fibred.Basic
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Skein.Homotopy.Dense
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Skein.Homotopy.LoopCurve
import Canon.Lemmas.Skein.Homotopy.ChartChain
import Canon.Lemmas.Skein.Homotopy.DenseStart

/-!
# Density of knots, keeping an arc

Let `γ` be a loop through interior points of a smooth manifold `M` of dimension three whose
curve `s ↦ γ (exp (2πis))` is, on an open interval `(a, b)` of parameters, a smooth embedded arc
that misses finitely many given smooth curves.  Then every open set of loops containing `γ`
contains a loop `κ` which traces an embedded smooth knot missing the given curves and which
agrees with `γ` on any given closed subinterval `[a', b']` of `(a, b)`
(`FurtherProofs.DInvariant.Skein.Homotopy.exists_knot_mem_of_isOpen_of_arc`).

The proof is that of `FurtherProofs.DInvariant.Skein.Homotopy.exists_knot_mem_forall_ne`, with two
changes: the first curve, which joins the junction points of a chain of charts, follows `γ` on a
neighbourhood of `[a', b']` (`Skein.Homotopy.exists_start_loop` with the curve of `γ` as junction
germ there), and only the windows that do not meet `[a', b']` are perturbed
(`FurtherProofs.DInvariant.Skein.Homotopy.exists_perturb_windows`). -/

open Set Filter Topology Module

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Skein.Homotopy

open _root_.Skein.Homotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### Curves of period one under integer translations -/

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- A curve of period one takes the same value at parameters that differ by an integer. -/
theorem apply_add_intCast_of_periodic {c : ℝ → M} (hc1 : ∀ t, c (t + 1) = c t) (t : ℝ)
    (k : ℤ) : c (t + k) = c t := by
  have h := (show Function.Periodic c 1 from hc1).int_mul k t
  rwa [mul_one] at h

/-- A curve of period one which is smooth at a parameter is smooth at its integer
translates. -/
theorem contMDiffAt_add_intCast {c : ℝ → M} (hc1 : ∀ t, c (t + 1) = c t) {t : ℝ} (k : ℤ)
    (h : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ c t) : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ c (t + k) := by
  have h1 : c ∘ (fun x : ℝ => x - k) = c := by
    funext x
    have h2 := apply_add_intCast_of_periodic hc1 (x - k) k
    rw [sub_add_cancel] at h2
    exact h2.symm
  have h3 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ => x - k) (t + k) :=
    (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt
  have h4 := ContMDiffAt.comp_of_eq (x := t + k) h h3 (add_sub_cancel_right t (k : ℝ))
  rwa [h1] at h4

/-- A smooth curve of period one which is immersed at a parameter is immersed at its integer
translates. -/
theorem injective_mfderiv_add_intCast {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c)
    (hc1 : ∀ t, c (t + 1) = c t) (t : ℝ) (k : ℤ)
    (h : Function.Injective (mfderiv 𝓘(ℝ, ℝ) I c t)) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ) I c (t + k)) := by
  have h1 : c ∘ (fun x : ℝ => x + k) = c :=
    funext fun x => apply_add_intCast_of_periodic hc1 x k
  have hτ : HasFDerivAt (fun x : ℝ => x + k) (ContinuousLinearMap.id ℝ ℝ) t :=
    (hasFDerivAt_id t).add_const _
  have h2 := mfderiv_comp t (hc.mdifferentiableAt (by simp) (x := t + k))
    hτ.differentiableAt.mdifferentiableAt
  rw [h1, mfderiv_eq_fderiv, hτ.fderiv] at h2
  intro x y hxy
  apply h
  rw [h2]
  exact hxy

/-- The window function takes the same value at parameters that differ by an integer. -/
theorem windowBump_add_intCast (s₀ δ t : ℝ) (k : ℤ) :
    CoreTube.windowBump s₀ δ (t + k) = CoreTube.windowBump s₀ δ t := by
  have h := (show Function.Periodic (CoreTube.windowBump s₀ δ) 1 from
    CoreTube.windowBump_add_one s₀ δ).int_mul k t
  rwa [mul_one] at h

/-! ### Density, keeping an arc -/

variable [IsManifold I ∞ M]

/-- **Embedded smooth knots are dense, keeping an arc.**  Let `γ` be a loop through interior
points of a smooth manifold `M` of dimension three, `N` an open set of loops containing `γ`, and
`f j` finitely many smooth curves in `M`.  Assume that on the interval `(a, b)` the curve of `γ`
is smooth, immersed and injective and does not meet the curves `f j`, and let `a < a'` and
`b' < b`.  Then there is a loop `κ` in `N` whose curve is an embedded smooth knot (a core system
with one curve), agrees with the curve of `γ` on `[a', b']`, and meets none of the curves
`f j`. -/
theorem exists_knot_mem_of_isOpen_of_arc (hE : finrank ℝ E = 3) (γ : C(Circle, M))
    (hγ : ∀ z, I.IsInteriorPoint (γ z)) {N : Set C(Circle, M)} (hN : IsOpen N) (hγN : γ ∈ N)
    {n : ℕ} (f : Fin n → ℝ → M) (hf : ∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (f j)) {a a' b' b : ℝ}
    (ha : a < a') (hb : b' < b)
    (hsm : ∀ s ∈ Ioo a b, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (loopCurve γ) s)
    (himm : ∀ s ∈ Ioo a b, Function.Injective (mfderiv 𝓘(ℝ, ℝ) I (loopCurve γ) s))
    (hinj : InjOn (loopCurve γ) (Ioo a b))
    (hmiss : ∀ j, ∀ s ∈ Ioo a b, ∀ t, loopCurve γ s ≠ f j t) :
    ∃ κ ∈ N, Fibred.IsCoreSystem I (fun _ : Fin 1 => loopCurve κ) ∧
      (∀ s ∈ Icc a' b', loopCurve κ s = loopCurve γ s) ∧ ∀ j s t, loopCurve κ t ≠ f j s := by
  classical
  have hEfin : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  have hVE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = finrank ℝ E := by
    rw [finrank_euclideanSpace, Fintype.card_fin, hE]
  have hV : 2 < finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
    norm_num
  -- a chain of charts with arcs much shorter than the margins of the arc to be kept
  obtain ⟨m₁, hm₁⟩ := exists_nat_gt (4 / (a' - a))
  obtain ⟨m₂, hm₂⟩ := exists_nat_gt (4 / (b - b'))
  obtain ⟨m, e, hm3, hmm₀, hem, hechart, hγe, hNe⟩ :=
    exists_chart_chain (ContinuousLinearEquiv.ofFinrankEq hVE) γ hγ (hN.mem_nhds hγN) (m₁ + m₂)
  have hm : 0 < m := by omega
  have hm3' : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hm0 : (0 : ℝ) < m := by linarith
  have hmm₁ : (m₁ : ℝ) + m₂ ≤ m := by exact_mod_cast hmm₀
  have hgap1 : 4 / (m : ℝ) < a' - a := by
    have h1 : 4 / (a' - a) < m := by
      have : (0 : ℝ) ≤ m₂ := Nat.cast_nonneg _
      linarith
    rw [div_lt_iff₀ (sub_pos.2 ha)] at h1
    rw [div_lt_iff₀ hm0]
    linarith
  have hgap2 : 4 / (m : ℝ) < b - b' := by
    have h1 : 4 / (b - b') < m := by
      have : (0 : ℝ) ≤ m₁ := Nat.cast_nonneg _
      linarith
    rw [div_lt_iff₀ (sub_pos.2 hb)] at h1
    rw [div_lt_iff₀ hm0]
    linarith
  have hγper : ∀ t, loopCurve γ (t + 1) = loopCurve γ t := loopCurve_add_one γ
  have hγe' : ∀ (j : ℤ) (t : ℝ), (j : ℝ) - 1 / 4 ≤ m * t → (m : ℝ) * t ≤ j + 5 / 4 →
      loopCurve γ t ∈ (e j).source := fun j t h1 h2 =>
    hγe j t ⟨(div_le_iff₀ hm0).2 (by linarith), (le_div_iff₀ hm0).2 (by linarith)⟩
  -- the junction points, and the junctions near which the curve of `γ` is kept
  set u : ℤ → M := fun j => loopCurve γ ((j : ℝ) / m) with hudef
  have hum : ∀ j, u (j + m) = u j := fun j => by
    simp only [hudef]
    rw [show (((j + (m : ℤ) : ℤ) : ℝ)) / m = (j : ℝ) / m + 1 by
      push_cast
      field_simp]
    exact hγper _
  have hu : ∀ j, u j ∈ (e j).source := fun j =>
    hγe' j _ (by rw [mul_div_cancel₀ _ hm0.ne']; linarith)
      (by rw [mul_div_cancel₀ _ hm0.ne']; linarith)
  have hu' : ∀ j, u (j + 1) ∈ (e j).source := fun j => by
    have h := hγe' j (((j : ℝ) + 1) / m) (by rw [mul_div_cancel₀ _ hm0.ne']; linarith)
      (by rw [mul_div_cancel₀ _ hm0.ne']; linarith)
    simpa only [hudef, Int.cast_add, Int.cast_one] using h
  set kept : ℤ → Prop := fun j =>
    ∃ K : ℤ, a ≤ ((j : ℝ) - 1) / m - K ∧ ((j : ℝ) + 1) / m - K ≤ b with hkept
  have hkeptm : ∀ j, kept (j + m) ↔ kept j := by
    intro j
    have e1 : (((j + (m : ℤ) : ℤ) : ℝ) - 1) / m = ((j : ℝ) - 1) / m + 1 := by
      push_cast
      field_simp
      ring
    have e2 : (((j + (m : ℤ) : ℤ) : ℝ) + 1) / m = ((j : ℝ) + 1) / m + 1 := by
      push_cast
      field_simp
      ring
    constructor
    · rintro ⟨K, h1, h2⟩
      refine ⟨K - 1, ?_, ?_⟩
      · rw [e1] at h1
        push_cast
        linarith
      · rw [e2] at h2
        push_cast
        linarith
    · rintro ⟨K, h1, h2⟩
      refine ⟨K + 1, ?_, ?_⟩
      · rw [e1]
        push_cast
        linarith
      · rw [e2]
        push_cast
        linarith
  set J : ℤ → ℝ → M := fun j => if kept j then loopCurve γ else fun _ => u j with hJdef
  have hJkept : ∀ j, kept j → J j = loopCurve γ := fun j hj => if_pos hj
  have hJnot : ∀ j, ¬kept j → J j = fun _ => u j := fun j hj => if_neg hj
  have hJm : ∀ j t, J (j + m) (t + 1) = J j t := by
    intro j t
    by_cases hj : kept j
    · rw [hJkept j hj, hJkept _ ((hkeptm j).2 hj)]
      exact hγper t
    · rw [hJnot j hj, hJnot _ fun h => hj ((hkeptm j).1 h)]
      exact hum j
  have hJsm : ∀ (j : ℤ) (t : ℝ), (j : ℝ) - 1 < m * t → (m : ℝ) * t < j + 1 →
      ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (J j) t := by
    intro j t h1 h2
    by_cases hj : kept j
    · rw [hJkept j hj]
      obtain ⟨K, hK1, hK2⟩ := hj
      have h3 : ((j : ℝ) - 1) / m < t := (div_lt_iff₀ hm0).2 (by linarith)
      have h4 : t < ((j : ℝ) + 1) / m := (lt_div_iff₀ hm0).2 (by linarith)
      have h5 := contMDiffAt_add_intCast (I := I) hγper K
        (hsm (t - K) ⟨by linarith, by linarith⟩)
      rwa [sub_add_cancel] at h5
    · rw [hJnot j hj]
      exact contMDiffAt_const
  have hJ₁ : ∀ (j : ℤ) (t : ℝ), (j : ℝ) - 1 / 4 ≤ m * t → (m : ℝ) * t ≤ j + 1 →
      J j t ∈ (e j).source := by
    intro j t h1 h2
    by_cases hj : kept j
    · rw [hJkept j hj]
      exact hγe' j t h1 (by linarith)
    · rw [hJnot j hj]
      exact hu j
  have hJ₂ : ∀ (j : ℤ) (t : ℝ), (j : ℝ) ≤ m * t → (m : ℝ) * t ≤ j + 5 / 4 →
      J (j + 1) t ∈ (e j).source := by
    intro j t h1 h2
    by_cases hj : kept (j + 1)
    · rw [hJkept _ hj]
      exact hγe' j t (by linarith) h2
    · rw [hJnot _ hj]
      exact hu' j
  obtain ⟨c₀, hc₀, hc₀1, hc₀e, -, hc₀K⟩ := exists_start_loop (I := I) hm hem
    (fun j => (hechart j).1) (fun j => (hechart j).2.1) (fun j => (hechart j).2.2.1) hJm hJsm
    hJ₁ hJ₂
  -- the first curve follows `γ` near the arc to be kept
  have hgap1' : (m : ℝ) * a + 4 < m * a' := by
    have h := (div_lt_iff₀ hm0).1 hgap1
    nlinarith
  have hgap2' : (m : ℝ) * b' + 4 < m * b := by
    have h := (div_lt_iff₀ hm0).1 hgap2
    nlinarith
  have hG : ∀ s, a' - 2 / m < s → s < b' + 2 / m → c₀ s = loopCurve γ s := by
    intro s hs1 hs2
    have hs1' : (m : ℝ) * a' - 2 < m * s := by
      have h : (m : ℝ) * (a' - 2 / m) < m * s := mul_lt_mul_of_pos_left hs1 hm0
      rw [mul_sub, mul_div_cancel₀ _ hm0.ne'] at h
      exact h
    have hs2' : (m : ℝ) * s < m * b' + 2 := by
      have h : (m : ℝ) * s < m * (b' + 2 / m) := mul_lt_mul_of_pos_left hs2 hm0
      rw [mul_add, mul_div_cancel₀ _ hm0.ne'] at h
      exact h
    have hj1 : ((⌊(m : ℝ) * s⌋ : ℤ) : ℝ) ≤ m * s := Int.floor_le _
    have hj2 : (m : ℝ) * s < ⌊(m : ℝ) * s⌋ + 1 := Int.lt_floor_add_one _
    have hk1 : kept ⌊(m : ℝ) * s⌋ := by
      refine ⟨0, ?_, ?_⟩
      · rw [Int.cast_zero, sub_zero, le_div_iff₀ hm0]
        linarith
      · rw [Int.cast_zero, sub_zero, div_le_iff₀ hm0]
        linarith
    have hk2 : kept (⌊(m : ℝ) * s⌋ + 1) := by
      refine ⟨0, ?_, ?_⟩
      · rw [Int.cast_zero, sub_zero, le_div_iff₀ hm0]
        push_cast
        linarith
      · rw [Int.cast_zero, sub_zero, div_le_iff₀ hm0]
        push_cast
        linarith
    have h := hc₀K ⌊(m : ℝ) * s⌋ s hj1 hj2 (by rw [hJkept _ hk1, hJkept _ hk2])
    rwa [hJkept _ hk1] at h
  have hGab : ∀ s, a' - 2 / m < s → s < b' + 2 / m → s ∈ Ioo a b := fun s hs1 hs2 => by
    have h2 : (2 : ℝ) / m < 4 / m := div_lt_div_of_pos_right (by norm_num) hm0
    exact ⟨by linarith, by linarith⟩
  -- the windows that are perturbed: those that do not meet the arc to be kept
  set A : Fin m → Prop := fun a₀ => ∀ t,
    CoreTube.windowBump ((((a₀ : ℕ) : ℝ) + 1 / 2) / m) (3 / (4 * m)) t ≠ 0 →
      ∀ K : ℤ, t + K ∉ Icc a' b' with hAdef
  obtain ⟨k, hk, hk1, hke, hkg, hkk⟩ := exists_perturb_windows (I := I) hV hm3
    (fun j => ⟨(hechart j).1, (hechart j).2.1, (hechart j).2.2.1⟩) hc₀ hc₀1
    (fun a₀ t ht => hc₀e (a₀ : ℕ) t (by simpa only [Int.cast_natCast] using ht)) f hf A
  -- every parameter lies in a perturbed window or is, up to an integer, near the kept arc
  have hh2 : (3 : ℝ) / (4 * m) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hh0 : (0 : ℝ) < 3 / (4 * m) := by positivity
  have hcases : ∀ t, (∃ a₀, A a₀ ∧
      CoreTube.windowBump ((((a₀ : ℕ) : ℝ) + 1 / 2) / m) (3 / (4 * m)) t ≠ 0) ∨
      ((∀ a₀, A a₀ →
        CoreTube.windowBump ((((a₀ : ℕ) : ℝ) + 1 / 2) / m) (3 / (4 * m)) t = 0) ∧
        ∃ K : ℤ, a' - 2 / m < t - K ∧ t - K < b' + 2 / m) := by
    intro t
    by_cases hex : ∃ a₀, A a₀ ∧
        CoreTube.windowBump ((((a₀ : ℕ) : ℝ) + 1 / 2) / m) (3 / (4 * m)) t ≠ 0
    · exact Or.inl hex
    · right
      have hun : ∀ a₀, A a₀ →
          CoreTube.windowBump ((((a₀ : ℕ) : ℝ) + 1 / 2) / m) (3 / (4 * m)) t = 0 :=
        fun a₀ ha₀ => by_contra fun h => hex ⟨a₀, ha₀, h⟩
      refine ⟨hun, ?_⟩
      obtain ⟨a₀, ha₀⟩ := exists_windowBump_ne_zero hm3 t
      have hnA : ¬A a₀ := fun h => ha₀ (hun a₀ h)
      simp only [hAdef, not_forall, not_not] at hnA
      obtain ⟨t₁, ht₁, K₁, hK₁⟩ := hnA
      obtain ⟨k₂, hk₂⟩ := CoreTube.exists_int_abs_sub_le_of_cos_le hh0 hh2
        (windowBump_ne_zero_iff.1 ha₀).le
      obtain ⟨k₃, hk₃⟩ := CoreTube.exists_int_abs_sub_le_of_cos_le hh0 hh2
        (windowBump_ne_zero_iff.1 ht₁).le
      rw [abs_le] at hk₂ hk₃
      have h3 : (3 : ℝ) / (4 * m) + 3 / (4 * m) < 2 / m := by
        rw [← add_div, div_lt_div_iff₀ (by positivity) hm0]
        nlinarith
      refine ⟨k₂ - k₃ - K₁, ?_, ?_⟩
      · push_cast
        linarith [hK₁.1]
      · push_cast
        linarith [hK₁.2]
  -- at the parameters near the kept arc the knot is the curve of `γ`
  have hnear : ∀ t, (∀ a₀, A a₀ →
      CoreTube.windowBump ((((a₀ : ℕ) : ℝ) + 1 / 2) / m) (3 / (4 * m)) t = 0) →
      ∀ K : ℤ, a' - 2 / m < t - K → t - K < b' + 2 / m → k t = loopCurve γ (t - K) := by
    intro t hun K h1 h2
    rw [(hkk t hun).1, ← hG (t - K) h1 h2]
    have h3 := apply_add_intCast_of_periodic hc₀1 (t - K) K
    rw [sub_add_cancel] at h3
    exact h3
  have himmk : ∀ t, Function.Injective (mfderiv 𝓘(ℝ, ℝ) I k t) := by
    intro t
    rcases hcases t with ⟨a₀, hA₀, ht⟩ | ⟨hun, K, h1, h2⟩
    · exact (hkg a₀ hA₀ t ht).1
    · have hun' : ∀ a₀, A a₀ →
          CoreTube.windowBump ((((a₀ : ℕ) : ℝ) + 1 / 2) / m) (3 / (4 * m)) (t - K) = 0 := by
        intro a₀ hA₀
        have h3 := windowBump_add_intCast ((((a₀ : ℕ) : ℝ) + 1 / 2) / m) (3 / (4 * m)) (t - K) K
        rw [sub_add_cancel] at h3
        rw [← h3]
        exact hun a₀ hA₀
      have hopen : IsOpen (Ioo (a' - 2 / (m : ℝ)) (b' + 2 / m)) := isOpen_Ioo
      have heq : c₀ =ᶠ[𝓝 (t - K)] loopCurve γ := by
        filter_upwards [hopen.mem_nhds ⟨h1, h2⟩] with s hs
        exact hG s hs.1 hs.2
      have h4 : Function.Injective (mfderiv 𝓘(ℝ, ℝ) I c₀ (t - K)) := by
        rw [heq.mfderiv_eq]
        exact himm _ (hGab _ h1 h2)
      have h5 := injective_mfderiv_add_intCast hk hk1 (t - K) K ((hkk (t - K) hun').2 h4)
      rwa [sub_add_cancel] at h5
  obtain ⟨κ, hκ⟩ := exists_loop_of_periodic hk.continuous hk1
  have hκk : loopCurve κ = k := funext hκ
  refine ⟨κ, ?_, ?_, ?_, ?_⟩
  · -- the loop lies in `N`
    refine hNe κ fun j hj0 hjm t ht => ?_
    rw [hκ]
    obtain ⟨a₀, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
    have ham : a₀ < m := by exact_mod_cast hjm
    have h1 := hke ⟨a₀, ham⟩ t
    have e1 : ((a₀ : ℝ) - 1 / 4) / m ≤ (a₀ : ℝ) / m :=
      div_le_div_of_nonneg_right (by linarith) hm0.le
    have e2 : ((a₀ : ℝ) + 1) / m ≤ ((a₀ : ℝ) + 5 / 4) / m :=
      div_le_div_of_nonneg_right (by linarith) hm0.le
    have ht' : (a₀ : ℝ) / m ≤ t ∧ t ≤ ((a₀ : ℝ) + 1) / m := by
      simpa only [Int.cast_natCast, mem_Icc] using ht
    exact h1 ⟨e1.trans ht'.1, ht'.2.trans e2⟩
  · -- the curve is a knot
    rw [hκk]
    refine ⟨fun _ => hk, fun _ => hk1, fun _ s => himmk s, fun i j s s' hss' =>
      ⟨Subsingleton.elim i j, ?_⟩, fun _ s => ?_⟩
    · rcases hcases s with ⟨a₀, hA₀, hs⟩ | ⟨hun, K, h1, h2⟩
      · exact (hkg a₀ hA₀ s hs).2.2 s' hss'
      · rcases hcases s' with ⟨a₀', hA₀', hs'⟩ | ⟨hun', K', h1', h2'⟩
        · obtain ⟨K₀, hK₀⟩ := (hkg a₀' hA₀' s' hs').2.2 s hss'.symm
          exact ⟨-K₀, by push_cast; linarith⟩
        · have h3 : loopCurve γ (s - K) = loopCurve γ (s' - K') := by
            rw [← hnear s hun K h1 h2, ← hnear s' hun' K' h1' h2']
            exact hss'
          have h4 := hinj (hGab _ h1 h2) (hGab _ h1' h2') h3
          exact ⟨K' - K, by push_cast; linarith⟩
    · obtain ⟨a₀, ha₀⟩ := exists_windowBump_ne_zero hm3 s
      exact (hechart (a₀ : ℕ)).2.2.2 _
        (mem_of_cos_le hm3 hk1 a₀ (hke a₀) (windowBump_ne_zero_iff.1 ha₀).le)
  · -- the arc is kept
    intro s hs
    rw [hκk]
    have hun : ∀ a₀, A a₀ →
        CoreTube.windowBump ((((a₀ : ℕ) : ℝ) + 1 / 2) / m) (3 / (4 * m)) s = 0 := by
      intro a₀ hA₀
      by_contra h
      exact hA₀ s h 0 (by simpa using hs)
    have h2 : (0 : ℝ) < 2 / m := by positivity
    have h3 := hnear s hun 0 (by simp only [Int.cast_zero, sub_zero]; linarith [hs.1])
      (by simp only [Int.cast_zero, sub_zero]; linarith [hs.2])
    simpa using h3
  · -- the given curves are missed
    intro j s t
    rw [hκk]
    rcases hcases t with ⟨a₀, hA₀, ht⟩ | ⟨hun, K, h1, h2⟩
    · exact (hkg a₀ hA₀ t ht).2.1 j s
    · rw [hnear t hun K h1 h2]
      exact hmiss j _ (hGab _ h1 h2) s

end FurtherProofs.DInvariant.Skein.Homotopy
