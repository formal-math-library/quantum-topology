/-
Orbits that must leave compact sets.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.Rate
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.GradientField
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Limits

/-!
# Orbits that must leave compact sets

Where a function rises along the field on a compact set, every orbit leaves the set in both
directions, and it leaves through points from which the function rises.

## Main results

* `HandleCalculus.exists_notMem_of_rate_pos`, `HandleCalculus.exists_exit`.
-/

noncomputable section

open Set Filter Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {X Y : M → EuclideanSpace ℝ (Fin n)} {φ ψ : ℝ → M → M} {f : M → ℝ}
  {S O : Set M} {x : M}

/-- Just after a point with positive rate the function is larger, just before it is smaller. -/
theorem eventually_lt_of_rate_pos (hφ : IsFlowOf φ X) {T : ℝ}
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f (φ T x))
    (hpos : 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f (φ T x) (X (φ T x))) :
    (∀ᶠ s in 𝓝[>] T, f (φ T x) < f (φ s x)) ∧ ∀ᶠ s in 𝓝[<] T, f (φ s x) < f (φ T x) := by
  have h := (hasDerivAt_comp_flow hφ x T hf).tendsto_slope.eventually_const_lt hpos
  constructor
  · filter_upwards [h.filter_mono (nhdsWithin_mono _ fun s (hs : s ∈ Ioi T) => hs.ne'),
      self_mem_nhdsWithin] with s hs (hs' : T < s)
    rw [slope_def_field] at hs
    exact sub_pos.1 ((div_pos_iff_of_pos_right (sub_pos.2 hs')).1 hs)
  · filter_upwards [h.filter_mono (nhdsWithin_mono _ fun s (hs : s ∈ Iio T) => hs.ne),
      self_mem_nhdsWithin] with s hs (hs' : s < T)
    rw [slope_def_field] at hs
    rcases div_pos_iff.1 hs with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact absurd h2 (by linarith)
    · linarith

/-- Just after a point with negative rate the function is smaller, just before it is larger. -/
theorem eventually_lt_of_rate_neg (hφ : IsFlowOf φ X) {T : ℝ}
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f (φ T x))
    (hneg : differential (𝓡 n) 𝓘(ℝ, ℝ) f (φ T x) (X (φ T x)) < 0) :
    (∀ᶠ s in 𝓝[>] T, f (φ s x) < f (φ T x)) ∧ ∀ᶠ s in 𝓝[<] T, f (φ T x) < f (φ s x) := by
  have h := eventually_lt_of_rate_pos hφ hf.neg (x := x) (f := -f) (by
    rw [show differential (𝓡 n) 𝓘(ℝ, ℝ) (-f) (φ T x) (X (φ T x)) =
      -differential (𝓡 n) 𝓘(ℝ, ℝ) f (φ T x) (X (φ T x)) from DFunLike.congr_fun mfderiv_neg _]
    linarith)
  simpa using h

/-- Where the rate of a function is positive on a compact set every orbit leaves it in both
directions. -/
theorem exists_notMem_of_rate_pos
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    (hφ : IsFlowOf φ X) (hS : IsCompact S) (hO : IsOpen O) (hSO : S ⊆ O)
    (hf : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) 1 f O)
    (hpos : ∀ y ∈ S, 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) f y (X y)) (x : M) :
    (∃ t, 0 ≤ t ∧ φ t x ∉ S) ∧ ∃ t, t ≤ 0 ∧ φ t x ∉ S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨⟨0, le_rfl, notMem_empty _⟩, 0, le_rfl, notMem_empty _⟩
  have hrate := (continuousOn_rate hX hO hf).mono hSO
  obtain ⟨y₀, hy₀, hmin⟩ := hS.exists_isMinOn hne hrate
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (hf.continuousOn.mono hSO)
  set κ := differential (𝓡 n) 𝓘(ℝ, ℝ) f y₀ (X y₀)
  have hκ : 0 < κ := hpos y₀ hy₀
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB y₀ hy₀)
  set T := (2 * B + 1) / κ
  have hT : 0 < T := div_pos (by linarith) hκ
  have key : ∀ a b : ℝ, a + T ≤ b → ¬∀ s ∈ Icc a b, φ s x ∈ S := by
    intro a b hab hmem
    have hd : ∀ s ∈ Icc a b, HasDerivAt (fun s => f (φ s x))
        (differential (𝓡 n) 𝓘(ℝ, ℝ) f (φ s x) (X (φ s x))) s := fun s hs =>
      hasDerivAt_comp_flow hφ x s (((hf _ (hSO (hmem s hs))).contMDiffAt
        (hO.mem_nhds (hSO (hmem s hs)))).mdifferentiableAt one_ne_zero)
    have hmv : κ * (b - a) ≤ f (φ b x) - f (φ a x) := by
      refine (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
        (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs => ?_) a (left_mem_Icc.2 (by linarith)) b (right_mem_Icc.2 (by linarith))
        (by linarith)
      rw [(hd s (interior_subset hs)).deriv]
      exact isMinOn_iff.1 hmin _ (hmem s (interior_subset hs))
    have h1 := hB _ (hmem a (left_mem_Icc.2 (by linarith)))
    have h2 := hB _ (hmem b (right_mem_Icc.2 (by linarith)))
    rw [Real.norm_eq_abs, abs_le] at h1 h2
    have h3 : 2 * B + 1 ≤ κ * (b - a) := by
      calc 2 * B + 1 = κ * T := by simp only [T]; field_simp
        _ ≤ κ * (b - a) := mul_le_mul_of_nonneg_left (by linarith) hκ.le
    linarith
  constructor
  · by_contra h
    push Not at h
    exact key 0 T (by linarith) fun s hs => h s hs.1
  · by_contra h
    push Not at h
    exact key (-T) 0 (by linarith) fun s hs => h s hs.2

/-- An orbit leaving a closed set has a time up to which it stays in it and after which there are
points outside arbitrarily soon. -/
theorem exists_exit (hφ : IsFlowOf φ X) (hS : IsClosed S) (hx : x ∈ S) {t : ℝ} (ht : 0 ≤ t)
    (hout : φ t x ∉ S) :
    ∃ T, 0 ≤ T ∧ T < t ∧ (∀ s ∈ Icc 0 T, φ s x ∈ S) ∧ ∃ᶠ s in 𝓝[>] T, φ s x ∉ S := by
  set A := {s : ℝ | 0 ≤ s ∧ φ s x ∉ S}
  have hA : A.Nonempty := ⟨t, ht, hout⟩
  have hb : BddBelow A := ⟨0, fun s hs => hs.1⟩
  set T := sInf A
  have hT0 : 0 ≤ T := le_csInf hA fun s hs => hs.1
  have hc : Continuous fun s => φ s x :=
    hφ.continuous.comp (continuous_id.prodMk continuous_const)
  have hlt : ∀ s ∈ Ico 0 T, φ s x ∈ S := fun s hs => by
    by_contra h
    exact hs.2.not_ge (csInf_le hb ⟨hs.1, h⟩)
  have hTS : φ T x ∈ S := by
    rcases hT0.eq_or_lt with h0 | h0
    · rw [← h0, hφ.map_zero]; exact hx
    · refine hS.mem_of_tendsto ((hc.tendsto T).mono_left (nhdsWithin_le_nhds (s := Iio T))) ?_
      filter_upwards [Ico_mem_nhdsLT h0] with s hs using hlt s hs
  refine ⟨T, hT0, lt_of_le_of_ne (csInf_le hb ⟨ht, hout⟩) fun h => hout (h ▸ hTS),
    fun s hs => hs.2.eq_or_lt.elim (fun h => h ▸ hTS) fun h => hlt s ⟨hs.1, h⟩, ?_⟩
  rw [frequently_nhdsWithin_iff]
  refine Metric.nhds_basis_ball.frequently_iff.2 fun δ hδ => ?_
  obtain ⟨s, hs, hsd⟩ := exists_lt_of_csInf_lt hA (show T < T + δ by linarith)
  have hTs : T < s := lt_of_le_of_ne (csInf_le hb hs) fun h => hs.2 (h ▸ hTS)
  exact ⟨s, by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith, hs.2, hTs⟩

end HandleCalculus

end
