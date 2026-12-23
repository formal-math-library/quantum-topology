/-
Necks in the cylinders over hosts with one strand.
-/
import Canon.Lemmas.FurtherProofs.SkeinTriangle.StaticNeck

/-!
# Static necks round one strand

In the cylinder over a slice a neck goes round the core of a solid torus and round a ball, which the
link crosses in one straight line.  It meets the link in two fibres and in one small circle, so it
has two generators.

## Main result

* `FurtherProofs.SkeinTriangle.exists_isInnerNeck_of_strand`
-/

open scoped Manifold ContDiff Quaternion
open Function Manifold Metric Set

noncomputable section

namespace FurtherProofs.SkeinTriangle

open Orbifold SingularCube SplitCircles

/-- The angles of the centre of the small circle. -/
private def turns : Set ℝ := {c | ∃ n : ℤ, c = n * (2 * Real.pi)}

private theorem isRow_turns {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hR : R ≤ 1) :
    IsRow turns r R where
  pos := hr
  lt := hrR
  le := by
    rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩ h
    have h1 := not_lt.1 (mt (eq_of_abs_sub_lt_two_pi (m := m) (n := n)) fun hmn => h (by rw [hmn]))
    linarith [Real.two_le_pi]
  add_mem_iff {c} := by
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n - 1, by push_cast; linarith⟩
    · rintro ⟨n, rfl⟩
      exact ⟨n + 1, by push_cast; ring⟩

private theorem turns_inter_Ico : turns ∩ Ico 0 (2 * Real.pi) = {0} := by
  refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨⟨0, by simp⟩, le_rfl, Real.two_pi_pos⟩)
  rintro _ ⟨⟨n, rfl⟩, h0, h1⟩
  obtain rfl : n = 0 := eq_of_abs_sub_lt_two_pi (by
    rwa [Int.cast_zero, zero_mul, sub_zero, abs_of_nonneg h0])
  simp

/-- **The neck meets one strand in one small circle.** -/
private theorem isNeckPicture_strand {K ε : ℝ} (hK : 0 < K) (hε : 0 < ε) (hε' : ε ≤ 1 / 100) :
    IsNeckPicture K ε {p | p 1 = 0 ∧ p 2 = 0} turns := by
  have hA := isRow_turns (r := 3 * ε) (R := 4 * ε) (by positivity) (by linarith) (by linarith)
  refine ⟨⟨fun _ _ => .rfl, fun _ _ => .rfl, fun {s t r q} _ hr _ => ?_, fun {s q} _ h => ?_⟩, ?_⟩
  · show q 1 = 0 ∧ q 2 = 0 ↔ r * q 1 = 0 ∧ r * q 2 = 0
    simp [hr.ne']
  · have h : q 1 = 0 ∧ q 2 = 0 := h
    rw [h.1, zero_pow two_ne_zero]
    positivity
  obtain ⟨g, hg⟩ := hA.exists_isRowBump
  have key {y z : ℝ} (hy : |y| ≤ Real.pi) : g (y, z) = 1 ↔ y ^ 2 + z ^ 2 = (3 * ε) ^ 2 := by
    rw [hg.eq_one_iff]
    refine ⟨?_, fun h => ⟨0, ⟨0, by simp⟩, by simpa using h⟩⟩
    rintro ⟨_, ⟨n, rfl⟩, h⟩
    have h1 : |y - n * (2 * Real.pi)| ≤ 3 * ε :=
      abs_le_of_sq_le_sq (by dsimp only at h; linarith [sq_nonneg z]) (by positivity)
    obtain rfl : n = 0 := eq_of_abs_sub_lt_two_pi (by
      have h2 := abs_sub y (y - n * (2 * Real.pi))
      rw [sub_sub_cancel] at h2
      rw [Int.cast_zero, zero_mul, sub_zero]
      linarith [Real.two_le_pi])
    simpa using h
  refine ⟨3 * ε, 4 * ε, g, .refl _ _ _, hA, hg, by linarith, fun y hy z h => ?_, fun _ _ => rfl,
    fun x hx => ?_⟩
  · rw [(key (abs_le.2 hy)).1 h]
    gcongr
    norm_num
  · have h1 : |ε * x 1| ≤ Real.pi := by
      rw [abs_mul, abs_of_pos hε]
      have h5 := mul_le_mul hε' ((PiLp.norm_apply_le x 1).trans hx.le) (norm_nonneg _) (by norm_num)
      exact h5.trans (by linarith [Real.two_le_pi])
    have h2 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have h3 : (√3)⁻¹ ≠ 0 := by positivity
    rw [key h1]
    show (√3)⁻¹ * ((9 - ‖x‖ ^ 2) / K) = 0 ∧ (√3)⁻¹ * x 2 = 0 ↔ _
    rw [mul_eq_zero_iff_left h3, mul_eq_zero_iff_left h3, div_eq_zero_iff, or_iff_left hK.ne', h2,
      and_comm]
    refine and_congr_right fun h4 => ?_
    rw [h4]
    constructor
    · intro h5
      linear_combination -ε ^ 2 * h5
    · intro h5
      refine mul_left_cancel₀ (pow_ne_zero 2 hε.ne') ?_
      linear_combination -h5

/-- **Static necks round one strand.**  In the cylinder over a host a neck goes round the core and
the ball, which the link crosses once.  It lies over the set `O`, and from the time `-s` to the time
`s` its inside contains the inner part of the place.  It has two generators, whose degrees differ by
two. -/
theorem exists_isInnerNeck_of_strand : ∃ m₀ ≥ 5, ∀ m ≥ m₀, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
    ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
      [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [SigmaCompactSpace Y] {N : FloerSlice}
      {S : InstantonKnot.MetricFrame (𝓡 3) Y 3} {C : ConeStructure (𝓡 3) Y} {q : N.Space ≃ₜ Y}
      {Ψ : Circle × ℂ → Y}, IsHost N.bundle S C q ε m Ψ →
      (∀ p, ‖p‖ ≤ m → (Ψ (tonguePoint ε p) ∈ C.zeros ↔ p 1 = 0 ∧ p 2 = 0)) →
    ∀ {O : Set (Circle × ℂ)}, IsOpen O → place ε m ⊆ O → ∀ {s β : ℝ}, 0 < s → s < β →
      ∃ (J : FloerSlice) (c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × N.Space))
        (n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (f : ℝ × N.Space → ℝ) (δ : ℝ),
        IsInnerNeck N J c n f β δ ∧ J.IsEven ∧ (∃ θ₀ θ₁ : J.Generator, (∀ θ, θ = θ₀ ∨ θ = θ₁) ∧
          ∀ d : J.Generator → ZMod 4, J.datum.IsIndexDegree d → d θ₁ = d θ₀ + 2) ∧
        (∀ t z, q z ∉ Ψ '' O → 1 ≤ f (t, z)) ∧
        ∀ x ∈ innerPlace ε, ∀ t, |t| ≤ s → f (t, q.symm (Ψ x)) ≤ -(1 / 2) := by
  obtain ⟨m₀, hm₀, h⟩ := exists_isInnerNeck_of_isNeckPicture (K := 1 / 2) (by norm_num) le_rfl
  refine ⟨m₀, hm₀, fun m hm => ?_⟩
  obtain ⟨ε₀, hε₀, h⟩ := h m hm
  refine ⟨√3 * min ε₀ (1 / 100), by positivity, fun ε' hε hε' => ?_⟩
  obtain ⟨ε, rfl⟩ : ∃ ε, ε' = √3 * ε := ⟨ε' / √3, (mul_div_cancel₀ _ (by positivity)).symm⟩
  replace hε : 0 < ε := pos_of_mul_pos_right hε (by positivity)
  obtain ⟨hε₁, hε₂⟩ := le_min_iff.1 (le_of_mul_le_mul_left hε' (by positivity))
  intro Y _ _ _ _ _ N S C q Ψ hΨ hP O hO hpO s β hs hsβ
  obtain ⟨J, c, n, f, δ, e, hf, hJ, hd, hO', hs'⟩ := h ε hε hε₁ hΨ
    (isNeckPicture_strand (by norm_num) hε hε₂) hP hO hpO hs hsβ
  refine ⟨J, c, n, f, δ, hf, hJ, ?_, hO', fun x hx t ht => (hs' x hx t ht).trans (by norm_num)⟩
  have h0 : (0 : ℝ) ∈ turns ∩ Ico 0 (2 * Real.pi) := turns_inter_Ico.ge rfl
  have : Subsingleton ↥(turns ∩ Ico 0 (2 * Real.pi)) :=
    subsingleton_coe _ |>.2 (turns_inter_Ico ▸ subsingleton_singleton)
  have : Nonempty ↥(turns ∩ Ico 0 (2 * Real.pi)) := ⟨⟨0, h0⟩⟩
  refine ⟨e.symm ∅, e.symm univ, fun θ => ?_, fun d hd' => ?_⟩
  · rw [e.eq_symm_apply, e.eq_symm_apply]
    exact (e θ).eq_empty_or_nonempty.imp_right fun h => Subsingleton.eq_univ_of_nonempty h
  · have h1 := hd d hd' (e.symm univ) (e.symm ∅)
    rw [e.apply_symm_apply, e.apply_symm_apply, ncard_univ, Nat.card_unique, ncard_empty] at h1
    rw [sub_eq_iff_eq_add'.1 h1]
    norm_num

end FurtherProofs.SkeinTriangle
