/-
Necks in the cylinders over hosts with the pictures of a crossing.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Pictures
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.StaticNeck

/-!
# Static necks round a crossing

In the cylinder over a slice which contains the place of the changes of a crossing, a neck goes
round this place.  It meets the link in two fibres and in two small circles, so it has at most four
generators.

## Main result

* `FurtherProofs.SkeinTriangle.exists_isInnerNeck_of_isHost`
-/

open scoped Manifold ContDiff Quaternion Topology
open Function Manifold Metric Set

noncomputable section

namespace FurtherProofs.SkeinTriangle

open InstantonFloer.CubeExample Orbifold OrbifoldSpace SingularCube SplitCircles

/-- The pictures stand still. -/
private theorem isStillNearNeck_picture (d : ZMod 3) :
    IsStillNearNeck {x | turnEquation d (0, x.2) = 0} := by
  refine ⟨fun _ _ => .rfl, fun _ _ => .rfl, fun {s t r q} hq hr hq' => ?_, fun {s q} hq h => ?_⟩
  · exact (turnEquation_eq_zero_iff_ray d (x := (0, q)) hq).trans ((isRayPoint_smul hr q).symm.trans
      (turnEquation_eq_zero_iff_ray d (x := (0, r • q)) hq').symm)
  · rw [((turnEquation_eq_zero_iff_ray d (x := (0, q)) hq).1 h).1]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- The angles of the centres of the two small circles. -/
private def centres (ε : ℝ) : Set ℝ := {c | ∃ n : ℤ, |c - n * (2 * Real.pi)| = 2 * ε}

/-- Turns are large. -/
theorem eq_of_abs_sub_lt_two_pi {m n : ℤ}
    (h : |m * (2 * Real.pi) - n * (2 * Real.pi)| < 2 * Real.pi) : m = n := by
  rw [← sub_mul, abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_left Real.two_pi_pos] at h
  have h1 : |m - n| < 1 := by exact_mod_cast h
  exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 h1)

variable {ε : ℝ}

private theorem isRow_centres (hε : 0 < ε) (hε' : ε ≤ 1 / 100) : IsRow (centres ε) ε (2 * ε) where
  pos := hε
  lt := by linarith
  le := by
    rintro c c' ⟨m, hm⟩ ⟨n, hn⟩ h
    obtain rfl | hmn := eq_or_ne m n
    · obtain h1 | h1 := abs_eq_abs.1 (hm.trans hn.symm)
      · exact absurd (sub_left_injective h1) h
      · rw [show c - c' = 2 * (c - m * (2 * Real.pi)) by linarith, abs_mul, hm, abs_two]
    · have h1 := not_lt.1 (mt eq_of_abs_sub_lt_two_pi hmn)
      rw [show m * (2 * Real.pi) - n * (2 * Real.pi) =
        (c' - n * (2 * Real.pi)) - (c - m * (2 * Real.pi)) + (c - c') by ring] at h1
      have h2 := h1.trans (abs_add_le _ _)
      have h3 := abs_sub (c' - n * (2 * Real.pi)) (c - m * (2 * Real.pi))
      linarith [Real.two_le_pi]
  add_mem_iff {c} := by
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n - 1, ?_⟩
      rw [← hn]
      push_cast
      ring_nf
    · rintro ⟨n, hn⟩
      refine ⟨n + 1, ?_⟩
      rw [← hn]
      push_cast
      ring_nf

private theorem card_set_centres_le (hε : 0 < ε) (hε' : ε ≤ 1 / 100) :
    Nat.card (Set ↥(centres ε ∩ Ico 0 (2 * Real.pi))) ≤ 4 := by
  have h : centres ε ∩ Ico 0 (2 * Real.pi) ⊆ {2 * ε, 2 * Real.pi - 2 * ε} := by
    rintro c ⟨⟨n, hn⟩, h0, h1⟩
    have hpi := Real.two_le_pi
    obtain h2 | h2 := (abs_eq (by positivity)).1 hn
    · obtain rfl : n = 0 := eq_of_abs_sub_lt_two_pi (by
        rw [Int.cast_zero, zero_mul, sub_zero, abs_lt]
        constructor <;> linarith)
      left
      simpa using h2
    · obtain rfl : n = 1 := eq_of_abs_sub_lt_two_pi (by
        rw [Int.cast_one, one_mul, abs_lt]
        constructor <;> linarith)
      right
      rw [mem_singleton_iff]
      push_cast at h2
      linarith
  have := ((toFinite {2 * ε, 2 * Real.pi - 2 * ε}).subset h).fintype
  rw [Nat.card_eq_fintype_card, Fintype.card_set, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  exact Nat.pow_le_pow_right two_pos ((ncard_le_ncard h).trans
    ((ncard_insert_le _ _).trans_eq (by rw [ncard_singleton])))

private theorem eq_one_iff {g : ℝ × ℝ → ℝ} (hg : IsRowBump (centres ε) ε (2 * ε) g) (hε : 0 < ε)
    (hε' : ε ≤ 1 / 100) {y z : ℝ} (hy : |y| ≤ Real.pi) :
    g (y, z) = 1 ↔ (y - 2 * ε) ^ 2 + z ^ 2 = ε ^ 2 ∨ (y + 2 * ε) ^ 2 + z ^ 2 = ε ^ 2 := by
  rw [hg.eq_one_iff]
  constructor
  · rintro ⟨c, ⟨n, hn⟩, h⟩
    have h1 : |y - c| ≤ ε := abs_le_of_sq_le_sq (by dsimp only at h; linarith [sq_nonneg z]) hε.le
    have h2 : n * (2 * Real.pi) - (0 : ℤ) * (2 * Real.pi) =
        y - (y - c) - (c - n * (2 * Real.pi)) := by
      push_cast
      ring
    obtain rfl : n = 0 := eq_of_abs_sub_lt_two_pi (by
      rw [h2]
      have h3 := abs_sub (y - (y - c)) (c - n * (2 * Real.pi))
      have h4 := abs_sub y (y - c)
      linarith [Real.two_le_pi])
    rw [Int.cast_zero, zero_mul, sub_zero] at hn
    obtain rfl | rfl := (abs_eq (by positivity)).1 hn
    · exact .inl h
    · rw [sub_neg_eq_add] at h
      exact .inr h
  · rintro (h | h)
    · exact ⟨2 * ε, ⟨0, by simp [abs_of_pos hε]⟩, h⟩
    · exact ⟨-(2 * ε), ⟨0, by simp [abs_of_pos hε]⟩, by rw [sub_neg_eq_add]; exact h⟩

/-- **The neck meets each picture in two small circles.** -/
private theorem exists_isNeckPicture : ∃ K > 0, K ≤ 1 / 2 ∧ ∀ ε, 0 < ε → ε ≤ 1 / 100 →
    ∀ d : ZMod 3, IsNeckPicture K ε {p | turnEquation d (0, p) = 0} (centres ε) := by
  obtain ⟨K₀, hK₀, hψ⟩ := exists_diffeomorph_ballPoint
  refine ⟨min K₀ (1 / 2), by positivity, min_le_right _ _, fun ε hε hε' d =>
    ⟨isStillNearNeck_picture d, ?_⟩⟩
  obtain ⟨ψ, hψ4, hψ⟩ := hψ (min K₀ (1 / 2)) (by positivity) (min_le_left _ _) d
  obtain ⟨g, hg⟩ := (isRow_centres hε hε').exists_isRowBump
  refine ⟨ε, 2 * ε, g, ψ, isRow_centres hε hε', hg, by linarith, fun y hy z h => ?_, hψ4,
    fun x hx => (hψ x).trans (and_congr_right fun _ => ?_)⟩
  · rcases (eq_one_iff hg hε hε' (abs_le.2 hy)).1 h with h | h
    · nlinarith [sq_nonneg z, sq_nonneg (y - 3 * ε), sq_nonneg (y + 2 * ε)]
    · nlinarith [sq_nonneg z, sq_nonneg (y + 3 * ε), sq_nonneg (y - 2 * ε)]
  · have h5 : |ε * x 1| ≤ Real.pi := by
      rw [abs_mul, abs_of_pos hε]
      have h5 := mul_le_mul hε' ((PiLp.norm_apply_le x 1).trans hx.le) (norm_nonneg _) (by norm_num)
      exact h5.trans (by linarith [Real.two_le_pi])
    rw [eq_one_iff hg hε hε' h5]
    have h6 (y z s : ℝ) : (ε * y + s * ε) ^ 2 + (ε * z) ^ 2 = ε ^ 2 ↔ (y + s) ^ 2 + z ^ 2 = 1 := by
      rw [← mul_right_inj' (pow_ne_zero 2 hε.ne') (b := (y + s) ^ 2 + z ^ 2), mul_one]
      ring_nf
    have h7 := h6 (x 1) (x 0) (-2)
    rw [neg_mul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h7
    exact (or_congr h7 (h6 _ _ _)).symm

/-- **Static necks exist.**  In the cylinder over a host a neck goes round the core and the ball,
where the link shows the picture `d - 1`.  It lies over the set `O`, and from the time `-s` to the
time `s` its inside contains the inner part of the place. -/
theorem exists_isInnerNeck_of_isHost (Q : SaddleEquations) (d : ZMod 3) :
    ∃ m₀ ≥ 5, ∀ m ≥ m₀, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
        [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [SigmaCompactSpace Y] {N : FloerSlice}
        {S : InstantonKnot.MetricFrame (𝓡 3) Y 3} {C : ConeStructure (𝓡 3) Y} {q : N.Space ≃ₜ Y}
        {Ψ : Circle × ℂ → Y}, IsHost N.bundle S C q ε m Ψ → ShowsPicture Q d C ε m Ψ →
      ∀ {O : Set (Circle × ℂ)}, IsOpen O → place ε m ⊆ O → ∀ {s β : ℝ}, 0 < s → s < β →
        ∃ (J : FloerSlice) (c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × N.Space))
          (n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (f : ℝ × N.Space → ℝ) (δ : ℝ),
          IsInnerNeck N J c n f β δ ∧ J.IsEven ∧ Nat.card J.Generator ≤ 4 ∧
          (∀ t z, q z ∉ Ψ '' O → 1 ≤ f (t, z)) ∧
          ∀ x ∈ innerPlace ε, ∀ t, |t| ≤ s → f (t, q.symm (Ψ x)) ≤ -1 := by
  obtain ⟨K, hK, hK', hP⟩ := exists_isNeckPicture
  obtain ⟨m₀, hm₀, h⟩ := exists_isInnerNeck_of_isNeckPicture hK hK'
  refine ⟨m₀, hm₀, fun m hm => ?_⟩
  obtain ⟨ε₀, hε₀, h⟩ := h m hm
  refine ⟨√3 * min ε₀ (1 / 100), by positivity, fun ε' hε hε' => ?_⟩
  obtain ⟨ε, rfl⟩ : ∃ ε, ε' = √3 * ε := ⟨ε' / √3, (mul_div_cancel₀ _ (by positivity)).symm⟩
  replace hε : 0 < ε := pos_of_mul_pos_right hε (by positivity)
  obtain ⟨hε₁, hε₂⟩ := le_min_iff.1 (le_of_mul_le_mul_left hε' (by positivity))
  intro Y _ _ _ _ _ N S C q Ψ hΨ hQ O hO hpO s β hs hsβ
  obtain ⟨J, c, n, f, δ, e, hf, hJ, -, h⟩ := h ε hε hε₁ hΨ (hP ε hε hε₂ (d - 1)) (fun p hp => by
    obtain ⟨k, hk⟩ := C.exists_mem_source (Ψ (tonguePoint (√3 * ε) p))
    exact (C.isEquationSystem.eq_zero_iff hk).symm.trans
      ((hQ p k hp hk).eq_zero_iff.trans ((Q.isEquation_still (d - 1)).eq_zero_iff p)))
    hO hpO hs hsβ
  exact ⟨J, c, n, f, δ, hf, hJ, (Nat.card_congr e).trans_le (card_set_centres_le hε hε₂), h⟩

end FurtherProofs.SkeinTriangle
