/-
Moving the holes of a planar domain.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.PlanarDomain.Diffeo.Scale
import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Moving round holes of the disc

Any two configurations of equally many disjoint round discs in the open unit disc, of one radius
in each, are carried to each other by an orientation preserving diffeomorphism of the plane which
is the identity near and outside the unit circle and is affine near each disc, in the prescribed
order.

## Main results

* `HandleCalculus.PlanarDiscs.exists_move`: moving points by translations near them.
* `HandleCalculus.PlanarDiscs.exists_diffeo_discs`: moving and rescaling discs.
-/

open Set Metric Function PlaneDiffeo
open scoped Topology Manifold

noncomputable section

namespace HandleCalculus.PlanarDiscs

/-- A point of the open disc is carried to any other by a translation near it, fixing a
neighbourhood of finitely many further points and of the outside. -/
theorem exists_push {F : Set ℂ} (hF : F.Finite) {a b : ℂ} (ha : a ∈ ball (0 : ℂ) 1 \ F)
    (hb : b ∈ ball (0 : ℂ) 1 \ F) :
    ∃ (G : ℂ ≃ₜ ℂ) (ρ : ℝ), IsOrientedDiffeo G ∧ 0 < ρ ∧
      (∀ z, dist z a ≤ ρ → G z = z + (b - a)) ∧ (∀ q ∈ F, ∀ z, dist z q ≤ ρ → G z = z) ∧
      ∀ z, 1 - ρ ≤ ‖z‖ → G z = z := by
  have hopen : IsOpen (ball (0 : ℂ) 1 \ F) := isOpen_ball.sdiff hF.isClosed
  have hconn : IsPreconnected (ball (0 : ℂ) 1 \ F) := by
    have hrk : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
    exact Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) hrk isOpen_ball
      (convex_ball _ _).isPreconnected (fun x _ => BoundarylessManifold.isInteriorPoint) hF
  refine hconn.induction₂ (fun a b => ∃ (G : ℂ ≃ₜ ℂ) (ρ : ℝ), IsOrientedDiffeo G ∧ 0 < ρ ∧
      (∀ z, dist z a ≤ ρ → G z = z + (b - a)) ∧ (∀ q ∈ F, ∀ z, dist z q ≤ ρ → G z = z) ∧
      ∀ z, 1 - ρ ≤ ‖z‖ → G z = z) (fun x hx => ?_) ?_ ?_ ha hb
  · obtain ⟨d, hd, hsub⟩ := Metric.isOpen_iff.1 hopen x hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (half_pos (half_pos hd)))] with y hy
    obtain ⟨G, hG, hG1, hG0⟩ := exists_isOrientedDiffeo_translate x (y - x)
      (show (0 : ℝ) < d / 8 by linarith) (show d / 8 < d / 4 by linarith)
    have hfix : ∀ z, d / 2 ≤ dist z x → G z = z := fun z hz => hG0 z fun t ht => by
      have h1 : dist (x + t • (y - x)) x ≤ d / 4 := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1, ← dist_eq_norm]
        nlinarith [mem_ball.1 hy, dist_nonneg (x := y) (y := x), ht.2]
      linarith [dist_triangle z (x + t • (y - x)) x]
    refine ⟨G, d / 8, hG, by linarith, hG1, fun q hq z hz => hfix z ?_, fun z hz => hfix z ?_⟩
    · have : d ≤ dist q x := not_lt.1 fun h => (hsub (mem_ball.2 h)).2 hq
      linarith [dist_triangle_left q x z]
    · by_contra hcon
      have hdx : ‖x‖ + 3 / 4 * d ≤ 1 := by
        have hlt : ∀ v ∈ ball x d, ‖v‖ < 1 := fun v hv => mem_ball_zero_iff.1 (hsub hv).1
        rcases eq_or_ne x 0 with rfl | hx0
        · have := hlt ((3 / 4 * d : ℝ) : ℂ) (by simp [abs_of_pos hd]; linarith)
          simp [abs_of_pos hd] at this
          simp
          linarith
        · have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
          have := hlt ((1 + 3 / 4 * d / ‖x‖) • x) (by
            rw [mem_ball, dist_eq_norm, add_smul, one_smul, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn.ne']
            linarith)
          rw [norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
            div_mul_cancel₀ _ hn.ne'] at this
          exact this.le
      have h2 : ‖z‖ ≤ ‖x‖ + dist z x := by
        rw [dist_eq_norm]
        simpa using norm_add_le x (z - x)
      linarith [not_le.1 hcon]
  · rintro x y z - - - ⟨G, ρ, hG, hρ, h1, h2, h3⟩ ⟨G', ρ', hG', hρ', h1', h2', h3'⟩
    refine ⟨G.trans G', min ρ ρ', hG.trans hG', lt_min hρ hρ', fun w hw => ?_,
      fun q hq w hw => ?_, fun w hw => ?_⟩
    · show G' (G w) = _
      rw [h1 w (hw.trans (min_le_left _ _)), h1' _ ?_]
      · ring
      · have e : dist (w + (y - x)) y = dist w x := by
          rw [dist_eq_norm, dist_eq_norm]
          congr 1
          ring
        rw [e]
        exact hw.trans (min_le_right _ _)
    · show G' (G w) = w
      rw [h2 q hq w (hw.trans (min_le_left _ _)), h2' q hq w (hw.trans (min_le_right _ _))]
    · show G' (G w) = w
      rw [h3 w (by linarith [min_le_left ρ ρ']), h3' w (by linarith [min_le_right ρ ρ'])]
  · rintro x y - - ⟨G, ρ, hG, hρ, h1, h2, h3⟩
    refine ⟨G.symm, ρ, hG.symm, hρ, fun w hw => ?_, fun q hq w hw => ?_, fun w hw => ?_⟩
    · refine G.symm_apply_eq.2 ?_
      rw [h1 _ (by rw [dist_eq_norm, show w + (x - y) - x = w - y by ring, ← dist_eq_norm]; exact hw)]
      ring
    · exact G.symm_apply_eq.2 (h2 q hq w hw).symm
    · exact G.symm_apply_eq.2 (h3 w hw).symm

variable {k : ℕ}

/-- Points are moved onto disjoint others by translations near them. -/
theorem exists_move_of_disjoint {x y : Fin k → ℂ} (hx : Injective x) (hy : Injective y)
    (hxy : Disjoint (range x) (range y)) (hxb : ∀ i, ‖x i‖ < 1) (hyb : ∀ i, ‖y i‖ < 1) :
    ∃ (G : ℂ ≃ₜ ℂ) (ρ : ℝ), IsOrientedDiffeo G ∧ 0 < ρ ∧
      (∀ i z, dist z (x i) ≤ ρ → G z = z + (y i - x i)) ∧ ∀ z, 1 - ρ ≤ ‖z‖ → G z = z := by
  classical
  have key : ∀ s : Finset (Fin k), ∃ (G : ℂ ≃ₜ ℂ) (ρ : ℝ), IsOrientedDiffeo G ∧ 0 < ρ ∧
      (∀ i z, dist z (x i) ≤ ρ → G z = z + (if i ∈ s then y i - x i else 0)) ∧
      ∀ z, 1 - ρ ≤ ‖z‖ → G z = z := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨Homeomorph.refl ℂ, 1, IsOrientedDiffeo.refl, one_pos,
        fun i z _ => by simp, fun z _ => rfl⟩
    | insert j s hj ih =>
      obtain ⟨G, ρ, hG, hρ, h1, h3⟩ := ih
      have hja : x j ∉ y '' {i | i ∈ s} ∪ x '' {i | i ≠ j} := by
        rintro (⟨i, -, e⟩ | ⟨i, hi, e⟩)
        · exact disjoint_left.1 hxy ⟨j, rfl⟩ ⟨i, e⟩
        · exact hi (hx e)
      have hjb : y j ∉ y '' {i | i ∈ s} ∪ x '' {i | i ≠ j} := by
        rintro (⟨i, hi, e⟩ | ⟨i, -, e⟩)
        · exact hj (hy e ▸ hi)
        · exact disjoint_left.1 hxy ⟨i, e⟩ ⟨j, rfl⟩
      obtain ⟨G', ρ', hG', hρ', h1', h2', h3'⟩ := exists_push (Set.toFinite _)
        (show x j ∈ ball (0 : ℂ) 1 \ _ from ⟨mem_ball_zero_iff.2 (hxb j), hja⟩)
        (show y j ∈ ball (0 : ℂ) 1 \ _ from ⟨mem_ball_zero_iff.2 (hyb j), hjb⟩)
      refine ⟨G.trans G', min ρ ρ', hG.trans hG', lt_min hρ hρ', fun i z hz => ?_,
        fun z hz => ?_⟩
      · show G' (G z) = _
        have e := h1 i z (hz.trans (min_le_left _ _))
        have hd := hz.trans (min_le_right _ _)
        rw [e]
        rcases eq_or_ne i j with rfl | hij
        · rw [if_neg hj, add_zero, if_pos (Finset.mem_insert_self _ _), h1' z hd]
        · by_cases his : i ∈ s
          · rw [if_pos his, if_pos (Finset.mem_insert_of_mem his),
              h2' (y i) (Or.inl ⟨i, his, rfl⟩) _ ?_]
            rw [dist_eq_norm, show z + (y i - x i) - y i = z - x i by ring, ← dist_eq_norm]
            exact hd
          · rw [if_neg his, add_zero, if_neg (by simp [hij, his]), add_zero,
              h2' (x i) (Or.inr ⟨i, hij, rfl⟩) z hd]
      · show G' (G z) = z
        rw [h3 z (by linarith [min_le_left ρ ρ']), h3' z (by linarith [min_le_right ρ ρ'])]
  obtain ⟨G, ρ, hG, hρ, h1, h3⟩ := key Finset.univ
  exact ⟨G, ρ, hG, hρ, fun i z hz => by simpa using h1 i z hz, h3⟩

/-- Points of the open disc are moved to any others by translations near them. -/
theorem exists_move {x y : Fin k → ℂ} (hx : Injective x) (hy : Injective y)
    (hxb : ∀ i, ‖x i‖ < 1) (hyb : ∀ i, ‖y i‖ < 1) :
    ∃ (G : ℂ ≃ₜ ℂ) (ρ : ℝ), IsOrientedDiffeo G ∧ 0 < ρ ∧
      (∀ i z, dist z (x i) ≤ ρ → G z = z + (y i - x i)) ∧ ∀ z, 1 - ρ ≤ ‖z‖ → G z = z := by
  have hinf : (ball (0 : ℂ) 1 \ (range x ∪ range y)).Infinite :=
    (infinite_of_mem_nhds (0 : ℂ) (ball_mem_nhds 0 one_pos)).sdiff
      ((finite_range x).union (finite_range y))
  set e : Fin k → ℂ := fun i => (hinf.natEmbedding _ i : ℂ)
  have he : Injective e := fun i j h => Fin.ext ((hinf.natEmbedding _).injective (Subtype.ext h))
  have hmem : ∀ i, ‖e i‖ < 1 ∧ e i ∉ range x ∧ e i ∉ range y := fun i => by
    obtain ⟨h1, h2⟩ := (hinf.natEmbedding _ i).2
    exact ⟨mem_ball_zero_iff.1 h1, fun h => h2 (Or.inl h), fun h => h2 (Or.inr h)⟩
  obtain ⟨G, ρ, hG, hρ, h1, h3⟩ := exists_move_of_disjoint hx he
    (disjoint_right.2 (by rintro _ ⟨i, rfl⟩; exact (hmem i).2.1)) hxb (fun i => (hmem i).1)
  obtain ⟨G', ρ', hG', hρ', h1', h3'⟩ := exists_move_of_disjoint he hy
    (disjoint_left.2 (by rintro _ ⟨i, rfl⟩; exact (hmem i).2.2)) (fun i => (hmem i).1) hyb
  refine ⟨G.trans G', min ρ ρ', hG.trans hG', lt_min hρ hρ', fun i z hz => ?_, fun z hz => ?_⟩
  · show G' (G z) = _
    rw [h1 i z (hz.trans (min_le_left _ _)), h1' i _ ?_]
    · ring
    · rw [dist_eq_norm, show z + (e i - x i) - e i = z - x i by ring, ← dist_eq_norm]
      exact hz.trans (min_le_right _ _)
  · show G' (G z) = z
    rw [h3 z (by linarith [min_le_left ρ ρ']), h3' z (by linarith [min_le_right ρ ρ'])]

/-- Disjoint discs are shrunk about their centres, affinely near them. -/
theorem exists_shrink {a : Fin k → ℂ} {r δ c R : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hin : ∀ i, ‖a i‖ + (r + 2 * δ) ≤ R) (hsep : ∀ i j, i ≠ j → 2 * (r + 2 * δ) ≤ ‖a i - a j‖)
    (hc : 0 < c) (hc1 : c ≤ 1) :
    ∃ G : ℂ ≃ₜ ℂ, IsOrientedDiffeo G ∧
      (∀ i z, dist z (a i) ≤ r + δ → G z = a i + c • (z - a i)) ∧
      ∀ z, R ≤ ‖z‖ → G z = z := by
  classical
  have key : ∀ s : Finset (Fin k), ∃ G : ℂ ≃ₜ ℂ, IsOrientedDiffeo G ∧
      (∀ i ∈ s, ∀ z, dist z (a i) ≤ r + δ → G z = a i + c • (z - a i)) ∧
      ∀ z, (∀ i ∈ s, r + 2 * δ ≤ dist z (a i)) → G z = z := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨Homeomorph.refl ℂ, IsOrientedDiffeo.refl, by simp, fun z _ => rfl⟩
    | insert j s hj ih =>
      obtain ⟨G, hG, h1, h0⟩ := ih
      obtain ⟨T, hT, hT1, hT0⟩ := exists_isOrientedDiffeo_dilation (a j) hc
        (show (0 : ℝ) < r + δ by linarith) (show r + δ < r + 2 * δ by linarith)
        (show c * (r + δ) < r + 2 * δ by nlinarith)
      have hfar : ∀ i l, i ≠ l → ∀ z, dist z (a i) ≤ r + δ → r + 2 * δ ≤ dist z (a l) :=
        fun i l hi z hz => by
          have := hsep i l hi
          rw [← dist_eq_norm] at this
          linarith [dist_triangle_left (a i) (a l) z]
      refine ⟨T.trans G, hT.trans hG, fun i hi z hz => ?_, fun z hz => ?_⟩
      · show G (T z) = _
        rcases eq_or_ne i j with rfl | hij
        · rw [hT1 z hz, h0 _ fun l hl => ?_]
          refine hfar i l (fun e => hj (e.symm ▸ hl)) _ ?_
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc.le,
            ← dist_eq_norm]
          nlinarith [dist_nonneg (x := z) (y := a i)]
        · rw [hT0 z (hfar i j hij z hz),
            h1 i ((Finset.mem_insert.1 hi).resolve_left hij) z hz]
      · show G (T z) = z
        rw [hT0 z (hz j (Finset.mem_insert_self _ _)),
          h0 z fun i hi => hz i (Finset.mem_insert_of_mem hi)]
  obtain ⟨G, hG, h1, h0⟩ := key Finset.univ
  refine ⟨G, hG, fun i => h1 i (Finset.mem_univ i), fun z hz => h0 z fun i _ => ?_⟩
  have := norm_le_norm_add_norm_sub' z (a i)
  rw [dist_eq_norm]
  linarith [hin i]

/-- **Moving holes.** Two configurations of equally many disjoint discs are carried to each other,
affinely near each disc and with nothing moved near the unit circle. -/
theorem exists_diffeo_discs {a b : Fin k → ℂ} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (ha : Injective a) (hb : Injective b) (hain : ∀ i, ‖a i‖ + r < 1) (hbin : ∀ i, ‖b i‖ + s < 1)
    (hasep : ∀ i j, i ≠ j → 2 * r < ‖a i - a j‖) (hbsep : ∀ i j, i ≠ j → 2 * s < ‖b i - b j‖) :
    ∃ (G : ℂ ≃ₜ ℂ) (δ : ℝ), IsOrientedDiffeo G ∧ 0 < δ ∧
      (∀ i z, dist z (a i) ≤ r + δ → G z = b i + (s / r) • (z - a i)) ∧
      ∀ z, 1 - δ ≤ ‖z‖ → G z = z := by
  -- room round the discs
  have room : ∀ {a : Fin k → ℂ} {r : ℝ}, (∀ i, ‖a i‖ + r < 1) →
      (∀ i j, i ≠ j → 2 * r < ‖a i - a j‖) → ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        (∀ i, ‖a i‖ + (r + 2 * δ) ≤ 1 - δ) ∧
          ∀ i j, i ≠ j → 2 * (r + 2 * δ) ≤ ‖a i - a j‖ := by
    intro a r h1 h2
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    refine Filter.Eventually.and (Filter.eventually_all.2 fun i => ?_)
      (Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_)
    · have hc : Continuous fun δ : ℝ => ‖a i‖ + (r + 2 * δ) + δ := by fun_prop
      filter_upwards [(hc.tendsto 0).eventually (eventually_lt_nhds
        (show ‖a i‖ + (r + 2 * 0) + 0 < 1 by linarith [h1 i]))] with δ hδ
      linarith
    · rcases eq_or_ne i j with rfl | hij
      · exact Filter.Eventually.of_forall fun δ h => absurd rfl h
      · have hc : Continuous fun δ : ℝ => 2 * (r + 2 * δ) := by fun_prop
        filter_upwards [(hc.tendsto 0).eventually (eventually_lt_nhds
          (show 2 * (r + 2 * 0) < ‖a i - a j‖ by linarith [h2 i j hij]))] with δ hδ _
        exact hδ.le
  obtain ⟨δ, ⟨⟨ha1, ha2⟩, hb1, hb2⟩, hδ⟩ :=
    (((room hain hasep).and (room hbin hbsep)).and self_mem_nhdsWithin).exists
  replace hδ : (0 : ℝ) < δ := hδ
  obtain ⟨M, ρ₀, hM, hρ₀, hM1, hM0⟩ := exists_move ha hb (fun i => by linarith [hain i])
    (fun i => by linarith [hbin i])
  set ρ := min ρ₀ (min r s)
  have hρ : 0 < ρ := lt_min hρ₀ (lt_min hr hs)
  -- the two shrinkings bring the discs to the radius of the translations
  set c := ρ / (r + δ)
  have hc : 0 < c := by positivity
  have hρr : ρ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hρs : ρ ≤ s := (min_le_right _ _).trans (min_le_right _ _)
  have hc1 : c ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hcr : c * (r + δ) = ρ := div_mul_cancel₀ _ (by positivity)
  set c' := c * r / s
  have hc' : 0 < c' := by positivity
  have hc'1 : c' ≤ 1 := (div_le_one hs).2 (by nlinarith)
  obtain ⟨A, hA, hA1, hA0⟩ := exists_shrink hr hδ (R := 1 - δ) (fun i => by linarith [ha1 i]) ha2 hc hc1
  obtain ⟨B, hB, hB1, hB0⟩ := exists_shrink hs hδ (R := 1 - δ) (fun i => by linarith [hb1 i]) hb2 hc' hc'1
  refine ⟨(A.trans M).trans B.symm, min δ (min ρ₀ (δ * r / s)), (hA.trans hM).trans hB.symm,
    lt_min hδ (lt_min hρ₀ (by positivity)), fun i z hz => ?_, fun z hz => ?_⟩
  · show B.symm (M (A z)) = _
    have hz1 : dist z (a i) ≤ r + δ := hz.trans (by linarith [min_le_left δ (min ρ₀ (δ * r / s))])
    have hAz := hA1 i z hz1
    rw [hAz, hM1 i _ ?_]
    · refine B.symm_apply_eq.2 ?_
      rw [hB1 i]
      · simp only [c', add_sub_cancel_left, smul_smul]
        rw [show c * r / s * (s / r) = c by field_simp]
        ring
      · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
          ← dist_eq_norm]
        have hz2 : dist z (a i) ≤ r + δ * r / s := hz.trans (by
          linarith [min_le_right δ (min ρ₀ (δ * r / s)), min_le_right ρ₀ (δ * r / s)])
        calc s / r * dist z (a i) ≤ s / r * (r + δ * r / s) :=
              mul_le_mul_of_nonneg_left hz2 (by positivity)
          _ = s + δ := by field_simp
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc.le,
        ← dist_eq_norm]
      calc c * dist z (a i) ≤ c * (r + δ) := mul_le_mul_of_nonneg_left hz1 hc.le
        _ ≤ ρ₀ := hcr.trans_le (min_le_left _ _)
  · show B.symm (M (A z)) = z
    have hz1 := hz.trans' (show 1 - ρ₀ ≤ 1 - min δ (min ρ₀ (δ * r / s)) by
      linarith [min_le_right δ (min ρ₀ (δ * r / s)), min_le_left ρ₀ (δ * r / s)])
    have hz2 := hz.trans' (show 1 - δ ≤ 1 - min δ (min ρ₀ (δ * r / s)) by
      linarith [min_le_left δ (min ρ₀ (δ * r / s))])
    have hAfix : ∀ w : ℂ, 1 - δ ≤ ‖w‖ → A w = w ∧ B w = w := fun w hw =>
      ⟨hA0 w hw, hB0 w hw⟩
    rw [(hAfix z hz2).1, hM0 z hz1]
    exact B.symm_apply_eq.2 (hAfix z hz2).2.symm

end HandleCalculus.PlanarDiscs
