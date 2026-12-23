/-
The triangle between the core of a band, a small sine and a fibre.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Handles.Proofs.BandCoordinate
import Canon.Lemmas.FloerAnalysis.HS.OrientedBand
import Canon.Lemmas.FloerAnalysis.HS.Proofs.RotatedRegion
import Canon.Lemmas.FloerAnalysis.HS.Proofs.UprightWedge

/-!
# Upright triangles

The core of a band, the graph of `A sin (s - φ)` and a fibre off the zeros of the sine bound a
triangle in the band.  Its third vertex is the zero at which the graph rises in the positive band,
whatever the band was, and with the fibre, the core and the graph as first, second and third side
the shifts of the arguments at the corners are those of a small translate.  No smallness of `A` is
needed, as the fibre is straight.

## Main results

* `FloerTheory.AbsoluteGrading.exists_uprightTriangle`: the triangle.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Filter Function Complex HeegaardFloer FloerAnalysis
open FloerAnalysis.Isotopy (IsBand IsPositiveAt)

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type} {G G' : ℝ × ℝ → S} {c : Circle → S}

/-- Directions in a band read in the band moved by an angle and a sign of the height. -/
theorem runsAlong_moved {a e : ℝ} (he : e * e = 1)
    (hG' : ∀ p : ℝ × ℝ, G' p = G (p.1 + a, e * p.2)) {p v : ℝ × ℝ}
    (h : HS.RunsAlong G c p v) :
    HS.RunsAlong G' c (p.1 - a, e * p.2) (v.1, e * v.2) := by
  obtain ⟨u, hu, q, μ, hμ, hd, hq, hev⟩ := h
  have hback : ∀ r : ℝ × ℝ, G' (r.1 - a, e * r.2) = G r := fun r => by
    rw [hG', sub_add_cancel, ← mul_assoc, he, one_mul]
  refine ⟨u, hu.trans (hback p).symm, fun φ => ((q φ).1 - a, e * (q φ).2), μ, hμ, ?_,
    by simp [hq], hev.trans (Eventually.of_forall fun φ => (hback (q φ)).symm)⟩
  have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hd).sub_const a
  have h2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hd).const_mul e
  exact (h1.prodMk h2).congr_deriv (Prod.ext (by simp) (by simp; ring))

/-- A curve runs along every non-zero multiple of a direction. -/
theorem runsAlong_smul {p v : ℝ × ℝ} {r : ℝ} (hr : r ≠ 0) (h : HS.RunsAlong G c p (r • v)) :
    HS.RunsAlong G c p v := by
  obtain ⟨u, hu, q, μ, hμ, hd, hq, hev⟩ := h
  exact ⟨u, hu, q, μ * r, mul_ne_zero hμ hr, by rwa [mul_smul], hq, hev⟩

variable [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [PreconnectedSpace S]

/-- The triangle in a positive band, with the fibre less than half a turn from the zero. -/
private theorem exists_triangle_positive (hG : IsBand G) (hpos : IsPositiveAt G 0) {A φ s₁ : ℝ}
    (hA : A ∈ Ioo (0 : ℝ) 1) (hs₁ : |s₁ - φ| < π) (hne : s₁ ≠ φ) {α β γ : Circle → S}
    (hα : ∀ t, |t| ≤ A → HS.RunsAlong G α (s₁, t) (0, 1))
    (hβ : ∀ s, HS.RunsAlong G β (s, 0) (1, 0))
    (hγ : ∀ s, HS.RunsAlong G γ (s, A * Real.sin (s - φ)) (1, A * Real.cos (s - φ))) :
    ∃ (K : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (χ : OpenPartialHomeomorph S ℂ),
      IsTriangleRegion K ∅ ∅ Φ Ψ ∧ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S ∧ K ⊆ χ.source ∧
      K ⊆ G '' {p | |p.2| ≤ A} ∧ Ψ (-I) = G (s₁, 0) ∧
      Ψ I = G (s₁, A * Real.sin (s₁ - φ)) ∧ Ψ (-1) = G (φ, 0) ∧
      HS.HasTurns χ Ψ α β γ π 0 π := by
  set h : ℝ → ℝ := fun s => A * Real.sin (s - φ) with hh
  have hd : ∀ s, HasDerivAt h (A * Real.cos (s - φ)) s := fun s => by
    simpa [hh] using (((hasDerivAt_id s).sub_const φ).sin).const_mul A
  have hle : ∀ s, |h s| ≤ A := fun s => by
    rw [hh, abs_mul, abs_of_pos hA.1]
    exact mul_le_of_le_one_right hA.1.le (Real.abs_sin_le_one _)
  have hsub : s₁ - φ ≠ 0 := sub_ne_zero.2 hne
  have hsign : ∀ x : ℝ, x ≠ 0 → |x| < π → 0 < x * Real.sin x := fun x hx hx' => by
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · exact mul_pos_of_neg_of_neg hlt
        (Real.sin_neg_of_neg_of_neg_pi_lt hlt (by linarith [(abs_lt.1 hx').1]))
    · exact mul_pos hgt (Real.sin_pos_of_pos_of_lt_pi hgt (abs_lt.1 hx').2)
  have hD : HS.IsShapeData φ s₁ (fun _ => s₁) h (Ioo (-1) 1) :=
    { convex := convex_Ioo _ _
      zero_mem := ⟨by norm_num, one_pos⟩
      top_mem := abs_lt.1 ((hle _).trans_lt hA.2)
      zero := by simp [hh]
      corner := rfl
      diff_strand := fun _ _ => differentiableAt_const _
      side := fun _ _ => mul_self_pos.2 hsub
      diff_graph := fun _ _ _ _ => (hd _).differentiableAt
      pos := fun t _ p hp => by
        have hx := hsign (p * (s₁ - φ)) (mul_ne_zero hp.1.ne' hsub) (by
          rw [abs_mul, abs_of_pos hp.1]
          exact (mul_le_of_le_one_left (abs_nonneg _) hp.2).trans_lt hs₁)
        simp only [hh, add_sub_cancel_left]
        have hx' : 0 < p * ((s₁ - φ) * Real.sin (p * (s₁ - φ))) := by linarith
        nlinarith [mul_pos hA.1 (pos_of_mul_pos_right hx' hp.1.le)]
      height_mem := fun _ _ _ _ => abs_lt.1 ((hle _).trans_lt hA.2)
      flat := fun t _ => by simp }
  set W : Set (ℝ × ℝ) := Ioo (φ - π) (φ + π) ×ˢ Ioo (-1) 1
  set A₁ := |s₁ - φ| with hA₁
  set P : Set (ℝ × ℝ) := Icc (φ - A₁) (φ + A₁) ×ˢ Icc (-A) A
  have hwedge := hD.wedge_eq_of_upright
  have hsubP : HS.wedge φ s₁ (fun _ => s₁) h ⊆ P := fun p hp => by
    rw [hwedge] at hp
    refine ⟨?_, ?_⟩
    · have := abs_sub_left_of_mem_uIcc hp.1
      rw [abs_le] at this
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · have := abs_sub_left_of_mem_uIcc hp.2
      simp only [sub_zero] at this
      exact abs_le.1 (this.trans (hle _))
  have hPW : P ⊆ W := fun p hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
    by linarith [hp.2.1, hA.2], by linarith [hp.2.2, hA.2]⟩
  have hstrip : ∀ p ∈ W, |p.2| < 1 := fun p hp => abs_lt.2 hp.2
  have hinjW : InjOn G W := hG.injOn hstrip fun p hp q hq => by
    rw [abs_lt]
    constructor <;> linarith [hp.1.1, hp.1.2, hq.1.1, hq.1.2]
  obtain ⟨Φ, Ψ, pos, hR, hc, hmaps, hΨ, hx, hv, hy, hright, hupper, hlower⟩ :=
    HS.exists_wedgeRegion (isOpen_Ioo.prod isOpen_Ioo) (hG.contMDiff.of_le (by simp)).contMDiffOn
      hinjW (fun p hp => hG.bandArea_pos hpos (hstrip p hp)) hD (hsubP.trans hPW)
      (A := ∅) (B := ∅) (fun _ _ hm => (notMem_empty _ hm).elim)
      fun _ _ hm => (notMem_empty _ hm).elim
  obtain ⟨A₂, hA₂, hA₂'⟩ := exists_between hs₁
  obtain ⟨B, hB, hB'⟩ := exists_between hA.2
  have hKW : Icc (φ - A₂) (φ + A₂) ×ˢ Icc (-B) B ⊆ W := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  obtain ⟨χ, hχ, hsrc⟩ := Isotopy.exists_chart_of_injOn (G := G)
    (K := Icc (φ - A₂) (φ + A₂) ×ˢ Icc (-B) B) (isCompact_Icc.prod isCompact_Icc)
    ((convex_Icc _ _).prod (convex_Icc _ _))
    ⟨(φ, 0), by
      rw [interior_prod_eq, interior_Icc, interior_Icc]
      constructor <;> constructor <;> linarith [abs_nonneg (s₁ - φ), hA.1]⟩
    hG.contMDiff.continuous.continuousOn (hinjW.mono hKW)
  rw [interior_prod_eq, interior_Icc, interior_Icc] at hsrc
  have hPO : P ⊆ Ioo (φ - A₂) (φ + A₂) ×ˢ Ioo (-B) B := fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hdir := HS.exists_wedgeDirections hχ (isOpen_Ioo.prod isOpen_Ioo) hPO
    (isCompact_Icc.prod isCompact_Icc) ((convex_Icc _ _).prod (convex_Icc _ _))
    (hG.contMDiff.of_le (by simp)).contMDiffOn (mapsTo_iff_image_subset.2 hsrc)
    (fun p hp => hG.bandArea_pos hpos (hstrip p (hPW hp))) hD hsubP hc hmaps hΨ hv hy hright
    hupper hlower (by simpa using continuousOn_const)
    (by
      rw [show deriv h = fun s => A * Real.cos (s - φ) from funext fun s => (hd s).deriv]
      fun_prop)
    (by rw [(hd φ).deriv]; simpa using hA.1) (α := α) (β := β) (γ := γ)
    (fun p hp _ e => by
      rw [deriv_const, show p = (s₁, p.2) from Prod.ext e rfl]
      exact hα _ (abs_le.2 (hsubP hp).2))
    (fun p _ e => by
      rw [show p = (p.1, (0 : ℝ)) from Prod.ext rfl e]
      exact hβ _)
    fun p _ e => by
      rw [show p = (p.1, h p.1) from Prod.ext rfl e, (hd p.1).deriv]
      exact hγ _
  refine ⟨_, Φ, Ψ, χ, hR, hχ, ?_, ?_, by rw [hΨ _ (by simp), hx],
    by rw [hΨ _ (by simp), hv], by rw [hΨ _ (by simp), hy], ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hsrc ⟨p, hPO (hsubP hp), rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, abs_le.2 (hsubP hp).2, rfl⟩
  · simpa only [HS.HasTurns, add_zero] using hdir

/-- **The upright triangle**: the fibre at `s₁`, the core and the graph of `A sin (s - φ)` bound a
triangle from `G (s₁, 0)` to the rising zero and the point of the graph on the fibre. -/
theorem exists_uprightTriangle (hG : IsBand G) {A φ s₁ : ℝ} (hA : A ∈ Ioo (0 : ℝ) 1)
    (hs₁ : Real.sin (s₁ - φ) ≠ 0) {α β γ : Circle → S}
    (hα : ∀ t, |t| ≤ A → RunsInBand G α (s₁, t) (0, 1))
    (hβ : ∀ s, RunsInBand G β (s, 0) (1, 0))
    (hγ : ∀ s, RunsInBand G γ (s, A * Real.sin (s - φ)) (1, A * Real.cos (s - φ))) :
    ∃ (K : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (χ : OpenPartialHomeomorph S ℂ),
      IsTriangleRegion K ∅ ∅ Φ Ψ ∧ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S ∧ K ⊆ χ.source ∧
      K ⊆ G '' {p | |p.2| ≤ A} ∧ Ψ (-I) = G (s₁, 0) ∧
      Ψ I = G (s₁, A * Real.sin (s₁ - φ)) ∧ Ψ (-1) = HS.orientedBand G (φ, 0) ∧
      HS.HasTurns χ Ψ α β γ π 0 π := by
  obtain ⟨a, e, hcase, hval⟩ := HS.exists_orientedBand_eq G
  have he : e * e = 1 := by rcases hcase with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> norm_num
  have he0 : e ≠ 0 := fun h => by simp [h] at he
  have hsin : ∀ s, Real.sin (s + a - φ) = e * Real.sin (s - φ) := fun s => by
    rcases hcase with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;>
      simp [add_sub_right_comm, Real.sin_add_pi]
  have hcos : ∀ s, Real.cos (s + a - φ) = e * Real.cos (s - φ) := fun s => by
    rcases hcase with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;>
      simp [add_sub_right_comm, Real.cos_add_pi]
  set s₀ := toIocMod Real.two_pi_pos (φ - π) (s₁ - a)
  obtain ⟨hlo, hhi⟩ := toIocMod_mem_Ioc Real.two_pi_pos (φ - π) (s₁ - a)
  obtain ⟨m, hm⟩ : ∃ m : ℤ, s₀ + a + (m : ℝ) * (2 * π) = s₁ := by
    refine ⟨toIocDiv Real.two_pi_pos (φ - π) (s₁ - a), ?_⟩
    have := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (φ - π) (s₁ - a)
    rw [zsmul_eq_mul] at this
    linarith
  have hs₁' : Real.sin (s₁ - φ) = e * Real.sin (s₀ - φ) := by
    rw [← hm, show s₀ + a + (m : ℝ) * (2 * π) - φ = s₀ + a - φ + m * (2 * π) by ring,
      Real.sin_add_int_mul_two_pi, hsin]
  have hne : s₀ ≠ φ := fun h => hs₁ (by rw [hs₁', h]; simp)
  have hlt : |s₀ - φ| < π := abs_lt.2 ⟨by linarith, lt_of_le_of_ne (by linarith) fun h => hs₁
    (by rw [hs₁', h]; simp)⟩
  -- the same band with the angles moved by whole turns
  have hval' : ∀ p : ℝ × ℝ, HS.orientedBand G p = G (p.1 + (a + m * (2 * π)), e * p.2) :=
    fun p => by rw [hval, ← add_assoc, hG.periodic_int]
  obtain ⟨K, Φ, Ψ, χ, hR, hχ, hsrc, hK, hx, hv, hy, hturn⟩ :=
    exists_triangle_positive (HS.isBand_orientedBand hG) (HS.isPositive_orientedBand hG) hA hlt hne
      (α := α) (β := β) (γ := γ)
      (fun t ht => by
        have h := runsAlong_moved he hval' (hα (e * t) (by
          rcases hcase with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simpa using ht)).1
        rw [show s₁ - (a + (m : ℝ) * (2 * π)) = s₀ by linarith, ← mul_assoc, he, one_mul] at h
        exact runsAlong_smul he0 (by simpa using h))
      (fun s => by
        have h := runsAlong_moved he hval (hβ (s + a)).1
        simpa using h)
      (fun s => by
        have h := runsAlong_moved he hval (hγ (s + a)).1
        simp only [hsin, hcos, add_sub_cancel_right] at h
        rwa [show e * (A * (e * Real.sin (s - φ))) = e * e * (A * Real.sin (s - φ)) by ring,
          show e * (A * (e * Real.cos (s - φ))) = e * e * (A * Real.cos (s - φ)) by ring, he,
          one_mul, one_mul] at h)
  refine ⟨K, Φ, Ψ, χ, hR, hχ, hsrc, hK.trans ?_, hx.trans ?_, hv.trans ?_, hy, hturn⟩
  · rintro _ ⟨q, hq, rfl⟩
    refine ⟨(q.1 + a, e * q.2), ?_, (hval q).symm⟩
    rcases hcase with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simpa using hq
  · rw [hval', mul_zero, ← add_assoc, hm]
  · rw [hval', ← add_assoc, hm, hs₁', mul_left_comm A e]

end FloerTheory.AbsoluteGrading

end
