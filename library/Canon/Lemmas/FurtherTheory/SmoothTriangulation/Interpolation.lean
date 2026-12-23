/-
Piecewise affine maps near a map of class `C¹`.
-/
import Canon.Lemmas.Analysis.UniformStrictDeriv
import Canon.Lemmas.Geometry.Metric.PiecewiseLipschitz
import Canon.Lemmas.PiecewiseLinear.AffineSelection
import Canon.Lemmas.PiecewiseLinear.Cells
import Canon.Lemmas.Triangulation.Kuhn
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Piecewise affine approximation in the class `C¹`

On a bounded set a map of class `C¹` is the sum of a piecewise affine map and a map with small
values and a small Lipschitz constant: interpolate between the vertices of a fine Kuhn triangulation.

## Main results

* `FurtherTheory.SmoothTriangulation.exists_isAffineSelectionOn_near`
-/

open Set Metric AbstractSimplicialComplex PiecewiseLinear Filter Topology

namespace FurtherTheory.SmoothTriangulation

variable {q n N : ℕ} {a δ : ℝ}

/-- On a simplex of a fine Kuhn complex the interpolation of a function that is nearly linear there
differs from it by a function with a small Lipschitz constant. -/
theorem abs_sum_sub_mul_sub_le_of_mem_closedFace (hδ : 0 < δ) {c : Finset (Fin q → Fin (N + 1))}
    (hc : c ∈ (Kuhn.complex q N).faces) {y z : (Fin q → Fin (N + 1)) → ℝ} (hy : y ∈ closedFace c)
    (hz : z ∈ closedFace c) {f : (Fin q → ℝ) → ℝ} {A : (Fin q → ℝ) →L[ℝ] ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hA : ∀ u ∈ closedBall (Kuhn.toBox q N a δ y) (2 * δ),
      ∀ u' ∈ closedBall (Kuhn.toBox q N a δ y) (2 * δ), |f u - f u' - A (u - u')| ≤ ε * ‖u - u'‖) :
    |(∑ v, (y v - z v) * f (Kuhn.pos q N a δ v)) -
        (f (Kuhn.toBox q N a δ y) - f (Kuhn.toBox q N a δ z))| ≤
      ε * (4 * q + 5) * ‖Kuhn.toBox q N a δ y - Kuhn.toBox q N a δ z‖ := by
  have hv : ∀ v, y v ≠ 0 ∨ z v ≠ 0 → v ∈ c := fun v h =>
    h.elim (mem_of_mem_closedFace_of_ne_zero hy) (mem_of_mem_closedFace_of_ne_zero hz)
  have hyc : ∀ v ∈ c, ‖Kuhn.toBox q N a δ y - Kuhn.pos q N a δ v‖ ≤ δ := fun v =>
    Kuhn.norm_toBox_sub_pos_le a hδ.le hc hy
  have hzc : ∀ v ∈ c, ‖Kuhn.toBox q N a δ z - Kuhn.pos q N a δ v‖ ≤ δ := fun v =>
    Kuhn.norm_toBox_sub_pos_le a hδ.le hc hz
  obtain ⟨v₀, hv₀⟩ := hc.1
  have hzy : ‖Kuhn.toBox q N a δ z - Kuhn.toBox q N a δ y‖ ≤ 2 * δ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (Kuhn.pos q N a δ v₀) _).trans ?_
    rw [norm_sub_rev (Kuhn.pos q N a δ v₀)]
    linarith [hyc v₀ hv₀, hzc v₀ hv₀]
  have h := abs_sum_sub_mul_sub_le (Kuhn.pos q N a δ) (D := 2 * δ) hA hy.1 hz.1
    (fun v h => by
      rw [mem_closedBall_iff_norm']
      exact (hyc v (hv v h)).trans (by linarith))
    (fun v w h h' => by
      refine (norm_sub_le_norm_sub_add_norm_sub _ (Kuhn.toBox q N a δ y) _).trans ?_
      rw [norm_sub_rev]
      linarith [hyc v (hv v h), hyc w (hv w h')])
    (mem_closedBall_self (by positivity)) (mem_closedBall_iff_norm.2 hzy) hε
  refine h.trans ?_
  have h1 := Kuhn.sum_abs_sub_le a hδ hc hy hz
  have h2 : ∑ v, y v • Kuhn.pos q N a δ v - ∑ v, z v • Kuhn.pos q N a δ v =
    Kuhn.toBox q N a δ y - Kuhn.toBox q N a δ z := rfl
  rw [h2]
  nlinarith [mul_le_mul_of_nonneg_left h1 hε]

/-- On a simplex of the Kuhn complex the barycentric coordinates are affine functions of the
point. -/
theorem exists_affine_coords (hδ : 0 < δ) {c : Finset (Fin q → Fin (N + 1))}
    (hc : c ∈ (Kuhn.complex q N).faces) :
    ∃ b : (Fin q → ℝ) →ᵃ[ℝ] ((Fin q → Fin (N + 1)) → ℝ), ∀ y ∈ closedFace c,
      b (Kuhn.toBox q N a δ y) = y :=
  exists_affine_leftInverse (convex_closedFace c)
    (Fintype.linearCombination ℝ (Kuhn.pos q N a δ)).toAffineMap
    ((Kuhn.injOn_toBox a hδ).mono (closedFace_subset_realization _ hc))

/-- **Piecewise affine approximation.**  A map of class `C¹` differs on a bounded set from a selection
among affine maps by a map with small values and a small Lipschitz constant. -/
theorem exists_isAffineSelectionOn_near {f : (Fin q → ℝ) → Fin n → ℝ} (hf : ContDiff ℝ 1 f) (R : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : (Fin q → ℝ) → Fin n → ℝ, IsAffineSelectionOn L (closedBall 0 R) ∧
      (∀ x ∈ closedBall (0 : Fin q → ℝ) R, ‖L x - f x‖ ≤ ε) ∧
      ∀ x ∈ closedBall (0 : Fin q → ℝ) R, ∀ y ∈ closedBall (0 : Fin q → ℝ) R,
        ‖L x - f x - (L y - f y)‖ ≤ ε * ‖x - y‖ := by
  classical
  have hq : (0 : ℝ) < 4 * q + 5 := by positivity
  set r : ℝ := |R| + 1 with hr
  have hr0 : 0 < r := by positivity
  have hRr : closedBall (0 : Fin q → ℝ) R ⊆ closedBall 0 r :=
    closedBall_subset_closedBall ((le_abs_self R).trans (by linarith))
  -- the map is nearly linear on balls of a common radius
  choose η hη hlin using fun i => exists_forall_closedBall_abs_sub_sub_le (h := fun x => f x i)
    isOpen_univ ((contDiff_pi.1 hf i).contDiffOn) (isCompact_closedBall (0 : Fin q → ℝ) r)
    (subset_univ _) (div_pos hε hq)
  have hlim := tendsto_const_div_atTop_nhds_zero_nat (2 * r)
  obtain ⟨N, ⟨hN1, hNη⟩, hN0⟩ := (((hlim.eventually (gt_mem_nhds one_pos)).and
    (eventually_all.2 fun i => hlim.eventually (gt_mem_nhds (half_pos (hη i))))).and
    (eventually_gt_atTop 0)).exists
  set δ : ℝ := 2 * r / N with hδ'
  have hN : (0 : ℝ) < N := by exact_mod_cast hN0
  have hδ : 0 < δ := by positivity
  have hbox : closedBall (0 : Fin q → ℝ) R ⊆ Icc (fun _ => -r) fun _ => -r + δ * N := fun x hx => by
    have h := (pi_norm_le_iff_of_nonneg hr0.le).1 (mem_closedBall_zero_iff.1 (hRr hx))
    have h2 : δ * N = 2 * r := div_mul_cancel₀ _ hN.ne'
    exact ⟨fun i => (abs_le.1 (h i)).1, fun i => by linarith [(abs_le.1 (h i)).2]⟩
  obtain ⟨κ, -, hκ, hκ'⟩ := Kuhn.exists_coords (n := q) (N := N) (-r) hδ
  -- the interpolation, and the estimate on one simplex
  let L : (Fin q → ℝ) → Fin n → ℝ := fun x => ∑ v, κ x v • f (Kuhn.pos q N (-r) δ v)
  have hL : ∀ c ∈ (Kuhn.complex q N).faces, ∀ y ∈ closedFace c,
      L (Kuhn.toBox q N (-r) δ y) = ∑ v, y v • f (Kuhn.pos q N (-r) δ v) := fun c hc y hy => by
    simp only [L, hκ' y (closedFace_subset_realization _ hc hy)]
  have hsimplex : ∀ c ∈ (Kuhn.complex q N).faces, ∀ y ∈ closedFace c, ∀ z ∈ closedFace c,
      ‖L (Kuhn.toBox q N (-r) δ y) - f (Kuhn.toBox q N (-r) δ y) -
        (L (Kuhn.toBox q N (-r) δ z) - f (Kuhn.toBox q N (-r) δ z))‖ ≤
      ε * ‖Kuhn.toBox q N (-r) δ y - Kuhn.toBox q N (-r) δ z‖ := fun c hc y hy z hz => by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    have hyr : Kuhn.toBox q N (-r) δ y ∈ closedBall (0 : Fin q → ℝ) r := by
      have h := Kuhn.toBox_mem_Icc (-r) hδ.le hy.1
      have h2 : δ * N = 2 * r := div_mul_cancel₀ _ hN.ne'
      exact mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg hr0.le).2 fun i =>
        abs_le.2 ⟨h.1 i, (h.2 i).trans (by simp only; linarith)⟩)
    obtain ⟨A, hA⟩ := hlin i _ hyr
    have hδη : 2 * δ ≤ η i := by linarith [hNη i]
    have h := abs_sum_sub_mul_sub_le_of_mem_closedFace hδ hc hy hz (div_pos hε hq).le
      fun u hu u' hu' => hA u (closedBall_subset_closedBall hδη hu) u'
        (closedBall_subset_closedBall hδη hu')
    rw [div_mul_cancel₀ _ hq.ne'] at h
    refine le_trans (le_of_eq ?_) h
    rw [hL c hc y hy, hL c hc z hz, Real.norm_eq_abs]
    congr 1
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
      Finset.sum_sub_distrib]
    ring
  have hface : ∀ x ∈ closedBall (0 : Fin q → ℝ) R, ∃ c ∈ (Kuhn.complex q N).faces,
      ∃ y ∈ closedFace c, Kuhn.toBox q N (-r) δ y = x := fun x hx => by
    obtain ⟨h1, h2⟩ := hκ x (hbox hx)
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 h1
    exact ⟨c, hc, κ x, hxc, h2⟩
  refine ⟨L, ?_, fun x hx => ?_, fun x hx y hy => ?_⟩
  · choose! b hb using fun c hc => exists_affine_coords (a := -r) hδ (c := c) hc
    refine ⟨Finset.univ.image fun c => (Fintype.linearCombination ℝ fun v =>
      f (Kuhn.pos q N (-r) δ v)).toAffineMap.comp (b c), fun x hx => ?_⟩
    obtain ⟨c, hc, y, hy, rfl⟩ := hface x hx
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ c), ?_⟩
    rw [hL c hc y hy, AffineMap.comp_apply, hb c hc y hy]
    rfl
  · obtain ⟨c, hc, y, hy, rfl⟩ := hface x hx
    obtain ⟨v, hv⟩ := hc.1
    have h := hsimplex c hc y hy (Pi.single v 1) (single_mem_closedFace hv)
    have hpos : Kuhn.toBox q N (-r) δ (Pi.single v 1) = Kuhn.pos q N (-r) δ v := by
      simp [Kuhn.toBox, Pi.single_apply]
    rw [hL c hc (Pi.single v 1) (single_mem_closedFace hv), hpos] at h
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, sub_self, sub_zero] at h
    refine h.trans (mul_le_of_le_one_right hε.le ?_)
    exact (Kuhn.norm_toBox_sub_pos_le (-r) hδ.le hc hy hv).trans hN1.le
  · have h := Metric.dist_le_of_finite_closed_cover
      (γ := fun t => L (AffineMap.lineMap y x t) - f (AffineMap.lineMap y x t)) (v := ε * ‖x - y‖)
      (Finset.univ.filter (· ∈ (Kuhn.complex q N).faces))
      (fun c => AffineMap.lineMap y x ⁻¹' (Kuhn.toBox q N (-r) δ '' closedFace c))
      (fun c _ => ((isCompact_closedFace c).image (Kuhn.continuous_toBox (-r) δ)).isClosed.preimage
        AffineMap.lineMap_continuous)
      (fun c hc u hu t ht hut => by
        obtain ⟨y₁, hy₁, h₁⟩ := hu
        obtain ⟨y₂, hy₂, h₂⟩ := ht
        have h := hsimplex c (Finset.mem_filter.1 hc).2 y₁ hy₁ y₂ hy₂
        rw [h₁, h₂, ← dist_eq_norm (AffineMap.lineMap y x u), dist_lineMap_lineMap, dist_comm u,
          Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hut), dist_comm y, dist_eq_norm x] at h
        rw [dist_eq_norm]
        exact h.trans (le_of_eq (by ring))) zero_le_one fun t ht => by
        obtain ⟨c, hc, y', hy', h'⟩ := hface _
          ((convex_closedBall (0 : Fin q → ℝ) R).lineMap_mem hy hx ht)
        exact ⟨c, by simpa using hc, y', hy', h'⟩
    rw [dist_comm, dist_eq_norm] at h
    simpa using h

end FurtherTheory.SmoothTriangulation
