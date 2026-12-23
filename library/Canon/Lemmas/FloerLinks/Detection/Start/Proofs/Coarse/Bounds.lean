/-
Lemmas only: bounds that hold near the edge of a generic cut and near a sampled set of cubes.
-/
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Coarse.Cone
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Coarse.Sampling
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Coarse.SideValue
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.Families.Cut

/-!
# Bounds for sampling a generic cut

Near the edge of a generic cut some coordinate of the gradient of the height is bounded below, and
near the suture the cone of signed axes misses the gradient of the sign, with one margin for all.
Near a sampled set the height is small, and it falls across the boundary only a little.

## Main results

* `FloerLinks.Detection.IsGenericCut.eventually_margin`
* `FloerLinks.Lattice.exists_sampled_margins`
-/

noncomputable section

open Set Metric Filter Topology Grid.Cubical
open scoped ContDiff

namespace FloerLinks.Lattice

/-- The differential along the three axes. -/
def axisGradient (f : Space → ℝ) (y : Space) : Fin 3 → ℝ :=
  fun q => fderiv ℝ f y (EuclideanSpace.single q 1)

/-- The differential along the axes is continuous. -/
theorem continuous_axisGradient {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (axisGradient f) :=
  continuous_pi fun _ => (hf.continuous_fderiv (by simp)).clm_apply continuous_const

end FloerLinks.Lattice

namespace FloerLinks.Detection

open FloerLinks.Lattice (axisGradient continuous_axisGradient)

variable {f s : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- **One margin for a generic cut**: where the height is small some slope of it is larger, and
where the sign is small too the sign changes along two axes and the signed cone misses it. -/
theorem IsGenericCut.eventually_margin (h : IsGenericCut f s) (ρ : ℝ) :
    ∀ᶠ η in 𝓝 (0 : ℝ), ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) ρ, |f y| ≤ η →
      (∃ q, η < |axisGradient f y q|) ∧ (|s y| ≤ η →
        (∀ p, ∃ q, q ≠ p ∧ axisGradient s y q ≠ 0) ∧
        ∀ V : Fin 3 → ℝ, ∀ b lam : ℝ, 0 ≤ b → (∀ q, -η * |V q| ≤ V q * axisGradient f y q) →
          (∀ q, V q + b * axisGradient f y q = lam * axisGradient s y q) → V = 0 ∧ b = 0 ∧ lam =
              0) := by
  have hfc := h.contDiff_height.continuous
  have hsc := h.contDiff_sign.continuous
  have hg := continuous_axisGradient h.contDiff_height
  have hm := continuous_axisGradient h.contDiff_sign
  refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun y _ => ?_
  by_cases hy : f y = 0
  swap
  · refine (ContinuousAt.eventually_lt (f := fun z : ℝ × EuclideanSpace ℝ (Fin 3) => z.1)
      (g := fun z => |f z.2|) (x₀ := (0, y)) (by fun_prop) (by fun_prop) (abs_pos.2 hy)).mono
      fun z hz hle => absurd hle hz.not_ge
  obtain ⟨q, hq⟩ : ∃ q, axisGradient f y q ≠ 0 := by
    by_contra! hz
    refine h.regular y hy (ContinuousLinearMap.ext fun v => ?_)
    rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v, map_sum]
    simp only [map_smul, EuclideanSpace.basisFun_apply]
    exact Finset.sum_eq_zero fun q _ => by
      rw [show fderiv ℝ f y (EuclideanSpace.single q 1) = 0 from hz q, smul_zero]
  have hreg : ∀ᶠ z : ℝ × EuclideanSpace ℝ (Fin 3) in 𝓝 (0, y),
      z.1 < |axisGradient f z.2 q| :=
    ContinuousAt.eventually_lt (by fun_prop)
      ((continuous_apply q).comp (hg.comp continuous_snd)).abs.continuousAt (abs_pos.2 hq)
  by_cases hys : s y = 0
  swap
  · have hlt : ∀ᶠ z : ℝ × EuclideanSpace ℝ (Fin 3) in 𝓝 (0, y), z.1 < |s z.2| :=
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (abs_pos.2 hys)
    filter_upwards [hreg, hlt] with z hz hz' _
    exact ⟨⟨q, hz⟩, fun hle => absurd hle hz'.not_ge⟩
  have haxes : ∀ p, ∀ᶠ z : ℝ × EuclideanSpace ℝ (Fin 3) in 𝓝 (0, y),
      ∃ q, q ≠ p ∧ axisGradient s z.2 q ≠ 0 := fun p => by
    obtain ⟨r, hr, hne⟩ := h.sign_axes y hy hys p
    exact ((((continuous_apply r).comp (hm.comp continuous_snd)).continuousAt
      (x := ((0 : ℝ), y))).eventually_ne hne).mono fun z hz => ⟨r, hr, hz⟩
  have hcone := (((hg.comp continuous_snd).prodMk ((hm.comp continuous_snd).prodMk
    continuous_fst)).continuousAt (x := ((0 : ℝ), y))).eventually
    (eventually_cone_transverse (g₀ := axisGradient f y) (m₀ := axisGradient s y)
      (h.height_axes y hy hys) (h.sign_axes y hy hys) (h.orthogonal y hy hys))
  filter_upwards [hreg, eventually_all.2 haxes, hcone] with z hz hax hc _
  exact ⟨⟨q, hz⟩, fun _ => ⟨hax, hc⟩⟩

end FloerLinks.Detection

namespace FloerLinks.Lattice

open FloerLinks.Detection (outerFaces)
open FloerLinks.Sampling (point)

variable {N : ℕ} {P : Finset Vertex}

/-- The coordinates of a centre. -/
theorem latticeSpace_point_apply (c : Vertex) (q : Plane) :
    latticeSpace N (point 1 c) (axisIndex q) = ((normalCoord q c : ℝ) + 1 / 2) / N := by
  cases q <;> simp [latticeSpace, point, centre, axisIndex, normalCoord]

/-- A point within a mesh of a vertex is within five of the centres of the cubes there. -/
theorem norm_sub_latticeSpace_point_le (hN : 0 < N) {y : Space} {v : Vertex}
    (hv : ∀ q, |y (axisIndex q) * N - normalCoord q v| ≤ 1) (o : Octant) :
    ‖y - latticeSpace N (point 1 (octantCube v o))‖ ≤ 5 / N := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have key : ∀ q, |(y - latticeSpace N (point 1 (octantCube v o))) (axisIndex q)| ≤ 3 / 2 / N := by
    intro q
    rw [PiLp.sub_apply, latticeSpace_point_apply, normalCoord_octantCube, le_div_iff₀ hN',
      ← abs_of_pos hN', ← abs_mul, sub_mul, abs_of_pos hN', div_mul_cancel₀ _ hN'.ne']
    obtain ⟨h₁, h₂⟩ := abs_le.1 (hv q)
    cases o.side q <;> simp only [Bool.false_eq_true, if_false, if_true] <;> push_cast <;>
      rw [abs_le] <;> constructor <;> linarith
  set z := y - latticeSpace N (point 1 (octantCube v o))
  have hz : ‖z‖ ≤ |z 0| + |z 1| + |z 2| := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three]
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (z 0), abs_nonneg (z 1), abs_nonneg (z 2)]
  have h₀ := key .xz
  have h₁ := key .yz
  have h₂ := key .xy
  simp only [axisIndex] at h₀ h₁ h₂
  have : (5 : ℝ) / N = 3 / 2 / N + 3 / 2 / N + 3 / 2 / N + 1 / 2 / N := by ring
  have : (0 : ℝ) ≤ 1 / 2 / N := by positivity
  linarith

/-- Centres of neighbours differ by a step along their axis. -/
theorem point_flip_sub_point (v : Vertex) (o : Octant) (q : Plane) :
    latticeSpace N (point 1 (octantCube v (o.flip q))) - latticeSpace N (point 1 (octantCube v o)) =
      (-(sideSgn (o.side q) / N)) • EuclideanSpace.single (axisIndex q) (1 : ℝ) := by
  ext i
  obtain ⟨r, rfl⟩ : ∃ r, axisIndex r = i := by
    fin_cases i
    exacts [⟨.xz, rfl⟩, ⟨.yz, rfl⟩, ⟨.xy, rfl⟩]
  rw [PiLp.sub_apply, latticeSpace_point_apply, latticeSpace_point_apply, normalCoord_octantCube,
    normalCoord_octantCube, PiLp.smul_apply]
  by_cases hr : r = q
  · subst hr
    rw [Octant.side_flip_self]
    cases o.side r <;> simp [sideSgn] <;> ring
  · rw [Octant.side_flip_of_ne _ hr]
    cases r <;> cases q <;> first | exact absurd rfl hr | simp [axisIndex]

/-- **Margins of a sampled set.**  A smooth height positive beyond a radius has, on every fine
enough mesh, a two-sided set in a fixed ball near which it is at most `η`, near whose complement
at least `-η`, and against whose boundary squares it falls at most at the rate `η`. -/
theorem exists_sampled_margins {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) {R : ℝ}
    (hpos : ∀ y, R ≤ ‖y‖ → 0 < f y) {η : ℝ} (hη : 0 < η) :
    ∃ N₀, ∀ N : ℕ, N₀ ≤ N → 0 < N ∧ ∃ P : Finset Vertex, IsTwoSided P ∧
      ∀ y v, (∀ q, |y (axisIndex q) * (N : ℝ) - normalCoord q v| ≤ 1) →
        (∀ o, octantCube v o ∈ P → f y ≤ η ∧ ‖y‖ ≤ 3 * (|R| + 1) + 5) ∧
        (∀ o, octantCube v o ∉ P → -η ≤ f y) ∧
        ∀ o q, octantCube v o ∈ P → IsExposed (↑(outerFaces P) : Set Square) v o q →
          sideSgn (o.side q) * fderiv ℝ f y (EuclideanSpace.single (axisIndex q) 1) ≤ η := by
  set ρ := 3 * (|R| + 1) + 20
  have hfd : Differentiable ℝ f := hf.differentiable (by simp)
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff_le.1
    ((isCompact_closedBall (0 : Space) ρ).uniformContinuousOn_of_continuous
      ((hf.continuous.prodMk (continuous_axisGradient hf)).continuousOn)) (η / 2) (half_pos hη)
  obtain ⟨N₁, hN₁⟩ := exists_sampled_isTwoSided hf hpos (half_pos hη)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max (10 / δ) 10)
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  have hN' : (max (10 / δ) 10 : ℝ) < N :=
    hN₂.trans_le (by exact_mod_cast (le_max_right _ _).trans hN)
  have hN10 : (10 : ℝ) < N := (le_max_right _ _).trans_lt hN'
  have hN0 : 0 < N := (Nat.cast_pos (α := ℝ)).1 ((by norm_num : (0 : ℝ) < 10).trans hN10)
  obtain ⟨P, hP, hin, hout, hdiff⟩ := hN₁ N ((le_max_left _ _).trans hN)
  refine ⟨hN0, P, hP, fun y v hv => ?_⟩
  have hsmall : 10 / (N : ℝ) ≤ 1 ∧ 10 / (N : ℝ) ≤ δ := by
    refine ⟨(div_le_one (by positivity)).2 hN10.le, ?_⟩
    rw [div_le_iff₀ (by positivity), ← div_le_iff₀' hδ]
    exact (le_max_left _ _).trans hN'.le
  have h5 : (5 : ℝ) / N ≤ 10 / N := by gcongr; norm_num
  set x := fun o => latticeSpace N (point 1 (octantCube v o))
  have hd : ∀ o, ‖y - x o‖ ≤ 5 / N := norm_sub_latticeSpace_point_le hN0 hv
  have hin' : ∀ o, octantCube v o ∈ P → ‖y‖ ≤ 3 * (|R| + 1) + 5 := fun o ho => by
    have h₁ := norm_le_norm_add_norm_sub' y (x o)
    have h₂ := (hin _ ho).2
    linarith [hd o]
  have hclose : ∀ z z', ‖z‖ ≤ ρ → ‖z'‖ ≤ ρ → ‖z - z'‖ ≤ 10 / N →
      |f z - f z'| ≤ η / 2 ∧ ∀ q, |axisGradient f z q - axisGradient f z' q| ≤ η / 2 := fun z z' hz
          hz' hzz => by
    have h := huc z (mem_closedBall_zero_iff.2 hz) z' (mem_closedBall_zero_iff.2 hz')
      (by rw [dist_eq_norm]; exact hzz.trans hsmall.2)
    rw [Prod.dist_eq, max_le_iff, dist_pi_le_iff (half_pos hη).le] at h
    exact ⟨h.1, h.2⟩
  have hρ : 3 * (|R| + 1) + 20 = ρ := rfl
  refine ⟨fun o ho => ⟨?_, hin' o ho⟩, fun o ho => ?_, fun o q ho he => ?_⟩
  · have hxo : ‖x o‖ ≤ ρ := by linarith [(hin _ ho).2]
    have := (abs_le.1 (hclose y (x o) (by linarith [hin' o ho]) hxo (by linarith [hd o])).1).2
    linarith [(hin _ ho).1]
  · by_cases hy : ‖y‖ ≤ ρ - 1
    · have hxo : ‖x o‖ ≤ ρ := by
        linarith [norm_le_norm_add_norm_sub' (x o) y, norm_sub_rev y (x o), hd o]
      have := (abs_le.1 (hclose y (x o) (by linarith) hxo (by linarith [hd o])).1).1
      linarith [hout _ ho]
    · linarith [hpos y (by linarith [le_abs_self R, abs_nonneg R])]
  · have hnot : octantCube v (o.flip q) ∉ P := by
      rw [mem_iff_of_isExposed he]
      exact not_not.2 ho
    have hstep : x (o.flip q) - x o =
        (-(sideSgn (o.side q) / N)) • EuclideanSpace.single (axisIndex q) (1 : ℝ) :=
      point_flip_sub_point v o q
    have hone : ‖point 1 (octantCube v (o.flip q)) - point 1 (octantCube v o)‖ ≤ 1 :=
      Sampling.norm_point_sub_le zero_le_one (hasCorner_octantCube v o)
        (hasCorner_octantCube v (o.flip q))
    -- the slope somewhere between the centres
    set e : Space := x (o.flip q) - x o
    have hder : ∀ t : ℝ, HasDerivAt (fun t : ℝ => f (x o + t • e))
        (fderiv ℝ f (x o + t • e) e) t := fun t =>
      (hfd _).hasFDerivAt.comp_hasDerivAt t
        (by simpa using ((hasDerivAt_id' t).smul_const e).const_add (x o))
    obtain ⟨t, ht, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => f (x o + t • e)) _
      zero_lt_one (fun t _ => (hder t).continuousAt.continuousWithinAt) fun t _ => hder t
    simp only [one_smul, zero_smul, add_zero, sub_zero, div_one,
      show x o + e = x (o.flip q) from add_sub_cancel _ _] at hslope
    have hfall := hdiff _ ho _ hnot hone
    rw [← hslope, show fderiv ℝ f (x o + t • e) e = -(sideSgn (o.side q) / N) *
        fderiv ℝ f (x o + t • e) (EuclideanSpace.single (axisIndex q) 1) from
      (congrArg (fderiv ℝ f (x o + t • e)) hstep).trans (map_smul _ _ _)] at hfall
    have hup : sideSgn (o.side q) *
        fderiv ℝ f (x o + t • e) (EuclideanSpace.single (axisIndex q) 1) ≤ η / 2 := by
      have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
      field_simp at hfall
      linarith
    have he' : ‖t • e‖ ≤ 1 / N := by
      rw [norm_smul, hstep, norm_smul, PiLp.norm_single, norm_neg, norm_div, Real.norm_natCast,
        Real.norm_of_nonneg ht.1.le, norm_one, mul_one]
      have : ‖sideSgn (o.side q)‖ = 1 := by cases o.side q <;> simp [sideSgn]
      rw [this]
      exact mul_le_of_le_one_left (by positivity) ht.2.le
    have h6 : (1 : ℝ) / N ≤ 5 / N := by gcongr; norm_num
    have h10 : (10 : ℝ) / N = 5 / N + 5 / N := by ring
    have hxo := (hin _ ho).2
    have hzy : ‖y - (x o + t • e)‖ ≤ 10 / N := by
      rw [← sub_sub]
      exact (norm_sub_le _ _).trans (by linarith [hd o])
    have hz : ‖x o + t • e‖ ≤ ρ := (norm_add_le _ _).trans (by linarith)
    have hc := abs_le.1 ((hclose y _ (by linarith [hin' o ho]) hz hzy).2 (axisIndex q))
    simp only [axisGradient] at hc
    rcases hs : o.side q <;> simp [sideSgn, hs] at hup ⊢ <;> linarith [hc.1, hc.2]

end FloerLinks.Lattice

end
