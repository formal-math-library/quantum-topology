/-
A function on a ball of space with one maximum and a pair of saddles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.AtPoint

/-!
# Caps with a pair of saddles

The function `t - ‖y‖ ^ 2` on three-dimensional space has one critical point.  A birth of a pair of
critical points of the indices one and two at a regular point gives a Morse function that is
equal to it far out, has its only maximum at the origin and has two saddles besides.

## Main definitions

* `FurtherProofs.BorderedSphere.IsPairCap`: such a function, with a field that raises it.

## Main results

* `FurtherProofs.BorderedSphere.exists_isPairCap`: it exists.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Canon HandleCalculus HandleCalculus.BirthModel

noncomputable section

namespace FurtherProofs.BorderedSphere

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {G G' : M → ℝ} {a c : ℝ} {ψ : OpenPartialHomeomorph M (Space 2)}

/-- Coordinates in which the model with a birth is a sum of squares with signs near `(u, 0)`. -/
def squareCoords (a u : ℝ) (p : E3) : E3 :=
  WithLp.toLp 2 (Fin.cons ((p 0 - u) * √(a * (u * p 0 + 2) / 3)) fun k : Fin 2 => √a * p k.succ)

/-- The set where they are smooth and the model has its form. -/
def squareDomain (u : ℝ) : Set E3 :=
  {p | ‖p‖ ^ 2 < 1024 ∧ 0 < u * p 0 + 2}

/-- This set is open. -/
theorem isOpen_squareDomain (u : ℝ) : IsOpen (squareDomain u) := by
  have h1 : IsOpen {p : E3 | ‖p‖ ^ 2 < 1024} := isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {p : E3 | 0 < u * p 0 + 2} := isOpen_lt continuous_const (by fun_prop)
  exact h1.inter h2

/-- The coordinates are smooth. -/
theorem contDiffOn_squareCoords (ha : 0 < a) (u : ℝ) :
    ContDiffOn ℝ ∞ (squareCoords a u) (squareDomain u) := by
  refine contDiffOn_euclidean.2 fun l => ?_
  refine Fin.cases ?_ (fun k => ?_) l
  · simp only [squareCoords, Fin.cons_zero]
    refine ContDiffOn.mul (by fun_prop) (ContDiffOn.sqrt (by fun_prop) fun p hp => ?_)
    have := hp.2
    positivity
  · simp only [squareCoords, Fin.cons_succ]
    fun_prop

/-- Their derivative at the point `(u, 0)` is a multiple of the identity. -/
theorem hasFDerivAt_squareCoords (ha : 0 < a) {u : ℝ} (hu : u ^ 2 = 1) :
    HasFDerivAt (squareCoords a u) (√a • ContinuousLinearMap.id ℝ E3) (axisPoint 2 u) := by
  have hpos : a * (u * axisPoint 2 u 0 + 2) / 3 = a := by
    rw [axisPoint_apply_zero]
    linear_combination a / 3 * hu
  refine hasFDerivWithinAt_univ.1
    (hasFDerivWithinAt_euclidean.2 fun l => hasFDerivWithinAt_univ.2 ?_)
  refine Fin.cases ?_ (fun k => ?_) l
  · have h0 : HasFDerivAt (fun p : E3 => p 0 - u) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) :
        E3 →L[ℝ] ℝ) (axisPoint 2 u) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.sub_const u
    have h1 : DifferentiableAt ℝ (fun p : E3 => √(a * (u * p 0 + 2) / 3)) (axisPoint 2 u) :=
      DifferentiableAt.sqrt (by fun_prop) (by rw [hpos]; exact ha.ne')
    refine (h0.mul h1.hasFDerivAt).congr_fderiv ?_
    rw [hpos, axisPoint_apply_zero, sub_self, zero_smul, zero_add]
    ext v
    simp
  · refine (((EuclideanSpace.proj (𝕜 := ℝ) k.succ : E3 →L[ℝ] ℝ).hasFDerivAt).const_mul
      √a).congr_fderiv ?_
    ext v
    simp

/-- The model with a birth in these coordinates. -/
theorem height_eq_squareCoords (ha : 0 < a) {u : ℝ} (hu : u ^ 2 = 1) {p : E3}
    (hp : p ∈ squareDomain u) :
    a * height (morseSign 1) 0 p = a * height (morseSign 1) 0 (axisPoint 2 u) +
      ∑ l, (Fin.cons u (morseSign 1) : Fin 3 → ℝ) l * squareCoords a u p l ^ 2 := by
  have hn : ‖axisPoint 2 u‖ ^ 2 ≤ 1024 := by
    rw [norm_sq_eq]
    simp [transSq, hu]
  have hs : √(a * (u * p 0 + 2) / 3) ^ 2 = a * (u * p 0 + 2) / 3 :=
    Real.sq_sqrt (by have := hp.2; positivity)
  have hs' : √a ^ 2 = a := Real.sq_sqrt ha.le
  simp only [height, coeff, cutoff_eq_one hp.1.le, cutoff_eq_one hn, Fin.sum_univ_succ,
    squareCoords, Fin.cons_zero, Fin.cons_succ, mul_pow, hs, hs', transForm, axisPoint_apply_zero,
    axisPoint_apply_succ]
  simp
  linear_combination (-(a / 3) * (3 * u + p 0 ^ 3 - 2 * u * p 0 ^ 2 + (u ^ 2 - 3) * p 0)) * hu

/-- The signs at `(u, 0)` sorted. -/
theorem exists_perm_cons {u : ℝ} {i : ℕ} (hu : u = 1 ∧ i = 1 ∨ u = -1 ∧ i = 2) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ l,
      (Fin.cons u (morseSign 1) : Fin 3 → ℝ) (σ l) = morseSign i l := by
  rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨Equiv.swap 0 1, fun l => by fin_cases l <;> simp [morseSign]; rfl⟩
  · exact ⟨1, fun l => by fin_cases l <;> simp [morseSign]; rfl⟩

/-- **Morse charts at the new points** of a birth of a pair of the indices one and two. -/
theorem exists_isMorseChart_axisPoint (hb : IsBirth (n := 2) G G' 1 a c ψ) {u : ℝ} {i : ℕ}
    (hu : u = 1 ∧ i = 1 ∨ u = -1 ∧ i = 2) :
    ∃ φ, IsMorseChart (n := 3) G' (ψ.symm (axisPoint 2 u)) i φ ∧ φ.source ⊆ ψ.source := by
  have hu2 : u ^ 2 = 1 := by rcases hu with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have ha := hb.scale_pos
  have hn : ‖axisPoint 2 u‖ ^ 2 = 1 := by
    rw [norm_sq_eq]
    simp [transSq, hu2]
  have hmem : axisPoint 2 u ∈ squareDomain u := ⟨by rw [hn]; norm_num, by
    rw [axisPoint_apply_zero]; nlinarith⟩
  have ht := hb.axisPoint_mem_target hu2
  let A : E3 ≃L[ℝ] E3 := ContinuousLinearEquiv.smulLeft (Units.mk0 √a (Real.sqrt_ne_zero'.2 ha))
  obtain ⟨Γ, hpΓ, hΓV, hΓF, hΓ, hΓs⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn
    (isOpen_squareDomain u) hmem (contDiffOn_squareCoords ha u) (A := A)
    ((hasFDerivAt_squareCoords ha hu2).congr_fderiv (by ext v; simp [A, Units.smul_def]))
  obtain ⟨σ, hσ⟩ := exists_perm_cons hu
  set L : E3 ≃L[ℝ] E3 :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm).toContinuousLinearEquiv
  have hL : ∀ (v : E3) l, L v l = v (σ l) := fun v l => by
    simp [L, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  have hatlas := hb.mem_atlas
  refine ⟨(ψ.trans Γ).transHomeomorph L.toHomeomorph, ⟨?_, ⟨ψ.map_target ht, ?_⟩, ?_, ?_⟩,
    fun x hx => hx.1⟩
  · refine transHomeomorph_mem_maximalAtlas_of_contDiff
      (OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_) L.toHomeomorph L.contDiff
      L.symm.contDiff
    · exact hΓ.contMDiffOn.comp ((contMDiffOn_of_mem_maximalAtlas hatlas).mono fun z hz => hz.1)
        fun z hz => hz.2
    · exact (contMDiffOn_symm_of_mem_maximalAtlas hatlas).comp
        (hΓs.contMDiffOn.mono fun z hz => hz.1) fun z hz => hz.2
  · show ψ (ψ.symm _) ∈ Γ.source
    rwa [ψ.right_inv ht]
  · show L (Γ (ψ (ψ.symm _))) = 0
    have h0 : squareCoords a u (axisPoint 2 u) = 0 := by
      ext l
      refine Fin.cases ?_ (fun k => ?_) l <;> simp [squareCoords]
    rw [ψ.right_inv ht, hΓF, h0, map_zero]
  · intro x hx
    have hx2 : ψ x ∈ squareDomain u := hΓV hx.2
    rw [hb.eq_height x hx.1, hb.eq_height _ (ψ.map_target ht), ψ.right_inv ht,
      height_eq_squareCoords ha hu2 hx2, add_right_comm, ← Equiv.sum_comp σ]
    refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
    rw [hσ]
    show _ = morseSign i l * L (Γ (ψ x)) l ^ 2
    rw [hL, hΓF]

/-- A cap with a pair of saddles: a function which is `t - ‖y‖ ^ 2` near and outside the sphere of
radius `r`, has its maximum at the origin and two more critical points, with a field. -/
structure IsPairCap (r t : ℝ) (F : E3 → ℝ) (V : E3 → E3) (low high : ℝ) : Prop where
  /-- The function is a Morse function. -/
  isMorse : IsMorseFunction (𝓡 3) F
  /-- The field raises it. -/
  isGradientLike : IsGradientLike (n := 3) F V
  /-- The function and the field are radial far out. -/
  eq_of_le : ∀ y, 3 * r / 4 ≤ ‖y‖ → F y = t - ‖y‖ ^ 2 ∧ V y = -y
  /-- The value at the origin. -/
  zero : F 0 = t
  /-- The other values. -/
  mem_Ioo : ∀ y, y ≠ 0 → ‖y‖ < r → F y ∈ Ioo (t - r ^ 2) t
  /-- The critical values. -/
  values : t - r ^ 2 < low ∧ low < high ∧ high < t
  /-- The critical points. -/
  critical : ∀ y, IsCriticalPoint (𝓡 3) F y → (y = 0 ∧ HasMorseIndex 3 F y 3) ∨
    (F y = low ∧ HasMorseIndex 3 F y 1) ∨ (F y = high ∧ HasMorseIndex 3 F y 2)
  /-- There is a saddle. -/
  exists_saddle : ∃ y, ‖y‖ < r ∧ IsCriticalPoint (𝓡 3) F y ∧ F y = low

/-- The radial function has a Morse chart at the origin. -/
theorem isMorseChart_sub_norm_sq (t : ℝ) :
    IsMorseChart (n := 3) (fun y : E3 => t - ‖y‖ ^ 2) 0 3 (OpenPartialHomeomorph.refl E3) := by
  have h := IsManifold.chart_mem_maximalAtlas (I := 𝓡 3) (n := ∞) (0 : E3)
  rw [chartAt_self_eq] at h
  refine ⟨h, trivial, rfl, fun x _ => ?_⟩
  simp [EuclideanSpace.norm_sq_eq, morseSign, sub_eq_add_neg]

/-- The origin is its only critical point. -/
theorem eq_zero_of_isCriticalPoint {t : ℝ} {y : E3}
    (h : IsCriticalPoint (𝓡 3) (fun y : E3 => t - ‖y‖ ^ 2) y) : y = 0 := by
  have h1 : fderiv ℝ (fun y : E3 => t - ‖y‖ ^ 2) y = -(2 • innerSL ℝ y) :=
    ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_sub t).fderiv
  have h2 : (-(2 • innerSL ℝ y)) y = (0 : ℝ) :=
    DFunLike.congr_fun (h1.symm.trans (mfderiv_eq_fderiv.symm.trans h.2)) y
  simpa using h2

/-- The radial function is a Morse function. -/
theorem isMorseFunction_sub_norm_sq (t : ℝ) :
    IsMorseFunction (𝓡 3) fun y : E3 => t - ‖y‖ ^ 2 := by
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y : E3 => t - ‖y‖ ^ 2 :=
    (contDiff_const.sub (contDiff_norm_sq ℝ)).contMDiff
  refine ⟨hs, fun x hx => ?_⟩
  rw [eq_zero_of_isCriticalPoint hx]
  exact (isMorseChart_sub_norm_sq t).isNondegenerateCriticalPoint
    (hs.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))

/-- **Caps with a pair of saddles exist.** -/
theorem exists_isPairCap {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ∃ F V low high, IsPairCap r t F V low high := by
  set G₀ : E3 → ℝ := fun y => t - ‖y‖ ^ 2 with hG₀
  set x₀ : E3 := EuclideanSpace.single 0 (r / 2)
  set U := ball x₀ (r / 4)
  have hx₀ : ‖x₀‖ = r / 2 := by simp [x₀, abs_of_pos hr]
  have hU : ∀ y ∈ U, r / 4 < ‖y‖ ∧ ‖y‖ < 3 * r / 4 := fun y hy => by
    have h1 := abs_le.1 (abs_norm_sub_norm_le y x₀)
    have h2 : ‖y - x₀‖ < r / 4 := mem_ball_iff_norm.1 hy
    constructor <;> linarith
  have hreg : ¬IsCriticalPoint (𝓡 3) G₀ x₀ := fun h => by
    have := eq_zero_of_isCriticalPoint h
    simp [this] at hx₀
    linarith
  obtain ⟨a, ψ, F, hb, hF, hsub, hxψ⟩ := exists_isBirth_of_not_isCriticalPoint (n := 2)
    (isMorseFunction_sub_norm_sq t) hreg
    (isOpen_ball.mem_nhds (mem_ball_self (by linarith)) : U ∈ 𝓝 x₀) (j := 1) (by norm_num)
  have ha := hb.scale_pos
  have hFs := hF.1
  -- the scale is small
  have hscale : a * 699000 < r ^ 2 := by
    have ht : axisPoint 2 128 ∈ ψ.target := hb.closedBall_subset (by simp [axisPoint])
    have h1 := hb.eq_flat _ (ψ.map_target ht)
    have h2 := (hU _ (hsub (ψ.map_target ht))).1
    rw [ψ.right_inv ht] at h1
    simp only [flat, transForm, axisPoint_apply_zero, axisPoint_apply_succ, hx₀] at h1
    norm_num at h1
    nlinarith
  have hdiff : ∀ y ∈ ψ.source, |F y - G₀ y| ≤ 92 * a := fun y hy => by
    have h0 : F y - G₀ y = -(2 * cutoff (ψ y) * ψ y 0) * a := by
      rw [hb.eq_height y hy, show G₀ y = _ from hb.eq_flat y hy]
      simp only [height, flat, coeff]
      ring
    rw [h0, abs_mul, abs_of_pos ha]
    refine mul_le_mul_of_nonneg_right ?_ ha.le
    rcases le_or_gt 2048 (‖ψ y‖ ^ 2) with h | h
    · simp [cutoff_eq_zero h]
    · have h1 : |ψ y 0| ≤ 46 := by
        have := PiLp.norm_apply_le (ψ y) 0
        rw [Real.norm_eq_abs] at this
        nlinarith [norm_nonneg (ψ y)]
      obtain ⟨h2, h3⟩ := cutoff_mem_Icc (ψ y)
      rw [abs_neg, abs_mul, abs_of_nonneg (by positivity)]
      nlinarith [abs_nonneg (ψ y 0)]
  -- the critical points
  have hev : ∀ y ∉ U, F =ᶠ[𝓝 y] G₀ := fun y hy => hb.eventuallyEq_of_notMem fun h => hy (hsub h)
  have h0U : (0 : E3) ∉ U := fun h => by
    have := (hU 0 h).1
    rw [norm_zero] at this
    linarith
  have hcrit : ∀ y, IsCriticalPoint (𝓡 3) F y → y = 0 ∨
      (∃ u i, (u = 1 ∧ i = 1 ∨ u = -1 ∧ i = 2) ∧ y = ψ.symm (axisPoint 2 u)) := fun y hy => by
    rcases hb.eq_or_of_isCriticalPoint hFs hy with h | h | ⟨-, -, h⟩
    · exact .inr ⟨1, 1, .inl ⟨rfl, rfl⟩, h⟩
    · exact .inr ⟨-1, 2, .inr ⟨rfl, rfl⟩, h⟩
    · exact .inl (eq_zero_of_isCriticalPoint h)
  have hfin : {y | IsCriticalPoint (𝓡 3) F y}.Finite := by
    refine (Set.toFinite {0, ψ.symm (axisPoint 2 1), ψ.symm (axisPoint 2 (-1))}).subset
      fun y hy => ?_
    rcases hcrit y hy with h | ⟨u, i, ⟨rfl, -⟩ | ⟨rfl, -⟩, h⟩
    exacts [.inl h, .inr (.inl h), .inr (.inr h)]
  -- the field
  obtain ⟨V, hV, hVU⟩ : ∃ V, IsGradientLike (n := 3) F V ∧ ∀ x, x ∉ U → V x = -x := by
    refine exists_isGradientLike_mem_of_finite hF hfin
      (fun x => {v | x ∉ U → (show E3 from v) = -x}) (fun x v hv w hw s t _ _ hst hx => ?_)
      (fun p hp => ?_) fun x hx => ?_
    · show s • (show E3 from v) + t • (show E3 from w) = -x
      rw [hv hx, hw hx, ← add_smul, hst, one_smul]
    · rcases hcrit p hp with rfl | ⟨u, i, hu, rfl⟩
      · refine ⟨3, _, (isMorseChart_sub_norm_sq t).restr isOpen_ball
          (mem_ball_self (show 0 < r / 4 by linarith)) fun x hx => (hev x fun h => ?_).eq_of_nhds,
          fun x hx v hv _ => ?_⟩
        · linarith [(hU x h).1, mem_ball_zero_iff.1 hx]
        · have h1 : differential (𝓡 3) (𝓡 3) (id : E3 → E3) x v = _ := hv
          rw [show differential (𝓡 3) (𝓡 3) (id : E3 → E3) x = _ from mfderiv_id] at h1
          refine Eq.trans (show (show E3 from v) = _ from h1) (PiLp.ext fun l => ?_)
          simp [morseSign]
      · obtain ⟨φ, hφ, hφs⟩ := exists_isMorseChart_axisPoint hb hu
        exact ⟨i, φ, hφ, fun x hx v _ hxU => absurd (hsub (hφs hx)) hxU⟩
    · by_cases hxU : x ∈ U
      · obtain ⟨W, hW, V, hV, hpos⟩ := exists_local_field_pos hFs hx
        exact ⟨W ∩ U, inter_mem hW (isOpen_ball.mem_nhds hxU), V, hV.mono inter_subset_left,
          fun y hy => ⟨hpos y hy.1, fun h => absurd hy.2 h⟩⟩
      · have hx0 : x ≠ 0 := fun h => hx ((isCriticalPoint_iff_of_eventuallyEq (hev x hxU)).2 (by
          rw [h]
          exact ((isMorseChart_sub_norm_sq t).isNondegenerateCriticalPoint
            ((isMorseFunction_sub_norm_sq t).1.contMDiffAt.of_le
              (WithTop.coe_le_coe.2 le_top))).2.2.1))
        refine ⟨{y | F =ᶠ[𝓝 y] G₀} ∩ {0}ᶜ, inter_mem (hev x hxU).eventually_nhds
          (isOpen_compl_singleton.mem_nhds hx0), fun y => (-y : E3), fun y _ =>
          contMDiffWithinAt_vectorSpace_iff_contDiffWithinAt.2 contDiff_neg.contDiffWithinAt,
          fun y hy => ⟨?_, fun _ => rfl⟩⟩
        have h1 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F y = fderiv ℝ G₀ y :=
          (Filter.EventuallyEq.mfderiv_eq hy.1).trans mfderiv_eq_fderiv
        have h2 : fderiv ℝ G₀ y = -(2 • innerSL ℝ y) :=
          ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_sub t).fderiv
        have h3 := norm_pos_iff.2 (show y ≠ 0 from hy.2)
        have h4 : (0 : ℝ) < (-(2 • innerSL ℝ y)) (-y) := by
          simp
          positivity
        exact lt_of_lt_of_eq h4 (DFunLike.congr_fun (h1.trans h2) (-y)).symm
  have hvalue : ∀ u : ℝ, u ^ 2 = 1 →
      F (ψ.symm (axisPoint 2 u)) = t - 2 / 3 * u * a - r ^ 2 / 4 := fun u hu => by
    have hn : ‖axisPoint 2 u‖ ^ 2 ≤ 1024 := by
      rw [norm_sq_eq]
      simp [transSq, hu]
    have ht := hb.axisPoint_mem_target hu
    rw [hb.eq_height _ (ψ.map_target ht), ψ.right_inv ht, hx₀]
    simp [height, coeff, cutoff_eq_one hn, transForm]
    linear_combination (a * u / 3) * hu
  have hindex : ∀ u i, (u = 1 ∧ i = 1 ∨ u = -1 ∧ i = 2) →
      HasMorseIndex 3 F (ψ.symm (axisPoint 2 u)) i := fun u i hu =>
    let ⟨φ, hφ, _⟩ := exists_isMorseChart_axisPoint hb hu
    ⟨by rcases hu with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num, φ, hφ⟩
  have hF0 : F 0 = t := by rw [(hev 0 h0U).eq_of_nhds]; simp [G₀]
  refine ⟨F, V, t - 2 / 3 * a - r ^ 2 / 4, t + 2 / 3 * a - r ^ 2 / 4, hF, hV, fun y hy => ?_, hF0,
    fun y hy0 hy => ?_, ⟨by nlinarith, by linarith, by nlinarith⟩, fun y hy => ?_,
    ψ.symm (axisPoint 2 1), ?_, ?_, ?_⟩
  · have hyU : y ∉ U := fun h => (hU y h).2.not_ge hy
    exact ⟨(hev y hyU).eq_of_nhds, hVU y hyU⟩
  · have hy1 := norm_pos_iff.2 hy0
    by_cases hys : y ∈ ψ.source
    · obtain ⟨h1, h2⟩ := hU y (hsub hys)
      obtain ⟨h3, h4⟩ := abs_le.1 (hdiff y hys)
      simp only [G₀] at h3 h4
      constructor <;> nlinarith
    · rw [(hb.eventuallyEq_of_notMem hys).eq_of_nhds]
      constructor <;> nlinarith
  · rcases hcrit y hy with rfl | ⟨u, i, hu, rfl⟩
    · exact .inl ⟨rfl, by norm_num, _, (isMorseChart_sub_norm_sq t).restr isOpen_ball
        (mem_ball_self (show 0 < r / 4 by linarith)) fun x hx => (hev x fun h => by
          linarith [(hU x h).1, mem_ball_zero_iff.1 hx]).eq_of_nhds⟩
    · have hi := hindex u i hu
      rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr (.inl ⟨by rw [hvalue 1 (one_pow 2)]; ring, hi⟩)
      · exact .inr (.inr ⟨by rw [hvalue (-1) (by norm_num)]; ring, hi⟩)
  · linarith [(hU _ (hsub (ψ.map_target (hb.axisPoint_mem_target (one_pow 2))))).2]
  · exact (hb.isCriticalPoint_iff hFs (ψ.map_target (hb.axisPoint_mem_target (one_pow 2)))).2
      (.inl (ψ.right_inv (hb.axisPoint_mem_target (one_pow 2))))
  · rw [hvalue 1 (one_pow 2)]
    ring

end FurtherProofs.BorderedSphere
