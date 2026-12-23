/-
Generic representatives of the free classes of a planar surface.
-/
import Canon.Lemmas.Goldman.Loops.GenericFamily
import Canon.Lemmas.Goldman.Loops.TransverseFamily
import Canon.Lemmas.GoldmanTuraev.FigureEight
import Canon.Lemmas.GoldmanTuraev.Geometry.Interior
import Canon.Lemmas.GoldmanTuraev.Geometry.SmallGeneric
import Canon.Lemmas.GoldmanTuraev.RotationNumber

/-!
# Representatives of free classes

Every free class of a planar surface has a generic immersion of rotation number `0` in the
interior: a smooth representative is corrugated by a fast small figure eight, whose velocity turns
`0` times and outweighs that of the representative, and then moved into general position by a
`C¹` small change.  Any two classes have a generic pair.

## Main results

* `GoldmanTuraev.exists_isGenericImmersion_hasRotationNumberZero`.
* `GoldmanTuraev.exists_isGenericPair_interiorClass`.
-/

open scoped Manifold ContDiff Real
open Set Metric
open Diagram (planeDet)

noncomputable section

namespace GoldmanTuraev

variable {n : ℕ} {P : PlanarSurface n}

/-- A plane curve without a vertical upward velocity has a continuous angle of velocity. -/
theorem exists_periodic_angle {V : ℝ → EuclideanSpace ℝ (Fin 2)} (hV : Continuous V)
    (hper : Function.Periodic V 1) (h : ∀ t, V t 0 = 0 → V t 1 < 0) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ Function.Periodic φ 1 ∧
      ∀ t, ∃ r : ℝ, 0 < r ∧ V t = r • !₂[Real.cos (φ t), Real.sin (φ t)] := by
  let w : ℝ → ℂ := fun t => Complex.equivRealProdCLM.symm (-(V t 1), V t 0)
  have hre : ∀ t, (w t).re = -(V t 1) := fun t => by simp [w]
  have him : ∀ t, (w t).im = V t 0 := fun t => by simp [w]
  have hslit : ∀ t, w t ∈ Complex.slitPlane := fun t => by
    rw [Complex.mem_slitPlane_iff, hre, him, neg_pos]
    rcases eq_or_ne (V t 0) 0 with h0 | h0
    · exact .inl (h t h0)
    · exact .inr h0
  refine ⟨fun t => Complex.arg (w t) - π / 2, ?_, fun t => by simp only [w, hper t], fun t => ?_⟩
  · refine Continuous.sub (continuous_iff_continuousAt.2 fun t =>
      (Complex.continuousAt_arg (hslit t)).comp (Continuous.continuousAt ?_)) continuous_const
    fun_prop
  · refine ⟨‖w t‖, norm_pos_iff.2 (Complex.slitPlane_ne_zero (hslit t)), ?_⟩
    ext i
    fin_cases i
    · simp only [PiLp.smul_apply, smul_eq_mul]
      simp [Real.cos_sub_pi_div_two, Complex.norm_mul_sin_arg, him]
    · simp only [PiLp.smul_apply, smul_eq_mul]
      simp [Real.sin_sub_pi_div_two, Complex.norm_mul_cos_arg, hre]

/-- The fast small figure eight. -/
def wiggle (A : ℝ) (N : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (A / N) • !₂[Real.sin (2 * π * N * t), Real.sin (2 * π * N * t) * Real.cos (2 * π * N * t)]

/-- The wiggle has period one. -/
theorem periodic_wiggle (A : ℝ) (N : ℕ) : Function.Periodic (wiggle A N) 1 := fun t => by
  simp only [wiggle, show 2 * π * N * (t + 1) = 2 * π * N * t + N * (2 * π) by ring,
    Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]

/-- The wiggle is small. -/
theorem norm_wiggle_le {A : ℝ} (hA : 0 ≤ A) (N : ℕ) (t : ℝ) : ‖wiggle A N t‖ ≤ A / N * 2 := by
  rw [wiggle, norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hA N.cast_nonneg)]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hA N.cast_nonneg)
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_iff]
  refine ⟨zero_le_two, ?_⟩
  simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [Real.sin_sq_add_cos_sq (2 * π * N * t), mul_le_mul_of_nonneg_left
    (Real.cos_sq_le_one (2 * π * N * t)) (sq_nonneg (Real.sin (2 * π * N * t)))]

/-- The velocity of the wiggle. -/
theorem hasDerivAt_wiggle (A : ℝ) {N : ℕ} (hN : N ≠ 0) (t : ℝ) :
    HasDerivAt (wiggle A N) ((2 * π * A) •
      !₂[Real.cos (2 * π * N * t),
        Real.cos (2 * π * N * t) ^ 2 - Real.sin (2 * π * N * t) ^ 2]) t := by
  set θ := 2 * π * N * t
  have hl : HasDerivAt (fun u : ℝ => 2 * π * N * u) (2 * π * N) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π * (N : ℝ))
  have hs := hl.sin
  have hc := hl.cos
  refine ((FigureEight.hasDerivAt_pair hs (hs.fun_mul hc)).const_smul (A / N : ℝ)).congr_deriv ?_
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  ext i
  fin_cases i
  · simp [θ]
    field_simp
  · simp [θ]
    field_simp
    ring

/-- The wiggle is smooth. -/
theorem contDiff_wiggle (A : ℝ) (N : ℕ) : ContDiff ℝ ∞ (wiggle A N) := by
  refine ContDiff.const_smul (A / N : ℝ) (contDiff_euclidean.2 fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- A velocity near the sped up one of the figure eight never points vertically upwards. -/
theorem apply_one_neg_of_near {A θ : ℝ} (hA : 0 < A) {v : EuclideanSpace ℝ (Fin 2)}
    (h : ‖v - (2 * π * A) • !₂[Real.cos θ, Real.cos θ ^ 2 - Real.sin θ ^ 2]‖ < A) (h0 : v 0 = 0) :
    v 1 < 0 := by
  have hπ := Real.pi_gt_three
  have a0 := (PiLp.norm_apply_le (v - (2 * π * A) •
    (!₂[Real.cos θ, Real.cos θ ^ 2 - Real.sin θ ^ 2] : EuclideanSpace ℝ (Fin 2))) 0).trans_lt h
  have a1 := (PiLp.norm_apply_le (v - (2 * π * A) •
    (!₂[Real.cos θ, Real.cos θ ^ 2 - Real.sin θ ^ 2] : EuclideanSpace ℝ (Fin 2))) 1).trans_lt h
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, Matrix.cons_val_zero,
    Matrix.cons_val_one, h0, zero_sub, abs_neg] at a0 a1
  rw [abs_lt] at a0 a1
  have hsc := Real.sin_sq_add_cos_sq θ
  have hA6 : 6 * A ≤ 2 * π * A := by nlinarith
  have hc : |Real.cos θ| < 1 / 6 := by
    rw [abs_lt]
    constructor <;> nlinarith
  have hc2 : Real.cos θ ^ 2 ≤ 1 / 36 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hc.le 2
    rw [sq_abs] at this
    linarith
  nlinarith

/-- A periodic plane curve in the interior as a closed curve. -/
def interiorCurve (c : ℝ → EuclideanSpace ℝ (Fin 2)) (hc : ContDiff ℝ ∞ c)
    (hper : Function.Periodic c 1) (hmem : ∀ t, c t ∈ P.openPart) :
    C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯ :=
  ⟨fun z => ⟨Goldman.closedCurveOf c hc.contMDiff hper z, by
      obtain ⟨t, rfl⟩ := Circle.exists_exp_two_pi_mul z
      rw [show Goldman.closedCurveOf c hc.contMDiff hper (Circle.exp (2 * π * t)) = c t from
        congrFun (Goldman.circleCurve_closedCurveOf c hc.contMDiff hper) t]
      exact hmem t⟩,
    FigureEight.contMDiff_corestrict (Goldman.closedCurveOf c hc.contMDiff hper).contMDiff⟩

section interiorCurve

variable {c : ℝ → EuclideanSpace ℝ (Fin 2)} {hc : ContDiff ℝ ∞ c} {hper : Function.Periodic c 1}
  {hmem : ∀ t, c t ∈ P.openPart}

/-- The points of the closed curve. -/
theorem coe_interiorCurve (t : ℝ) :
    (interiorCurve c hc hper hmem (Circle.exp (2 * π * t)) : EuclideanSpace ℝ (Fin 2)) = c t :=
  congrFun (Goldman.circleCurve_closedCurveOf c hc.contMDiff hper) t

/-- Its velocity is the scaled derivative. -/
theorem circleVelocity_interiorCurve (t : ℝ) :
    Goldman.circleVelocity (interiorCurve c hc hper hmem) (Circle.exp (2 * π * t)) =
      (2 * π)⁻¹ • deriv c t := by
  refine FigureEight.circleVelocity_eq ?_
  have e : (fun u : ℝ => (interiorCurve c hc hper hmem
      (Circle.exp (2 * π * t) * Circle.exp u) : EuclideanSpace ℝ (Fin 2))) =
      fun u => c (t + u * (2 * π)⁻¹) := funext fun u => by
    rw [← Circle.exp_add, show 2 * π * t + u = 2 * π * (t + u * (2 * π)⁻¹) by field_simp,
      coe_interiorCurve]
  rw [e]
  have h1 : HasDerivAt (fun u : ℝ => t + u * (2 * π)⁻¹) (2 * π)⁻¹ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (2 * π)⁻¹).const_add t
  exact HasDerivAt.scomp_of_eq 0 ((hc.differentiable (by simp)).differentiableAt.hasDerivAt) h1
    (by simp)

/-- A curve in general position gives a generic immersion. -/
theorem isGenericImmersion_interiorCurve (himm : ∀ t, deriv c t ≠ 0)
    (htrans : ∀ s t : ℝ, (¬∃ k : ℤ, t = s + k) → c s = c t →
      planeDet (deriv c s) (deriv c t) ≠ 0)
    (htriple : ∀ s t u : ℝ, (¬∃ k : ℤ, t = s + k) → (¬∃ k : ℤ, u = t + k) →
      (¬∃ k : ℤ, u = s + k) → c s = c t → c t ≠ c u) :
    IsGenericImmersion (interiorCurve c hc hper hmem) := by
  set α := interiorCurve c hc hper hmem
  have hvel : ∀ a : ℝ, Goldman.circleVelocity α (Circle.exp a) =
      (2 * π)⁻¹ • deriv c (a / (2 * π)) := fun a => by
    rw [← circleVelocity_interiorCurve (hc := hc) (hper := hper) (hmem := hmem)]
    congr 2
    field_simp
  have hne : ∀ a : ℝ, Goldman.circleVelocity α (Circle.exp a) ≠ 0 := fun a => by
    rw [hvel]
    exact smul_ne_zero (inv_ne_zero Real.two_pi_pos.ne') (himm _)
  have hnot : ∀ {s t : ℝ}, Circle.exp (2 * π * s) ≠ Circle.exp (2 * π * t) →
      ¬∃ k : ℤ, t = s + k := fun h => fun hk => h (Goldman.exp_two_pi_mul_eq_iff.2 hk)
  have hval : ∀ s t : ℝ, α (Circle.exp (2 * π * s)) = α (Circle.exp (2 * π * t)) → c s = c t :=
    fun s t h => by
      have h' := congrArg Subtype.val h
      rwa [coe_interiorCurve, coe_interiorCurve] at h'
  refine ⟨α.contMDiff, fun x => ?_, fun p => ?_, fun x y hxy hf => ?_⟩
  · obtain ⟨a, rfl⟩ := Circle.exp_surjective x
    exact (FigureEight.injective_mfderiv (hne a)).1
  · by_contra hp
    rw [not_le] at hp
    obtain ⟨T, hT, hT3⟩ := exists_subset_encard_eq (Order.add_one_le_of_lt hp)
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := encard_eq_three.1 (hT3.trans two_add_one_eq_three)
    obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul x
    obtain ⟨t, rfl⟩ := Circle.exists_exp_two_pi_mul y
    obtain ⟨u, rfl⟩ := Circle.exists_exp_two_pi_mul z
    have hs : α (Circle.exp (2 * π * s)) = p := hT (by simp)
    have ht : α (Circle.exp (2 * π * t)) = p := hT (by simp)
    have hu : α (Circle.exp (2 * π * u)) = p := hT (by simp)
    exact htriple s t u (hnot hxy) (hnot hyz) (hnot hxz) (hval s t (hs.trans ht.symm))
      (hval t u (ht.trans hu.symm))
  · obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul x
    obtain ⟨t, rfl⟩ := Circle.exists_exp_two_pi_mul y
    have hd := htrans s t (hnot hxy) (hval s t hf)
    have hmemb : ∀ r : ℝ, deriv c r ∈ LinearMap.range (show _ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡 1) (𝓡 2) α (Circle.exp (2 * π * r))).toLinearMap := fun r => by
      have h := Submodule.smul_mem _ (2 * π) (FigureEight.injective_mfderiv (hne (2 * π * r))).2
      rwa [circleVelocity_interiorCurve, smul_inv_smul₀ Real.two_pi_pos.ne'] at h
    refine eq_top_iff.2 fun v _ => ?_
    have hv : v = (planeDet v (deriv c t) / planeDet (deriv c s) (deriv c t)) • deriv c s +
        (planeDet (deriv c s) v / planeDet (deriv c s) (deriv c t)) • deriv c t := by
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]
      fin_cases i <;> simp [planeDet] <;> ring
    rw [hv]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.mem_sup_left (hmemb s)))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right (hmemb t)))

/-- A velocity without vertical upward value has rotation number `0`. -/
theorem hasRotationNumberZero_interiorCurve (h : ∀ t, deriv c t 0 = 0 → deriv c t 1 < 0) :
    HasRotationNumberZero (interiorCurve c hc hper hmem) := by
  obtain ⟨φ, hφc, hφp, hφ⟩ := exists_periodic_angle (hc.continuous_deriv (by simp))
    (Reidemeister.periodic_deriv hper) h
  refine hasRotationNumberZero_of_angle (φ := fun u => φ (u / (2 * π)))
    (hφc.comp (continuous_id.div_const _)) (fun u => ?_) fun u => ?_
  · simp only [add_div, div_self Real.two_pi_pos.ne']
    exact hφp _
  · obtain ⟨r, hr, hV⟩ := hφ (u / (2 * π))
    refine ⟨(2 * π)⁻¹ * r, mul_pos (inv_pos.2 Real.two_pi_pos) hr, ?_⟩
    rw [mul_smul, ← hV, ← circleVelocity_interiorCurve (hc := hc) (hper := hper) (hmem := hmem)]
    congr 2
    field_simp

end interiorCurve

/-- Free classes of the interior give free classes of the surface. -/
theorem interiorClass_congr {c c' : C(Circle, P.openPart)} (h : c.Homotopic c') :
    interiorClass c = interiorClass c' :=
  Quotient.sound ((ContinuousMap.Homotopic.refl P.inclusion).comp h)

/-- **A representative of rotation number zero.**  Every free class of the surface is that of a
generic immersion in the interior of rotation number `0`. -/
theorem exists_isGenericImmersion_hasRotationNumberZero (x : Goldman.FreeLoopClass P.carrier) :
    ∃ α : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯, IsGenericImmersion α ∧ HasRotationNumberZero α ∧
      interiorClass ⟨α, α.contMDiff.continuous⟩ = x := by
  obtain ⟨κ, rfl⟩ := exists_interiorClass_eq P x
  obtain ⟨γ, -, hγ⟩ := Goldman.exists_isDiagram_homotopic P.orientation fun _ : Fin 1 => κ
  rw [← interiorClass_congr (hγ 0)]
  set c₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t =>
    ((Goldman.circleCurve (γ 0) t : P.openPart) : EuclideanSpace ℝ (Fin 2))
  have hc₀ : ContDiff ℝ ∞ c₀ :=
    (contMDiff_subtype_val.comp (Goldman.contMDiff_circleCurve (γ 0))).contDiff
  have hper₀ : Function.Periodic c₀ 1 := fun t => by
    show ((γ 0) (Circle.exp (2 * π * (t + 1))) : EuclideanSpace ℝ (Fin 2)) = _
    rw [mul_add, mul_one, Circle.exp_add_two_pi]
    rfl
  -- room around the curve, and a bound of its velocity
  obtain ⟨δ, hδ, hthick⟩ := (hper₀.compact_of_continuous one_ne_zero hc₀.continuous
    ).exists_thickening_subset_open P.openPart.2 (range_subset_iff.2 fun _ => Subtype.coe_prop _)
  obtain ⟨M, hM⟩ := ((Reidemeister.periodic_deriv hper₀).compact_of_continuous one_ne_zero
    (hc₀.continuous_deriv (by simp))).isBounded.exists_norm_le
  set A := M + 1
  have hA : 0 < A := by
    have := (norm_nonneg (deriv c₀ 0)).trans (hM _ (mem_range_self 0))
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * A / δ)
  have hN0 : (0 : ℝ) < N := lt_trans (div_pos (by linarith) hδ) hN
  have hN' : N ≠ 0 := Nat.cast_ne_zero.1 hN0.ne'
  set σ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => c₀ t + wiggle A N t
  obtain ⟨c, hc, hper, hc0, hc1, himm, htrans, htriple⟩ :=
    exists_small_generic (σ := σ) (hc₀.add (contDiff_wiggle A N))
      (hper₀.add (periodic_wiggle A N)) (lt_min (half_pos hδ) one_pos)
  have hclose : ∀ t, dist (c t) (c₀ t) < δ := fun t => by
    have h1 : ‖wiggle A N t‖ ≤ δ / 2 := by
      refine (norm_wiggle_le hA.le N t).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ hN0]
      rw [div_lt_iff₀ hδ] at hN
      nlinarith
    have h2 : ‖c t - σ t‖ < δ / 2 := (hc0 t).trans_le (min_le_left _ _)
    rw [dist_eq_norm, show c t - c₀ t = (c t - σ t) + wiggle A N t by simp only [σ]; abel]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hseg : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, c₀ t + u • (c t - c₀ t) ∈ P.openPart := fun t u hu => by
    refine hthick (mem_thickening_iff.2 ⟨c₀ t, mem_range_self t, ?_⟩)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans_lt (dist_eq_norm (c t) _ ▸ hclose t)
  have hmem : ∀ t, c t ∈ P.openPart := fun t => by simpa using hseg t 1 (right_mem_Icc.2 zero_le_one)
  refine ⟨interiorCurve c hc hper hmem, isGenericImmersion_interiorCurve himm htrans htriple,
    hasRotationNumberZero_interiorCurve fun t => ?_, (interiorClass_congr ?_).symm⟩
  · refine apply_one_neg_of_near hA (θ := 2 * π * N * t) ?_
    have hσ : deriv σ t = deriv c₀ t + _ :=
      ((hc₀.differentiable (by simp)).differentiableAt.hasDerivAt.fun_add
        (hasDerivAt_wiggle A hN' t)).deriv
    rw [show deriv c t - (2 * π * A) • !₂[Real.cos (2 * π * N * t),
        Real.cos (2 * π * N * t) ^ 2 - Real.sin (2 * π * N * t) ^ 2] =
      (deriv c t - deriv σ t) + deriv c₀ t by rw [hσ]; abel]
    have h1 : ‖deriv c t - deriv σ t‖ < 1 := (hc1 t).trans_le (min_le_right _ _)
    have h2 := hM _ (mem_range_self t)
    exact (norm_add_le _ _).trans_lt (by linarith)
  · set α := interiorCurve c hc hper hmem
    have hm : ∀ p : unitInterval × Circle, (γ 0 p.2 : EuclideanSpace ℝ (Fin 2)) +
        (p.1 : ℝ) • ((α p.2 : EuclideanSpace ℝ (Fin 2)) - γ 0 p.2) ∈ P.openPart := fun p => by
      obtain ⟨t, ht⟩ := Circle.exists_exp_two_pi_mul p.2
      rw [← ht, coe_interiorCurve]
      exact hseg t p.1 p.1.2
    exact ⟨{
      toFun := fun p => ⟨_, hm p⟩
      continuous_toFun := by
        have h1 : Continuous fun z => (γ 0 z : EuclideanSpace ℝ (Fin 2)) :=
          continuous_subtype_val.comp (γ 0).contMDiff.continuous
        have h2 : Continuous fun z => (α z : EuclideanSpace ℝ (Fin 2)) :=
          continuous_subtype_val.comp α.contMDiff.continuous
        exact ((h1.comp continuous_snd).add ((continuous_subtype_val.comp continuous_fst).smul
          ((h2.comp continuous_snd).sub (h1.comp continuous_snd)))).subtype_mk hm
      map_zero_left := fun z => Subtype.ext (by simp)
      map_one_left := fun z => Subtype.ext (by simp) }⟩

/-- Any two free classes of the surface are those of a generic pair. -/
theorem exists_isGenericPair_interiorClass (x y : Goldman.FreeLoopClass P.carrier) :
    ∃ α β : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯, Goldman.IsGenericPair α β ∧
      interiorClass ⟨α, α.contMDiff.continuous⟩ = x ∧
      interiorClass ⟨β, β.contMDiff.continuous⟩ = y := by
  obtain ⟨κ, rfl⟩ := exists_interiorClass_eq P x
  obtain ⟨μ, rfl⟩ := exists_interiorClass_eq P y
  obtain ⟨c, hd, hc⟩ := Goldman.exists_isDiagram_homotopic P.orientation ![κ, μ]
  exact ⟨c 0, c 1, hd.isGenericPair (by decide), interiorClass_congr (hc 0),
    interiorClass_congr (hc 1)⟩

end GoldmanTuraev

end
