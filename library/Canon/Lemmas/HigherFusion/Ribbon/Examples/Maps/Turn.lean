import Canon.Lemmas.Manifold3.ComplexSphere.Degree

/-!
# Turning a map of the plane to the sphere twice is not null

The map of the plane to the two-sphere that collapses the outside of the unit disc, turned twice
round the centre, is a loop of maps that is not null homotopic: a null homotopy would lift through
the Hopf map on the boundary of a four-dimensional cube to a null homotopic self-map of the
three-sphere, which differs by a phase from one of degree `-2`.

## Main results

* `HigherFusion.MapsExample.TwiceTurned.false_of_filling`: there is no null homotopy.
-/

open Set Metric Manifold3
open scoped unitInterval ComplexConjugate Real

noncomputable section

namespace HigherFusion.MapsExample.TwiceTurned

/-- The unit sphere of `ℂ²`. -/
abbrev S3 : Type := sphere (0 : EuclideanSpace ℂ (Fin 2)) 1

/-- The unit sphere of `ℝ × ℂ`. -/
abbrev S2 : Type := {q : ℝ × ℂ // q.1 ^ 2 + ‖q.2‖ ^ 2 = 1}

/-- The squared norm of a pair. -/
def size (v : ℂ × ℂ) : ℝ := ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2

/-- A pair other than zero has positive size. -/
theorem size_pos {v : ℂ × ℂ} (hv : v ≠ 0) : 0 < size v := by
  rcases (by simpa [Prod.ext_iff, imp_iff_not_or] using hv : ¬v.1 = 0 ∨ ¬v.2 = 0) with h | h
  all_goals
    have := norm_pos_iff.2 h
    unfold size
    positivity

/-- The values of the Hopf map. -/
def hopfVal (v : ℂ × ℂ) : ℝ × ℂ :=
  ((‖v.1‖ ^ 2 - ‖v.2‖ ^ 2) / size v, 2 * v.1 * conj v.2 / (size v : ℂ))

/-- They lie on the sphere. -/
theorem hopfVal_mem {v : ℂ × ℂ} (hv : v ≠ 0) : (hopfVal v).1 ^ 2 + ‖(hopfVal v).2‖ ^ 2 = 1 := by
  have h := size_pos hv
  simp only [hopfVal, norm_div, norm_mul, Complex.norm_conj, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos h]
  norm_num
  field_simp
  unfold size
  ring

/-- The Hopf map. -/
def hopf (v : S3) : ℝ × ℂ :=
  hopfVal ((v : EuclideanSpace ℂ (Fin 2)) 0, (v : EuclideanSpace ℂ (Fin 2)) 1)

/-- On the sphere the Hopf map has no denominator. -/
theorem hopf_eq (v : S3) : hopf v =
    (‖(v : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2 - ‖(v : EuclideanSpace ℂ (Fin 2)) 1‖ ^ 2,
      2 * (v : EuclideanSpace ℂ (Fin 2)) 0 * conj ((v : EuclideanSpace ℂ (Fin 2)) 1)) := by
  simp [hopf, hopfVal, size, ComplexSphere.norm_sq_add v]

/-- A pair divided by its norm. -/
def normalize (v : ℂ × ℂ) (hv : v ≠ 0) : S3 :=
  ComplexSphere.mk (v.1 / (Real.sqrt (size v) : ℂ)) (v.2 / (Real.sqrt (size v) : ℂ)) (by
    have h := size_pos hv
    rw [norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, div_pow, sq_abs,
      Real.sq_sqrt h.le, ← add_div]
    exact div_self h.ne')

/-- Normalising is continuous. -/
def normalizeMap {Z : Type} [TopologicalSpace Z] (v : C(Z, ℂ × ℂ)) (hv : ∀ z, v z ≠ 0) :
    C(Z, S3) :=
  ⟨fun z => normalize (v z) (hv z), by
    have h : ∀ z, (Real.sqrt (size (v z)) : ℂ) ≠ 0 := fun z =>
      Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (size_pos (hv z)))
    have hn : Continuous fun z => (Real.sqrt (size (v z)) : ℂ) := by unfold size; fun_prop
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · exact (continuous_fst.comp v.continuous).div hn h
    · exact (continuous_snd.comp v.continuous).div hn h⟩

/-- The Hopf map forgets the norm. -/
theorem hopf_normalize (v : ℂ × ℂ) (hv : v ≠ 0) : hopf (normalize v hv) = hopfVal v := by
  have h := size_pos hv
  have hs : (Real.sqrt (size v) : ℂ) ^ 2 = (size v : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h.le]
  rw [hopf_eq]
  refine Prod.ext ?_ ?_
  · simp [normalize, hopfVal, Complex.norm_real, div_pow, Real.sq_sqrt h.le, sub_div]
  · simp only [normalize, hopfVal, ComplexSphere.mk_zero, ComplexSphere.mk_one, map_div₀,
      Complex.conj_ofReal]
    rw [← hs]
    ring

/-- Homotopic by a family of pairs other than zero. -/
theorem homotopic_of_family {Z : Type} [TopologicalSpace Z] {f g : C(Z, S3)}
    (v : C(I × Z, ℂ × ℂ)) (hv : ∀ p, v p ≠ 0) (h₀ : ∀ z, normalize (v (0, z)) (hv _) = f z)
    (h₁ : ∀ z, normalize (v (1, z)) (hv _) = g z) : f.Homotopic g :=
  ⟨{ toContinuousMap := normalizeMap v hv, map_zero_left := h₀, map_one_left := h₁ }⟩

/-- Normalising a point of the sphere does nothing. -/
theorem normalize_self (x : S3)
    (h : ((x : EuclideanSpace ℂ (Fin 2)) 0, (x : EuclideanSpace ℂ (Fin 2)) 1) ≠ 0) :
    normalize _ h = x := by
  apply ComplexSphere.ext <;> simp [normalize, size, ComplexSphere.norm_sq_add x]

/-- A point of the sphere is not zero. -/
theorem pair_ne_zero (x : S3) :
    ((x : EuclideanSpace ℂ (Fin 2)) 0, (x : EuclideanSpace ℂ (Fin 2)) 1) ≠ 0 := by
  intro h
  have := ComplexSphere.norm_sq_add x
  obtain ⟨ha, hb⟩ := Prod.mk_eq_zero.1 h
  rw [ha, hb] at this
  norm_num at this

/-! ### Lifting through the Hopf map -/

/-- The projection to the line over a point of the two-sphere, twice. -/
def project (q : ℝ × ℂ) (v : ℂ × ℂ) : ℂ × ℂ :=
  ((1 + q.1) * v.1 + q.2 * v.2, conj q.2 * v.1 + (1 - q.1) * v.2)

/-- It does not vanish off the opposite point. -/
theorem project_ne_zero {q : ℝ × ℂ} (hq : q.1 ^ 2 + ‖q.2‖ ^ 2 = 1) (v : S3)
    (h : hopf v ≠ -q) :
    project q ((v : EuclideanSpace ℂ (Fin 2)) 0, (v : EuclideanSpace ℂ (Fin 2)) 1) ≠ 0 := by
  obtain ⟨a, b⟩ := q
  set z := (v : EuclideanSpace ℂ (Fin 2)) 0 with hz
  set w := (v : EuclideanSpace ℂ (Fin 2)) 1 with hw
  intro e
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
  simp only [project, Prod.fst_zero, Prod.snd_zero] at e₁ e₂
  have hn : ((‖z‖ ^ 2 + ‖w‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [hz, hw, ComplexSphere.norm_sq_add v, Complex.ofReal_one]
  push_cast at hn
  have e₂' : b * conj z + (1 - (a : ℂ)) * conj w = 0 := by simpa using congrArg conj e₂
  have hz2 : z * conj z = (‖z‖ : ℂ) ^ 2 := Complex.mul_conj' z
  have hw2 : w * conj w = (‖w‖ : ℂ) ^ 2 := Complex.mul_conj' w
  have hdiff : (((‖z‖ ^ 2 - ‖w‖ ^ 2 : ℝ)) : ℂ) = ((-a : ℝ) : ℂ) := by
    push_cast
    linear_combination conj z * e₁ - w * e₂' - (1 + (a : ℂ)) * hz2 + (1 - (a : ℂ)) * hw2 -
      (a : ℂ) * hn
  refine h ((hopf_eq v).trans (Prod.ext ?_ ?_))
  · exact Complex.ofReal_injective hdiff
  · change 2 * z * conj w = -b
    by_cases ha : 1 + (a : ℂ) = 0
    · have ha' : a = -1 := by
        have : 1 + a = 0 := by exact_mod_cast ha
        linarith
      have hb : b = 0 := by
        refine norm_eq_zero.1 ?_
        simp only [ha'] at hq
        nlinarith [norm_nonneg b]
      have hw0 : w = 0 := by
        rw [hb, ha'] at e₂
        push_cast at e₂
        rw [map_zero, zero_mul, zero_add] at e₂
        linear_combination e₂ / 2
      simp [hw0, hb]
    · refine mul_left_cancel₀ ha ?_
      push_cast at hdiff
      linear_combination 2 * conj w * e₁ - 2 * b * hw2 - b * hn + b * hdiff

/-- The projection lies over the point. -/
theorem hopfVal_project {q : ℝ × ℂ} (hq : q.1 ^ 2 + ‖q.2‖ ^ 2 = 1) {v : ℂ × ℂ}
    (hv : project q v ≠ 0) : hopfVal (project q v) = q := by
  obtain ⟨a, b⟩ := q
  have hq' : (a : ℂ) ^ 2 + b * conj b = 1 := by
    rw [Complex.mul_conj']
    exact_mod_cast hq
  obtain ⟨z, w⟩ := v
  set W := project (a, b) (z, w) with hW
  have r₁ : (1 - (a : ℂ)) * W.1 = b * W.2 := by
    simp only [hW, project]
    linear_combination -z * hq'
  have r₂ : (1 + (a : ℂ)) * W.2 = conj b * W.1 := by
    simp only [hW, project]
    linear_combination -w * hq'
  have r₂' : (1 + (a : ℂ)) * conj W.2 = b * conj W.1 := by simpa using congrArg conj r₂
  have h₁ : W.1 * conj W.1 = (‖W.1‖ : ℂ) ^ 2 := Complex.mul_conj' _
  have h₂ : W.2 * conj W.2 = (‖W.2‖ : ℂ) ^ 2 := Complex.mul_conj' _
  have hs : (size W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (size_pos hv).ne'
  refine Prod.ext (Complex.ofReal_injective ?_) ?_
  · simp only [hopfVal]
    push_cast
    rw [div_eq_iff hs]
    simp only [size]
    push_cast
    linear_combination conj W.1 * r₁ - W.2 * r₂' - (1 - (a : ℂ)) * h₁ + (1 + (a : ℂ)) * h₂
  · simp only [hopfVal]
    rw [div_eq_iff hs]
    simp only [size]
    push_cast
    linear_combination conj W.2 * r₁ + W.1 * r₂' + b * h₁ + b * h₂

/-- The projection of a point over the point keeps it. -/
theorem normalize_project_self (v : S3)
    (h : project (hopf v) ((v : EuclideanSpace ℂ (Fin 2)) 0,
      (v : EuclideanSpace ℂ (Fin 2)) 1) ≠ 0) : normalize _ h = v := by
  set z := (v : EuclideanSpace ℂ (Fin 2)) 0 with hz
  set w := (v : EuclideanSpace ℂ (Fin 2)) 1 with hw
  have hn : ((‖z‖ : ℂ) ^ 2 + (‖w‖ : ℂ) ^ 2) = 1 := by
    exact_mod_cast ComplexSphere.norm_sq_add v
  have hz2 : z * conj z = (‖z‖ : ℂ) ^ 2 := Complex.mul_conj' z
  have hw2 : w * conj w = (‖w‖ : ℂ) ^ 2 := Complex.mul_conj' w
  have e : project (hopf v) (z, w) = (2 * z, 2 * w) := by
    rw [hopf_eq]
    refine Prod.ext ?_ ?_
    · simp only [project, ← hz, ← hw]
      push_cast
      linear_combination 2 * z * hw2 + z * hn
    · simp only [project, ← hz, ← hw, map_mul, Complex.conj_conj, map_ofNat]
      push_cast
      linear_combination 2 * w * hz2 + w * hn
  have hs : Real.sqrt (size ((2 * z, 2 * w) : ℂ × ℂ)) = 2 := by
    rw [size]
    simp only [norm_mul, Complex.norm_ofNat, mul_pow]
    rw [← mul_add, hz, hw, ComplexSphere.norm_sq_add v, mul_one,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  apply ComplexSphere.ext <;> simp only [normalize, ComplexSphere.mk_zero, ComplexSphere.mk_one,
    ← hz, ← hw, e, hs] <;> simp

/-- **A homotopy in the two-sphere that is constant at the start lifts to the three-sphere.** -/
theorem exists_lift {Z : Type} [PseudoMetricSpace Z] [CompactSpace Z] (F : C(I × Z, S2)) (v₀ : S3)
    (h₀ : ∀ z, (F (0, z)).1 = hopf v₀) :
    ∃ H : C(I × Z, S3), (∀ p, hopf (H p) = (F p).1) ∧ ∀ z, H (0, z) = v₀ := by
  obtain ⟨δ, hδ, hF⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous F.continuous) 1 one_pos
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let r : ℕ → C(I, I) := fun k =>
    ⟨fun s => projIcc 0 1 zero_le_one (min (s : ℝ) (k / ((n : ℝ) + 1))),
      continuous_projIcc.comp (by fun_prop)⟩
  have step : ∀ k, ∃ H : C(I × Z, S3), (∀ p, hopf (H p) = (F (r k p.1, p.2)).1) ∧
      ∀ z, H (0, z) = v₀ := by
    intro k
    induction k with
    | zero =>
      refine ⟨ContinuousMap.const _ v₀, fun p => ?_, fun _ => rfl⟩
      have : r 0 p.1 = 0 := Subtype.ext (by simp [r, p.1.2.1])
      rw [this, h₀]
      rfl
    | succ k ih =>
      obtain ⟨H, hH, hH0⟩ := ih
      have hne : ∀ p : I × Z, hopf (H p) ≠ -(F (r (k + 1) p.1, p.2)).1 := by
        intro p e
        have hd : dist (r (k + 1) p.1, p.2) (r k p.1, p.2) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Subtype.dist_eq, Real.dist_eq]
          refine lt_of_le_of_lt ?_ hn
          refine ((LipschitzWith.projIcc zero_le_one).dist_le_mul _ _).trans ?_
          rw [NNReal.coe_one, one_mul, Real.dist_eq]
          refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
          rw [sub_self, abs_zero]
          push_cast
          rw [← sub_div, add_sub_cancel_left, abs_of_nonneg (by positivity)]
          simp
          positivity
        have h1 := hF hd
        rw [Subtype.dist_eq] at h1
        have hq := (F (r (k + 1) p.1, p.2)).2
        have hFk : (F (r k p.1, p.2)).1 = -(F (r (k + 1) p.1, p.2)).1 := (hH p).symm.trans e
        rw [hFk, Prod.dist_eq, max_lt_iff] at h1
        simp only [Prod.fst_neg, Prod.snd_neg, dist_eq_norm, sub_neg_eq_add, ← two_mul] at h1
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Real.norm_eq_abs, Real.norm_eq_abs] at h1
        norm_num at h1
        nlinarith [abs_nonneg (F (r (k + 1) p.1, p.2)).1.1,
          norm_nonneg (F (r (k + 1) p.1, p.2)).1.2,
          sq_abs (F (r (k + 1) p.1, p.2)).1.1]
      let v : C(I × Z, ℂ × ℂ) :=
        ⟨fun p => project (F (r (k + 1) p.1, p.2)).1 ((H p : EuclideanSpace ℂ (Fin 2)) 0,
          (H p : EuclideanSpace ℂ (Fin 2)) 1), by
          have := H.continuous
          have := F.continuous
          have := (r (k + 1)).continuous
          unfold project
          fun_prop⟩
      have hv : ∀ p, v p ≠ 0 := fun p => project_ne_zero (F _).2 (H p) (hne p)
      refine ⟨normalizeMap v hv, fun p => (hopf_normalize (v p) (hv p)).trans
        (hopfVal_project (F _).2 (hv p)), fun z => ?_⟩
      have e : (F (r (k + 1) 0, z)).1 = hopf (H (0, z)) := by
        rw [hH0, ← h₀ z]
        congr
        exact Subtype.ext (by simp [r])
      have : ∀ (u : ℂ × ℂ) (hu : u ≠ 0), u = project (hopf (H (0, z)))
          ((H (0, z) : EuclideanSpace ℂ (Fin 2)) 0, (H (0, z) : EuclideanSpace ℂ (Fin 2)) 1) →
          normalize u hu = v₀ := by
        rintro _ hu rfl
        exact (normalize_project_self _ hu).trans (hH0 z)
      exact this _ (hv (0, z)) (congrArg (fun q => project q _) e)
  obtain ⟨H, hH, hH0⟩ := step (n + 1)
  refine ⟨H, fun p => (hH p).trans ?_, hH0⟩
  have : r (n + 1) p.1 = p.1 := Subtype.ext (by
    have := p.1.2
    simp [r, div_self (Nat.cast_add_one_ne_zero n : (n : ℝ) + 1 ≠ 0), this.2])
  rw [this]

/-! ### The boundary value -/

/-- The clamp to `[-1, 1]`. -/
def clamp (a : ℝ) : ℝ := projIcc (-1) 1 (by norm_num) a

/-- The coordinate of the plane of a coordinate of the cube. -/
def planeCoord (u : ℝ) : ℝ :=
  Real.tan (π / 2 * projIcc (-(3 / 4)) (3 / 4) (by norm_num) (2 * u))

/-- The point of the plane of a point of the cube. -/
def plane (u : ℝ × ℝ) : ℂ := ⟨planeCoord u.1, planeCoord u.2⟩

/-- The height over a point of the plane. -/
def height (ζ : ℂ) : ℝ := Real.sqrt (max 0 (1 - ‖ζ‖ ^ 2))

/-- The plane collapsed outside the unit disc. -/
def collapse (ζ : ℂ) : ℝ × ℂ := hopfVal (ζ, (height ζ : ℂ))

/-- The point to which the outside goes. -/
def pole : S2 := ⟨(1, 0), by simp⟩

/-- The pair of a collapse is not zero. -/
theorem collapse_ne_zero (ζ : ℂ) : (ζ, (height ζ : ℂ)) ≠ 0 := fun h => by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  simp only [Prod.fst_zero] at h₁
  simp [h₁, height] at h₂

/-- Outside the disc the collapse is the pole. -/
theorem collapse_of_one_le {ζ : ℂ} (h : 1 ≤ ‖ζ‖) : collapse ζ = pole.1 := by
  have h0 : height ζ = 0 := Real.sqrt_eq_zero'.2 (max_le le_rfl (by nlinarith))
  have hz : ‖ζ‖ ≠ 0 := by linarith
  simp [collapse, hopfVal, size, h0, pole, hz]

/-- The collapse is continuous. -/
theorem continuous_collapse : Continuous collapse := by
  have hp : Continuous fun ζ : ℂ => ((ζ, (height ζ : ℂ)) : ℂ × ℂ) := by unfold height; fun_prop
  have hs : ∀ ζ : ℂ, size (ζ, (height ζ : ℂ)) ≠ 0 := fun ζ => (size_pos (collapse_ne_zero ζ)).ne'
  have hsc : Continuous fun ζ : ℂ => size (ζ, (height ζ : ℂ)) := by unfold size height; fun_prop
  exact (((by fun_prop : Continuous fun v : ℂ × ℂ => ‖v.1‖ ^ 2 - ‖v.2‖ ^ 2).comp hp).div hsc hs
    ).prodMk (((by fun_prop : Continuous fun v : ℂ × ℂ => 2 * v.1 * conj v.2).comp hp).div
      (Complex.continuous_ofReal.comp hsc) fun ζ => Complex.ofReal_ne_zero.2 (hs ζ))

/-- At the edge of the cube the plane coordinate is at least one. -/
theorem one_le_abs_planeCoord {u : ℝ} (h : 3 / 8 ≤ |u|) : 1 ≤ |planeCoord u| := by
  have h1 : 1 ≤ Real.tan (π / 2 * (3 / 4)) := by
    rw [← Real.tan_pi_div_four]
    exact (Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (by positivity)
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])).le
  rcases le_abs.1 h with h | h
  · rw [planeCoord, projIcc_of_right_le _ (by linarith : (3 / 4 : ℝ) ≤ 2 * u)]
    exact h1.trans (le_abs_self _)
  · rw [planeCoord, projIcc_of_le_left _ (by linarith : 2 * u ≤ -(3 / 4))]
    simp only [mul_neg, Real.tan_neg, abs_neg]
    exact h1.trans (le_abs_self _)

/-- At the edge of the cube the plane point is outside the disc. -/
theorem one_le_norm_plane {u : ℝ × ℝ} (h : 3 / 8 ≤ |u.1| ∨ 3 / 8 ≤ |u.2|) : 1 ≤ ‖plane u‖ :=
  h.elim (fun h => (one_le_abs_planeCoord h).trans (Complex.abs_re_le_norm (plane u)))
    fun h => (one_le_abs_planeCoord h).trans (Complex.abs_im_le_norm (plane u))

/-- The plane coordinate is continuous. -/
theorem continuous_planeCoord : Continuous planeCoord := by
  refine Real.continuousOn_tan_Ioo.comp_continuous (by fun_prop) fun u => ?_
  have h := (projIcc (-(3 / 4) : ℝ) (3 / 4) (by norm_num) (2 * u)).2
  constructor <;> nlinarith [h.1, h.2, Real.pi_pos]

/-- The plane point is continuous. -/
theorem continuous_plane : Continuous plane := by
  have h : plane = fun u => (planeCoord u.1 : ℂ) + planeCoord u.2 * Complex.I :=
    funext fun u => (Complex.re_add_im (plane u)).symm
  rw [h]
  have := continuous_planeCoord
  fun_prop

/-- The plane coordinate has the sign of the coordinate. -/
theorem planeCoord_sign (u : ℝ) :
    (0 < u → 0 < planeCoord u) ∧ (u < 0 → planeCoord u < 0) ∧ (u = 0 → planeCoord u = 0) := by
  have hp : ∀ {a : ℝ}, 0 < a → a ≤ 3 / 4 → 0 < Real.tan (π / 2 * a) := fun ha ha' =>
    Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by nlinarith [Real.pi_pos])
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [planeCoord, coe_projIcc]
  · exact hp (by simp [h]) (max_le (by norm_num) (min_le_left _ _))
  · rw [← neg_pos, ← Real.tan_neg, ← mul_neg]
    have h2 : min (3 / 4 : ℝ) (2 * u) = 2 * u := min_eq_right (by linarith)
    rw [h2]
    exact hp (by rw [neg_pos]; exact max_lt (by norm_num) (by linarith))
      (neg_le.1 (le_max_left _ _))
  · subst h
    norm_num

/-! ### The map of the three-sphere -/

/-- The clamped coordinates of a complex number. -/
def square (w : ℂ) : ℝ × ℝ := (clamp (2 * w.re), clamp (2 * w.im))

/-- The phase over the boundary of the square of parameters: two turns on one side, none on the
others, continued over the square. -/
def phase (w : ℂ) : ℂ :=
  ((1 - (1 + (square w).1) / 2 : ℝ) : ℂ) *
      Complex.exp ((2 * π * (1 + (square w).2) : ℝ) * Complex.I) +
    (((1 + (square w).1) / 2 : ℝ) : ℂ)

/-- The pair of a point of the three-sphere. -/
def boundaryPair (x : S3) : ℂ × ℂ :=
  (plane (square ((x : EuclideanSpace ℂ (Fin 2)) 0)),
    (height (plane (square ((x : EuclideanSpace ℂ (Fin 2)) 0))) : ℂ) *
      phase ((x : EuclideanSpace ℂ (Fin 2)) 1))

/-- A clamped coordinate of size at least one half is at an end. -/
theorem clamp_two_mul {a : ℝ} (h : 1 / 2 ≤ |a|) : clamp (2 * a) = 1 ∨ clamp (2 * a) = -1 := by
  rcases le_abs.1 h with h | h
  · exact Or.inl (by rw [clamp, projIcc_of_right_le _ (by linarith : (1 : ℝ) ≤ 2 * a)])
  · exact Or.inr (by rw [clamp, projIcc_of_le_left _ (by linarith : 2 * a ≤ -1)])

/-- Some coordinate of a number of squared norm at least one half has size at least one half. -/
theorem exists_large {w : ℂ} (h : 1 / 2 ≤ ‖w‖ ^ 2) : 1 / 2 ≤ |w.re| ∨ 1 / 2 ≤ |w.im| := by
  by_contra hc
  simp only [not_or, not_le] at hc
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
  nlinarith [abs_nonneg w.re, abs_nonneg w.im, sq_abs w.re, sq_abs w.im]

/-- Either the first coordinate goes to the edge or the second to the boundary. -/
theorem edge_or_side (x : S3) :
    (1 ≤ |(square ((x : EuclideanSpace ℂ (Fin 2)) 0)).1| ∨
        1 ≤ |(square ((x : EuclideanSpace ℂ (Fin 2)) 0)).2|) ∨
      (((square ((x : EuclideanSpace ℂ (Fin 2)) 1)).1 = 1 ∨
          (square ((x : EuclideanSpace ℂ (Fin 2)) 1)).1 = -1) ∨
        ((square ((x : EuclideanSpace ℂ (Fin 2)) 1)).2 = 1 ∨
          (square ((x : EuclideanSpace ℂ (Fin 2)) 1)).2 = -1)) := by
  have he : ∀ {a : ℝ}, clamp (2 * a) = 1 ∨ clamp (2 * a) = -1 → 1 ≤ |clamp (2 * a)| := by
    rintro a (h | h) <;> simp [h]
  have := ComplexSphere.norm_sq_add x
  rcases le_or_gt (1 / 2) (‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2) with h | h
  · exact Or.inl ((exists_large h).imp (fun h => he (clamp_two_mul h)) fun h =>
      he (clamp_two_mul h))
  · exact Or.inr ((exists_large (by linarith)).imp clamp_two_mul clamp_two_mul)

/-- On the boundary of the square the phase is a turn. -/
theorem norm_phase_eq_one {w : ℂ} (h : ((square w).1 = 1 ∨ (square w).1 = -1) ∨
    ((square w).2 = 1 ∨ (square w).2 = -1)) : ‖phase w‖ = 1 := by
  rcases h with (h | h) | (h | h)
  · simp [phase, h]
  · simp only [phase, h]
    norm_num
    rw [show 2 * (π : ℂ) * (1 + ((square w).2 : ℂ)) * Complex.I =
      ((2 * π * (1 + (square w).2) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  all_goals
    have he : Complex.exp ((2 * π * (1 + (square w).2) : ℝ) * Complex.I) = 1 := by
      rw [h]
      norm_num
      try rw [show (2 : ℂ) * (π : ℂ) * 2 * Complex.I = 2 * (2 * π * Complex.I) by ring]
      try exact_mod_cast Complex.exp_int_mul_two_pi_mul_I 2
    rw [phase, he]
    push_cast
    ring_nf
    simp

/-- The pair does not vanish. -/
theorem boundaryPair_ne_zero (x : S3) : boundaryPair x ≠ 0 := fun h => by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  simp only [boundaryPair, Prod.fst_zero, Prod.snd_zero] at h₁ h₂
  rcases edge_or_side x with he | hs
  · have := one_le_norm_plane (he.imp (le_trans (by norm_num)) (le_trans (by norm_num)))
    rw [h₁, norm_zero] at this
    linarith
  · have := norm_phase_eq_one hs
    rw [h₁] at h₂
    simp [height] at h₂
    simp [h₂] at this

/-- The pairs are continuous. -/
theorem continuous_boundaryPair : Continuous boundaryPair := by
  have := continuous_plane
  have hc : Continuous fun a : ℝ => clamp a := continuous_subtype_val.comp continuous_projIcc
  unfold boundaryPair height phase square
  fun_prop

/-- The map of the three-sphere over the boundary value. -/
def boundaryMap : C(S3, S3) :=
  normalizeMap ⟨boundaryPair, continuous_boundaryPair⟩ boundaryPair_ne_zero

/-- The phase on the circle. -/
def circlePhase : C(Circle, Circle) :=
  ⟨fun u => ⟨phase u, mem_sphere_zero_iff_norm.2 (norm_phase_eq_one
    ((exists_large (by rw [Circle.norm_coe]; norm_num)).imp clamp_two_mul clamp_two_mul))⟩, by
    have hc : Continuous fun a : ℝ => clamp a := continuous_subtype_val.comp continuous_projIcc
    refine Continuous.subtype_mk ?_ _
    unfold phase square
    fun_prop⟩

/-- The phase turns the circle twice backwards. -/
theorem circlePhase_homotopic :
    circlePhase.Homotopic ((ContinuousMap.id Circle) ^ (-2 : ℤ)) := by
  let L : Circle → ℝ := fun u => if (u : ℂ).re ≤ 0 then
      2 * π * clamp (2 * (u : ℂ).im) + 2 * π - 2 * Real.arcsin (u : ℂ).im
    else 2 * π + 2 * Real.arcsin (u : ℂ).im
  have hc : Continuous fun a : ℝ => clamp a := continuous_subtype_val.comp continuous_projIcc
  have hu : ∀ u : Circle, (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := fun u => by
    have := Circle.normSq_coe u
    rw [Complex.normSq_apply] at this
    linarith
  have hL : Continuous L := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const
      fun u h => ?_
    have h2 := hu u
    rw [h] at h2
    rcases sq_eq_one_iff.1 (by linarith : (u : ℂ).im ^ 2 = 1) with e | e <;>
      simp [e, clamp, coe_projIcc] <;> ring
  have key : ∀ u : Circle, circlePhase u = Circle.exp (L u) * u ^ (-2 : ℤ) := by
    intro u
    have hsq := hu u
    set a := Real.arcsin (u : ℂ).im
    have hs : Real.sin a = (u : ℂ).im :=
      Real.sin_arcsin (by nlinarith) (by nlinarith)
    have hco : Real.cos a = |(u : ℂ).re| := by
      rw [Real.cos_arcsin, ← Real.sqrt_sq_eq_abs]
      congr 1
      linarith
    rw [zpow_neg, ← div_eq_mul_inv, eq_div_iff_mul_eq']
    apply Circle.ext
    rw [Circle.coe_mul, Circle.coe_zpow, Circle.coe_exp]
    change phase u * (u : ℂ) ^ (2 : ℤ) = _
    simp only [zpow_ofNat]
    by_cases hre : (u : ℂ).re ≤ 0
    · have hθ : (u : ℂ) = Complex.exp ((π - a : ℝ) * Complex.I) := by
        apply Complex.ext <;>
          simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, -Complex.ofReal_sub,
            hs, hco, abs_of_nonpos hre]
      have hp : phase u = Complex.exp ((2 * π * clamp (2 * (u : ℂ).im) : ℝ) * Complex.I) := by
        rcases le_or_gt ((u : ℂ).re) (-(1 / 2)) with h | h
        · have h1 : (square (u : ℂ)).1 = -1 := by
            simp only [square]
            rw [clamp, projIcc_of_le_left _ (by linarith : 2 * (u : ℂ).re ≤ -1)]
          rw [phase, h1]
          simp only [square]
          norm_num
          rw [show 2 * (π : ℂ) * (1 + (clamp (2 * (u : ℂ).im) : ℂ)) * Complex.I =
            2 * π * Complex.I + 2 * π * (clamp (2 * (u : ℂ).im) : ℂ) * Complex.I by ring,
            Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
        · have him : 1 / 2 ≤ |(u : ℂ).im| := by
            rcases exists_large (w := (u : ℂ)) (by rw [Circle.norm_coe]; norm_num) with h' | h'
            · rw [abs_of_nonpos hre] at h'
              linarith
            · exact h'
          rcases clamp_two_mul him with e | e <;> simp only [phase, square, e] <;>
            norm_num [Complex.exp_neg]
          all_goals
            rw [show (2 : ℂ) * π * 2 * Complex.I = 2 * (2 * π * Complex.I) by ring,
              show Complex.exp (2 * (2 * (π : ℂ) * Complex.I)) = 1 from
                by exact_mod_cast Complex.exp_int_mul_two_pi_mul_I 2]
            ring
      rw [hp, show (u : ℂ) ^ 2 = Complex.exp ((2 : ℕ) * ((π - a : ℝ) * Complex.I)) by
        rw [hθ, ← Complex.exp_nat_mul], ← Complex.exp_add]
      congr 1
      simp only [L, if_pos hre, a]
      push_cast
      ring
    · have hpos := lt_of_not_ge hre
      have hθ : (u : ℂ) = Complex.exp ((a : ℝ) * Complex.I) := by
        apply Complex.ext <;>
          simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hs, hco,
            abs_of_pos hpos]
      have hp : phase u = 1 := by
        rcases exists_large (w := (u : ℂ)) (by rw [Circle.norm_coe]; norm_num) with h' | h'
        · rw [abs_of_pos hpos] at h'
          have h1 : (square (u : ℂ)).1 = 1 := by
            simp only [square]
            rw [clamp, projIcc_of_right_le _ (by linarith : (1 : ℝ) ≤ 2 * (u : ℂ).re)]
          simp [phase, h1]
        · rcases clamp_two_mul h' with e | e <;> simp only [phase, square, e] <;> norm_num
          all_goals
            rw [show (2 : ℂ) * π * 2 * Complex.I = 2 * (2 * π * Complex.I) by ring,
              show Complex.exp (2 * (2 * (π : ℂ) * Complex.I)) = 1 from
                by exact_mod_cast Complex.exp_int_mul_two_pi_mul_I 2]
            ring
      rw [hp, hθ, ← Complex.exp_nat_mul, one_mul]
      simp only [L, if_neg hre]
      rw [show Real.arcsin (u : ℂ).im = a from rfl]
      rw [show ((2 * π + 2 * a : ℝ) : ℂ) * Complex.I =
        2 * π * Complex.I + ((2 : ℕ) : ℂ) * ((a : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  exact ⟨{
    toFun := fun p => Circle.exp ((1 - (p.1 : ℝ)) * L p.2) * p.2 ^ (-2 : ℤ)
    continuous_toFun := (Circle.exp.continuous.comp ((continuous_const.sub
      (continuous_subtype_val.comp continuous_fst)).mul (hL.comp continuous_snd))).mul
        (continuous_snd.zpow _)
    map_zero_left := fun u => by simp [key u]
    map_one_left := fun u => by simp }⟩

/-- The plane coordinate and the coordinate are not both undone by a convex combination. -/
theorem combination_ne_zero {a b : ℝ} (h₁ : 0 < a → 0 < b) (h₂ : a < 0 → b < 0) (ha : a ≠ 0)
    (r : I) : (1 - (r : ℝ)) * b + r * a ≠ 0 := by
  have := r.2.1
  have := r.2.2
  rcases ha.lt_or_gt with h | h
  · have hb := h₂ h
    intro e
    rcases r.2.1.eq_or_lt with hr | hr
    · rw [← hr] at e
      linarith
    · nlinarith [mul_neg_of_pos_of_neg hr h]
  · have hb := h₁ h
    intro e
    rcases r.2.1.eq_or_lt with hr | hr
    · rw [← hr] at e
      linarith
    · nlinarith [mul_pos hr h]

/-- The map over the boundary value is the radial map of the phase. -/
theorem boundaryMap_homotopic : boundaryMap.Homotopic (ComplexSphere.radialMap circlePhase) := by
  let M := ComplexSphere.radialMap circlePhase
  let v : C(I × S3, ℂ × ℂ) := ⟨fun p => ((1 - (p.1 : ℝ) : ℂ) * (boundaryPair p.2).1 +
      (p.1 : ℝ) * (M p.2 : EuclideanSpace ℂ (Fin 2)) 0,
    (1 - (p.1 : ℝ) : ℂ) * (boundaryPair p.2).2 +
      (p.1 : ℝ) * (M p.2 : EuclideanSpace ℂ (Fin 2)) 1), by
    have hr : Continuous fun p : I × S3 => ((p.1 : ℝ) : ℂ) := by fun_prop
    have hb : Continuous fun p : I × S3 => boundaryPair p.2 :=
      continuous_boundaryPair.comp' continuous_snd
    have hM : ∀ i, Continuous fun p : I × S3 => (M p.2 : EuclideanSpace ℂ (Fin 2)) i := fun i =>
      (ComplexSphere.continuous_coord i).comp' (M.continuous.comp' continuous_snd)
    exact (((continuous_const.sub hr).mul (continuous_fst.comp' hb)).add (hr.mul (hM 0))).prodMk
      (((continuous_const.sub hr).mul (continuous_snd.comp' hb)).add (hr.mul (hM 1)))⟩
  refine homotopic_of_family v ?_ (fun x => ?_) fun x => ?_
  · rintro ⟨r, x⟩ e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    set z := (x : EuclideanSpace ℂ (Fin 2)) 0 with hz
    set w := (x : EuclideanSpace ℂ (Fin 2)) 1 with hw
    simp only [v, M, ContinuousMap.coe_mk, boundaryPair, ← hz, ← hw, ComplexSphere.radialMap_zero,
      ComplexSphere.radialMap_one, Prod.fst_zero, Prod.snd_zero] at e₁ e₂
    have hc : ∀ a : ℝ, (0 < a → 0 < clamp (2 * a)) ∧ (a < 0 → clamp (2 * a) < 0) := fun a =>
      ⟨fun h => by rw [clamp, coe_projIcc]; simp [h],
        fun h => by
          rw [clamp, coe_projIcc]
          exact max_lt (by norm_num) ((min_le_right _ _).trans_lt (by linarith))⟩
    by_cases h0 : z = 0
    · have hn : ‖w‖ = 1 := by
        have := ComplexSphere.norm_sq_add x
        rw [← hz, ← hw, h0, norm_zero] at this
        nlinarith [norm_nonneg w]
      have hd : ((ComplexSphere.unitDirection w : Circle) : ℂ) = w := by
        have := ComplexSphere.norm_mul_unitDirection w
        rwa [hn, Complex.ofReal_one, one_mul] at this
      have hph : ‖phase w‖ = 1 :=
        norm_phase_eq_one ((exists_large (by rw [hn]; norm_num)).imp clamp_two_mul clamp_two_mul)
      have hω : height (plane (square z)) = 1 := by
        have : plane (square z) = 0 := by
          rw [h0]
          apply Complex.ext <;> simp [plane, square, clamp, planeCoord, coe_projIcc] <;> norm_num
        simp [this, height]
      have e3 : phase w = 0 := by
        have hcp : (circlePhase (ComplexSphere.unitDirection w) : ℂ) = phase w := congrArg phase hd
        rw [hcp, hω, hn, Complex.ofReal_one] at e₂
        linear_combination e₂
      simp [e3] at hph
    · rcases not_and_or.1 (fun h => h0 (Complex.ext h.1 h.2) :
          ¬(z.re = (0 : ℂ).re ∧ z.im = (0 : ℂ).im)) with hne | hne
      · refine combination_ne_zero (b := planeCoord (square z).1) ?_ ?_ hne r ?_
        · exact fun h => (planeCoord_sign _).1 ((hc _).1 h)
        · exact fun h => (planeCoord_sign _).2.1 ((hc _).2 h)
        · simpa [plane] using congrArg Complex.re e₁
      · refine combination_ne_zero (b := planeCoord (square z).2) ?_ ?_ hne r ?_
        · exact fun h => (planeCoord_sign _).1 ((hc _).1 h)
        · exact fun h => (planeCoord_sign _).2.1 ((hc _).2 h)
        · simpa [plane] using congrArg Complex.im e₁
  · have e : v (0, x) = boundaryPair x := by simp [v]
    have : ∀ (u : ℂ × ℂ) (hu : u ≠ 0), u = boundaryPair x → normalize u hu = boundaryMap x := by
      rintro _ hu rfl
      rfl
    exact this _ _ e
  · have e : v (1, x) = ((M x : EuclideanSpace ℂ (Fin 2)) 0,
        (M x : EuclideanSpace ℂ (Fin 2)) 1) := by simp [v]
    have : ∀ (u : ℂ × ℂ) (hu : u ≠ 0), u = ((M x : EuclideanSpace ℂ (Fin 2)) 0,
        (M x : EuclideanSpace ℂ (Fin 2)) 1) → normalize u hu = M x := by
      rintro _ hu rfl
      exact normalize_self _ hu
    exact this _ _ e

/-- **The map over the boundary value has degree `-2`.** -/
theorem degree_boundaryMap : ComplexSphere.degree boundaryMap = -2 := by
  rw [ComplexSphere.homotopic_iff_degree_eq.1 (boundaryMap_homotopic.trans
    (ComplexSphere.radialMap_homotopic circlePhase_homotopic)), ComplexSphere.radialMap_zpow,
    ComplexSphere.degree_powerMap]

/-- A point of the sphere orthogonal to a point. -/
def orthogonal (c : S3) : S3 :=
  ComplexSphere.mk (-conj ((c : EuclideanSpace ℂ (Fin 2)) 1))
    (conj ((c : EuclideanSpace ℂ (Fin 2)) 0)) (by
      rw [norm_neg, Complex.norm_conj, Complex.norm_conj, add_comm]
      exact ComplexSphere.norm_sq_add c)

/-- A map that is a phase times a null homotopic one is null homotopic. -/
theorem degree_eq_zero_of_phase (f : C(S3, S3)) (H : C(I × S3, S3)) {c : S3}
    (h₀ : ∀ x, H (0, x) = c) (hf : ∀ x, hopf (f x) = hopf (H (1, x))) :
    ComplexSphere.degree f = 0 := by
  let p : S3 → ℂ := fun x =>
    conj ((H (1, x) : EuclideanSpace ℂ (Fin 2)) 0) * (f x : EuclideanSpace ℂ (Fin 2)) 0 +
      conj ((H (1, x) : EuclideanSpace ℂ (Fin 2)) 1) * (f x : EuclideanSpace ℂ (Fin 2)) 1
  have hp : ∀ x, p x * (H (1, x) : EuclideanSpace ℂ (Fin 2)) 0 =
        (f x : EuclideanSpace ℂ (Fin 2)) 0 ∧
      p x * (H (1, x) : EuclideanSpace ℂ (Fin 2)) 1 = (f x : EuclideanSpace ℂ (Fin 2)) 1 := by
    intro x
    set a := (H (1, x) : EuclideanSpace ℂ (Fin 2)) 0 with ha
    set b := (H (1, x) : EuclideanSpace ℂ (Fin 2)) 1 with hb
    set u := (f x : EuclideanSpace ℂ (Fin 2)) 0 with hu
    set v := (f x : EuclideanSpace ℂ (Fin 2)) 1 with hv
    have h := hf x
    rw [hopf_eq, hopf_eq, ← ha, ← hb, ← hu, ← hv] at h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    have n₁ : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := ComplexSphere.norm_sq_add _
    have n₂ : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1 := ComplexSphere.norm_sq_add _
    have hr : ‖v‖ ^ 2 = ‖b‖ ^ 2 := by
      simp only at h₁
      linarith
    have hr' : (‖v‖ : ℂ) ^ 2 = (‖b‖ : ℂ) ^ 2 := by exact_mod_cast hr
    have m₁ : (‖a‖ : ℂ) ^ 2 + (‖b‖ : ℂ) ^ 2 = 1 := by exact_mod_cast n₁
    have h₃ : u * conj v = a * conj b := by
      simp only at h₂
      linear_combination h₂ / 2
    have h₃' : conj u * v = conj a * b := by simpa using congrArg conj h₃
    have k₁ := Complex.mul_conj' a
    have k₂ := Complex.mul_conj' b
    have k₃ := Complex.mul_conj' v
    constructor
    · simp only [p, ← ha, ← hb, ← hu, ← hv]
      linear_combination u * k₁ - v * h₃ + u * k₃ + u * hr' + u * m₁
    · simp only [p, ← ha, ← hb, ← hu, ← hv]
      linear_combination v * k₂ - u * h₃' + v * Complex.mul_conj' u + v * m₁ +
        v * ((by
          have : ‖u‖ ^ 2 = ‖a‖ ^ 2 := by linarith
          exact_mod_cast this) : (‖u‖ : ℂ) ^ 2 = (‖a‖ : ℂ) ^ 2)
  have hp1 : ∀ x, ‖p x‖ = 1 := by
    intro x
    have n₁ := ComplexSphere.norm_sq_add (H (1, x))
    have n₂ := ComplexSphere.norm_sq_add (f x)
    rw [← (hp x).1, ← (hp x).2, norm_mul, norm_mul, mul_pow, mul_pow, ← mul_add, n₁, mul_one]
      at n₂
    nlinarith [norm_nonneg (p x)]
  have hpc : Continuous p := by
    have := f.continuous
    have := H.continuous
    fun_prop
  let v₁ : C(I × S3, ℂ × ℂ) := ⟨fun q =>
    (p q.2 * (H (σ q.1, q.2) : EuclideanSpace ℂ (Fin 2)) 0,
      p q.2 * (H (σ q.1, q.2) : EuclideanSpace ℂ (Fin 2)) 1), by
    have := H.continuous
    fun_prop⟩
  let v₂ : C(I × S3, ℂ × ℂ) := ⟨fun q =>
    ((1 - (q.1 : ℝ) : ℂ) * (p q.2 * (c : EuclideanSpace ℂ (Fin 2)) 0) +
        (q.1 : ℝ) * (orthogonal c : EuclideanSpace ℂ (Fin 2)) 0,
      (1 - (q.1 : ℝ) : ℂ) * (p q.2 * (c : EuclideanSpace ℂ (Fin 2)) 1) +
        (q.1 : ℝ) * (orthogonal c : EuclideanSpace ℂ (Fin 2)) 1), by fun_prop⟩
  have hP : ∀ x, ((p x * (c : EuclideanSpace ℂ (Fin 2)) 0,
      p x * (c : EuclideanSpace ℂ (Fin 2)) 1) : ℂ × ℂ) ≠ 0 := fun x e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk_eq_zero.1 e
    have hne : p x ≠ 0 := fun h => by simpa [h] using hp1 x
    exact pair_ne_zero c (Prod.ext ((mul_eq_zero.1 e₁).resolve_left hne)
      ((mul_eq_zero.1 e₂).resolve_left hne))
  let P : C(S3, S3) := normalizeMap
    ⟨fun x => (p x * (c : EuclideanSpace ℂ (Fin 2)) 0, p x * (c : EuclideanSpace ℂ (Fin 2)) 1),
      by fun_prop⟩ hP
  have key : ∀ (u u' : ℂ × ℂ) (hu : u ≠ 0) (hu' : u' ≠ 0), u = u' →
      normalize u hu = normalize u' hu' := by rintro _ _ _ _ rfl; rfl
  have h₁ : f.Homotopic P := by
    refine homotopic_of_family v₁ (fun q e => ?_) (fun x => ?_) fun x => ?_
    · obtain ⟨e₁, e₂⟩ := Prod.mk_eq_zero.1 e
      have hne : p q.2 ≠ 0 := fun h => by simpa [h] using hp1 q.2
      exact pair_ne_zero (H (σ q.1, q.2)) (Prod.ext ((mul_eq_zero.1 e₁).resolve_left hne)
        ((mul_eq_zero.1 e₂).resolve_left hne))
    · refine (key _ _ _ (pair_ne_zero (f x)) ?_).trans (normalize_self _ _)
      simp [v₁, hp x]
    · exact key _ _ _ (hP x) (by simp [v₁, h₀])
  have h₂ : P.Homotopic (ContinuousMap.const S3 (orthogonal c)) := by
    refine homotopic_of_family v₂ ?_ (fun x => ?_) fun x => ?_
    · rintro ⟨r, x⟩ e
      obtain ⟨e₁, e₂⟩ := Prod.mk_eq_zero.1 e
      set a := (c : EuclideanSpace ℂ (Fin 2)) 0 with ha
      set b := (c : EuclideanSpace ℂ (Fin 2)) 1 with hb
      simp only [orthogonal, ComplexSphere.mk_zero, ComplexSphere.mk_one, ← ha, ← hb] at e₁ e₂
      have m : (‖a‖ : ℂ) ^ 2 + (‖b‖ : ℂ) ^ 2 = 1 := by exact_mod_cast ComplexSphere.norm_sq_add c
      have k₁ := Complex.mul_conj' a
      have k₂ := Complex.mul_conj' b
      have hr : ((r : ℝ) : ℂ) = 0 := by
        linear_combination a * e₂ - b * e₁ - (r : ℝ) * k₁ - (r : ℝ) * k₂ - (r : ℝ) * m
      have hr' : (1 - (r : ℝ) : ℂ) * p x = 0 := by
        linear_combination conj a * e₁ + conj b * e₂ - (1 - (r : ℝ) : ℂ) * p x * k₁ -
          (1 - (r : ℝ) : ℂ) * p x * k₂ - (1 - (r : ℝ) : ℂ) * p x * m
      rw [hr, sub_zero, one_mul] at hr'
      simpa [hr'] using hp1 x
    · exact key _ _ _ (hP x) (by simp [v₂])
    · refine (key _ _ _ (pair_ne_zero (orthogonal c)) ?_).trans (normalize_self _ _)
      simp [v₂]
  rw [ComplexSphere.homotopic_iff_degree_eq.1 (h₁.trans h₂), ComplexSphere.degree,
    ContinuousMap.comp_const, ComplexSphere.exponent_const]

/-- **There is no null homotopy of the collapse turned twice.** -/
theorem false_of_filling (G : C(I × I × (ℝ × ℝ), S2))
    (h₀ : ∀ t u, (G (0, t, u)).1 =
      collapse (Complex.exp ((-(4 * π * t) : ℝ) * Complex.I) * plane u))
    (h₁ : ∀ t u, (G (1, t, u)).1 = collapse (plane u))
    (hl : ∀ s u, (G (s, 0, u)).1 = collapse (plane u))
    (hr : ∀ s u, (G (s, 1, u)).1 = collapse (plane u))
    (he : ∀ s t u, (1 ≤ |u.1| ∨ 1 ≤ |u.2|) → G (s, t, u) = pole) : False := by
  let param : ℝ → I := fun a => projIcc 0 1 zero_le_one ((1 + a) / 2)
  have hc : Continuous fun a : ℝ => clamp a := continuous_subtype_val.comp continuous_projIcc
  have hpc : Continuous param := continuous_projIcc.comp (by fun_prop)
  let F : C(I × S3, S2) := ⟨fun q => G
    (param ((q.1 : ℝ) * (square ((q.2 : EuclideanSpace ℂ (Fin 2)) 1)).1),
      param ((q.1 : ℝ) * (square ((q.2 : EuclideanSpace ℂ (Fin 2)) 1)).2),
      ((q.1 : ℝ) * (square ((q.2 : EuclideanSpace ℂ (Fin 2)) 0)).1,
        (q.1 : ℝ) * (square ((q.2 : EuclideanSpace ℂ (Fin 2)) 0)).2)), by
    have := G.continuous
    unfold square
    fun_prop⟩
  let z₀ : ℝ × ℂ := (G (param 0, param 0, (0, 0))).1
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : S3, hopf v₀ = z₀ := by
    have hq := (G (param 0, param 0, (0, 0))).2
    by_cases h : project z₀ (1, 0) = 0
    · have h' : project z₀ (0, 1) ≠ 0 := fun h' => by
        have a := congrArg Prod.fst h
        have b := congrArg Prod.snd h'
        simp [project] at a b
        have : (2 : ℂ) = 0 := by linear_combination a + b
        norm_num at this
      exact ⟨normalize _ h', (hopf_normalize _ _).trans (hopfVal_project hq h')⟩
    · exact ⟨normalize _ h, (hopf_normalize _ _).trans (hopfVal_project hq h)⟩
  obtain ⟨H, hH, hH0⟩ := exists_lift F v₀ fun x => by simp [F, hv₀, z₀]
  suffices hs : ∀ x, hopf (boundaryMap x) = hopf (H (1, x)) by
    have := degree_eq_zero_of_phase boundaryMap H hH0 hs
    rw [degree_boundaryMap] at this
    norm_num at this
  intro x
  rw [hH]
  refine (hopf_normalize (boundaryPair x) (boundaryPair_ne_zero x)).trans ?_
  set z := (x : EuclideanSpace ℂ (Fin 2)) 0 with hz
  set w := (x : EuclideanSpace ℂ (Fin 2)) 1 with hw
  set ζ := plane (square z) with hζ
  have hF : (F (1, x)).1 =
      (G (param (square w).1, param (square w).2, ((square z).1, (square z).2))).1 := by
    simp [F, ← hz, ← hw]
  rw [hF]
  change hopfVal (ζ, (height ζ : ℂ) * phase w) = _
  rcases edge_or_side x with h | h
  · have h1 : 1 ≤ ‖ζ‖ := one_le_norm_plane (h.imp (le_trans (by norm_num)) (le_trans (by norm_num)))
    rw [he _ _ _ h, ← collapse_of_one_le h1]
    have h0 : height ζ = 0 := Real.sqrt_eq_zero'.2 (max_le le_rfl (by nlinarith))
    simp [collapse, h0]
  · rw [← hw] at h
    have turn : ∀ β : ℂ, ‖β‖ = 1 → collapse (β * ζ) = hopfVal (ζ, (height ζ : ℂ) * conj β) := by
      intro β hβ
      simp only [collapse, hopfVal, size, height, norm_mul, hβ, one_mul, mul_one,
        Complex.norm_conj, map_mul, Complex.conj_conj, Complex.conj_ofReal]
      refine Prod.ext rfl ?_
      ring
    have one : ∀ a : ℝ, a = 1 ∨ a = -1 → (param a = 1 ∨ param a = 0) := fun a h =>
      h.imp (fun h => Subtype.ext (by simp [param, h])) fun h => Subtype.ext (by simp [param, h])
    rcases h with (h | h) | (h | h)
    · have : param (square w).1 = 1 := Subtype.ext (by simp [param, h])
      rw [this, h₁]
      simp [phase, h, collapse, ← hζ]
    · have hs : param (square w).1 = 0 := Subtype.ext (by simp [param, h])
      have ht : (param (square w).2 : ℝ) = (1 + (square w).2) / 2 := by
        have h2 := (projIcc (-1 : ℝ) 1 (by norm_num) (2 * w.im)).2
        exact congrArg Subtype.val (projIcc_of_mem (h := zero_le_one)
          ⟨by simp only [square, clamp]; linarith [h2.1],
            by simp only [square, clamp]; linarith [h2.2]⟩)
      rw [hs, h₀, turn _ (Complex.norm_exp_ofReal_mul_I _), ← Complex.exp_conj]
      congr 3
      simp only [phase, h, ht, map_mul, Complex.conj_ofReal, Complex.conj_I]
      norm_num
      congr 1
      ring
    all_goals
      have hp : phase w = 1 := by
        have he : Complex.exp ((2 * π * (1 + (square w).2) : ℝ) * Complex.I) = 1 := by
          rw [h]
          norm_num
          try rw [show (2 : ℂ) * (π : ℂ) * 2 * Complex.I = 2 * (2 * π * Complex.I) by ring]
          try exact_mod_cast Complex.exp_int_mul_two_pi_mul_I 2
        rw [phase, he]
        push_cast
        ring
      rw [hp, mul_one]
    · have : param (square w).2 = 1 := Subtype.ext (by simp [param, h])
      rw [this, hr]
      rfl
    · have : param (square w).2 = 0 := Subtype.ext (by simp [param, h])
      rw [this, hl]
      rfl

end HigherFusion.MapsExample.TwiceTurned

end
