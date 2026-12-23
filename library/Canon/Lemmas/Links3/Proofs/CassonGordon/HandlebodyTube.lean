import Canon.Lemmas.Analysis.ThinTube
import Canon.Lemmas.CassonGordon.Filling.SurgeryMap
import Canon.Lemmas.Kirby.HopfTubeWinding
import Canon.Lemmas.Knot.SolidTorusWinding

/-!
# A tube about the cores of the standard handlebody

The cores of the open standard handlebody are a link in it, and tubes of small radius are a tubular
neighbourhood of this link.

## Main definitions and results

* `Published3.Links.HandlebodySurgery.coreTube`: the tubular neighbourhood.
* `Published3.Links.HandlebodySurgery.mem_openTube_iff`,
  `Published3.Links.HandlebodySurgery.mem_boundaryTorus_iff`: its interior and its boundary tori.
-/

open Set Surface.StandardModel Knot.CassonGordon.Filling
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.HandlebodySurgery

variable {g : ℕ} {δ : ℝ}

/-- The radial contraction of the plane onto the open disc of radius `δ / √2`. -/
def contract (δ : ℝ) : ℂ → ℂ := OpenPartialHomeomorph.univBall (0 : ℂ) (δ / √2)

/-- The contraction multiplies by a positive number. -/
theorem contract_apply (hδ : 0 < δ) (w : ℂ) :
    contract δ w = ((δ / √2 * (√(1 + ‖w‖ ^ 2))⁻¹ : ℝ) : ℂ) * w :=
  Kirby.univBall_zero_apply (by positivity) w

/-- On the unit circle the contraction multiplies by `δ / 2`. -/
theorem contract_of_norm_eq_one (hδ : 0 < δ) {w : ℂ} (hw : ‖w‖ = 1) :
    contract δ w = ((δ / 2 : ℝ) : ℂ) * w := by
  rw [contract_apply hδ, hw]
  have h : δ / √2 * (√(1 + 1 ^ 2))⁻¹ = δ / 2 := by
    have h2 : √(1 + 1 ^ 2 : ℝ) = √2 := by norm_num
    rw [h2, div_mul_eq_mul_div, div_eq_iff (by positivity), ← div_eq_mul_inv,
      div_eq_iff (by positivity), mul_assoc, Real.mul_self_sqrt (by norm_num)]
    ring
  rw [h]

/-- The square of the modulus of a contracted point. -/
theorem norm_contract_sq (hδ : 0 < δ) (w : ℂ) :
    ‖contract δ w‖ ^ 2 = (δ / 2) ^ 2 * (2 * ‖w‖ ^ 2 / (1 + ‖w‖ ^ 2)) := by
  rw [contract_apply hδ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
    mul_pow, div_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp

/-- The contraction carries the open unit disc to the disc of radius `δ / 2`. -/
theorem norm_contract_lt_iff (hδ : 0 < δ) (w : ℂ) : ‖contract δ w‖ < δ / 2 ↔ ‖w‖ < 1 := by
  rw [← sq_lt_sq₀ (norm_nonneg _) (by positivity), norm_contract_sq hδ,
    mul_lt_iff_lt_one_right (by positivity), div_lt_one (by positivity),
    ← sq_lt_sq₀ (norm_nonneg _) zero_le_one, one_pow]
  constructor <;> intro h <;> linarith

/-- The contraction carries the unit circle to the circle of radius `δ / 2`. -/
theorem norm_contract_eq_iff (hδ : 0 < δ) (w : ℂ) : ‖contract δ w‖ = δ / 2 ↔ ‖w‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_contract_sq hδ,
    mul_eq_left₀ (by positivity), div_eq_one_iff_eq (by positivity),
    ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow]
  constructor <;> intro h <;> linarith

/-- Contracted points are close to zero. -/
theorem norm_contract_lt (hδ : 0 < δ) (w : ℂ) : ‖contract δ w‖ < δ := by
  refine (mem_ball_zero_iff.1 (ThinTube.univBall_mem_ball (by positivity) w)).trans_le ?_
  exact div_le_self hδ.le (Real.one_le_sqrt.2 (by norm_num))

/-- The parametrisation of the tube about a core. -/
def tubeFun (δ : ℝ) (i : Fin g) (p : ℝ × ℂ) : E3 :=
  torusPoint i (Circle.exp p.1) (contract δ p.2)

/-- The position of a point of the tube in the meridian disc. -/
theorem toCore_tubeFun (h : IsThinRadius g δ) (i : Fin g) (p : ℝ × ℂ) :
    toCore i (tubeFun δ i p) = contract δ p.2 :=
  toCore_torusPoint i (Circle.norm_coe _) ((norm_contract_lt h.1 _).trans_le (h.le_coreRadius i))

/-- The parametrisation is smooth. -/
theorem contDiff_tubeFun (i : Fin g) : ContDiff ℝ ∞ (tubeFun δ i) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => ((Circle.exp p.1 : Circle) : ℂ) := by
    simp only [Circle.coe_exp]
    exact Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)
  exact (contDiff_torusPoint i).comp
    (h1.prodMk (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd))

/-- The differential of the parametrisation is injective. -/
theorem fderiv_tubeFun_injective (h : IsThinRadius g δ) (i : Fin g) (p : ℝ × ℂ) :
    Function.Injective (fderiv ℝ (tubeFun δ i) p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hd : DifferentiableAt ℝ (tubeFun δ i) p := (contDiff_tubeFun i).differentiable (by simp) p
  have hax : toAxis i (tubeFun δ i p) ≠ 0 := toAxis_ne_zero_of_norm_toCore_lt (by
    rw [toCore_tubeFun h]
    exact (norm_contract_lt h.1 _).trans_le (h.le_coreRadius i))
  have hψ : DifferentiableAt ℝ (contract δ) p.2 :=
    (OpenPartialHomeomorph.contDiff_univBall (n := 1)).differentiable (by norm_num) _
  -- the meridian coordinate
  have h2 : v.2 = 0 := by
    have h3 := fderiv_comp p ((contDiffAt_toCore i hax (n := 1)).differentiableAt (by norm_num)) hd
    have h4 : toCore i ∘ tubeFun δ i = contract δ ∘ Prod.snd := funext fun q => toCore_tubeFun h i q
    rw [h4, fderiv_comp p hψ differentiableAt_snd, fderiv_snd] at h3
    have h5 := DFunLike.congr_fun h3 v
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hv, map_zero] at h5
    exact (injective_iff_map_eq_zero _).1
      (ThinTube.injective_fderiv_univBall (div_pos h.1 (by positivity)) p.2) _ h5
  -- the angle along the core
  have h1 : v.1 = 0 := by
    set r : ℝ := coreRadius g + (contract δ p.2).re
    have hr : 0 < r := by
      have := (Complex.abs_re_le_norm _).trans_lt
        ((norm_contract_lt h.1 p.2).trans_le (h.le_coreRadius i))
      linarith [neg_abs_le (contract δ p.2).re]
    have h3 : HasDerivAt (fun s : ℝ => toAxis i (tubeFun δ i (p + s • v)))
        (fderiv ℝ (toAxis i) (tubeFun δ i p) (fderiv ℝ (tubeFun δ i) p v)) 0 := by
      have h4 : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
      have h5 : HasFDerivAt (tubeFun δ i) (fderiv ℝ (tubeFun δ i) p) (p + (0 : ℝ) • v) := by
        simpa using hd.hasFDerivAt
      have h6 : HasFDerivAt (toAxis i) (fderiv ℝ (toAxis i) (tubeFun δ i p))
          (tubeFun δ i (p + (0 : ℝ) • v)) := by
        simpa using ((contDiff_toAxis i (n := 1)).differentiable (by norm_num) _).hasFDerivAt
      exact h6.comp_hasDerivAt 0 (h5.comp_hasDerivAt 0 h4)
    have h7 : (fun s : ℝ => toAxis i (tubeFun δ i (p + s • v))) =
        fun s : ℝ => (r : ℂ) * Complex.exp ((p.1 + s * v.1 : ℝ) * Complex.I) := by
      funext s
      rw [tubeFun, toAxis_torusPoint, Circle.coe_exp]
      simp [h2, r]
    have h8 : HasDerivAt (fun s : ℝ => (r : ℂ) * Complex.exp ((p.1 + s * v.1 : ℝ) * Complex.I))
        ((r : ℂ) * (Complex.exp ((p.1 : ℝ) * Complex.I) * (v.1 * Complex.I))) 0 := by
      have h9 : HasDerivAt (fun s : ℝ => ((p.1 + s * v.1 : ℝ) : ℂ) * Complex.I)
          (v.1 * Complex.I) 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1
        simpa using this.ofReal_comp.mul_const Complex.I
      simpa using (h9.cexp).const_mul (r : ℂ)
    rw [h7, hv, map_zero] at h3
    have h9 := h8.unique h3
    simpa [hr.ne', Complex.exp_ne_zero] using h9
  exact Prod.ext h1 h2

/-- The tubes about the cores are embedded and disjoint. -/
theorem tubeFun_injective (h : IsThinRadius g δ) (i j : Fin g) (s t : ℝ) (w w' : ℂ)
    (hst : tubeFun δ i (s, w) = tubeFun δ j (t, w')) :
    i = j ∧ w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hij : i = j := by
    by_contra hij
    have h1 := h.lt_norm_toCore hij (q := tubeFun δ i (s, w)) (by
      rw [toCore_tubeFun h]
      exact (norm_contract_lt h.1 _).le)
    rw [hst, toCore_tubeFun h] at h1
    exact h1.not_gt (norm_contract_lt h.1 _)
  subst hij
  have h1 : contract δ w = contract δ w' := by
    rw [← toCore_tubeFun h i (s, w), hst, toCore_tubeFun h]
  have h2 := congrArg (toAxis i) hst
  rw [tubeFun, tubeFun, toAxis_torusPoint, toAxis_torusPoint, h1] at h2
  have hr : 0 < coreRadius g + (contract δ w').re := by
    have := (Complex.abs_re_le_norm _).trans_lt
      ((norm_contract_lt h.1 w').trans_le (h.le_coreRadius i))
    linarith [neg_abs_le (contract δ w').re]
  have h3 : Circle.exp s = Circle.exp t :=
    Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h2)
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h3
  exact ⟨rfl, ThinTube.injective_univBall h1, k, by rw [hk]; ring⟩

/-- The cores of the standard handlebody, as a link in space. -/
def spaceCores (h : IsThinRadius g δ) : Knot.Link (𝓡 3) E3 g where
  toFun i t := tubeFun δ i (t, 0)
  contMDiff' i := Knot.Tube.contMDiff_comp_curve
    (Knot.Tube.contMDiff_of_contDiff (contDiff_tubeFun i)) contDiff_id contDiff_const
  periodic' i t := by simp [tubeFun]
  mfderiv_ne_zero' i t := Knot.Tube.mfderiv_comp_ne_zero
    (Knot.Tube.contMDiff_of_contDiff (contDiff_tubeFun i)) (hasDerivAt_id t)
    (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero) (by
      rw [Knot.Tube.mfderiv_eq_fderiv_of_euclidean]
      exact fderiv_tubeFun_injective h i _)
  injective' i j s t hst := by
    obtain ⟨h1, -, h2⟩ := tubeFun_injective h i j s t 0 0 hst
    exact ⟨h1, h2⟩

/-- The tubes about the cores, in space. -/
def spaceTube (h : IsThinRadius g δ) : Knot.Tube (spaceCores h) where
  toFun i := tubeFun δ i
  contMDiff' i := Knot.Tube.contMDiff_of_contDiff (contDiff_tubeFun i)
  periodic' i t w := by simp [tubeFun]
  mfderiv_injective' i p := by
    rw [Knot.Tube.mfderiv_eq_fderiv_of_euclidean]
    exact fderiv_tubeFun_injective h i p
  injective' := tubeFun_injective h
  core' i t := rfl

/-- The open standard handlebody. -/
def openHandlebody (g : ℕ) : TopologicalSpace.Opens E3 :=
  ⟨{q | defect g q < 0}, isOpen_lt (contDiff_defect g).continuous continuous_const⟩

/-- The tubes lie in the open handlebody. -/
theorem tubeFun_mem (h : IsThinRadius g δ) (i : Fin g) (p : ℝ × ℂ) :
    tubeFun δ i p ∈ openHandlebody g :=
  (h.2 i).2 _ (by rw [toCore_tubeFun h]; exact (norm_contract_lt h.1 _).le)

/-- The tubular neighbourhood of the cores in the open standard handlebody. -/
def coreTube (h : IsThinRadius g δ) :
    Knot.Tube ((spaceCores h).restrict (openHandlebody g) fun i t => tubeFun_mem h i (t, 0)) :=
  (spaceTube h).restrict (openHandlebody g) _ (tubeFun_mem h)

/-- The points of the tubular neighbourhood. -/
theorem coe_coreTube (h : IsThinRadius g δ) (i : Fin g) (p : ℝ × ℂ) :
    (coreTube h i p : E3) = tubeFun δ i p := rfl

/-- A point near a core lies on the tube about it. -/
theorem exists_tubeFun_eq (h : IsThinRadius g δ) (i : Fin g) {q : E3}
    (hq : ‖toCore i q‖ ≤ δ / 2) : ∃ p, tubeFun δ i p = q := by
  have h1 : toCore i q ∈ (OpenPartialHomeomorph.univBall (0 : ℂ) (δ / √2)).target := by
    rw [OpenPartialHomeomorph.univBall_target _ (div_pos h.1 (by positivity)), mem_ball_zero_iff]
    refine hq.trans_lt (div_lt_div_of_pos_left h.1 (by positivity) ?_)
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨((toAxis i q).arg, (OpenPartialHomeomorph.univBall (0 : ℂ) (δ / √2)).symm (toCore i q)),
    ?_⟩
  refine Eq.trans ?_ (torusPoint_toCore i q)
  exact congrArg (torusPoint i _) ((OpenPartialHomeomorph.univBall (0 : ℂ) (δ / √2)).right_inv h1)

/-- The open tubular neighbourhood consists of the points closer than `δ / 2` to a core. -/
theorem mem_openTube_iff (h : IsThinRadius g δ) (x : openHandlebody g) :
    x ∈ (coreTube h).openTube ↔ ∃ i : Fin g, ‖toCore i x.1‖ < δ / 2 := by
  constructor
  · intro hx
    obtain ⟨i, ⟨p, ⟨-, hp⟩, rfl⟩⟩ := mem_iUnion.1 hx
    refine ⟨i, ?_⟩
    rw [coe_coreTube, toCore_tubeFun h, norm_contract_lt_iff h.1]
    exact mem_ball_zero_iff.1 hp
  · rintro ⟨i, hi⟩
    obtain ⟨p, hp⟩ := exists_tubeFun_eq h i hi.le
    refine mem_iUnion.2 ⟨i, p, ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩, Subtype.ext hp⟩
    rwa [← norm_contract_lt_iff h.1, ← toCore_tubeFun h i p, hp]

/-- The boundary torus about a core consists of the points at the distance `δ / 2` from it. -/
theorem mem_boundaryTorus_iff (h : IsThinRadius g δ) (i : Fin g) (x : openHandlebody g) :
    x ∈ (coreTube h).boundaryTorus i ↔ ‖toCore i x.1‖ = δ / 2 := by
  constructor
  · rintro ⟨p, ⟨-, hp⟩, rfl⟩
    rw [coe_coreTube, toCore_tubeFun h, norm_contract_eq_iff h.1]
    exact mem_sphere_zero_iff_norm.1 hp
  · intro hi
    obtain ⟨p, hp⟩ := exists_tubeFun_eq h i hi.le
    refine ⟨p, ⟨mem_univ _, mem_sphere_zero_iff_norm.2 ?_⟩, Subtype.ext hp⟩
    rwa [← norm_contract_eq_iff h.1, ← toCore_tubeFun h i p, hp]

end Published3.Links.HandlebodySurgery
