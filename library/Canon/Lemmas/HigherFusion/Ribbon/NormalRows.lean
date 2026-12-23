import Canon.Lemmas.HigherFusion.Ribbon.SimplexFamily
import Canon.Lemmas.HigherFusion.Ribbon.PositiveTangent
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Tangent and normal fields from trivialisations of normal planes

A normal trivialisation of the curves of a simplex is given by two covectors at each point that
vanish together exactly on the tangent vectors of the fibres.  Read along a path their cross
product is a covector field that orients the curves, also where the height waits: there it sees
the vertical component alone, whose sign is that of the vertical component of the orientation.
The normal vector on which the covectors take the values `0` and `-1` is the framing.

## Main definitions

* `HigherFusion.Ribbon.IsNormalRows σ r`: the covectors.
* `HigherFusion.Ribbon.rowCovector`, `HigherFusion.Ribbon.rowTangent`,
  `HigherFusion.Ribbon.rowFraming`: the covector field and the two fields.

## Main results

* `HigherFusion.Ribbon.IsNormalRows.isFibreField`,
  `HigherFusion.Ribbon.IsNormalRows.continuousOn_rowFraming`,
  `HigherFusion.Ribbon.IsNormalRows.rowFraming_ne`.
-/

open Set Function Module
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion.Ribbon

open HigherBord

variable {k : Fin 3 → ℕ} {l : ℕ}

/-- Two covectors at the points of a simplex that trivialise the normal planes of its curves: they
are continuous, independent and vanish on the tangent vectors of the fibres. -/
structure IsNormalRows (σ : PBordSimplex 0 1 3 k l)
    (r : Total 0 3 l → Fin 2 → Fin 3 → ℝ) : Prop where
  continuousOn : ContinuousOn r σ.M
  independent : ∀ x ∈ σ.M, r x 0 ⨯₃ r x 1 ≠ 0
  vanish : ∀ x ∈ σ.M, ∀ w : Fin 3 → ℝ,
    IsTangent (Total.toAmbient '' σ.M) x.toAmbient (0, w, 0) → ∀ j, r x j ⬝ᵥ w = 0

/-- A covector read in coordinates along a path. -/
def chartRow (D : PathChart l) (r : Total 0 3 l → Fin 2 → Fin 3 → ℝ) (y : EuclideanThree × ℝ)
    (j : Fin 2) : Fin 3 → ℝ :=
  fun i => r (boxTotal D y) j i * pathFactor D y i

/-- The cross product of the two covectors, as a covector. -/
def rowCovector (D : PathChart l) (r : Total 0 3 l → Fin 2 → Fin 3 → ℝ)
    (y : EuclideanThree × ℝ) : EuclideanThree →L[ℝ] ℝ :=
  innerSL ℝ (WithLp.toLp 2 (chartRow D r y 0 ⨯₃ chartRow D r y 1))

/-- The tangent field of the orientation that the covectors induce. -/
def rowTangent (D : PathChart l) (σ : PBordSimplex 0 1 3 k l)
    (r : Total 0 3 l → Fin 2 → Fin 3 → ℝ) : EuclideanThree × ℝ → EuclideanThree :=
  unitTangent (chartFamily D σ.M) (rowCovector D r)

/-- The normal vector at which the covectors take the values `0` and `-1`. -/
def rowFraming (D : PathChart l) (r : Total 0 3 l → Fin 2 → Fin 3 → ℝ)
    (y : EuclideanThree × ℝ) : EuclideanThree :=
  WithLp.toLp 2 (-((chartRow D r y 0 ⨯₃ chartRow D r y 1) ⬝ᵥ
    (chartRow D r y 0 ⨯₃ chartRow D r y 1))⁻¹ •
      ((chartRow D r y 0 ⨯₃ chartRow D r y 1) ⨯₃ chartRow D r y 0))

/-- The cross product is continuous. -/
theorem _root_.ContinuousOn.crossProduct {X : Type*} [TopologicalSpace X] {s : Set X}
    {a b : X → Fin 3 → ℝ} (ha : ContinuousOn a s) (hb : ContinuousOn b s) :
    ContinuousOn (fun x => a x ⨯₃ b x) s := by
  have h : ∀ (c : X → Fin 3 → ℝ), ContinuousOn c s → ∀ i, ContinuousOn (fun x => c x i) s :=
    fun c hc i => (continuous_apply i).comp_continuousOn hc
  refine continuousOn_pi.2 fun i => ?_
  fin_cases i <;>
  · simp only [cross_apply]
    exact ((h a ha _).mul (h b hb _)).sub ((h a ha _).mul (h b hb _))

/-- A vector orthogonal to two independent vectors is a multiple of their cross product. -/
theorem exists_smul_cross_eq {a b w : Fin 3 → ℝ} (h : a ⨯₃ b ≠ 0) (ha : a ⬝ᵥ w = 0)
    (hb : b ⬝ᵥ w = 0) : ∃ t : ℝ, t • (a ⨯₃ b) = w := by
  have hcross : (a ⨯₃ b) ⨯₃ w = 0 := by
    rw [cross_cross_eq_smul_sub_smul]
    simp [ha, hb]
  by_contra hne
  exact crossProduct_ne_zero_iff_linearIndependent.2
    ((LinearIndependent.pair_iff' h).2 fun t ht => hne ⟨t, ht⟩) hcross

namespace IsPathChart

variable {I : ∀ i, IntSimplex (k i) l} {D : PathChart l} (hg : IsPathChart I D)
  {y e : EuclideanThree × ℝ}
include hg

/-- Where the parameters and the rectangle do not move, the coordinates move by their factors
alone. -/
theorem fderiv_boxCoord_of_rest
    (hl : ∀ j, fderiv ℝ (D.left j) (paramHeight y) (paramHeight e) = 0 ∧
      fderiv ℝ (D.width j) (paramHeight y) (paramHeight e) = 0)
    (he : e.2 = 0)
    (h : fderiv ℝ D.level (paramHeight y) (0, 1) = D.speed (paramHeight y) ∨ e.1 2 = 0)
    (i : Fin 3) : fderiv ℝ (boxCoord D i) y e = pathFactor D y i * e.1 i := by
  have hline : HasDerivAt (fun r : ℝ => y + r • e) e 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const e |>.const_add y
  have hph : HasDerivAt (fun r : ℝ => paramHeight (y + r • e)) (paramHeight e) 0 :=
    paramHeight.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  have hrest : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f →
      fderiv ℝ f (paramHeight y) (paramHeight e) = 0 →
      HasDerivAt (fun r : ℝ => f (paramHeight (y + r • e))) 0 0 := fun {f} hf h0 =>
    (((hf.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ) hph
      (by simp)).congr_deriv h0
  have h1 := ((hg.contDiff_boxCoord i).differentiable (by simp) y).hasFDerivAt
    |>.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hc : ∀ j : Fin 3, HasDerivAt (fun r : ℝ => (y + r • e).1 j) (e.1 j) 0 := fun j => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.1 j)).const_add (y.1 j)
  obtain rfl | rfl | rfl := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i
  · refine h1.unique (((hrest (hg.smooth_left 0) (hl 0).1).add
      ((hrest (hg.smooth_width 0) (hl 0).2).mul (hc 0))).congr_deriv ?_)
    simp [pathFactor]
  · refine h1.unique (((hrest (hg.smooth_left 1) (hl 1).1).add
      ((hrest (hg.smooth_width 1) (hl 1).2).mul
        (((hc 1).add_const (1 : ℝ)).div_const 2))).congr_deriv ?_)
    simp [pathFactor]
    ring
  · rw [hg.fderiv_boxCoord_two, show paramHeight e = (0, e.1 2) from Prod.ext he rfl,
      apply_prod_split, Prod.mk_zero_zero, map_zero, zero_add]
    rcases h with h | h <;> simp [pathFactor, mul_comm, h]

end IsPathChart

namespace IsNormalRows

variable {σ : PBordSimplex 0 1 3 k l} {r : Total 0 3 l → Fin 2 → Fin 3 → ℝ}
  {I : ∀ i, IntSimplex (k i) l} {D : PathChart l} (hr : IsNormalRows σ r) (hg : IsPathChart I D)
include hr hg

/-- The covectors in coordinates are continuous. -/
theorem continuousOn_chartRow (j : Fin 2) :
    ContinuousOn (fun y => chartRow D r y j) (chartFamily D σ.M) := by
  refine continuousOn_pi.2 fun i => ContinuousOn.mul ?_ ?_
  · exact ((continuous_apply i).comp (continuous_apply j)).comp_continuousOn
      (hr.continuousOn.comp hg.continuous_boxTotal.continuousOn
        fun y (hy : y ∈ chartFamily D σ.M) => hy.1)
  · have hw := fun j => (hg.smooth_width j).continuous.comp paramHeight.continuous
    refine Continuous.continuousOn ?_
    obtain rfl | rfl | rfl := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i
    · exact hw 0
    · exact (hw 1).div_const 2
    · exact hg.continuous_speed.comp paramHeight.continuous

variable (hI : I = σ.I) {y : EuclideanThree × ℝ} (hy : y ∈ chartFamily D σ.M)
include hI hy

/-- Where the height waits, the curves of the simplex are transverse to the levels. -/
theorem cross_two_ne_zero (h : D.speed (paramHeight y) = 0) :
    (r (boxTotal D y) 0 ⨯₃ r (boxTotal D y) 1) 2 ≠ 0 := by
  obtain ⟨m, hm⟩ : ∃ m, D.level (paramHeight y) ∈
      Icc ((I 2).a m (D.point (paramHeight y))) ((I 2).b m (D.point (paramHeight y))) := by
    rcases hg.climb_or_wait y.2 _ hy.2 with ⟨h', -⟩ | ⟨-, hm⟩
    · exact absurd h (show D.speed (paramHeight y) ≠ 0 from h'.ne')
    · exact hm
  subst hI
  obtain ⟨-, c, F, -, hF, -, honto⟩ := σ.cut_submersive 2 m _ hy.1 hm.1 hm.2
  obtain ⟨e, he, hew⟩ := honto (fun _ => 1, 0) ⟨trivial, zero_mem _⟩
  have he2 : e.2.2 = 0 := congrArg Prod.snd hew
  have he1 : e.2.1 2 = 1 := congrFun (congrArg Prod.fst hew) ⟨2, le_rfl⟩
  have ht : IsTangent (Total.toAmbient '' σ.M) (boxTotal D y).toAmbient (0, e.2.1, 0) :=
    fun c' G hG => by
      rw [show ((0, e.2.1, 0) : Ambient 0 3 l) = e from
        Prod.ext (Subsingleton.elim _ _) (Prod.ext rfl he2.symm)]
      exact LinearMap.mem_ker.1 ((hF.ker_fderiv_eq hG (mem_image_of_mem _ hy.1)).le
        (LinearMap.mem_ker.2 he))
  obtain ⟨t, hte⟩ := exists_smul_cross_eq (hr.independent _ hy.1) (hr.vanish _ hy.1 _ ht 0)
    (hr.vanish _ hy.1 _ ht 1)
  intro h0
  have h2 := congrFun hte 2
  simp [he1, h0] at h2

/-- The covectors in coordinates are independent. -/
theorem cross_ne_zero : chartRow D r y 0 ⨯₃ chartRow D r y 1 ≠ 0 := by
  have h0 : pathFactor D y 0 ≠ 0 := (hg.width_pos 0 _).ne'
  have h1 : pathFactor D y 1 ≠ 0 := (div_pos (hg.width_pos 1 _) two_pos).ne'
  intro h
  set a := r (boxTotal D y) 0
  set b := r (boxTotal D y) 1
  set f := pathFactor D y
  have e : ∀ i, chartRow D r y 0 i = a i * f i ∧ chartRow D r y 1 i = b i * f i :=
    fun i => ⟨rfl, rfl⟩
  have h2 := congrFun h 2
  simp only [cross_apply, Matrix.cons_val, Pi.zero_apply, (e _).1, (e _).2] at h2
  have hz : (a ⨯₃ b) 2 = 0 := by
    simp only [cross_apply, Matrix.cons_val]
    exact mul_left_cancel₀ (mul_ne_zero h0 h1) (by linear_combination h2)
  by_cases hf2 : f 2 = 0
  · exact hr.cross_two_ne_zero hg hI hy hf2 hz
  refine hr.independent _ hy.1 (funext fun i => ?_)
  have g0 := congrFun h 0
  have g1 := congrFun h 1
  simp only [cross_apply, Matrix.cons_val, Pi.zero_apply, (e _).1, (e _).2] at g0 g1
  obtain rfl | rfl | rfl := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i
  · simp only [cross_apply, Matrix.cons_val, Pi.zero_apply]
    exact mul_left_cancel₀ (mul_ne_zero h1 hf2) (by linear_combination g0)
  · simp only [cross_apply, Matrix.cons_val, Pi.zero_apply]
    exact mul_left_cancel₀ (mul_ne_zero h0 hf2) (by linear_combination g1)
  · exact hz

/-- Where the parameters and the rectangle rest along a tangent vector of the fibre, the covectors
in coordinates vanish on it. -/
theorem rows_eq_zero {u : EuclideanThree} (hu : IsTangent (chartFamily D σ.M) y (u, 0))
    (hrest : fderiv ℝ (fun p => (D.point p).1) (paramHeight y) (paramHeight (u, (0 : ℝ))) = 0)
    (hH : fderiv ℝ D.level (paramHeight y) (0, 1) = D.speed (paramHeight y) ∨ u 2 = 0)
    (hl : ∀ j, fderiv ℝ (D.left j) (paramHeight y) (paramHeight (u, (0 : ℝ))) = 0 ∧
      fderiv ℝ (D.width j) (paramHeight y) (paramHeight (u, (0 : ℝ))) = 0) :
    ∀ j, chartRow D r y j ⬝ᵥ u.ofLp = 0 := by
  have hv : chartVelocity D y (u, 0) = (0, fun i => pathFactor D y i * u i, 0) :=
    Prod.ext rfl (Prod.ext (funext fun i => hg.fderiv_boxCoord_of_rest hl rfl hH i) hrest)
  have hw := (hg.isTangent_iff hI hy _).1 hu
  rw [hv] at hw
  intro j
  rw [← hr.vanish _ hy.1 _ hw j]
  exact Finset.sum_congr rfl fun i _ => by simp only [chartRow]; ring

/-- Where the height climbs, a tangent vector of the fibre is a multiple of the cross product. -/
theorem exists_smul_of_speed {u : EuclideanThree} (hu : IsTangent (chartFamily D σ.M) y (u, 0))
    (h : D.speed (paramHeight y) ≠ 0) :
    ∃ t : ℝ, t • (chartRow D r y 0 ⨯₃ chartRow D r y 1) = u.ofLp := by
  rcases hg.climb_or_wait y.2 _ hy.2 with ⟨-, h', h'', hj⟩ | ⟨h', -⟩
  · have hph : paramHeight (u, (0 : ℝ)) = u 2 • ((0, 1) : ℝ × ℝ) := by simp [paramHeight_apply]
    have hrows := hr.rows_eq_zero hg hI hy hu
      (by rw [hph, map_smul]; exact (congrArg _ h'').trans (smul_zero _)) (.inl h') fun j =>
        ⟨by rw [hph, map_smul]; exact (congrArg _ (hj j).1).trans (smul_zero _),
          by rw [hph, map_smul]; exact (congrArg _ (hj j).2).trans (smul_zero _)⟩
    exact exists_smul_cross_eq (hr.cross_ne_zero hg hI hy) (hrows 0) (hrows 1)
  · exact absurd h' h

/-- The values of the covectors on the framing. -/
theorem dot_rowFraming : chartRow D r y 0 ⬝ᵥ (rowFraming D r y).ofLp = 0 ∧
    chartRow D r y 1 ⬝ᵥ (rowFraming D r y).ofLp = -1 ∧
    (chartRow D r y 0 ⨯₃ chartRow D r y 1) ⬝ᵥ (rowFraming D r y).ofLp = 0 := by
  set a := chartRow D r y 0 with ha
  set b := chartRow D r y 1 with hb
  have h0 : (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b) ≠ 0 := fun e =>
    hr.cross_ne_zero hg hI hy (dotProduct_self_eq_zero.1 e)
  have h2 : b ⬝ᵥ (a ⨯₃ b) ⨯₃ a = (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b) := by
    rw [triple_product_permutation]
  simp only [rowFraming, ← ha, ← hb, dotProduct_smul, dot_cross_self, dot_self_cross,
    h2, smul_eq_mul, neg_mul, inv_mul_cancel₀ h0, mul_zero, and_self]

/-- A tangent vector of the fibre on which the cross product vanishes is zero. -/
theorem eq_zero_of_rowCovector {u : EuclideanThree}
    (hu : IsTangent (chartFamily D σ.M) y (u, 0)) (h : rowCovector D r y u = 0) : u = 0 := by
  have hdot : (chartRow D r y 0 ⨯₃ chartRow D r y 1) ⬝ᵥ u.ofLp = 0 := by
    rw [← h, rowCovector, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]
    simp
  have hph : paramHeight (u, (0 : ℝ)) = u 2 • ((0, 1) : ℝ × ℝ) := by
    simp [paramHeight_apply]
  obtain ⟨hrest, hH, hl⟩ :
      fderiv ℝ (fun p => (D.point p).1) (paramHeight y) (paramHeight (u, (0 : ℝ))) = 0 ∧
        (fderiv ℝ D.level (paramHeight y) (0, 1) = D.speed (paramHeight y) ∨ u 2 = 0) ∧
        ∀ j, fderiv ℝ (D.left j) (paramHeight y) (paramHeight (u, (0 : ℝ))) = 0 ∧
          fderiv ℝ (D.width j) (paramHeight y) (paramHeight (u, (0 : ℝ))) = 0 := by
    simp only [hph, map_smul]
    rcases hg.climb_or_wait y.2 _ hy.2 with ⟨-, h', h'', hj⟩ | ⟨h', -⟩
    · exact ⟨(congrArg _ h'').trans (smul_zero _), .inl h', fun j =>
        ⟨(congrArg _ (hj j).1).trans (smul_zero _), (congrArg _ (hj j).2).trans (smul_zero _)⟩⟩
    · replace h' : D.speed (paramHeight y) = 0 := h'
      have hz : (chartRow D r y 0 ⨯₃ chartRow D r y 1) 2 * u 2 = 0 := by
        refine Eq.trans ?_ hdot
        rw [dotProduct, Fin.sum_univ_three]
        simp [chartRow, pathFactor, h', cross_apply]
      have hc : (chartRow D r y 0 ⨯₃ chartRow D r y 1) 2 ≠ 0 := by
        refine fun h0 => hr.cross_ne_zero hg hI hy (funext fun i => ?_)
        obtain rfl | rfl | rfl := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i
        · simp [chartRow, pathFactor, h', cross_apply]
        · simp [chartRow, pathFactor, h', cross_apply]
        · exact h0
      have hu2 := (mul_eq_zero.1 hz).resolve_left hc
      simp [hu2]
  have hrows := hr.rows_eq_zero hg hI hy hu hrest hH hl
  obtain ⟨t, ht⟩ := exists_smul_cross_eq (hr.cross_ne_zero hg hI hy) (hrows 0) (hrows 1)
  rw [← ht, dotProduct_smul, smul_eq_mul, mul_eq_zero, dotProduct_self_eq_zero] at hdot
  rcases hdot with ht0 | h0
  · exact PiLp.ext fun i => by simpa [ht0] using (congrFun ht i).symm
  · exact absurd h0 (hr.cross_ne_zero hg hI hy)

omit hy in
/-- The cross product orients the fibres. -/
theorem orientsFibres : OrientsFibres (chartFamily D σ.M) (rowCovector D r) :=
  ⟨(innerSL ℝ).continuous.comp_continuousOn ((PiLp.continuous_toLp 2 _).comp_continuousOn
    ((hr.continuousOn_chartRow hg 0).crossProduct (hr.continuousOn_chartRow hg 1))),
    fun _ hy _ => hr.eq_zero_of_rowCovector hg hI hy⟩

omit hy in
/-- The tangent of the induced orientation is a field along the fibres. -/
theorem isFibreField : IsFibreField (chartFamily D σ.M) (rowTangent D σ r) :=
  (hg.isCurveFamily hI).isFibreField_unitTangent (hr.orientsFibres hg hI)

omit hy in
/-- The framing is continuous. -/
theorem continuousOn_rowFraming : ContinuousOn (rowFraming D r) (chartFamily D σ.M) := by
  have h := (hr.continuousOn_chartRow hg 0).crossProduct (hr.continuousOn_chartRow hg 1)
  have hd : ContinuousOn (fun y => (chartRow D r y 0 ⨯₃ chartRow D r y 1) ⬝ᵥ
      (chartRow D r y 0 ⨯₃ chartRow D r y 1)) (chartFamily D σ.M) := by
    exact continuousOn_finsetSum _ fun i _ =>
      ((continuous_apply i).comp_continuousOn h).mul ((continuous_apply i).comp_continuousOn h)
  exact (PiLp.continuous_toLp 2 _).comp_continuousOn
    ((hd.inv₀ fun y hy h0 => hr.cross_ne_zero hg hI hy (dotProduct_self_eq_zero.1 h0)).neg.smul
      (h.crossProduct (hr.continuousOn_chartRow hg 0)))

/-- The cross product vanishes on the framing, which is not zero; so it is nowhere tangent. -/
theorem rowFraming_ne (t : ℝ) : rowFraming D r y ≠ t • rowTangent D σ r y := by
  intro h
  set a := chartRow D r y 0 with ha
  set b := chartRow D r y 1 with hb
  have h1 := congrArg (rowCovector D r y) h
  rw [map_smul, rowTangent, ((hg.isCurveFamily hI).unitTangent_spec (hr.orientsFibres hg hI) hy).2,
    smul_eq_mul, mul_one, rowCovector, innerSL_apply_apply, rowFraming, ← ha, ← hb,
    EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm, dotProduct_smul,
    dot_self_cross, smul_zero] at h1
  subst h1
  rw [zero_smul, rowFraming, ← ha, ← hb] at h
  have h2 : b ⬝ᵥ (a ⨯₃ b) ⨯₃ a = (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b) := by
    rw [triple_product_permutation]
  have h0 : (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b) ≠ 0 := fun e =>
    hr.cross_ne_zero hg hI hy (dotProduct_self_eq_zero.1 e)
  have h3 := congrArg (fun z : EuclideanThree => b ⬝ᵥ z.ofLp) h
  simp only [WithLp.ofLp_zero, dotProduct_zero, dotProduct_smul, h2, smul_eq_mul, neg_mul,
    inv_mul_cancel₀ h0] at h3
  exact absurd h3 (by norm_num)

end IsNormalRows

end HigherFusion.Ribbon
