/-
The numbers of the classes of triangles of the surgeries on the unknot with a positive framing.
-/
import Canon.Lemmas.FurtherTheory.PositiveFraming.UnknotShift
import Canon.Lemmas.FurtherNotions.ReversedLens.Multiplicity

/-!
# The numbers of the triangles of a positively framed unknot

Between the circles `y = 0`, `x = 0` and `y = p x + π / 2` of the torus of two angles the straight
triangles of a negatively framed unknot, reflected in the axis `x = 0`, cover the plane with the
opposite orientation.  So `μ - 2 n_z` is `-1` for the first of them, the first Chern class takes the
value `l = 2 k + (p mod 2)` on a generator of the periodic domains, of square `p`, and the number
`(c₁² - 2 χ - 3 σ) / 4` of the class is `(l² - 5 p) / (4 p)`.

## Main definitions

* `FurtherNotions.ReversedLens.corner p k`: the last corner of the `k`-th triangle.
* `FurtherNotions.ReversedLens.triangle`: its class.

## Main results

* `FurtherNotions.ReversedLens.hasShiftedIndex_triangle`: the number `μ - 2 n_z`.
* `FurtherNotions.ReversedLens.hasTriangleShift_triangle_iff`: the number `(c₁² - 2 χ - 3 σ) / 4`.
-/

open scoped Real
open Set HeegaardFloer HeegaardFloer.AngleTorus HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk
  HeegaardFloer.PlaneModel

noncomputable section

namespace FurtherNotions.ReversedLens

open FloerAnalysis FramedUnknot TriangleModel PlaneTriangle StraightTriangle

/-- The last corner of the `k`-th triangle for the framing `p`. -/
def corner (p : ℕ) (k : ℤ) : AngleTorus := proj (-(height k / p) : ℝ)

variable {p : ℕ}

/-- The last corner depends on `k` modulo `p` only. -/
theorem corner_add (hp : 0 < p) (k : ℤ) : corner p (k + p) = corner p k := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  refine Prod.ext (Circle.exp_eq_exp.2 ⟨-1, ?_⟩) (by simp [corner, proj, AngleTorus.mk])
  simp only [Complex.ofReal_re, height]
  push_cast
  field_simp
  ring

/-- **The triangles of a positively framed unknot**, with the corners on the circles `x = 0` and
`y = 0` in the other order. -/
theorem isStraightTriangle (hp : 0 < p) (k : ℤ) :
    IsStraightTriangle (range (curveB 0)) (range (curveA 0)) (range (curveC p 0)) (proj 0)
      (corner p k) (proj ((π / 2 : ℝ) * Complex.I)) 0 (height k * Complex.I)
      (-(height k / p) : ℝ) where
  first t := proj_mem_curveB.2 (by simp)
  second t := proj_mem_curveA.2 (by simp)
  third t := proj_mem_curveC.2 (Circle.exp_eq_one.2 ⟨k, by
    have hp' : (p : ℝ) ≠ 0 := by positivity
    simp
    rw [height]
    field_simp
    ring⟩)
  proj_left := rfl
  proj_top := by rw [zero_add]; rfl
  proj_right := Prod.ext (by simp [proj, AngleTorus.mk]) (by simp [proj, AngleTorus.mk, exp_height])
  pos := by
    have h := height_ne_zero k
    have e : ((starRingEnd ℂ) (height k * Complex.I) * ((-(height k / p) : ℝ) : ℂ)).im =
        height k ^ 2 / p := by
      simp
      ring
    rw [e]
    positivity

/-- The next triangle with the same corners. -/
theorem isStraightTriangle_next (hp : 0 < p) (k : ℤ) :
    IsStraightTriangle (range (curveB 0)) (range (curveA 0)) (range (curveC p 0)) (proj 0)
      (corner p k) (proj ((π / 2 : ℝ) * Complex.I)) 0 (height (k + p) * Complex.I)
      (-(height (k + p) / p) : ℝ) :=
  corner_add hp k ▸ isStraightTriangle hp (k + p)

/-- The class of the `k`-th triangle. -/
def triangle (hp : 0 < p) (k : ℤ) :
    TriangleClass (torus (range ∘ curveA)) (torus (range ∘ curveB)) (torus (range ∘ curveC p))
      (SymmetricProductSpace.mk fun _ => proj 0)
      (SymmetricProductSpace.mk fun _ => proj ((π / 2 : ℝ) * Complex.I))
      (SymmetricProductSpace.mk fun _ => corner p k) :=
  (isStraightTriangle hp k).reversedClass

/-- The class of the next triangle with the same corners. -/
def nextTriangle (hp : 0 < p) (k : ℤ) :
    TriangleClass (torus (range ∘ curveA)) (torus (range ∘ curveB)) (torus (range ∘ curveC p))
      (SymmetricProductSpace.mk fun _ => proj 0)
      (SymmetricProductSpace.mk fun _ => proj ((π / 2 : ℝ) * Complex.I))
      (SymmetricProductSpace.mk fun _ => corner p k) :=
  (isStraightTriangle_next hp k).reversedClass

/-- The reflected triangle lies over the basepoint where the triangle does. -/
theorem proj_framePoint_reflected (h r : ℝ) (a : ℂ) :
    proj (framePoint 0 (-r : ℝ) (h * Complex.I) a) = point ↔
      proj (framePoint 0 (r : ℝ) (h * Complex.I) a) = point := by
  have h1 : (framePoint 0 (-r : ℝ) (h * Complex.I) a).re =
      -(framePoint 0 (r : ℝ) (h * Complex.I) a).re := by
    simp [framePoint]
  have h2 : (framePoint 0 (-r : ℝ) (h * Complex.I) a).im =
      (framePoint 0 (r : ℝ) (h * Complex.I) a).im := by
    simp [framePoint]
  have hpi : Circle.exp (-π) = Circle.exp π := Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩
  have e : ∀ x : ℝ, Circle.exp (-x) = Circle.exp π ↔ Circle.exp x = Circle.exp π := fun x => by
    rw [Circle.exp_neg, inv_eq_iff_eq_inv, ← Circle.exp_neg, hpi]
  simp only [proj, AngleTorus.mk, point, h1, h2]
  exact Prod.mk_inj.trans ((and_congr_left fun _ => e _).trans Prod.mk_inj.symm)

/-- Finitely many points of a triangle lie over the basepoint. -/
theorem exists_finset_over_point (hp : 0 < p) (k : ℤ) : ∃ T : Finset ℂ, ∀ a : ℂ, a ∈ T ↔
    0 < a.re ∧ 0 < a.im ∧ a.re + a.im < 1 ∧
      proj (framePoint 0 (height k / p : ℝ) (height k * Complex.I) a) = point := by
  have hK : (4 * k + 1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : (4 * k + 1 : ℤ) ≠ 0)
  suffices hfin : {a : ℂ | 0 < a.re ∧ 0 < a.im ∧ a.re + a.im < 1 ∧
      proj (framePoint 0 (height k / p : ℝ) (height k * Complex.I) a) = point}.Finite from
    ⟨hfin.toFinset, fun a => hfin.mem_toFinset⟩
  refine (((finite_Icc (-|4 * k + 1|) |4 * k + 1|).prod
    (finite_Icc (-|4 * k + 1|) |4 * k + 1|)).image fun q : ℤ × ℤ =>
      (⟨q.1 / (4 * k + 1), q.2 / (4 * k + 1)⟩ : ℂ)).subset ?_
  rintro a ⟨a1, a2, a3, a4⟩
  obtain ⟨i, j, hi, hj⟩ := (proj_framePoint_eq_point hp k a).1 a4
  have hbound : ∀ {x : ℝ} {n : ℤ}, 0 < x → x < 1 → x * (4 * k + 1) = n →
      n ∈ Icc (-|4 * k + 1|) |4 * k + 1| := fun {x n} h0 h1 hn => by
    have h2 : |(n : ℝ)| ≤ |(4 * k + 1 : ℝ)| := by
      rw [← hn, abs_mul, abs_of_pos h0]
      exact mul_le_of_le_one_left (abs_nonneg _) h1.le
    exact abs_le.1 (by exact_mod_cast h2)
  refine ⟨(2 * p * (2 * i + 1), 2 * (2 * j + 1)), ⟨hbound a1 (by linarith) (by push_cast; exact hi),
    hbound a2 (by linarith) (by push_cast; exact hj)⟩, Complex.ext ?_ ?_⟩
  · push_cast
    rw [← hi, mul_div_cancel_right₀ _ hK]
  · push_cast
    rw [← hj, mul_div_cancel_right₀ _ hK]

/-- **The reflected triangle has the opposite multiplicity** at the basepoint. -/
theorem isTriangleMultiplicity_neg (hp : 0 < p) {k n : ℤ} {x y z x' y' z' : AngleTorus}
    {h : IsStraightTriangle (range (curveA 0)) (range (curveB 0)) (range (curveC (-p) 0)) x y z 0
      (height k / p : ℝ) (height k * Complex.I)}
    (h' : IsStraightTriangle (range (curveB 0)) (range (curveA 0)) (range (curveC p 0)) x' z' y' 0
      (height k * Complex.I) (-(height k / p) : ℝ))
    (hn : IsTriangleMultiplicity point h.triangleClass n) :
    IsTriangleMultiplicity point h'.reversedClass (-n) := by
  obtain ⟨T, hT⟩ := exists_finset_over_point hp k
  obtain rfl : n = T.card :=
    (existsUnique_isTriangleMultiplicity
      (fun i hi => attaching_curveA.2.2.2 (mem_iUnion.2 ⟨i, hi⟩))
      (fun i hi => attaching_curveB.2.2.2 (mem_iUnion.2 ⟨i, hi⟩))
      (fun i hi => (attaching_curveC (-p)).2.2.2 (mem_iUnion.2 ⟨i, hi⟩)) _).unique hn
        (h.isTriangleMultiplicity_card (point_notMem _) T hT)
  exact isTriangleMultiplicity_reversedClass h' (point_notMem _) T
    fun a => (hT a).trans (by rw [proj_framePoint_reflected])

/-- The number `μ - 2 n_z` of the first triangles is `-1`. -/
theorem hasShiftedIndex_triangle (hp : 0 < p) {k : ℤ} (h₁ : -(p + 1) ≤ 2 * k) (h₂ : 2 * k ≤ p) :
    HasShiftedIndex point (triangle hp k) (-1) :=
  ⟨-1, _, (isStraightTriangle hp k).isTriangleIndex_reversedClass,
    isTriangleMultiplicity_neg hp _ (isTriangleMultiplicity_zero hp h₁ h₂), by simp⟩

/-- The number `μ - 2 n_z` of the next triangles. -/
theorem hasShiftedIndex_next (hp : 0 < p) {k : ℤ} (h₁ : -(p + 1) ≤ 2 * k) (h₂ : 2 * k ≤ p) :
    HasShiftedIndex point (nextTriangle hp k) (2 * ((2 * k + p + 1) / 2) - 1) :=
  ⟨-1, _, (isStraightTriangle_next hp k).isTriangleIndex_reversedClass,
    isTriangleMultiplicity_neg hp _ (isTriangleMultiplicity_next hp h₁ h₂), by ring⟩

/-- The `k`-th triangle as a disk of the first symmetric product. -/
def triangleDiskOf (p : ℕ) (k : ℤ) :
    C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1) :=
  (torusSym.toHomeomorph : C(Fin 1 → AngleTorus, SymmetricProductSpace AngleTorus 1)).comp
    (disk 0 (-(height k / p) : ℝ) (height k * Complex.I))

/-- The angles of the edges of the `k`-th triangle, up to whole turns. -/
theorem isBoundaryLift_triangleDiskOf (hp : 0 < p) (k m n : ℤ) :
    IsBoundaryLift curveA (triangleDiskOf p k) (-(π / 2)) (π / 2)
      (fun _ t => (triangleDisk (circlePt t)).re * -(height k / p)) ∧
    IsBoundaryLift (curveC p) (triangleDiskOf p k) (π / 2) π
      (fun _ t => (triangleDisk (circlePt t)).re * -(height k / p) + m * (2 * π)) ∧
    IsBoundaryLift curveB (triangleDiskOf p k) π (3 * π / 2)
      (fun _ t => (triangleDisk (circlePt t)).im * height k + n * (2 * π)) := by
  have hπ := Real.pi_pos
  have h := isStraightTriangle hp k
  have hc : Continuous fun t : ℝ => triangleDisk (circlePt t) :=
    triangleDisk.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
  set q : ℝ → AngleTorus := fun t => disk 0 (-(height k / p) : ℝ) (height k * Complex.I)
    (circlePt t) 0
  have hq : ∀ t : ℝ, diskExtension (triangleDiskOf p k) (Complex.exp (t * Complex.I)) =
      SymmetricProductSpace.mk fun _ => q t := fun t => VietaModel.diskExtension_exp_eq _ t
  have hq1 : ∀ t, (q t).1 = Circle.exp ((triangleDisk (circlePt t)).re * -(height k / p)) :=
    fun t => congrArg Circle.exp (by simp [framePoint, triangleDisk_apply])
  have hq2 : ∀ t, (q t).2 = Circle.exp ((triangleDisk (circlePt t)).im * height k) :=
    fun t => congrArg Circle.exp (by simp [framePoint, triangleDisk_apply])
  have edge := fun t => disk_mem_lines 0 (-(height k / p) : ℝ) (height k * Complex.I) (circlePt t)
    (norm_circlePt t)
  have hturn : ∀ (x : ℝ) (j : ℤ), Circle.exp (x + j * (2 * π)) = Circle.exp x := fun x j =>
    Circle.exp_eq_exp.2 ⟨j, rfl⟩
  refine ⟨⟨fun _ => ?_, fun t ht => ?_⟩, ⟨fun _ => ?_, fun t ht => ?_⟩, fun _ => ?_,
    fun t ht => ?_⟩
  · exact ((Complex.continuous_re.comp hc).mul continuous_const).continuousOn
  · obtain ⟨s, hs⟩ := (edge t).1 (by rw [re_circlePt]; exact cos_nonneg_of_mem ht)
    have hA : q t ∈ range (curveA 0) := (show q t = _ from hs) ▸ h.second s
    rw [hq]
    refine congrArg _ (funext fun _ => Prod.ext (hq1 t).symm ?_)
    exact (TorusCircles.mem_range_meridianCurve.1 hA).symm
  · exact (((Complex.continuous_re.comp hc).mul continuous_const).add
      continuous_const).continuousOn
  · obtain ⟨s, hs⟩ := (edge t).2.1
      (by rw [re_circlePt]; exact cos_nonpos_of_mem ⟨ht.1, by linarith [ht.2]⟩)
      (by rw [im_circlePt]; exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) ht.2)
    have hC : q t ∈ range (curveC p 0) := (show q t = _ from hs) ▸ h.third_swap s
    rw [hq]
    refine congrArg _ (funext fun i => ?_)
    rw [hturn, ← hq1]
    exact Prod.ext rfl (TorusCircles.mem_range_graphCurve.1 hC).symm
  · exact (((Complex.continuous_im.comp hc).mul continuous_const).add
      continuous_const).continuousOn
  · obtain ⟨s, hs⟩ := (edge t).2.2
      (by rw [re_circlePt]; exact cos_nonpos_of_mem ⟨by linarith [ht.1], ht.2⟩)
      (by rw [im_circlePt, show Real.sin t = -Real.sin (t - π) by simp [Real.sin_sub_pi]]
          exact neg_nonpos.2 (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1])
            (by linarith [ht.2])))
    have hB : q t ∈ range (curveB 0) := (show q t = _ from hs) ▸ h.first s
    rw [hq]
    refine congrArg _ (funext fun i => ?_)
    rw [hturn, ← hq2]
    exact Prod.ext (TorusCircles.mem_range_longitudeCurve.1 hB).symm rfl

/-- The angles of the edges of the next triangle start as those of the `k`-th and end one turn
earlier on the first edge, one turn later on the second and `p` turns earlier on the third. -/
theorem hasTurnedLifts (hp : 0 < p) (k : ℤ) :
    HasTurnedLifts curveA curveB (curveC p) (triangleDiskOf p k) (triangleDiskOf p (k + p))
      (fun _ t => (triangleDisk (circlePt t)).re * -(height k / p))
      (fun _ t => (triangleDisk (circlePt t)).re * -(height k / p) + (0 : ℤ) * (2 * π))
      (fun _ t => (triangleDisk (circlePt t)).im * height k + (0 : ℤ) * (2 * π))
      (fun _ t => (triangleDisk (circlePt t)).re * -(height (k + p) / p))
      (fun _ t => (triangleDisk (circlePt t)).re * -(height (k + p) / p) + (1 : ℤ) * (2 * π))
      (fun _ t => (triangleDisk (circlePt t)).im * height (k + p) + (-p : ℤ) * (2 * π))
      (fun _ => -1) (fun _ => -p) (fun _ => 1) := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  obtain ⟨a1, c1, b1⟩ := isBoundaryLift_triangleDiskOf hp k 0 0
  obtain ⟨a2, c2, b2⟩ := isBoundaryLift_triangleDiskOf hp (k + p) 1 (-p)
  obtain ⟨h0, h1, hI⟩ := triangleMap_corners
  have e0 : triangleDisk (circlePt (-(π / 2))) = 0 := by
    rw [triangleDisk_apply, coe_circlePt, exp_neg_pi_div_two_mul_I, h0]
  have e0' : triangleDisk (circlePt (3 * π / 2)) = 0 := by
    rw [triangleDisk_apply, coe_circlePt, exp_three_pi_div_two_mul_I, h0]
  have e1 : triangleDisk (circlePt (π / 2)) = 1 := by
    rw [triangleDisk_apply, coe_circlePt_pi_div_two, h1]
  have eI : triangleDisk (circlePt π) = Complex.I := by
    rw [triangleDisk_apply, coe_circlePt, Complex.exp_pi_mul_I, hI]
  refine ⟨a1, c1, b1, a2, c2, b2, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_,
    fun _ => ?_⟩
  · simp [e0]
  · simp [e1, height_add]
    field_simp
    ring
  · simp [eI, height_add]
  · simp [e1, height_add]
    field_simp
    ring
  · simp [eI]
  · simp [e0']

/-- **The value of the first Chern class** of the `k`-th triangle on a generator `R` of the periodic
domains, of square `p`. -/
theorem exists_hasTriangleChernPairing (hp : 0 < p) {k : ℤ} (h₁ : -(p + 1) ≤ 2 * k)
    (h₂ : 2 * k ≤ p) : ∃ R : AngleTorus → ℤ,
    HasIntersectionPairing curveA curveB (curveC p) point R R p ∧
    (∀ T, IsTriplyPeriodicDomain curveA curveB (curveC p) point T → ∃ r : ℤ,
      ∀ q ∈ offTriple curveA curveB (curveC p), T q = r * R q) ∧
    HasTriangleChernPairing point (triangle hp k) R (2 * k + p % 2) := by
  obtain ⟨R, hR, ht⟩ := (hasTurnedLifts hp k).exists_isTranslatedBy (isPointedTriple p)
    (isStraightTriangle hp k).isWhitneyTriangle_reversed
    (isStraightTriangle_next hp k).isWhitneyTriangle_reversed
  have hp1 : HasIntersectionPairing curveA curveB (curveC p) point R R p :=
    ⟨_, _, _, _, _, _, hR, hR, by simp [algebraicIntersection_curveB_curveC]⟩
  refine ⟨R, hp1, fun T hT => ?_, ?_⟩
  · obtain ⟨ja, jb, jc, h⟩ := hT
    exact ⟨jc 0, fun q hq => by simp [eq_mul_domain h q hq, eq_mul_domain hR q hq]⟩
  · rw [show (2 * k + p % 2 : ℤ) = 2 * ((2 * k + p + 1) / 2) - 1 - -1 - p by omega]
    exact (hasQuadraticIndex p _ _ _).hasTriangleChernPairing ht hp1
      (hasShiftedIndex_triangle hp h₁ h₂) (hasShiftedIndex_next hp h₁ h₂)

/-- **The square of the first Chern class** of the `k`-th triangle. -/
theorem hasTriangleChernSquare_triangle_iff (hp : 0 < p) {k : ℤ} (h₁ : -(p + 1) ≤ 2 * k)
    (h₂ : 2 * k ≤ p) (q : ℚ) :
    HasTriangleChernSquare point (triangle hp k) q ↔ q = (2 * k + p % 2 : ℤ) ^ 2 / p := by
  obtain ⟨R, hR, hspan, hl⟩ := exists_hasTriangleChernPairing hp h₁ h₂
  simpa using (isPointedTriple p).hasTriangleChernSquare_iff one_pos hR (by omega)
    (fun T hT => (hspan T hT).elim fun r hr => ⟨1, r, one_ne_zero, fun q hq => by
      rw [one_mul, hr q hq]⟩) hl q

/-- **The number `(c₁² - 2 χ - 3 σ) / 4`** of the `k`-th triangle. -/
theorem hasTriangleShift_triangle_iff (hp : 0 < p) {k : ℤ} (h₁ : -(p + 1) ≤ 2 * k)
    (h₂ : 2 * k ≤ p) (r : ℚ) :
    HasTriangleShift point 1 (triangle hp k) r ↔
      r = ((2 * k + p % 2 : ℤ) ^ 2 - 5 * p) / (4 * p) := by
  have hp' : (p : ℚ) ≠ 0 := by positivity
  have hσ : (p : ℤ).sign = 1 := Int.sign_eq_one_of_pos (by exact_mod_cast hp)
  constructor
  · rintro ⟨-, q, σ, hq, hσ', rfl⟩
    rw [(hasTriangleChernSquare_triangle_iff hp h₁ h₂ q).1 hq, (isTripleSignature_iff p σ).1 hσ',
      hσ]
    field_simp
    push_cast
    ring
  · rintro rfl
    refine ⟨(isTwoHandleTriple_iff p 1).2 rfl, _, 1,
      (hasTriangleChernSquare_triangle_iff hp h₁ h₂ _).2 rfl,
      (isTripleSignature_iff p 1).2 hσ.symm, ?_⟩
    field_simp
    push_cast
    ring

end FurtherNotions.ReversedLens
