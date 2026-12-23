import Canon.HigherFusion.GappedBoundary.FramedCircle
import Canon.Lemmas.HigherFusion.GappedBoundary.ArcChart
import Canon.Lemmas.HigherFusion.GappedBoundary.ArmCharts
import Canon.Lemmas.HigherFusion.GappedBoundary.SnakeChart

/-!
# The bounding circle is made of two arms

The bounding circle, cut at `t₀ = 1/2`, is a pair of composable 1-morphisms whose first one is
joined to the arm opening to the right and to the parabola, and whose second one is joined to the
mirrored arm; and the half-turned point is joined to the standard one.

## Main definitions

* `HigherFusion.Arm.splitCircle`: the cut circle.
* `HigherFusion.Arm.arcCell`, `HigherFusion.Arm.mirrorArcCell`, `HigherFusion.Arm.tentCell`,
  `HigherFusion.Arm.pointCell`: the arms and the half-turned point as bordisms.

## Main results

* `HigherFusion.Arm.splitCircle_long`: the long edge is the bounding circle.
* `HigherFusion.Arm.π₀_mk_splitCircle_first`, `HigherFusion.Arm.π₀_mk_splitCircle_second`
* `HigherFusion.Arm.π₀_mk_tentCell`, `HigherFusion.Arm.π₀_mk_pointCell`
-/

open CategoryTheory Simplicial Opposite Bundle
open scoped ContDiff

noncomputable section

namespace HigherFusion.Arm

open HigherCat HigherCat.NUpleSimplicialSpace HigherBord CobordismProgram.Fold BdryChart
open Snake (ints pairInt)

/-- The level of composable pairs of 1-morphisms. -/
abbrev splitLevel : Fin 3 → SimplexCategory :=
  (consFunctor 2).obj (⦋2⦌, zeroIndex 2)

/-- The three intervals of the cut circle. -/
def splitTriple : IntSimplex 2 0 :=
  IntSimplex.ofEnds ![0, 7 / 16, 3 / 4] ![1 / 4, 9 / 16, 1]
    (fun j => by fin_cases j <;> simp <;> norm_num)
    (Fin.monotone_iff_le_succ.2 fun j => by fin_cases j <;> simp <;> norm_num)
    (Fin.monotone_iff_le_succ.2 fun j => by fin_cases j <;> simp <;> norm_num)

/-- The intervals of the first half. -/
def firstPair : IntSimplex 1 0 :=
  pairInt 0 (1 / 4) (7 / 16) (9 / 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The intervals of the second half. -/
def secondPair : IntSimplex 1 0 :=
  pairInt (7 / 16) (9 / 16) (3 / 4) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The single interval `[3/8, 5/8]`. -/
def centreInt : IntSimplex 0 0 :=
  IntSimplex.ofEnds ![3 / 8] ![5 / 8] (fun j => by fin_cases j; norm_num)
    (fun i j _ => by rw [Subsingleton.elim (α := Fin 1) i j])
    (fun i j _ => by rw [Subsingleton.elim (α := Fin 1) i j])

/-- The intervals of the cut circle. -/
def splitInts : ∀ i, IntSimplex (splitLevel i).len 0 :=
  ints splitTriple (IntSimplex.unitFamily 0 0) (IntSimplex.unitFamily 0 0)

/-- The intervals of a half. -/
def halfInts (I : IntSimplex 1 0) : ∀ i, IntSimplex (arrowLevel i).len 0 :=
  ints I (IntSimplex.unitFamily 0 0) (IntSimplex.unitFamily 0 0)

/-- The intervals of the parabola. -/
def tentInts : ∀ i, IntSimplex (arrowLevel i).len 0 :=
  ints (pairInt 0 (1 / 4) (3 / 4) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    centreInt centreInt

/-- The height of the circle. -/
def roundHeight (t : ℝ) : ℝ := 64 * (t - 1 / 2) ^ 2 - 1 / 2

/-- The chart of the circle. -/
def roundChart : BdryChart 2 0 :=
  Arc.chart (a := fun _ => 64) (g := fun _ t => roundHeight t) contDiff_const
    (by unfold roundHeight; fun_prop)

/-- The charts from a half circle to a parabola in `t₁`. -/
def openChart (ε : ℝ) : BdryChart 2 0 :=
  Arc.chart (a := fun _ => 64)
    (g := fun τ t => (1 - τ) * roundHeight t + τ * (-(8 * ε) * (t - 1 / 2) - 3 / 4))
    contDiff_const (by unfold roundHeight; fun_prop)

/-- The derivative of the height of the circle. -/
theorem deriv_roundHeight (t : ℝ) : deriv roundHeight t = 128 * (t - 1 / 2) :=
  HasDerivAt.deriv (((((hasDerivAt_id t).sub_const (1 / 2)).pow 2).const_mul 64).sub_const
    (1 / 2) |>.congr_deriv (by simp; ring))

/-- The cut circle is a bordism. -/
theorem isBordism_split : roundChart.IsBordism splitInts splitInts := by
  refine Arc.isBordism_chart (fun _ _ => by norm_num) (fun j τ _ t hA hB => ?_)
    fun j τ _ t _ _ hd => ?_
  · rw [intA_self] at hA
    rw [intB_self] at hB
    rw [intA_self, intB_self]
    fin_cases j
    · right
      show (1 : ℝ) ≤ roundHeight t
      have : t ≤ 1 / 4 := hB
      unfold roundHeight
      nlinarith
    · left
      show roundHeight t ≤ 0
      have h₁ : 7 / 16 ≤ t := hA
      have h₂ : t ≤ 9 / 16 := hB
      unfold roundHeight
      nlinarith
    · right
      show (1 : ℝ) ≤ roundHeight t
      have : 3 / 4 ≤ t := hA
      unfold roundHeight
      nlinarith
  · left
    rw [deriv_roundHeight] at hd
    rw [intA_self]
    fin_cases j
    show roundHeight t < 0
    obtain rfl : t = 1 / 2 := by linarith
    norm_num [roundHeight]

/-- A half circle opens to a parabola. -/
theorem isBordism_open {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    (openChart ε).IsBordism (halfInts (if ε = 1 then firstPair else secondPair))
      (halfInts (if ε = 1 then firstPair else secondPair)) := by
  refine Arc.isBordism_chart (fun _ _ => by norm_num) (fun j τ hτ t hA hB => ?_)
    fun j τ hτ t _ _ hd => ?_
  · obtain ⟨h0, h1⟩ := hτ
    rw [intA_self] at hA
    rw [intB_self] at hB
    rw [intA_self, intB_self]
    rcases hε with rfl | rfl
    · simp only [if_true] at hA hB
      fin_cases j
      · right
        show (1 : ℝ) ≤ (1 - τ) * roundHeight t + τ * (-(8 * 1) * (t - 1 / 2) - 3 / 4)
        have : t ≤ 1 / 4 := hB
        have hr : 1 ≤ roundHeight t := by unfold roundHeight; nlinarith
        nlinarith
      · left
        show (1 - τ) * roundHeight t + τ * (-(8 * 1) * (t - 1 / 2) - 3 / 4) ≤ 0
        have h₁ : 7 / 16 ≤ t := hA
        have h₂ : t ≤ 9 / 16 := hB
        have hr : roundHeight t ≤ 0 := by unfold roundHeight; nlinarith
        nlinarith
    · rw [if_neg (by norm_num)] at hA hB
      fin_cases j
      · left
        show (1 - τ) * roundHeight t + τ * (-(8 * -1) * (t - 1 / 2) - 3 / 4) ≤ 0
        have h₁ : 7 / 16 ≤ t := hA
        have h₂ : t ≤ 9 / 16 := hB
        have hr : roundHeight t ≤ 0 := by unfold roundHeight; nlinarith
        nlinarith
      · right
        show (1 : ℝ) ≤ (1 - τ) * roundHeight t + τ * (-(8 * -1) * (t - 1 / 2) - 3 / 4)
        have : 3 / 4 ≤ t := hA
        have hr : 1 ≤ roundHeight t := by unfold roundHeight; nlinarith
        nlinarith
  · left
    have hd' : deriv (fun t => (1 - τ) * roundHeight t +
        τ * (-(8 * ε) * (t - 1 / 2) - 3 / 4)) t =
          (1 - τ) * (128 * (t - 1 / 2)) + τ * (-(8 * ε)) := by
      refine HasDerivAt.deriv ?_
      have hr : HasDerivAt roundHeight (128 * (t - 1 / 2)) t :=
        deriv_roundHeight t ▸ ((by unfold roundHeight; fun_prop :
          Differentiable ℝ roundHeight) t).hasDerivAt
      exact (hr.const_mul _).add (((((hasDerivAt_id t).sub_const (1 / 2)).const_mul _).sub_const
        (3 / 4)).const_mul τ |>.congr_deriv (by simp))
    rw [hd'] at hd
    rw [intA_self]
    fin_cases j
    show (1 - τ) * roundHeight t + τ * (-(8 * ε) * (t - 1 / 2) - 3 / 4) < 0
    obtain ⟨h0, h1⟩ := hτ
    have key : τ * (8 * ε) * (t - 1 / 2) = (1 - τ) * (128 * (t - 1 / 2) ^ 2) := by
      linear_combination -(t - 1 / 2) * hd
    unfold roundHeight
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (t - 1 / 2))]

/-- The cut circle. -/
def splitCircle : ((NUpleSimplicialSpace.curry ((PBordFrGamma 3 3).obj (1 : ℕ))) _⦋2⦌).Obj :=
  BdryChart.bordism isBordism_split fun _ : Fin 1 => 0

/-- The selection of a pair of the intervals of the cut circle. -/
abbrev selectHom (f : (⦋1⦌ : SimplexCategory) ⟶ ⦋2⦌) : arrowLevel ⟶ splitLevel :=
  (consFunctor 2).map ((f, 𝟙 _) :
    ((⦋1⦌, zeroIndex 2) : SimplexCategory × _) ⟶ (⦋2⦌, zeroIndex 2))

/-- A face of the cut circle is the circle over the selected intervals. -/
theorem splitCircle_face (i : Fin 3) :
    objMap ((NUpleSimplicialSpace.curry ((PBordFrGamma 3 3).obj (1 : ℕ))).δ i) splitCircle =
      BdryChart.bordism
        (isBordism_split.reindex fun m => (selectHom (SimplexCategory.δ i) m).toOrderHom)
        fun _ : Fin 1 => 0 :=
  Eq.trans rfl (bordism_reindex isBordism_split (fun _ : Fin 1 => (0 : ℝ))
    fun m => (selectHom (SimplexCategory.δ i) m).toOrderHom)

/-- **The long edge of the cut circle is the bounding circle.** -/
theorem splitCircle_long :
    objMap ((NUpleSimplicialSpace.curry ((PBordFrGamma 3 3).obj (1 : ℕ))).δ 1) splitCircle =
      boundingCircle := by
  rw [splitCircle_face]
  have hI : (moving (fun m => (splitInts m).reindex (selectHom (SimplexCategory.δ 1) m).toOrderHom)
      (fun m => (splitInts m).reindex (selectHom (SimplexCategory.δ 1) m).toOrderHom)
      fun _ : Fin 1 => (0 : ℝ)) = circleIntervals := by
    rw [moving_zero]
    funext m
    fin_cases m <;> refine IntSimplex.ext ?_ ?_ <;> funext j s <;> fin_cases j <;> rfl
  refine Subtype.ext (Prod.ext hI (funext fun _ => Set.ext fun z => ?_))
  have hb : ∀ q : (Fin 3 → ℝ) × ExtSimplex 0, q ∈ boxFamily circleIntervals ↔
      q.1 ∈ box (fun m => (splitInts m).reindex (selectHom (SimplexCategory.δ 1) m).toOrderHom)
        (fun m => (splitInts m).reindex (selectHom (SimplexCategory.δ 1) m).toOrderHom)
        (ExtSimplex.stepTime (fun _ : Fin 1 => (0 : ℝ)) q.2) := fun q => by
    rw [← hI]
    exact mem_boxFamily_moving
  refine Arc.mem_graph_chart.trans (Iff.trans ?_ (mem_graphInf_planarStrSimplex _ _ _ _ z).symm)
  simp only [deriv_roundHeight]
  constructor
  · rintro ⟨hbox, x, hx, h1, hv1, hv2⟩
    have hheight : circleHeight (x, z.1.1.2.1 0) = z.1.1.2.1 1 := by
      rw [h1]
      unfold circleHeight roundHeight
      ring
    refine ⟨(fun _ => x, z.1.1.2), (fun _ => frameCoord z 0, z.1.2.2),
      ⟨hheight, (hb _).2 hbox⟩, ?_, ?_⟩
    · rw [fderiv_circleHeight]
      simp only [hv2, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · refine Prod.ext (Prod.ext (Prod.ext hx rfl) (Prod.ext hv1 rfl))
        (congrArg (TotalSpace.mk PUnit.unit) (WithLp.ofLp_injective 2 (funext fun i => ?_)))
      fin_cases i
      · rfl
      · exact (congrFun hv2 0).symm
      · exact (congrFun hv2 2).symm
  · rintro ⟨q, u, hq, hu, rfl⟩
    rw [fderiv_circleHeight] at hu
    have hh : circleHeight (q.1 0, q.2.1 0) = q.2.1 1 := hq.1
    refine ⟨(hb _).1 hq.2, q.1 0, ?_, ?_, ?_, ?_⟩
    · exact congrArg (extendZero 1) (funext fun m => congrArg q.1 (Subsingleton.elim m 0))
    · show q.2.1 1 = 64 * q.1 0 ^ 2 + roundHeight (q.2.1 0)
      rw [← hh]
      unfold circleHeight roundHeight
      ring
    · exact congrArg (extendZero 1) (funext fun m => congrArg u.1 (Subsingleton.elim m 0))
    · funext m
      fin_cases m
      · rfl
      · show u.2 1 = 2 * 64 * q.1 0 * u.1 0 + 128 * (q.2.1 0 - 1 / 2) * u.2 0
        rw [← hu]
        ring
      · rfl

/-- The coefficient of the square at the time `τ`, clamped to `[0, 1]`. -/
def bendCoeff (τ : ℝ) : ℝ :=
  8 * (1 - max 0 (min 1 τ)) + max 0 (min 1 τ)

/-- The coefficient is positive. -/
theorem one_le_bendCoeff (τ : ℝ) : 1 ≤ bendCoeff τ := by
  unfold bendCoeff
  nlinarith [show max 0 (min 1 τ) ≤ 1 from max_le zero_le_one (min_le_left _ _)]

/-- The clamped time on `[0, 1]`. -/
theorem clamp_eq {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : max 0 (min 1 τ) = τ := by
  rw [min_eq_right hτ.2, max_eq_right hτ.1]

/-- The points of the family from the parabola in `t₁` to the parabola in `t₀`. -/
def bendPos (ε : ℝ) (q : ℝ × (Fin 3 → ℝ)) : (Fin 1 → ℝ) × (Fin 3 → ℝ) :=
  (fun _ => q.2 0, ![1 / 2 + ε * ((1 - q.1) * (8 * q.2 0 ^ 2 - 3 / 32 - q.2 1 / 8) +
    q.1 * q.2 0 ^ 2), q.2 1, q.2 2])

/-- The family from the parabola in `t₁` to the parabola in `t₀`, framed by the framing of the
plane at its beginning. -/
def bendChart (ε : ℝ) (hε : ε * ε = 1) : BdryChart 2 0 where
  pos := bendPos ε
  coord q := ![q.2.1 0, q.2.2 1, q.2.2 2]
  basis q := ![![1, 128 * (1 - max 0 (min 1 q.1)) * q.2 0, 0], ![0, -(ε * bendCoeff q.1), 0],
    ![0, 0, 1]]
  contDiff_pos := (contDiff_pi.2 fun _ => by fun_prop).prodMk (contDiff_pi.2 fun i => by
    fin_cases i <;> simp <;> fun_prop)
  contDiff_coord := contDiff_pi.2 fun i => by fin_cases i <;> simp <;> fun_prop
  coord_pos q := by
    funext i
    fin_cases i <;> simp [bendPos]
  continuous_basis := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;> simp [bendCoeff] <;> fun_prop
  linearIndependent_basis q := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    have h2 := congrFun hg 2
    simp [Fin.sum_univ_three] at h0 h1 h2
    have he : ε ≠ 0 := fun h => by simp [h] at hε
    have hc : bendCoeff q.1 ≠ 0 := (lt_of_lt_of_le one_pos (one_le_bendCoeff q.1)).ne'
    intro i
    fin_cases i
    · simpa using h0
    · simpa [h0, he, hc] using h1
    · simpa using h2

/-- The derivative of the family. -/
theorem deriv_bendChart {ε : ℝ} (hε : ε * ε = 1) (τ : ℝ) (p v : Fin 3 → ℝ) :
    (bendChart ε hε).deriv (τ, p) v =
      (fun _ => v 0, ![ε * ((1 - τ) * (16 * p 0 * v 0 - v 1 / 8) + τ * (2 * p 0 * v 0)),
        v 1, v 2]) := by
  refine deriv_apply_eq _ ?_
  have e : ∀ i, HasDerivAt (fun η : ℝ => p i + η * v i) (v i) 0 := fun i =>
    (hasDerivAt_mul_const (v i)).const_add (p i)
  refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun _ => e 0) (hasDerivAt_pi.2 fun i => ?_)
  fin_cases i
  · refine ((((((((e 0).pow 2).const_mul 8).sub_const (3 / 32)).sub ((e 1).div_const 8)).const_mul
      (1 - τ)).add (((e 0).pow 2).const_mul τ)).const_mul ε).const_add (1 / 2) |>.congr_deriv ?_
    simp
    ring_nf
    simp
  · exact e 1
  · exact e 2

/-- The family is a bordism between intervals inside the unit cube whose cuts of the direction `0`
miss the vertices. -/
theorem isBordism_bend {k : Fin 3 → ℕ} {J J' : ∀ i, IntSimplex (k i) 0} {ε : ℝ}
    (hε : ε * ε = 1)
    (hbox : ∀ τ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ intA J J' τ 0 0 ∧ intB J J' τ 0 (Fin.last _) ≤ 1 ∧
      0 ≤ intA J J' τ 1 0 ∧ intB J J' τ 1 (Fin.last _) ≤ 1)
    (hv : ∀ j, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ y, 0 < y → y < 1 →
      1 / 2 - ε * ((1 - τ) * (3 / 32 + y / 8)) < intA J J' τ 0 j ∨
        intB J J' τ 0 j < 1 / 2 - ε * ((1 - τ) * (3 / 32 + y / 8))) :
    (bendChart ε hε).IsBordism J J' where
  isBounded := by
    refine ⟨2, fun τ hτ p hp => ?_⟩
    obtain ⟨b₁, b₂, b₃, b₄⟩ := hbox τ hτ
    obtain ⟨h₁, h₂⟩ : intA J J' τ 0 0 < 1 / 2 + ε * ((1 - τ) * (8 * p 0 ^ 2 - 3 / 32 - p 1 / 8) +
        τ * p 0 ^ 2) ∧ 1 / 2 + ε * ((1 - τ) * (8 * p 0 ^ 2 - 3 / 32 - p 1 / 8) +
        τ * p 0 ^ 2) < intB J J' τ 0 (Fin.last _) := hp 0
    obtain ⟨h₃, h₄⟩ : intA J J' τ 1 0 < p 1 ∧ p 1 < intB J J' τ 1 (Fin.last _) := hp 1
    have hu : p 0 ^ 2 ≤ 1 := by
      obtain ⟨h0, h1⟩ := hτ
      rcases mul_self_eq_one_iff.1 hε with rfl | rfl <;>
        nlinarith [mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (p 0))]
    refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun _ => ?_
    show |p 0| ≤ 2
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  cut i j τ hτ p hp hA hB t := by
    rcases (by fin_cases i <;> simp : i = 0 ∨ i ≠ 0) with rfl | hi
    · have hu : p 0 ≠ 0 := by
        intro h
        obtain ⟨b₁, b₂, b₃, b₄⟩ := hbox τ hτ
        obtain ⟨h₃, h₄⟩ : intA J J' τ 1 0 < p 1 ∧ p 1 < intB J J' τ 1 (Fin.last _) := hp 1
        have h₁ : intA J J' τ 0 j ≤ 1 / 2 + ε * ((1 - τ) * (8 * p 0 ^ 2 - 3 / 32 - p 1 / 8) +
          τ * p 0 ^ 2) := hA
        have h₂ : 1 / 2 + ε * ((1 - τ) * (8 * p 0 ^ 2 - 3 / 32 - p 1 / 8) +
          τ * p 0 ^ 2) ≤ intB J J' τ 0 j := hB
        have he : 1 / 2 + ε * ((1 - τ) * (8 * p 0 ^ 2 - 3 / 32 - p 1 / 8) + τ * p 0 ^ 2) =
            1 / 2 - ε * ((1 - τ) * (3 / 32 + p 1 / 8)) := by rw [h]; ring
        rw [he] at h₁ h₂
        rcases hv j τ hτ (p 1) (by linarith) (by linarith) with h' | h' <;> linarith
      have hc : (1 - τ) * 16 + τ * 2 ≠ 0 := by nlinarith [hτ.1, hτ.2]
      have he : ε ≠ 0 := fun h => by simp [h] at hε
      refine ⟨![(t 0 + ε * (1 - τ) * t 1 / 8) / (ε * p 0 * ((1 - τ) * 16 + τ * 2)), t 1, t 2],
        fun m _ => ?_⟩
      rw [deriv_bendChart]
      fin_cases m <;> simp
      field_simp
      ring
    · refine ⟨![0, t 1, t 2], fun m hm => ?_⟩
      rw [deriv_bendChart]
      fin_cases m <;> simp
      exact absurd (le_antisymm hm (Fin.zero_le i)) hi

/-- The change of parameters from the plane of `(x, t₀)` to that of `(x, t₁)`. -/
def openEquiv (ε : ℝ) (hε : ε * ε = 1) : (Fin 3 → ℝ) ≃ (Fin 3 → ℝ) where
  toFun p := ![p 0, 64 * p 0 ^ 2 - 8 * ε * (p 1 - 1 / 2) - 3 / 4, p 2]
  invFun q := ![q 0, 1 / 2 + ε * (8 * q 0 ^ 2 - 3 / 32 - q 1 / 8), q 2]
  left_inv p := by
    funext i
    fin_cases i <;> simp
    linear_combination (p 1 - 1 / 2) * hε
  right_inv q := by
    funext i
    fin_cases i <;> simp
    linear_combination (-8 * (8 * q 0 ^ 2 - 3 / 32 - q 1 / 8)) * hε

/-- The intervals of the parabola with product ends. -/
def armInts : ∀ i, IntSimplex (arrowLevel i).len 0 :=
  halfInts (pairInt 0 (1 / 4) (3 / 4) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))

/-- The right half opens to the parabola. -/
theorem isBordism_bendRight :
    (bendChart 1 (one_mul 1)).IsBordism (halfInts firstPair) tentInts := by
  refine isBordism_bend _ (fun τ hτ => ?_) fun j τ hτ y hy hy' => ?_
  · obtain ⟨h0, h1⟩ := hτ
    refine ⟨show (0 : ℝ) ≤ (1 - τ) * 0 + τ * 0 by norm_num,
      show (1 - τ) * (9 / 16) + τ * 1 ≤ 1 by linarith,
      show (0 : ℝ) ≤ (1 - τ) * 0 + τ * (3 / 8) by linarith,
      show (1 - τ) * 1 + τ * (5 / 8) ≤ 1 by linarith⟩
  · obtain ⟨h0, h1⟩ := hτ
    fin_cases j
    · right
      show (1 - τ) * (1 / 4) + τ * (1 / 4) < 1 / 2 - 1 * ((1 - τ) * (3 / 32 + y / 8))
      nlinarith
    · left
      show 1 / 2 - 1 * ((1 - τ) * (3 / 32 + y / 8)) < (1 - τ) * (7 / 16) + τ * (3 / 4)
      nlinarith

/-- The left half opens to the parabola. -/
theorem isBordism_bendLeft :
    (bendChart (-1) (by norm_num)).IsBordism (halfInts secondPair) tentInts := by
  refine isBordism_bend _ (fun τ hτ => ?_) fun j τ hτ y hy hy' => ?_
  · obtain ⟨h0, h1⟩ := hτ
    refine ⟨show (0 : ℝ) ≤ (1 - τ) * (7 / 16) + τ * 0 by linarith,
      show (1 - τ) * 1 + τ * 1 ≤ 1 by linarith,
      show (0 : ℝ) ≤ (1 - τ) * 0 + τ * (3 / 8) by linarith,
      show (1 - τ) * 1 + τ * (5 / 8) ≤ 1 by linarith⟩
  · obtain ⟨h0, h1⟩ := hτ
    fin_cases j
    · right
      show (1 - τ) * (9 / 16) + τ * (1 / 4) < 1 / 2 - (-1) * ((1 - τ) * (3 / 32 + y / 8))
      nlinarith
    · left
      show 1 / 2 - (-1) * ((1 - τ) * (3 / 32 + y / 8)) < (1 - τ) * (3 / 4) + τ * (3 / 4)
      nlinarith

/-- The parabola becomes the arm with product ends. -/
theorem isBordism_arm {ε : ℝ} (hε : ε * ε = 1) : (chart ε hε).IsBordism tentInts armInts :=
  isBordism_chart hε fun j τ hτ => by
    fin_cases j
    · right
      show (1 - τ) * (1 / 4) + τ * (1 / 4) < 1 / 2
      linarith
    · left
      show 1 / 2 < (1 - τ) * (3 / 4) + τ * (3 / 4)
      linarith

/-- The parabola is a bordism. -/
theorem isBordism_tentChart : tentChart.IsBordism tentInts tentInts :=
  isBordism_at _ 0 ⟨le_rfl, zero_le_one⟩ fun j => by
    fin_cases j
    · exact Or.inr (show (1 : ℝ) / 4 < 1 / 2 by norm_num)
    · exact Or.inl (show (1 : ℝ) / 2 < 3 / 4 by norm_num)

/-- The arms with product ends are bordisms. -/
theorem isBordism_armEnd {ε : ℝ} (hε : ε * ε = 1) :
    ((chart ε hε).at_ 1).IsBordism armInts armInts :=
  isBordism_at _ 1 ⟨zero_le_one, le_rfl⟩ fun j => by
    fin_cases j
    · exact Or.inr (show (1 : ℝ) / 4 < 1 / 2 by norm_num)
    · exact Or.inl (show (1 : ℝ) / 2 < 3 / 4 by norm_num)

/-- The intervals of the arms are those of the bounding circle. -/
theorem armInts_eq : armInts = circleIntervals := by
  funext m
  fin_cases m <;> refine IntSimplex.ext ?_ ?_ <;> funext j s <;> fin_cases j <;> rfl

/-- The 1-morphisms of the framed bordisms. -/
abbrev Arrows : NUpleSimplicialSpace.{0} 2 :=
  (NUpleSimplicialSpace.curry ((PBordFrGamma 3 3).obj (1 : ℕ))) _⦋1⦌

/-- The arm opening to the right. -/
def arcCell : Arrows.Obj :=
  BdryChart.bordism (isBordism_armEnd (one_mul 1)) fun _ : Fin 1 => 0

/-- The arm opening to the left. -/
def mirrorArcCell : Arrows.Obj :=
  BdryChart.bordism (isBordism_armEnd (show (-1 : ℝ) * -1 = 1 by norm_num)) fun _ : Fin 1 => 0

/-- The parabola opening to the right. -/
def tentCell : Arrows.Obj :=
  BdryChart.bordism isBordism_tentChart fun _ : Fin 1 => 0

/-- The end of the opening of a half circle is the beginning of the bend. -/
theorem bordism_open_one {ε : ℝ} (hε : ε * ε = 1) {J J' : ∀ i, IntSimplex (arrowLevel i).len 0}
    (h : (openChart ε).IsBordism J J) (h' : (bendChart ε hε).IsBordism J J') :
    (BdryChart.bordism h fun _ : Fin 1 => (1 : ℝ)) = BdryChart.bordism h' fun _ : Fin 1 => 0 := by
  refine BdryChart.bordism_eq_bordism h h' _ _ (by rw [moving_one, moving_zero]) (openEquiv ε hε)
    fun s p _ => ?_
  simp only [ExtSimplex.stepTime_one, ExtSimplex.stepTime_zero]
  have hg : deriv (fun t : ℝ => (1 - (1 : ℝ)) * roundHeight t +
      1 * (-(8 * ε) * (t - 1 / 2) - 3 / 4)) (p 1) = -(8 * ε) := by
    simp
  refine ⟨congrArg _ (Prod.ext rfl (funext fun m => ?_)), fun i => congrArg _ ?_⟩
  · fin_cases m <;> simp [openChart, Arc.chart, Arc.pos, bendChart, bendPos, openEquiv]
    · linear_combination -(p 1 - 1 / 2) * hε
    · ring
  · simp only [BdryChart.frame, openChart, Arc.deriv_chart, hg, deriv_bendChart]
    fin_cases i <;> refine Prod.ext (funext fun _ => ?_) (funext fun m => ?_) <;>
      (try fin_cases m) <;> simp [Arc.chart, bendChart, bendCoeff, openEquiv]
    all_goals first | ring1 | linear_combination -hε | (ring_nf; simp)

/-- The end of the bend is the parabola. -/
theorem bordism_bend_one {ε : ℝ} (hε : ε * ε = 1) {J : ∀ i, IntSimplex (arrowLevel i).len 0}
    (h : (bendChart ε hε).IsBordism J tentInts) :
    (BdryChart.bordism h fun _ : Fin 1 => (1 : ℝ)) =
      BdryChart.bordism (isBordism_arm hε) fun _ : Fin 1 => 0 := by
  refine BdryChart.bordism_eq_bordism h _ _ _ (by rw [moving_one, moving_zero]) (Equiv.refl _)
    fun s p _ => ?_
  simp only [ExtSimplex.stepTime_one, ExtSimplex.stepTime_zero, Equiv.refl_apply]
  refine ⟨congrArg _ (Prod.ext (funext fun _ => ?_) (funext fun m => ?_)), fun i => congrArg _ ?_⟩
  · simp [bendChart, bendPos, Arm.chart, Arm.pos, denomAt]
  · fin_cases m <;> simp [bendChart, bendPos, Arm.chart, Arm.pos]
  · have hd : ∀ v : Fin 3 → ℝ, (Arm.chart ε hε).deriv (0, p) v =
        (fun _ => v 0, ![2 * ε * p 0 * v 0, v 1, v 2]) := fun v => by
      refine Prod.ext ?_ (Arm.deriv_chart hε 0 p v)
      have e : HasDerivAt (fun η : ℝ => ((Arm.pos ε (0, p + η • v)).1)) (fun _ => v 0) 0 :=
        hasDerivAt_pi.2 fun _ => by
          simpa [Arm.pos, denomAt] using (hasDerivAt_mul_const (v 0)).const_add (p 0)
      exact (HasFDerivAt.comp_hasDerivAt_of_eq
        (f := fun η : ℝ => ((0, p + η • v) : ℝ × (Fin 3 → ℝ))) 0
        ((Arm.chart ε hε).contDiff_pos.differentiable (by simp) (0, p)).hasFDerivAt.fst
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
          (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p)) (by simp) |>.congr_deriv
          (by simp [BdryChart.deriv])).unique e
    simp only [BdryChart.frame, deriv_bendChart, hd]
    fin_cases i <;> refine Prod.ext (funext fun _ => ?_) (funext fun m => ?_) <;>
      (try fin_cases m) <;> simp [bendChart, bendCoeff, Arm.chart, Arm.basis]
    all_goals ring

/-- The end of the family of arms is the arm with product ends. -/
theorem bordism_arm_one {ε : ℝ} (hε : ε * ε = 1) :
    (BdryChart.bordism (isBordism_arm hε) fun _ : Fin 1 => (1 : ℝ)) =
      BdryChart.bordism (isBordism_armEnd hε) fun _ : Fin 1 => 0 := by
  refine BdryChart.bordism_eq_bordism _ _ _ _ (by rw [moving_one, moving_zero]) (Equiv.refl _)
    fun s p _ => ?_
  simp only [ExtSimplex.stepTime_one, ExtSimplex.stepTime_zero, Equiv.refl_apply]
  refine ⟨rfl, fun i => congrArg _ ?_⟩
  simp only [BdryChart.frame, deriv_at]
  rfl

/-- The beginning of the family of arms is the parabola. -/
theorem bordism_arm_zero :
    (BdryChart.bordism (isBordism_arm (one_mul (1 : ℝ))) fun _ : Fin 1 => (0 : ℝ)) = tentCell := by
  refine BdryChart.bordism_eq_bordism _ _ _ _ (by rw [moving_zero, moving_zero]) (Equiv.refl _)
    fun s p _ => ?_
  simp only [ExtSimplex.stepTime_zero, Equiv.refl_apply, tentChart]
  refine ⟨rfl, fun i => congrArg _ ?_⟩
  simp only [BdryChart.frame, deriv_at]
  rfl

/-- A half of the cut circle is the beginning of its opening. -/
theorem splitCircle_face_eq {i : Fin 3} {ε : ℝ} {I : IntSimplex 1 0}
    (hI : (fun m => (splitInts m).reindex (selectHom (SimplexCategory.δ i) m).toOrderHom) =
      halfInts I) (h : (openChart ε).IsBordism (halfInts I) (halfInts I)) :
    objMap ((NUpleSimplicialSpace.curry ((PBordFrGamma 3 3).obj (1 : ℕ))).δ i) splitCircle =
      BdryChart.bordism h fun _ : Fin 1 => 0 := by
  rw [splitCircle_face]
  refine Arc.bordism_eq_bordism _ _ _ _ ?_ fun s => ⟨rfl, ?_⟩
  · rw [moving_zero, moving_zero, hI]
  · funext t
    simp [ExtSimplex.stepTime_zero]

/-- **The first half of the cut circle is joined to the parabola.** -/
theorem π₀_mk_splitCircle_first_tent :
    SSet.π₀.mk (X := (Arrows.obj (op (zeroIndex 2))))
        (objMap ((NUpleSimplicialSpace.curry ((PBordFrGamma 3 3).obj (1 : ℕ))).δ 2) splitCircle) =
      SSet.π₀.mk tentCell := by
  have hI : (fun m => (splitInts m).reindex (selectHom (SimplexCategory.δ 2) m).toOrderHom) =
      halfInts firstPair := by
    funext m
    fin_cases m <;> refine IntSimplex.ext ?_ ?_ <;> funext j s <;> fin_cases j <;> rfl
  have h : (openChart 1).IsBordism (halfInts firstPair) (halfInts firstPair) := by
    simpa using isBordism_open (ε := 1) (Or.inl rfl)
  exact (congrArg SSet.π₀.mk (splitCircle_face_eq hI h)).trans <|
    (π₀_mk_bordism_eq h).trans <|
      (congrArg SSet.π₀.mk (bordism_open_one (one_mul 1) h isBordism_bendRight)).trans <|
        (π₀_mk_bordism_eq isBordism_bendRight).trans
          (congrArg SSet.π₀.mk ((bordism_bend_one _ isBordism_bendRight).trans bordism_arm_zero))

/-- **The parabola is joined to the arm with product ends.** -/
theorem π₀_mk_tentCell :
    SSet.π₀.mk (X := (Arrows.obj (op (zeroIndex 2)))) tentCell = SSet.π₀.mk arcCell :=
  (congrArg SSet.π₀.mk bordism_arm_zero.symm).trans <|
    (π₀_mk_bordism_eq (isBordism_arm (one_mul 1))).trans
      (congrArg SSet.π₀.mk (bordism_arm_one (one_mul 1)))

/-- **The first half of the cut circle is joined to the arm opening to the right.** -/
theorem π₀_mk_splitCircle_first :
    SSet.π₀.mk (X := (Arrows.obj (op (zeroIndex 2))))
        (objMap ((NUpleSimplicialSpace.curry ((PBordFrGamma 3 3).obj (1 : ℕ))).δ 2) splitCircle) =
      SSet.π₀.mk arcCell :=
  π₀_mk_splitCircle_first_tent.trans π₀_mk_tentCell

/-- **The second half of the cut circle is joined to the arm opening to the left.** -/
theorem π₀_mk_splitCircle_second :
    SSet.π₀.mk (X := (Arrows.obj (op (zeroIndex 2))))
        (objMap ((NUpleSimplicialSpace.curry ((PBordFrGamma 3 3).obj (1 : ℕ))).δ 0) splitCircle) =
      SSet.π₀.mk mirrorArcCell := by
  have hI : (fun m => (splitInts m).reindex (selectHom (SimplexCategory.δ 0) m).toOrderHom) =
      halfInts secondPair := by
    funext m
    fin_cases m <;> refine IntSimplex.ext ?_ ?_ <;> funext j s <;> fin_cases j <;> rfl
  have h : (openChart (-1)).IsBordism (halfInts secondPair) (halfInts secondPair) := by
    have h := isBordism_open (ε := -1) (Or.inr rfl)
    rwa [if_neg (by norm_num)] at h
  exact (congrArg SSet.π₀.mk (splitCircle_face_eq hI h)).trans <|
    (π₀_mk_bordism_eq h).trans <|
      (congrArg SSet.π₀.mk (bordism_open_one (by norm_num) h isBordism_bendLeft)).trans <|
        (π₀_mk_bordism_eq isBordism_bendLeft).trans <|
          (congrArg SSet.π₀.mk (bordism_bend_one _ isBordism_bendLeft)).trans <|
            (π₀_mk_bordism_eq (isBordism_arm (by norm_num))).trans
              (congrArg SSet.π₀.mk (bordism_arm_one (by norm_num)))

/-- The half-turned point as an object of the framed bordisms. -/
def pointCell : ((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op (zeroIndex 3)) _⦋0⦌ :=
  BdryChart.bordism (isBordism_pointChart (J := fun _ : Fin 3 => IntSimplex.unitFamily 0 0)
    (J' := fun _ : Fin 3 => IntSimplex.unitFamily 0 0)) fun _ : Fin 1 => 0

/-- **The half-turned point is joined to the point.** -/
theorem π₀_mk_pointCell :
    SSet.π₀.mk (X := ((PBordFrGamma 3 3).obj (1 : ℕ)).obj (op (zeroIndex 3))) pointCell =
      SSet.π₀.mk (PBordFrGamma.point 3) := by
  have h := isBordism_turnChart (J := fun _ : Fin 3 => IntSimplex.unitFamily 0 0)
    (J' := fun _ : Fin 3 => IntSimplex.unitFamily 0 0)
  have e₀ : pointCell = BdryChart.bordism h fun _ : Fin 1 => 0 := by
    refine BdryChart.bordism_eq_bordism _ h _ _ rfl (Equiv.refl _) fun s p _ => ?_
    simp only [ExtSimplex.stepTime_zero, Equiv.refl_apply, pointChart]
    refine ⟨rfl, fun i => congrArg _ ?_⟩
    simp only [BdryChart.frame, deriv_at]
    rfl
  have e₁ : (BdryChart.bordism h fun _ : Fin 1 => (1 : ℝ)) = PBordFrGamma.point 3 := by
    refine Subtype.ext (Prod.ext (moving_one _ _) (funext fun _ => Set.ext fun z => ?_))
    have hb : z.1.1.2.1 ∈ box (fun _ : Fin 3 => IntSimplex.unitFamily 0 0)
        (fun _ : Fin 3 => IntSimplex.unitFamily 0 0)
        (ExtSimplex.stepTime (fun _ : Fin 1 => (1 : ℝ)) z.1.1.2.2) ↔
          z.1.1.2 ∈ boxFamily fun _ : Fin 3 => IntSimplex.unitFamily 0 0 := by
      rw [← mem_boxFamily_moving (q := z.1.1.2), moving_one]
    have hsum : ∀ p : Fin 3 → ℝ,
        ∑ i, frameCoord z i • turnChart.frame (1, p) i =
          ((0 : Fin 1 → ℝ), fun m => frameCoord z m) := fun p => by
      simp only [BdryChart.frame, deriv_turnChart]
      refine (Fin.sum_univ_three _).trans ?_
      refine Prod.ext (funext fun _ => ?_) (funext fun m => ?_)
      · simp
      · fin_cases m <;> simp [turnChart, turnBasis]
    have h0 : ∀ r, extendZero r (0 : Fin r → ℝ) = 0 := fun r => by
      funext m
      simp [extendZero]
    simp only [BdryChart.bordism, BdryChart.graph, ExtSimplex.stepTime_one, Set.mem_ofPred_eq, hsum]
    constructor
    · rintro ⟨hbox, p, hp, hv⟩
      rw [ExtSimplex.stepTime_one] at hb
      refine ⟨⟨((Fin.elim0, z.1.1.2), (Fin.elim0, z.1.2.2)), hb.1 hbox, ?_⟩, ?_⟩
      · erw [verticalSpace_box]
        · trivial
        · exact hb.1 hbox
      · refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl))
          (congrArg (TotalSpace.mk PUnit.unit) ?_)
        · exact ((congrArg Prod.fst hp :).trans ((h0 1).trans (((congrArg (extendZero 0)
            (Subsingleton.elim Fin.elim0 0)).trans (h0 0)).symm))).symm
        · exact ((congrArg Prod.fst hv :).trans ((h0 1).trans (((congrArg (extendZero 0)
            (Subsingleton.elim Fin.elim0 0)).trans (h0 0)).symm))).symm
        · exact WithLp.ofLp_injective 2 (funext fun i => congrFun (congrArg Prod.snd hv :) i)
    · rintro ⟨q, rfl⟩
      rw [ExtSimplex.stepTime_one] at hb
      have hu : ∀ u : Fin 0 → ℝ, extendZero 0 u = extendZero 1 (0 : Fin 1 → ℝ) := fun u =>
        (congrArg (extendZero 0) (Subsingleton.elim u 0)).trans ((h0 0).trans (h0 1).symm)
      exact ⟨hb.2 q.2.1, q.1.1.2.1, Prod.ext (hu q.1.1.1) rfl, Prod.ext (hu q.1.2.1) rfl⟩
  exact (congrArg SSet.π₀.mk e₀).trans
    ((π₀_mk_bordism_eq (K := zeroIndex 3) h).trans (congrArg SSet.π₀.mk e₁))

end HigherFusion.Arm

end
