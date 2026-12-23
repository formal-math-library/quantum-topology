import Canon.HigherFusion.GappedBoundary.BoundaryTheory
import Canon.Lemmas.HigherFusion.GappedBoundary.BendChart
import Canon.Lemmas.FurtherNotions.HalfIntervalProduct.FreeBoundary

/-!
# The circle and its product with a half-interval

The unit circle of the first two coordinates of `ℝ^∞`, thickened in the direction `1`, is a
closed cell of the 2-framed bordisms, and the bend at its end, cut along the collar, is its
product with a half-interval.

## Main definitions

* `HigherFusion.Circle.circleCell`, `HigherFusion.Circle.collarCell`

## Main results

* `HigherFusion.Circle.isClosedCell_circleCell`,
  `HigherFusion.Circle.isTimesHalfInterval_collarCell`
-/

open CategoryTheory Simplicial Opposite Bundle
open scoped ContDiff Topology

noncomputable section

namespace HigherFusion.Circle

open HigherCat HigherCat.NUpleSimplicialSpace HigherBord CobordismProgram
    CobordismProgram.Fold BdryChart
open Snake Cap Bend

/-- The squared length. -/
def normSq (u : Fin 2 → ℝ) : ℝ := u 0 ^ 2 + u 1 ^ 2

/-- The squared length is nonnegative. -/
theorem normSq_nonneg (u : Fin 2 → ℝ) : 0 ≤ normSq u := by
  unfold normSq
  positivity

/-- The squared length is smooth. -/
theorem contDiff_normSq : ContDiff ℝ ∞ normSq := by
  unfold normSq
  fun_prop

/-- The scaling along the radius. -/
def radialScale (x : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt (spread x)) - Real.sqrt (spread x)) / spread x

/-- The basis which the circle takes to its tangent and the normal direction. -/
def basis (q : ℝ × (Fin 2 → ℝ)) (i : Fin 2) : Fin 2 → ℝ :=
  fun j => Real.sqrt (spread (normSq q.2)) * (if j = i then 1 else 0) +
    radialScale (normSq q.2) * (q.2 i * q.2 j)

/-- The basis is independent. -/
theorem linearIndependent_basis (q : ℝ × (Fin 2 → ℝ)) : LinearIndependent ℝ (basis q) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h₀ := congrFun hg 0
  have h₁ := congrFun hg 1
  simp only [basis, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two,
    Pi.zero_apply] at h₀ h₁
  norm_num at h₀ h₁
  have hAB : 0 < Real.sqrt (spread (normSq q.2)) +
      radialScale (normSq q.2) * normSq q.2 := by
    have hψ := spread_pos (normSq q.2)
    have hr := Real.sqrt_pos.2 hψ
    have e := Real.sq_sqrt hψ.le
    have hρ := normSq_nonneg q.2
    have hle := le_spread (normSq q.2)
    unfold radialScale
    generalize Real.sqrt (spread (normSq q.2)) = r at hr e
    generalize spread (normSq q.2) = ψ at hψ e hle
    generalize normSq q.2 = ρ at hρ hle
    field_simp
    rcases hρ.eq_or_lt with rfl | h
    · nlinarith
    · nlinarith
  have hA : 0 < Real.sqrt (spread (normSq q.2)) := Real.sqrt_pos.2 (spread_pos _)
  generalize Real.sqrt (spread (normSq q.2)) = A at h₀ h₁ hA hAB
  generalize radialScale (normSq q.2) = B at h₀ h₁ hAB
  have hS : g 0 * q.2 0 + g 1 * q.2 1 = 0 := by
    refine mul_left_cancel₀ hAB.ne' ?_
    simp only [normSq]
    linear_combination q.2 0 * h₀ + q.2 1 * h₁
  have e₀ : g 0 * A = 0 := by linear_combination h₀ - B * q.2 0 * hS
  have e₁ : g 1 * A = 0 := by linear_combination h₁ - B * q.2 1 * hS
  intro i
  fin_cases i
  · simpa [hA.ne'] using e₀
  · simpa [hA.ne'] using e₁

/-- The chart of the circle thickened by the squared radius. -/
def chart : BdryChart 1 1 where
  pos q := (fun i => q.2 i * shrink (normSq q.2), ![-1, normSq q.2 - 3])
  coord q i := q.2.1 i * Real.sqrt (spread (q.2.2 1 + 3))
  basis := basis
  contDiff_pos := (contDiff_pi.2 fun i => ((contDiff_apply ℝ ℝ i).comp contDiff_snd).mul
      (contDiff_shrink.comp (contDiff_normSq.comp contDiff_snd))).prodMk
    (contDiff_pi.2 fun i => by
      fin_cases i
      · exact contDiff_const
      · exact (contDiff_normSq.comp contDiff_snd).sub contDiff_const)
  contDiff_coord := contDiff_pi.2 fun i =>
    (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ) => q.2.1 i).mul
      ((contDiff_spread.comp (by fun_prop)).sqrt fun q => (spread_pos _).ne')
  coord_pos q := by
    funext i
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, sub_add_cancel, shrink]
    rw [mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 (spread_pos _)).ne', mul_one]
  continuous_basis := by
    have hs : Continuous fun q : ℝ × (Fin 2 → ℝ) => spread (normSq q.2) :=
      (contDiff_spread.comp (contDiff_normSq.comp contDiff_snd)).continuous
    have hr : Continuous fun q : ℝ × (Fin 2 → ℝ) => Real.sqrt (spread (normSq q.2)) :=
      Real.continuous_sqrt.comp hs
    refine continuous_pi fun i => continuous_pi fun j => ?_
    refine (hr.mul continuous_const).add (Continuous.mul ?_ (by fun_prop))
    exact ((continuous_const.div (continuous_const.mul hr) fun q =>
      mul_ne_zero two_ne_zero (Real.sqrt_pos.2 (spread_pos _)).ne').sub hr).div hs
        fun q => (spread_pos _).ne'
  linearIndependent_basis := linearIndependent_basis

/-- The derivative of the chart of the circle. -/
theorem deriv_chart (τ : ℝ) (u v : Fin 2 → ℝ) :
    chart.deriv (τ, u) v =
      (fun i => v i * shrink (normSq u) +
          u i * (deriv shrink (normSq u) * (2 * u 0 * v 0 + 2 * u 1 * v 1)),
        ![0, 2 * u 0 * v 0 + 2 * u 1 * v 1]) := by
  refine deriv_apply_eq _ ?_
  have e : ∀ i, HasDerivAt (fun ε : ℝ => u i + ε * v i) (v i) 0 := fun i =>
    (hasDerivAt_mul_const (v i)).const_add (u i)
  have hn : HasDerivAt (fun ε : ℝ => normSq (u + ε • v)) (2 * u 0 * v 0 + 2 * u 1 * v 1) 0 := by
    refine (((e 0).pow 2).add ((e 1).pow 2)).congr_of_eventuallyEq (.of_forall fun ε => ?_)
      |>.congr_deriv ?_
    · simp [normSq]
    · simp
  have hs : HasDerivAt (fun ε : ℝ => shrink (normSq (u + ε • v)))
      (deriv shrink (normSq u) * (2 * u 0 * v 0 + 2 * u 1 * v 1)) 0 :=
    ((contDiff_shrink.differentiable (by simp) _).hasDerivAt.comp 0 hn).congr_deriv (by simp)
  refine HasDerivAt.prodMk (hasDerivAt_pi.2 fun i => ?_) (hasDerivAt_pi.2 fun i => ?_)
  · refine ((e i).mul hs).congr_deriv ?_
    simp
  · fin_cases i
    · exact hasDerivAt_const _ _
    · exact hn.sub_const 3

/-- The frame of the circle. -/
theorem frame_chart (τ : ℝ) {u : Fin 2 → ℝ} (h : 5 / 4 ≤ normSq u) (i : Fin 2) :
    chart.frame (τ, u) i =
      (fun j => (if j = i then 1 else 0) -
          u i / Real.sqrt (normSq u) * (u j / Real.sqrt (normSq u)),
        ![0, u i / Real.sqrt (normSq u)]) := by
  have h1 : 1 < normSq u := by linarith
  have hρ : 0 < normSq u := by linarith
  have hd : deriv shrink (normSq u) = -(1 / (2 * normSq u * Real.sqrt (normSq u))) := by
    have he : shrink =ᶠ[𝓝 (normSq u)] fun x => (Real.sqrt x)⁻¹ :=
      Filter.eventually_of_mem (lt_mem_nhds h1) fun x hx => by
        simp [shrink, spread_of_one_le (le_of_lt hx)]
    have hd' := ((hasDerivAt_id (normSq u)).sqrt hρ.ne').inv (Real.sqrt_pos.2 hρ).ne'
    rw [he.deriv_eq]
    refine hd'.deriv.trans ?_
    simp only [id_eq]
    rw [Real.sq_sqrt hρ.le]
    field_simp
  have hψ : spread (normSq u) = normSq u := spread_of_one_le h1.le
  have hr : 0 < Real.sqrt (normSq u) := Real.sqrt_pos.2 hρ
  have er := Real.sq_sqrt hρ.le
  have hρe : u 0 ^ 2 + u 1 ^ 2 = normSq u := rfl
  rw [BdryChart.frame, deriv_chart, show chart.basis (τ, u) i = basis (τ, u) i from rfl]
  simp only [basis, shrink, hd, hψ, radialScale]
  set r := Real.sqrt (normSq u)
  set ρ := normSq u
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> fin_cases i <;> fin_cases j <;>
    simp <;> field_simp <;> grind

/-- The level of the circle. -/
abbrev circleLevel : Fin 2 → SimplexCategory :=
  (consFunctor 1).obj (⦋1⦌, zeroIndex 1)

/-- The intervals around the circle. -/
def circleInts : ∀ i, IntSimplex (circleLevel i).len 0 := Fin.cases widePair fun _ => midInt

/-- The circle is a bordism. -/
theorem isBordism_chart : chart.IsBordism circleInts circleInts := by
  have hbox : ∀ {τ : ℝ} {u : Fin 2 → ℝ}, (chart.pos (τ, u)).2 ∈ box circleInts circleInts τ →
      5 / 2 < normSq u ∧ normSq u < 7 / 2 := fun {τ u} hp => by
    have h := hp 1
    rw [intA_self, intB_self] at h
    have ha : -(1 / 2) < normSq u - 3 := h.1
    have hb : normSq u - 3 < 1 / 2 := h.2
    constructor <;> linarith
  refine ⟨⟨1, fun τ _ u hu => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_⟩,
    fun i j τ _ u hu ha hb t => ?_⟩
  · rw [Real.norm_eq_abs]
    refine abs_mul_shrink_le ?_
    fin_cases i <;> simp [normSq] <;> positivity
  · rw [intA_self] at ha
    rw [intB_self] at hb
    fin_cases i
    · exfalso
      fin_cases j
      · have : (-1 : ℝ) ≤ -31 := hb
        linarith
      · have : (30 : ℝ) ≤ -1 := ha
        linarith
    · obtain ⟨h₁, -⟩ := hbox hu
      refine ⟨(t 1 / (2 * normSq u)) • u, fun m hm => ?_⟩
      rw [deriv_chart]
      fin_cases m
      · simp at hm
      · simp
        unfold normSq at h₁ ⊢
        field_simp

/-- The circle as a vertex of the 2-framed bordisms. -/
def circleCell : (((PBordFrGamma 2 2).obj (1 : ℕ)).obj (op (loopIndex 1 (zeroIndex 1)))) _⦋0⦌ :=
  ⟨(moving circleInts circleInts fun _ => 0, fun _ => chart.graph (fun _ => 0) circleInts
      circleInts),
    ⟨2, fun _ => exists_strSimplex isBordism_chart _⟩, Subsingleton.pairwise⟩

/-- The circle is a closed cell. -/
theorem isClosedCell_circleCell : IsClosedCell 1 circleCell := by
  refine ⟨by norm_num, fun i => by fin_cases i <;> rfl, ?_, fun z hz i hi => ?_⟩
  · let u : Fin 2 → ℝ := ![Real.sqrt 3, 0]
    have hu : normSq u = 3 := by simp [u, normSq]
    refine ⟨((((extendZeroProd 2 2 (chart.pos (0, u))).1,
      (chart.pos (0, u)).2, ExtSimplex.vertex 0), 0),
      TotalSpace.mk' _ PUnit.unit 0), ?_, u, ?_, ?_⟩
    · intro i
      rw [intA_self, intB_self]
      fin_cases i
      · exact ⟨show (-32 : ℝ) < -1 by norm_num, show (-1 : ℝ) < 31 by norm_num⟩
      · refine ⟨show -(1 / 2 : ℝ) < normSq u - 3 by rw [hu]; norm_num,
          show normSq u - 3 < (1 / 2 : ℝ) by rw [hu]; norm_num⟩
    · rw [ExtSimplex.stepTime_zero]
      rfl
    · simp [frameCoord]
  · fin_cases i
    · obtain ⟨-, u, hu, -⟩ := hz
      have h : z.1.1.2.1 0 = -1 := congrFun (congrArg Prod.snd hu) 0
      show (circleCell.1.1 0).b 0 _ < z.1.1.2.1 0 ∧ z.1.1.2.1 0 < (circleCell.1.1 0).a _ _
      rw [h, show circleCell.1.1 = circleInts from moving_zero _ _]
      exact ⟨show (-31 : ℝ) < -1 by norm_num, show (-1 : ℝ) < 30 by norm_num⟩
    · simp at hi

/-- The selection of the first two intervals of the direction `1`. -/
def collarSelect : capLevel ⟶ collarLevel :=
  (consFunctor 2).map ((𝟙 _, (consFunctor 1).map ((SimplexCategory.δ 2, 𝟙 _) :
      ((⦋1⦌, zeroIndex 1) : SimplexCategory × _) ⟶ (⦋2⦌, zeroIndex 1))) :
    ((⦋1⦌, (consFunctor 1).obj (⦋1⦌, zeroIndex 1)) : SimplexCategory × _) ⟶
      (⦋1⦌, (consFunctor 1).obj (⦋2⦌, zeroIndex 1)))

/-- The end of the bend, cut along the collar. -/
def collarCell :
    (((freeBoundaryBord 2).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 1)))) _⦋0⦌ :=
  BdryChart.cell (isCell_collar.reindex fun i => (collarSelect i).toOrderHom) fun _ : Fin 1 => 0

/-- **The end of the bend, cut along the collar, is the circle times a half-interval.** -/
theorem isTimesHalfInterval_collarCell :
    IsTimesHalfInterval 1 (Fin.last 2) circleCell collarCell.1.1.1 (collarCell.1.1.2 0) := by
  refine FurtherNotions.HalfInterval.toColoured_iff.2 ⟨fun i => by fin_cases i <;> rfl, rfl,
    fun i j j' hj => ?_, 0, ?_, ?_, fun z => ?_⟩
  · revert j j'
    fin_cases i
    all_goals
      intro j j' hj
      fin_cases j <;> fin_cases j' <;>
        first
        | exact ⟨rfl, rfl⟩
        | exact absurd hj (by decide)
  · rw [show collarCell.1.1.1 = fun i => (collarInts i).reindex (collarSelect i).toOrderHom from
      moving_zero _ _]
    exact show (-7 : ℝ) < 0 by norm_num
  · rw [show collarCell.1.1.1 = fun i => (collarInts i).reindex (collarSelect i).toOrderHom from
      moving_zero _ _]
    exact show (0 : ℝ) < 1 / 4 by norm_num
  have hτ : ∀ s : ExtSimplex 0, ExtSimplex.stepTime (fun _ : Fin 1 => (0 : ℝ)) s = 0 := fun s =>
    ExtSimplex.stepTime_zero s
  have hboxes : ∀ t : Fin 3 → ℝ,
      t ∈ box (fun i => (collarInts i).reindex (collarSelect i).toOrderHom)
        (fun i => (collarInts i).reindex (collarSelect i).toOrderHom) 0 →
      t 1 < 1 / 2 ∧ -(1 / 2) < t 2 ∧ t 2 < 1 / 2 := fun t h => by
    have h1 : t 1 < (1 - (0 : ℝ)) * (1 / 2) + 0 * (1 / 2) := (h 1).2
    have h2 : (1 - (0 : ℝ)) * -(1 / 2) + 0 * -(1 / 2) < t 2 := (h 2).1
    have h3 : t 2 < (1 - (0 : ℝ)) * (1 / 2) + 0 * (1 / 2) := (h 2).2
    constructor <;> [skip; constructor] <;> linarith
  constructor
  · rintro ⟨⟨hbox, p, hp, hv⟩, hhalf⟩
    have hb : z.1.1.2 ∈ boxFamily collarCell.1.1.1 := mem_boxFamily_moving.2 hbox
    rw [hτ] at hp hv hbox
    have hx : z.1.1.1 = extendZero 3 (Bend.pos (1, p)).1 := congrArg Prod.fst hp
    have ht : z.1.1.2.1 = (Bend.pos (1, p)).2 := congrArg Prod.snd hp
    have h0 : 0 ≤ cap p := by
      have hh : 0 ≤ z.1.1.1 0 := hhalf
      rw [hx] at hh
      simpa [extendZero, Bend.pos] using hh
    have h12 : cap p < 1 / 2 := by
      have := (hboxes _ hbox).1
      rw [ht, pos_one_one] at this
      exact this
    have hρ : 5 / 4 ≤ radiusSq p := by
      by_contra hlt
      push Not at hlt
      have : Real.sqrt (1 + radiusSq p) < 3 / 2 := (Real.sqrt_lt' (by norm_num)).2 (by linarith)
      rw [cap] at h12
      linarith
    have hρ0 : 0 < radiusSq p := by linarith
    obtain ⟨hF₀, hF₁, hF₂⟩ := frame_one hρ
    have hv' : z.1.2 = extendZeroProd 3 3 (∑ i, frameCoord z i • Bend.chart.frame (1, p) i) := by
      rw [hv]
      simp only [BdryChart.frame, deriv_at]
      rfl
    rw [Fin.sum_univ_three] at hv'
    rw [hF₀, hF₁, hF₂] at hv'
    refine ⟨by rw [hx]; simpa [extendZero, Bend.pos] using h0, hb, ?_, ?_, ?_, ?_⟩
    · rw [hx, ht]
      simp [extendZero, Bend.pos]
    · rw [hv']
      simp [extendZeroProd, extendZero]
    · rw [hv']
      simp [extendZeroProd, GraphInf.lastCoord, frameCoord]
    · have ht2 : -(1 / 2) < p 2 ∧ p 2 < 1 / 2 := by
        have h := (hboxes _ hbox).2
        rw [ht] at h
        exact h
      let k := Real.sqrt ((p 2 + 3) / radiusSq p)
      let u : Fin 2 → ℝ := ![(p 0 + 1) * k, p 1 * k]
      have hk : k ^ 2 = (p 2 + 3) / radiusSq p :=
        Real.sq_sqrt (div_nonneg (by linarith) hρ0.le)
      have hn : normSq u = p 2 + 3 := by
        simp only [normSq, u, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [mul_pow, mul_pow, hk, ← add_mul, show (p 0 + 1) ^ 2 + p 1 ^ 2 = radiusSq p from rfl]
        field_simp
      have hk' : Real.sqrt (normSq u) = k * Real.sqrt (radiusSq p) := by
        rw [hn, ← Real.sqrt_mul (div_nonneg (by linarith) hρ0.le), div_mul_cancel₀ _ hρ0.ne']
      have hk0 : k ≠ 0 := (Real.sqrt_pos.2 (div_pos (by linarith) hρ0)).ne'
      have hr0 : Real.sqrt (radiusSq p) ≠ 0 := (Real.sqrt_pos.2 hρ0).ne'
      have hsh : shrink (normSq u) = (Real.sqrt (normSq u))⁻¹ := by
        rw [shrink, spread_of_one_le (by linarith)]
      have hsh' : shrink (radiusSq p) = (Real.sqrt (radiusSq p))⁻¹ := by
        rw [shrink, spread_of_one_le (by linarith)]
      refine ⟨fun i => ?_, u, ?_, ?_⟩
      · rw [hτ, intA_self, intB_self]
        fin_cases i
        · show (-32 : ℝ) < z.1.1.2.1 0 ∧ z.1.1.2.1 0 < 31
          rw [ht]
          norm_num [Bend.pos]
        · show -(1 / 2 : ℝ) < z.1.1.2.1 2 ∧ z.1.1.2.1 2 < 1 / 2
          rw [ht]
          exact ht2
      · refine Prod.ext (funext fun m => ?_) (funext fun m => ?_)
        · show z.1.1.1 (m + 1) = _
          rw [hx, hτ]
          rcases m with _ | _ | m <;>
            simp [extendZeroProd, extendZero, Circle.chart, Bend.pos, hsh, hsh', hk', u] <;>
            field_simp
        · show z.1.1.2.1 ((1 : Fin 3).succAbove m) = _
          rw [ht, hτ]
          fin_cases m <;> simp [extendZeroProd, Circle.chart, Bend.pos, Fin.succAbove, hn]
      · rw [hτ, Fin.sum_univ_two, frame_chart 0 (by linarith), frame_chart 0 (by linarith)]
        refine Prod.ext (funext fun m => ?_) (funext fun m => ?_)
        · show z.1.2.1 (m + 1) = _
          rw [hv']
          rcases m with _ | _ | m <;>
            simp [extendZeroProd, extendZero, dropHalfInterval, frameCoord, hk', u] <;>
            field_simp
        · show z.1.2.2 ((1 : Fin 3).succAbove m) = _
          rw [hv']
          fin_cases m <;>
            simp [extendZeroProd, dropHalfInterval, frameCoord, Fin.succAbove, hk', u] <;>
            field_simp
  · rintro ⟨h0, hb, hxt, hvx, hlast, hqbox, u, hu, hv⟩
    rw [hτ] at hu hv hqbox
    have hux : ∀ m, z.1.1.1 (m + 1) = extendZero 2 (Circle.chart.pos (0, u)).1 m :=
      congrFun (congrArg Prod.fst hu)
    have hut : ∀ m, z.1.1.2.1 ((1 : Fin 3).succAbove m) = (Circle.chart.pos (0, u)).2 m :=
      congrFun (congrArg Prod.snd hu)
    have ht0 : z.1.1.2.1 0 = -1 := hut 0
    have ht2 : z.1.1.2.1 2 = normSq u - 3 := hut 1
    have hn : 5 / 4 ≤ normSq u := by
      have := (hqbox 1).1
      rw [intA_self] at this
      have : -(1 / 2) < normSq u - 3 := ht2 ▸ this
      linarith
    have hbox := mem_boxFamily_moving.1 hb
    rw [hτ] at hbox
    have hT : z.1.1.1 0 < 1 / 2 := by
      have := (hboxes _ hbox).1
      simp at hxt
      linarith
    let ρ : ℝ := (2 - z.1.1.1 0) ^ 2 - 1
    have hρ : 5 / 4 ≤ ρ := by simp only [ρ]; nlinarith
    let k := Real.sqrt (ρ / normSq u)
    let p : Fin 3 → ℝ := ![u 0 * k - 1, u 1 * k, normSq u - 3]
    have hk : k ^ 2 = ρ / normSq u := Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
    have hpρ : radiusSq p = ρ := by
      simp only [radiusSq, p, Matrix.cons_val_zero, Matrix.cons_val_one, sub_add_cancel]
      rw [mul_pow, mul_pow, hk, ← add_mul, show u 0 ^ 2 + u 1 ^ 2 = normSq u from rfl]
      field_simp
    have hcap : cap p = z.1.1.1 0 := by
      rw [cap, hpρ, show 1 + ρ = (2 - z.1.1.1 0) ^ 2 by simp [ρ], Real.sqrt_sq (by linarith)]
      ring
    have hk' : Real.sqrt ρ = k * Real.sqrt (normSq u) := by
      rw [← Real.sqrt_mul (div_nonneg (by linarith) (by linarith)),
        div_mul_cancel₀ _ (by linarith)]
    have hk0 : k ≠ 0 := (Real.sqrt_pos.2 (div_pos (by linarith) (by linarith))).ne'
    have hn0 : Real.sqrt (normSq u) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    have hsh : shrink (normSq u) = (Real.sqrt (normSq u))⁻¹ := by
      rw [shrink, spread_of_one_le (by linarith)]
    have hsh' : shrink ρ = (Real.sqrt ρ)⁻¹ := by
      rw [shrink, spread_of_one_le (by linarith)]
    rw [Fin.sum_univ_two, frame_chart 0 hn, frame_chart 0 hn] at hv
    have hv1 : ∀ m, z.1.2.1 (m + 1) = _ := congrFun (congrArg Prod.fst hv)
    have hv2 : ∀ m, z.1.2.2 ((1 : Fin 3).succAbove m) = _ := congrFun (congrArg Prod.snd hv)
    refine ⟨⟨by rw [hτ]; exact hbox, p, ?_, ?_⟩, h0⟩
    · rw [hτ]
      refine Prod.ext (funext fun m => ?_) (funext fun m => ?_)
      · rcases m with _ | _ | _ | m <;>
          simp [extendZeroProd, extendZero, BdryChart.at_, Bend.chart, Bend.pos, hcap, hux,
            Circle.chart, hpρ, hsh, hsh', hk', p] <;>
          field_simp
      · have h1 : z.1.1.2.1 1 = z.1.1.1 0 := by linarith
        fin_cases m <;>
          simp [extendZeroProd, BdryChart.at_, Bend.chart, Bend.pos, hcap, ht0, ht2, h1, p]
    · rw [hτ]
      obtain ⟨hF₀, hF₁, hF₂⟩ := frame_one (hρ.trans hpρ.ge)
      simp only [BdryChart.frame, deriv_at]
      rw [Fin.sum_univ_three]
      change z.1.2 = extendZeroProd 3 3 (frameCoord z 0 • Bend.chart.frame (1, p) 0 +
        frameCoord z 1 • Bend.chart.frame (1, p) 1 + frameCoord z 2 • Bend.chart.frame (1, p) 2)
      rw [hF₀, hF₁, hF₂]
      have hl : z.1.2.2 1 = frameCoord z 2 := hlast.symm
      refine Prod.ext (funext fun m => ?_) (funext fun m => ?_)
      · rcases m with _ | _ | _ | m <;>
          simp [extendZeroProd, extendZero, hv1, hvx, hl, hpρ, hk', p, dropHalfInterval,
            frameCoord] <;>
          field_simp
      · have h0' : z.1.2.2 0 = _ := hv2 0
        have h2' : z.1.2.2 2 = _ := hv2 1
        fin_cases m <;>
          simp [extendZeroProd, h0', h2', hl, hpρ, hk', p, dropHalfInterval, frameCoord] <;>
          field_simp

end HigherFusion.Circle
