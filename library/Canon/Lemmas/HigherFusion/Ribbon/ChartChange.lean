import Canon.Lemmas.HigherFusion.Ribbon.NormalRows

/-!
# Changing the coordinates of a path

When a path is another one read after a diagonal affine change of the coordinates of space, the
two families correspond under the change, and so do their orientations, and their framings modulo
tangent vectors.

## Main results

* `HigherFusion.Ribbon.IsNormalRows.exists_change`.
-/

open Set Filter Topology Function Module
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion.Ribbon

open HigherBord

/-- Scaling the three coordinates. -/
def scaleCoords (a : Fin 3 → ℝ) (x : EuclideanThree) : EuclideanThree :=
  WithLp.toLp 2 fun i => a i * x i

/-- A coordinate of a scaled point. -/
theorem scaleCoords_apply (a : Fin 3 → ℝ) (x : EuclideanThree) (i : Fin 3) :
    scaleCoords a x i = a i * x i :=
  rfl

namespace IsNormalRows

variable {k : Fin 3 → ℕ} {l : ℕ} {σ : PBordSimplex 0 1 3 k l}
  {r : Total 0 3 l → Fin 2 → Fin 3 → ℝ} {I : ∀ i, IntSimplex (k i) l} {D D' : PathChart l}

/-- **Change of coordinates.**  Where the path `D'` is the path `D` after a diagonal affine change
of space, the tangent fields agree up to positive factors and the framings up to tangent
vectors. -/
theorem exists_change (hr : IsNormalRows σ r) (hg : IsPathChart I D) (hg' : IsPathChart I D')
    (hI : I = σ.I) {a : Fin 3 → ℝ} (ha : ∀ i, 0 < a i) (b : EuclideanThree) {g : ℝ → ℝ}
    {J : Set ℝ} (hJ : IsOpen J)
    (hT : ∀ (x : EuclideanThree) (u : ℝ), height x ∈ J →
      boxTotal D' (x, u) = boxTotal D (scaleCoords a x + b, g u))
    (hF : ∀ (x : EuclideanThree) (u : ℝ), height x ∈ J → ∀ i,
      pathFactor D' (x, u) i = a i * pathFactor D (scaleCoords a x + b, g u) i)
    {x : EuclideanThree} {u : ℝ} (hx : height x ∈ J) (hy : (x, u) ∈ chartFamily D' σ.M)
    (hz : (scaleCoords a x + b, g u) ∈ chartFamily D σ.M) :
    (∃ c : ℝ, 0 < c ∧ scaleCoords a (rowTangent D' σ r (x, u)) =
      c • rowTangent D σ r (scaleCoords a x + b, g u)) ∧
    ∃ s : ℝ, scaleCoords a (rowFraming D' r (x, u)) =
      rowFraming D r (scaleCoords a x + b, g u) +
        s • rowTangent D σ r (scaleCoords a x + b, g u) := by
  set z : EuclideanThree × ℝ := (scaleCoords a x + b, g u)
  set v' := rowTangent D' σ r (x, u)
  set v := rowTangent D σ r z
  set C := chartRow D r z 0 ⨯₃ chartRow D r z 1 with hC
  obtain ⟨ht', hv'⟩ :=
    (hg'.isCurveFamily hI).unitTangent_spec (hr.orientsFibres hg' hI) hy
  obtain ⟨ht, hv⟩ := (hg.isCurveFamily hI).unitTangent_spec (hr.orientsFibres hg hI) hz
  have hrow : ∀ j, chartRow D' r (x, u) j = fun i => a i * chartRow D r z j i := fun j =>
    funext fun i => by
      simp only [chartRow, hT x u hx, hF x u hx i]
      ring
  -- the image of the tangent vector is tangent
  have htan : IsTangent (chartFamily D σ.M) z (scaleCoords a v', 0) := by
    refine (hg.isTangent_iff hI hz _).2 ?_
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), boxTotal D' ((x, u) + s • ((v', 0) : EuclideanThree × ℝ)) =
        boxTotal D (z + s • ((scaleCoords a v', 0) : EuclideanThree × ℝ)) := by
      have hc : Tendsto (fun s : ℝ => height (x + s • v')) (𝓝 0) (𝓝 (height x)) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      filter_upwards [hc.eventually (hJ.mem_nhds hx)] with s hs
      show boxTotal D' (x + s • v', u + s • (0 : ℝ)) =
        boxTotal D (scaleCoords a x + b + s • scaleCoords a v', g u + s • (0 : ℝ))
      simp only [smul_zero, add_zero]
      rw [hT _ _ hs]
      congr 2
      ext i
      simp [scaleCoords]
      ring
    have hline : ∀ (p e : EuclideanThree × ℝ), HasDerivAt (fun s : ℝ => p + s • e) e 0 :=
      fun p e => by simpa using (hasDerivAt_id (0 : ℝ)).smul_const e |>.const_add p
    have heq : chartVelocity D z (scaleCoords a v', 0) = chartVelocity D' (x, u) (v', 0) := by
      refine Prod.ext rfl (Prod.ext (funext fun i => ?_) ?_)
      · refine (((hg.contDiff_boxCoord i).differentiable (by simp) z).hasFDerivAt
          |>.comp_hasDerivAt_of_eq (0 : ℝ) (hline z (scaleCoords a v', 0)) (by simp)).unique ?_
        exact ((((hg'.contDiff_boxCoord i).differentiable (by simp) (x, u)).hasFDerivAt
          |>.comp_hasDerivAt_of_eq (0 : ℝ) (hline (x, u) (v', 0)) (by simp))).congr_of_eventuallyEq
            (hev.mono fun s hs => (congrFun (congrArg (fun t : Total 0 3 l => t.2.1) hs) i).symm)
      · refine (((hg.smooth_point.differentiable (by simp) (paramHeight z)).hasFDerivAt.comp z
          paramHeight.hasFDerivAt)
          |>.comp_hasDerivAt_of_eq (0 : ℝ) (hline z (scaleCoords a v', 0)) (by simp)).unique ?_
        exact (((hg'.smooth_point.differentiable (by simp) (paramHeight (x, u))).hasFDerivAt.comp
          (x, u) paramHeight.hasFDerivAt)
          |>.comp_hasDerivAt_of_eq (0 : ℝ) (hline (x, u) (v', 0)) (by simp)).congr_of_eventuallyEq
            (hev.mono fun s hs => (congrArg (fun t : Total 0 3 l => t.2.2.1) hs).symm)
    have h' := (hg'.isTangent_iff hI hy _).1 ht'
    rw [heq, ← hT x u hx]
    exact h'
  set c := rowCovector D r z (scaleCoords a v')
  have hne : c ≠ 0 := fun h0 => by
    have e := hr.eq_zero_of_rowCovector hg hI hz htan h0
    have e' : v' = 0 := PiLp.ext fun i => by
      simpa [scaleCoords_apply, (ha i).ne'] using congrArg (fun w : EuclideanThree => w i) e
    exact (hr.isFibreField hg' hI).2 _ hy |>.1 e'
  have hmul : scaleCoords a v' = c • v := by
    have h : c⁻¹ • scaleCoords a v' = v := by
      refine (hg.isCurveFamily hI).eq_unitTangent (hr.orientsFibres hg hI) hz (fun c' G hG => ?_) ?_
      · rw [show ((c⁻¹ • scaleCoords a v', 0) : EuclideanThree × ℝ) =
          c⁻¹ • (scaleCoords a v', 0) by simp, map_smul, htan c' G hG, smul_zero]
      · rw [map_smul, smul_eq_mul]
        exact inv_mul_cancel₀ hne
    rw [← h, smul_smul, mul_inv_cancel₀ hne, one_smul]
  have hcomp : ∀ i, a i * v' i = c * v i := fun i => congrArg (fun w : EuclideanThree => w i) hmul
  have h1' : (chartRow D' r (x, u) 0 ⨯₃ chartRow D' r (x, u) 1) ⬝ᵥ v'.ofLp = 1 := by
    rw [← hv', rowCovector, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]
    simp [v', rowTangent]
  have h1 : C ⬝ᵥ v.ofLp = 1 := by
    rw [← hv, rowCovector, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]
    simp [C, v, rowTangent]
  -- the covector of the changed path in the old coordinates
  have hP : (chartRow D' r (x, u) 0 ⨯₃ chartRow D' r (x, u) 1) ⬝ᵥ v'.ofLp =
      c * (a 0 * a 1 * a 2) *
        (C 0 * v 0 / a 0 ^ 2 + C 1 * v 1 / a 1 ^ 2 + C 2 * v 2 / a 2 ^ 2) := by
    have hi : ∀ i, v' i = c * v i / a i := fun i => by
      rw [← hcomp i, mul_div_cancel_left₀ _ (ha i).ne']
    rw [hrow, hrow, dotProduct, Fin.sum_univ_three]
    simp only [hC, cross_apply, Matrix.cons_val]
    rw [hi 0, hi 1, hi 2]
    have := (ha 0).ne'
    have := (ha 1).ne'
    have := (ha 2).ne'
    field_simp
  have hwait : D.speed (paramHeight z) = 0 → C 0 = 0 ∧ C 1 = 0 := fun h => by
    simp [C, chartRow, pathFactor, h, cross_apply]
  have hclimb : D.speed (paramHeight z) ≠ 0 → ∃ t : ℝ, t • C = v.ofLp :=
    hr.exists_smul_of_speed hg hI hz ht
  have hpos : 0 < C 0 * v 0 / a 0 ^ 2 + C 1 * v 1 / a 1 ^ 2 + C 2 * v 2 / a 2 ^ 2 := by
    have h1s : C 0 * v 0 + C 1 * v 1 + C 2 * v 2 = 1 := by
      rw [← h1, dotProduct, Fin.sum_univ_three]
    by_cases h : D.speed (paramHeight z) = 0
    · obtain ⟨e0, e1⟩ := hwait h
      simp only [e0, e1, zero_mul, zero_add] at h1s
      rw [e0, e1, h1s]
      have := ha 2
      simp only [zero_mul, zero_div, zero_add]
      positivity
    · obtain ⟨t, hte⟩ := hclimb h
      have hvi : ∀ i, v i = t * C i := fun i => (congrFun hte i).symm
      rw [hvi 0, hvi 1, hvi 2] at h1s ⊢
      have ht0 : 0 < t := by
        by_contra hle
        nlinarith [mul_self_nonneg (C 0), mul_self_nonneg (C 1), mul_self_nonneg (C 2)]
      have hCne : C ≠ 0 := fun e => by simp [e] at h1s
      obtain ⟨i, hi⟩ : ∃ i, C i ≠ 0 := not_forall.1 fun e => hCne (funext e)
      have hs : ∀ j, 0 ≤ C j * (t * C j) / a j ^ 2 := fun j => by
        have := mul_nonneg ht0.le (mul_self_nonneg (C j))
        exact div_nonneg (by linarith) (sq_nonneg _)
      have hsi : 0 < C i * (t * C i) / a i ^ 2 := by
        have := mul_pos ht0 (mul_self_pos.2 hi)
        exact div_pos (by linarith) (pow_pos (ha i) 2)
      obtain rfl | rfl | rfl := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i <;>
        linarith [hs 0, hs 1, hs 2]
  refine ⟨⟨c, ?_, hmul⟩, ?_⟩
  · rw [hP] at h1'
    have hA : 0 < a 0 * a 1 * a 2 := mul_pos (mul_pos (ha 0) (ha 1)) (ha 2)
    by_contra hle
    nlinarith [mul_pos hA hpos]
  -- the framings
  obtain ⟨f0, f1, fC⟩ := hr.dot_rowFraming hg hI hz
  obtain ⟨g0, g1, gC⟩ := hr.dot_rowFraming hg' hI hy
  set ν := rowFraming D r z
  set ν' := rowFraming D' r (x, u)
  have hsame : ∀ j, chartRow D r z j ⬝ᵥ (scaleCoords a ν').ofLp =
      chartRow D' r (x, u) j ⬝ᵥ ν'.ofLp := fun j => by
    rw [hrow, dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [scaleCoords_apply]; ring
  obtain ⟨t, hte⟩ := exists_smul_cross_eq (hr.cross_ne_zero hg hI hz)
    (w := (scaleCoords a ν').ofLp - ν.ofLp) (by rw [dotProduct_sub, hsame, g0, f0, sub_zero])
    (by rw [dotProduct_sub, hsame, g1, f1, sub_self])
  by_cases h : D.speed (paramHeight z) = 0
  · obtain ⟨e0, e1⟩ := hwait h
    have e2 : C 2 ≠ 0 := fun e => hr.cross_ne_zero hg hI hz (funext fun i => by
      obtain rfl | rfl | rfl := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i
      exacts [e0, e1, e])
    refine ⟨0, PiLp.ext fun i => ?_⟩
    have ht2 : t = 0 := by
      have hν : ν 2 = 0 := by
        have := fC
        rw [dotProduct, Fin.sum_univ_three, ← hC, e0, e1] at this
        simpa [e2] using this
      have hν' : ν' 2 = 0 := by
        have := gC
        rw [dotProduct, Fin.sum_univ_three, hrow, hrow] at this
        simp only [cross_apply, Matrix.cons_val] at this e0 e1 e2 hC
        rw [hC] at e0 e1 e2
        simp only [Matrix.cons_val] at e0 e1 e2
        have : a 0 * a 1 * (chartRow D r z 0 0 * chartRow D r z 1 1 -
            chartRow D r z 0 1 * chartRow D r z 1 0) * ν' 2 = 0 := by
          linear_combination this - a 1 * a 2 * ν' 0 * e0 - a 2 * a 0 * ν' 1 * e1
        exact (mul_eq_zero.1 this).resolve_left
          (mul_ne_zero (mul_ne_zero (ha 0).ne' (ha 1).ne') e2)
      have h2 := congrFun hte 2
      rw [Pi.smul_apply, Pi.sub_apply, scaleCoords_apply, hν, hν', mul_zero, sub_zero,
        smul_eq_mul, mul_eq_zero] at h2
      exact h2.resolve_right e2
    have hi := congrFun hte i
    rw [ht2, zero_smul, Pi.zero_apply, Pi.sub_apply] at hi
    simp only [zero_smul, add_zero]
    exact sub_eq_zero.1 hi.symm
  · obtain ⟨q, hq⟩ := hclimb h
    have hq0 : q ≠ 0 := fun e => by
      rw [← hq, e, zero_smul, dotProduct_zero] at h1
      exact zero_ne_one h1
    refine ⟨t / q, PiLp.ext fun i => ?_⟩
    have hi := congrFun hte i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi
    have hvi : v i = q * C i := (congrFun hq i).symm
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [hvi, ← mul_assoc, div_mul_cancel₀ _ hq0, hi]
    ring

end IsNormalRows

end HigherFusion.Ribbon
