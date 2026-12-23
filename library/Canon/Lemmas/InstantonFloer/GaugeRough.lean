/-
Gauge transformations of finite Sobolev class on the two spheres.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Canon.Lemmas.InstantonFloer.SobolevRough
import Canon.Lemmas.InstantonFloer.UniformJets

/-!
# Rough gauge transformations on the two spheres

Rotating by an angle `α (h (Re a) ψ)` about the axis of the half turn, for a function `h` of one
variable and a cut-off `ψ` away from the surface, gives a determinant-one gauge transformation of
the two spheres.  If `h` has `k` continuous derivatives, it is the limit, uniformly with its
derivatives of order at most `k`, of smooth ones, so it is of class `Ľ²_k`.

## Main results

* `InstantonFloer.GaugeRough.turnField_iterate_primitive_mem`: the gauge transformation whose
  profile is an iterated primitive of order `k` is of class `Ľ²_k`.
-/

open Matrix Filter MeasureTheory Metric
open scoped ContDiff Topology ENNReal Quaternion

noncomputable section

namespace InstantonFloer.GaugeRough

open ConeBundleSanity SobolevRough

/-- The iterated primitive of a continuous function is of the class of its order. -/
theorem contDiff_natCast_iterate_primitive {f : ℝ → ℝ} (hf : Continuous f) (j : ℕ) :
    ContDiff ℝ j (primitive^[j] f) := by
  induction j with
  | zero => simpa [contDiff_zero] using hf
  | succ j ih =>
    rw [Function.iterate_succ_apply', Nat.cast_add_one, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hasDerivAt_primitive ih.continuous t).differentiableAt, by simp, ?_⟩
    rwa [show deriv (primitive (primitive^[j] f)) = primitive^[j] f from
      funext fun t => (hasDerivAt_primitive ih.continuous t).deriv]

/-- The iterated primitives of uniform approximations converge with their derivatives on
`[-6, 6]`. -/
theorem tendstoUniformlyOn_iterate_primitive {f : ℝ → ℝ} (hf : Continuous f) {g : ℕ → ℝ → ℝ}
    (hg : ∀ n, ContDiff ℝ ∞ (g n)) (hgf : ∀ n t, |g n t - f t| ≤ 1 / (n + 1)) (k : ℕ) {j : ℕ}
    (hj : j ≤ k) :
    TendstoUniformlyOn (fun n => iteratedDeriv j (primitive^[k] (g n)))
      (iteratedDeriv j (primitive^[k] f)) atTop (Set.Icc (-6) 6) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h0 : Tendsto (fun n : ℕ => (8 : ℝ) ^ k * (1 / (n + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((8 : ℝ) ^ k)
  filter_upwards [h0.eventually (gt_mem_nhds hε)] with n hn t ht
  rw [dist_comm, Real.dist_eq, iteratedDeriv_iterate_primitive (hg n).continuous hj,
    iteratedDeriv_iterate_primitive hf hj]
  refine lt_of_le_of_lt ((abs_iterate_primitive_sub_le (hg n).continuous hf (hgf n) _
    (abs_le.2 ht)).trans ?_) hn
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
    Nat.one_div_pos_of_nat.le

theorem contDiff_potential {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (i : spheres.Index) :
    ContDiff ℝ ∞ (potential h i) :=
  (hh.comp (contDiff_variableAt i)).mul (contDiff_cutoff i)

theorem potential_eq_zero (h : ℝ → ℝ) (i : spheres.Index) {x : Coord}
    (hx : x ∉ closedBall (0 : Coord) 4) : potential h i x = 0 := by
  simp [potential, cutoff_eq_zero i hx]

/-- The angles converge with their jets of order `k` on the support. -/
theorem tendstoJets_potential {f : ℝ → ℝ} (hf : Continuous f) {g : ℕ → ℝ → ℝ}
    (hg : ∀ n, ContDiff ℝ ∞ (g n)) (hgf : ∀ n t, |g n t - f t| ≤ 1 / (n + 1)) (k : ℕ)
    (i : spheres.Index) :
    TendstoJets atTop (closedBall (0 : Coord) 4) k
      (fun n => potential (primitive^[k] (g n)) i) (potential (primitive^[k] f) i) := by
  have hK : IsCompact (closedBall (0 : Coord) 4) := isCompact_closedBall _ _
  have hs : ∀ n, ContDiff ℝ ∞ (primitive^[k] (g n)) := fun n => contDiff_iterate_primitive (hg n) _
  exact TendstoJets.mul hK
    (TendstoJets.of_profile hK (contDiff_variableAt i)
      (fun x _ => abs_le.1 (abs_variableAt_le i x)) hs (contDiff_natCast_iterate_primitive hf _)
      fun j hj => tendstoUniformlyOn_iterate_primitive hf hg hgf k hj)
    (TendstoJets.const (contDiff_cutoff i)) (fun n => (hs n).comp (contDiff_variableAt i))
    fun _ => contDiff_cutoff i

/-- The unit quaternion turning by the angle `t` about the axis of the half turn. -/
def turn (t : ℝ) : sphere (0 : ℍ[ℝ]) 1 :=
  ⟨(⟨Real.cos t, 0, 0, Real.sin t⟩ : ℍ[ℝ]), mem_sphere_zero_iff_norm.2 <| by
    have h1 : ‖(show ℍ[ℝ] from ⟨Real.cos t, 0, 0, Real.sin t⟩)‖ ^ 2 = 1 := by
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      simp
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1⟩

theorem re_turn (t : ℝ) : (turn t : ℍ[ℝ]).re = Real.cos t := rfl

theorem imVector_turn (t : ℝ) : imVector (turn t) = ![0, 0, Real.sin t] := rfl

/-- The unit quaternion along the axis. -/
def axisQuaternion : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

theorem turn_eq (t : ℝ) :
    (turn t : ℍ[ℝ]) = Real.cos t • (1 : ℍ[ℝ]) + Real.sin t • axisQuaternion := by
  have h : axisQuaternion.re = 0 ∧ axisQuaternion.imI = 0 ∧ axisQuaternion.imJ = 0 ∧
      axisQuaternion.imK = 1 := ⟨rfl, rfl, rfl, rfl⟩
  ext <;> simp [turn, h.1, h.2.1, h.2.2.1, h.2.2.2]

theorem dist_turn_le (s t : ℝ) : dist (turn s : ℍ[ℝ]) (turn t) ≤ 2 * |s - t| := by
  rw [dist_eq_norm, turn_eq, turn_eq, add_sub_add_comm, ← sub_smul, ← sub_smul]
  refine (norm_add_le _ _).trans ?_
  have hk : ‖axisQuaternion‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [axisQuaternion]
  rw [norm_smul, norm_smul, norm_one, hk, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
  have hc := Real.lipschitzWith_cos.dist_le_mul s t
  have hsin := Real.abs_sin_sub_sin_le s t
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hc
  linarith

/-- The gauge transformation turning by the angle `α` of the potential with the profile `h`. -/
def turnField (α h : ℝ → ℝ) : spheres.Index → Coord → sphere (0 : ℍ[ℝ]) 1 := fun i x =>
  turn (α (potential h i x))

theorem turnField_mem {α h : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (hh : ContDiff ℝ ∞ h) :
    turnField α h ∈ spheres.smoothGaugeGroup := by
  refine ⟨fun i => ContDiff.contDiffOn ?_, fun i x hx => absurd trivial hx,
    fun i j x _ y _ he _ => ⟨?_, ?_⟩⟩
  · simp only [turnField, turn_eq]
    have h := hα.comp (contDiff_potential hh i)
    exact ((Real.contDiff_cos.comp h).smul contDiff_const).add
      ((Real.contDiff_sin.comp h).smul contDiff_const)
  · simp only [turnField, potential_eq_of_coverChart_eq h he.symm]
  · simp only [turnField, potential_eq_of_coverChart_eq h he.symm, imVector_turn]
    change _ = frames i j x y *ᵥ _
    unfold frames
    split_ifs
    · rw [one_mulVec]
    · funext t; fin_cases t <;> simp [halfTurn, mulVec_diagonal]

/-- The gauge transformation whose profile has `k` continuous derivatives is of class `Ľ²_k`. -/
theorem turnField_iterate_primitive_mem {α f : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (hf : Continuous f)
    (k : ℕ) : turnField α (primitive^[k] f) ∈ sobolevGaugeGroup spheres k := by
  obtain ⟨g, hg, hgf⟩ := exists_smooth_approx hf
  have hs : ∀ n, ContDiff ℝ ∞ (primitive^[k] (g n)) := fun n => contDiff_iterate_primitive (hg n) _
  refine Subgroup.subset_closure ⟨fun i x hx => absurd trivial hx,
    fun n => ⟨turnField α (primitive^[k] (g n)), turnField_mem hα (hs n)⟩, ?_, fun i => ?_⟩
  · let _ : MeasurableSpace (OnePoint ℂ × OnePoint ℂ) := borel _
    have : Finite spheres.Index := inferInstanceAs (Finite (Bool × Bool))
    have hK : IsCompact (closedBall (0 : Coord) 4) := isCompact_closedBall _ _
    have hV : spheres.volume.restrict surfaceᶜ
        (⋃ i, spheres.coverChart i '' closedBall (0 : Coord) 4) ≠ ⊤ :=
      ne_top_of_le_ne_top volume_ne_top
        ((measure_mono (Set.subset_univ _)).trans_eq (Measure.restrict_apply_univ _))
    have hdet : ∀ x : Coord, (gram x).det ≠ 0 := fun x => by
      simp [gram, det_diagonal, Fin.prod_univ_four, (factor_pos _).ne']
    let θ : spheres.Index → ℕ → Coord → ℝ := fun i n x => α (potential (primitive^[k] (g n)) i x)
    have hθ : ∀ i n, ContDiff ℝ ∞ (θ i n) := fun i n => hα.comp (contDiff_potential (hs n) i)
    have hpair : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → ∀ i, TendstoJets (atTop : Filter (ℕ × ℕ))
        (closedBall (0 : Coord) 4) k
        (fun n x => φ (θ i n.1 x) - φ (θ i n.2 x)) 0 := fun φ hφ i => by
      rw [← prod_atTop_atTop_eq]
      exact TendstoJets.diff hK (F := fun n x => φ (θ i n x))
        (TendstoJets.comp hK hφ (TendstoJets.comp hK hα (tendstoJets_potential hf hg hgf k i)
          fun n => contDiff_potential (hs n) i) (hθ i))
        fun n => hφ.comp (hθ i n)
    have hre := spheres.tendsto_scalarEnergy_of_tendstoJets (k := k)
      (K := fun _ => closedBall (0 : Coord) 4) (l := (atTop : Filter (ℕ × ℕ)))
      (f := fun n i x => Real.cos (θ i n.1 x) - Real.cos (θ i n.2 x)) (fun _ => contDiff_gram)
      (fun _ => hK) hV (fun _ => hdet)
      (fun n i x hx => by simp [θ, potential_eq_zero _ i hx])
      (fun n i => (Real.contDiff_cos.comp (hθ i _)).sub (Real.contDiff_cos.comp (hθ i _)))
      (hpair Real.cos Real.contDiff_cos)
    have him := spheres.tendsto_sobolevNormSq_of_tendstoJets (k := k)
      (K := fun _ => closedBall (0 : Coord) 4) (l := (atTop : Filter (ℕ × ℕ)))
      (a := fun n i x (_ : Fin 0 → Fin 4) =>
        ![0, 0, Real.sin (θ i n.1 x)] - ![0, 0, Real.sin (θ i n.2 x)]) (fun _ => contDiff_gram)
      (fun _ => hK) hV (fun _ => hdet) (fun _ _ _ => contDiff_const)
      (fun n i x hx => by
        funext _
        simp [θ, potential_eq_zero _ i hx])
      (fun i idx s => by
        fin_cases s
        · exact ⟨fun n => by simpa using (contDiff_const : ContDiff ℝ ∞ fun _ : Coord => (0 : ℝ)),
            (TendstoJets.const (g := fun _ : Coord => (0 : ℝ)) contDiff_const).congr
              (fun n x => by simp) fun x => rfl⟩
        · exact ⟨fun n => by simpa using (contDiff_const : ContDiff ℝ ∞ fun _ : Coord => (0 : ℝ)),
            (TendstoJets.const (g := fun _ : Coord => (0 : ℝ)) contDiff_const).congr
              (fun n x => by simp) fun x => rfl⟩
        · exact ⟨fun n => by
              simpa using (Real.contDiff_sin.comp (hθ i n.1)).sub
                (Real.contDiff_sin.comp (hθ i n.2)),
            (hpair Real.sin Real.contDiff_sin i).congr (fun n x => by simp) fun x => rfl⟩)
    rw [Nat.range_succ_eq_Iic] at hre
    simpa [ConeBundle.gaugeDistSq, turnField, re_turn, imVector_turn, θ] using hre.add him
  · refine TendstoUniformlyOn.tendstoLocallyUniformlyOn (Metric.tendstoUniformlyOn_iff.2
      fun ε hε => ?_)
    have h := (TendstoJets.comp (isCompact_closedBall (0 : Coord) 4) hα
      (tendstoJets_potential hf hg hgf k i) fun n => contDiff_potential (hs n) i).uniform.1
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 h (ε / 2) (by positivity)] with n hn x _
    refine (dist_turn_le _ _).trans_lt ?_
    by_cases hx : x ∈ closedBall (0 : Coord) 4
    · have := hn x hx
      rw [Real.dist_eq] at this
      linarith
    · simpa [potential_eq_zero _ i hx] using hε

end InstantonFloer.GaugeRough

end
