import Canon.Lemmas.InstantonFloer.Admissible.TorusMetric
import Canon.Lemmas.Manifold.Integral.ModelSpace

/-!
# Sections over the flat torus as periodic functions

* `InstantonFloer.Admissible.TorusModel.contDiff_pderiv`: partial derivatives of a smooth function
  are smooth.
* `InstantonFloer.Admissible.TorusModel.eq_zero_of_integral_cube`: a continuous non-negative
  function whose integral over every translate of the unit cube is zero vanishes.
* `InstantonFloer.Admissible.TorusModel.integral_pderiv_comp_add`: the flux of a periodic section
  `(a, b, c)` has integral zero over every period.
* `InstantonFloer.Admissible.TorusModel.pderiv_add'`: the partial derivatives of a sum.
* `InstantonFloer.Admissible.TorusModel.pderiv_mul'`: the partial derivatives of a product.
* `InstantonFloer.Admissible.TorusModel.entry`: the entry in the row `k` and the column `l`.
* `InstantonFloer.Admissible.TorusModel.eq_so3_of_star`: a skew endomorphism is the element of
  `so(3)` of its three entries.
* `InstantonFloer.Admissible.TorusModel.unfold₀`: a section, read at each point of space in the
  chart centred there.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open InstantonWeb

noncomputable section

namespace InstantonFloer.Admissible.TorusModel

/-- A function with period one in the coordinates. -/
def IsPeriodic (f : Coord 3 → ℝ) : Prop :=
  ∀ z j, f (z + EuclideanSpace.single j (1 : ℝ)) = f z

/-- The partial derivative of a periodic function is periodic. -/
theorem IsPeriodic.pderiv {f : Coord 3 → ℝ} (h : IsPeriodic f) (μ : Fin 3) :
    IsPeriodic (InstantonWeb.pderiv μ f) := by
  intro z j
  have e : (fun w => f (w + EuclideanSpace.single j (1 : ℝ))) = f := funext fun w => h w j
  conv_rhs => rw [InstantonWeb.pderiv, ← e, fderiv_comp_add_right]
  rfl

theorem contDiff_pderiv {f : Coord 3 → ℝ} (h : ContDiff ℝ ∞ f) (μ : Fin 3) :
    ContDiff ℝ ∞ (pderiv μ f) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

/-- A continuous non-negative function whose integral over every translate of the unit cube is
zero vanishes. -/
theorem eq_zero_of_integral_cube {h : Coord 3 → ℝ} (hc : Continuous h) (hn : ∀ z, 0 ≤ h z)
    (hi : ∀ v, ∫ z in {z : Coord 3 | ∀ i, z i ∈ Ico (0 : ℝ) 1}, h (z + v) = 0) (w : Coord 3) :
    h w = 0 := by
  set m : Coord 3 := WithLp.toLp 2 fun _ => (1 / 2 : ℝ) with hm
  by_contra hw
  have hpos : 0 < h w := (hn w).lt_of_ne' hw
  set C : Set (Coord 3) := {z | ∀ i, z i ∈ Ico (0 : ℝ) 1} with hC
  have hc' : Continuous fun z => h (z + (w - m)) := hc.comp (by fun_prop)
  have key := hi (w - m)
  rw [setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun z => hn _)
    (Manifold.integrableOn_unitCube hc')] at key
  set O : Set (Coord 3) := {z | ∀ i, z i ∈ Ioo (0 : ℝ) 1} ∩ {z | 0 < h (z + (w - m))} with hO
  have hOopen : IsOpen O := by
    refine IsOpen.inter ?_ (isOpen_lt continuous_const hc')
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (by fun_prop)
  have hmO : m ∈ O := ⟨fun i => by simp [hm]; norm_num, by simpa using hpos⟩
  have hzero : volume O = 0 := by
    refine le_antisymm ?_ bot_le
    calc volume O ≤ (volume.restrict C) {z | ¬ h (z + (w - m)) = (0 : ℝ)} := by
          rw [Measure.restrict_apply' (Manifold.measurableSet_unitCube 3)]
          exact measure_mono fun z hz => ⟨ne_of_gt hz.2, fun i => Ioo_subset_Ico_self (hz.1 i)⟩
      _ = 0 := key
  exact (hOopen.measure_pos volume ⟨m, hmO⟩).ne' hzero

/-- The flux of a periodic section `(a, b, c)` has integral zero over every period. -/
theorem integral_pderiv_comp_add {F : Coord 3 → ℝ} (hF : ContDiff ℝ ∞ F) (hp : IsPeriodic F)
    (μ : Fin 3) (v : Coord 3) :
    ∫ z in {z : Coord 3 | ∀ i, z i ∈ Ico (0 : ℝ) 1}, pderiv μ F (z + v) = 0 := by
  have e : ∀ z, pderiv μ F (z + v) =
      fderiv ℝ (fun z => F (z + v)) z (EuclideanSpace.single μ 1) := by
    intro z
    rw [fderiv_comp_add_right]
    rfl
  simp only [e]
  exact Manifold.setIntegral_unitCube_fderiv ((hF.comp (by fun_prop)).of_le (by simp))
    (fun z j => by simpa [add_right_comm] using hp (z + v) j) _

theorem pderiv_add' {f g : Coord 3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (μ : Fin 3)
    (z : Coord 3) : pderiv μ (fun w => f w + g w) z = pderiv μ f z + pderiv μ g z := by
  simp [pderiv, fderiv_fun_add (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]

theorem pderiv_mul' {f g : Coord 3 → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (μ : Fin 3)
    (z : Coord 3) :
    pderiv μ (fun w => f w * g w) z = pderiv μ f z * g z + f z * pderiv μ g z := by
  simp [pderiv, fderiv_fun_mul (hf.differentiable (by simp) z) (hg.differentiable (by simp) z)]
  ring

/-- The entry in the row `k` and the column `l`. -/
def entry (k l : Fin 3) : End3 →L[ℝ] ℝ :=
  (EuclideanSpace.proj k).comp (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single l 1))

/-- A skew endomorphism is the element of `so(3)` of its three entries. -/
theorem eq_so3_of_star {A : End3} (h : star A = -A) :
    A = so3 (entry 2 1 A) (entry 0 2 A) (entry 1 0 A) := by
  obtain ⟨m, rfl⟩ :=
    EquivLike.surjective (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)) A
  rw [← map_star, ← map_neg] at h
  have hm := EquivLike.injective (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)) h
  have hk : ∀ k l, m l k = -m k l := fun k l => by simpa using congrFun (congrFun hm k) l
  have he : ∀ k l, entry k l (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) m) = m k l := by
    intro k l
    show FlatModel.ofMatrix m _ k = _
    simp [FlatModel.ofMatrix_apply]
  rw [he, he, he, so3, FlatModel.ofMatrix]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;>
    linarith [hk 0 0, hk 1 1, hk 2 2, hk 0 1, hk 0 2, hk 1 2]

/-- A section, read at each point of space in the chart centred there. -/
def unfold₀ (θ : FrameZeroForm atlas) (z : Coord 3) : End3 := θ z z

end InstantonFloer.Admissible.TorusModel
