/-
The Beltrami coefficients of the structures on the disc of a cell.
-/
import Canon.Lemmas.Kleinian.Uniformisation.DilatationTensor
import Canon.Lemmas.FurtherProofs.BorderedCells.DiscStructure

/-!
# The coefficients of a cell

A path of structures and a function with values in the unit interval give a structure at each point
of the disc of a cell.  Its Beltrami coefficient is smooth if the function is, it depends
continuously on the value of the function, and it is bounded by a constant below one that does not
depend on the function.

## Main definitions

* `FurtherProofs.BorderedCells.cellCoefficient`: the coefficient.

## Main results

* `FurtherProofs.BorderedCells.contDiffOn_cellCoefficient`: it is smooth.
* `FurtherProofs.BorderedCells.exists_norm_cellCoefficient_le`: its bound.
* `FurtherProofs.BorderedCells.tendsto_cellCoefficient`: its continuity.
-/

open Set Filter Metric HeegaardFloer BorderedFloer FloerTheory.BorderedNice Kleinian.Uniformisation
open FloerAnalysis.Beltrami (dzMap dbarMap)
open scoped Topology Manifold ContDiff

noncomputable section

namespace FurtherProofs.BorderedCells

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n : H.Surface → ℤ} {C : Cell H x y ρs n}
  {Φ : ℂ → H.Surface} {J : H.StructureFamily} {V : Set H.Surface} {w : ℂ → ℝ}

/-- The Beltrami coefficient of the structures at the values of a function. -/
def cellCoefficient (Φ : ℂ → H.Surface) (J : H.StructureFamily) (w : ℂ → ℝ) (z : ℂ) : ℂ :=
  tensorDilatation (discStructure Φ J (w z) z)

variable (hΦ : C.IsDiscParam Φ)
  (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
include hΦ hJ

/-- The structures keep the orientation. -/
theorem im_discStructure_pos {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    0 < (discStructure Φ J r z 1).im := by
  have h := fun v => discStructure_sq hΦ hJ hr hz v
  have h1 : 0 ≤ (discStructure Φ J r z 1).im := by
    simpa [CurveBootstrap.area] using (h 1).2
  refine h1.lt_of_ne fun h0 => ?_
  set c := (discStructure Φ J r z 1).re
  have e : discStructure Φ J r z 1 = c • (1 : ℂ) := by
    apply Complex.ext <;> simp [c, ← h0]
  have h2 := (h 1).1
  rw [e, map_smul, e] at h2
  have h3 := congrArg Complex.re h2
  simp at h3
  nlinarith [mul_self_nonneg c]

/-- **The coefficient is smooth.** -/
theorem contDiffOn_cellCoefficient (hw : ContDiffOn ℝ ∞ w (ball 0 1))
    (hw' : ∀ z ∈ ball (0 : ℂ) 1, w z ∈ Icc (0 : ℝ) 1) :
    ContDiffOn ℝ ∞ (cellCoefficient Φ J w) (ball 0 1) := by
  have h : ContDiffOn ℝ ∞ (fun z => discStructure Φ J (w z) z) (ball 0 1) :=
    ContDiffOn.comp (g := fun p : ℝ × ℂ => discStructure Φ J p.1 p.2) (f := fun z => (w z, z))
      (contDiffOn_discStructure hΦ hJ) (hw.prodMk contDiffOn_id) fun z hz => ⟨hw' z hz, hz⟩
  exact contDiffOn_tensorDilatation h
    (fun z hz v => (discStructure_sq hΦ hJ (hw' z hz) hz v).1)
    fun z hz => im_discStructure_pos hΦ hJ (hw' z hz) hz

/-- **The coefficients are bounded** by a constant below one. -/
theorem exists_norm_cellCoefficient_le : ∃ κ : ℝ, 0 ≤ κ ∧ κ < 1 ∧ ∀ w : ℂ → ℝ,
    ∀ z ∈ ball (0 : ℂ) 1, w z ∈ Icc (0 : ℝ) 1 → ‖cellCoefficient Φ J w z‖ ≤ κ := by
  obtain ⟨M, L, hM, -, hb⟩ := exists_structure_bounds hJ
  have hM0 : 0 ≤ M := by linarith
  refine ⟨M / (1 + M), by positivity, (div_lt_one (by positivity)).2 (by linarith),
    fun w z hz hwz => ?_⟩
  have hn := norm_discStructure_le (J := J) (r := w z) hΦ hz hM0 fun v => (hb _ hwz _ v).1
  obtain ⟨D, hD⟩ : ∃ D, D = discStructure Φ J (w z) z := ⟨_, rfl⟩
  have hsq : ∀ v, D (D v) = -v := fun v => hD ▸ (discStructure_sq hΦ hJ hwz hz v).1
  have hpos : 0 < (D 1).im := hD ▸ im_discStructure_pos hΦ hJ hwz hz
  rw [← hD] at hn
  rw [cellCoefficient, ← hD]
  obtain ⟨hre, -, hlt, hne⟩ := dzMap_facts hsq hpos
  have h1 : (dzMap D).im ≤ M := by
    have e1 : ‖D 1‖ ≤ M := (D.le_opNorm 1).trans (by simpa using hn)
    have e2 : ‖D Complex.I‖ ≤ M := (D.le_opNorm Complex.I).trans (by simpa using hn)
    refine (Complex.im_le_norm _).trans ?_
    rw [dzMap, norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]
    linarith
  have h2 : ‖Complex.I + dzMap D‖ = 1 + (dzMap D).im := by
    have h0 := norm_nonneg (dbarMap D)
    have e : Complex.I + dzMap D = ((1 + (dzMap D).im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre]
    rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h0 := norm_nonneg (dbarMap D)
  rw [tensorDilatation, norm_div, h2, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **The coefficient depends continuously on the value of the function.** -/
theorem tendsto_cellCoefficient {ι : Type*} {l : Filter ι} {u : ι → ℂ → ℝ} {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hu : ∀ i, u i z ∈ Icc (0 : ℝ) 1) (hw : w z ∈ Icc (0 : ℝ) 1)
    (hlim : Tendsto (fun i => u i z) l (𝓝 (w z))) :
    Tendsto (fun i => cellCoefficient Φ J (u i) z) l (𝓝 (cellCoefficient Φ J w z)) := by
  have h1 : Tendsto (fun i => discStructure Φ J (u i z) z) l (𝓝 (discStructure Φ J (w z) z)) :=
    Tendsto.comp (g := fun p : ℝ × ℂ => discStructure Φ J p.1 p.2) (f := fun i => (u i z, z))
      ((contDiffOn_discStructure hΦ hJ).continuousOn (w z, z) ⟨hw, hz⟩).tendsto
      (tendsto_nhdsWithin_iff.2 ⟨hlim.prodMk_nhds tendsto_const_nhds,
        Eventually.of_forall fun i => ⟨hu i, hz⟩⟩)
  obtain ⟨-, -, -, hne⟩ := dzMap_facts
    (fun v => (discStructure_sq hΦ hJ hw hz v).1) (im_discStructure_pos hΦ hJ hw hz)
  have h2 : ∀ v : ℂ, Tendsto (fun i => discStructure Φ J (u i z) z v) l
      (𝓝 (discStructure Φ J (w z) z v)) := fun v =>
    ((ContinuousLinearMap.apply ℝ ℂ v).continuous.tendsto _).comp h1
  exact ((((h2 1).add ((h2 Complex.I).const_mul _)).div_const 2).div
    (tendsto_const_nhds.add (((h2 1).sub ((h2 Complex.I).const_mul _)).div_const 2)) hne)

end FurtherProofs.BorderedCells
