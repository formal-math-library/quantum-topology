/-
Products of a surface and a plane whose lengths change in one direction of the plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Bracket
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.PlaneFactor

/-!
# Change of the lengths in one direction of the plane

Let a four-manifold be locally the product of a surface and a flat plane.  The lengths in one
direction of the planes are divided by a function which only depends on the position in this
direction.  The new manifold is locally the product of the same surface and a flat plane.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.HasPlaneFactor.stretch_diagonal`: the new manifold.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {κ f : M → ℝ} {k : T.Index} {x : M} {G : T.Stretch}

private theorem planeForm_swap (i j : Fin 4) : planeForm 0 1 i j = -planeForm 0 1 j i := by
  fin_cases i <;> fin_cases j <;> simp [planeForm]

/-- The Riemannian curvature in a gauge whose last two fields are parallel. -/
private theorem riemann_eq_of_leviCivita {w : Fin 4 → M → ℝ}
    (h : ∀ y ∈ T.source k, ∀ i j m, T.leviCivita k i j m y = planeForm 0 1 j m * w i y)
    (hk : x ∈ T.source k) (hw : ∀ i, MDifferentiableAt I 𝓘(ℝ) (w i) x) (i j : Fin 4) :
    T.riemann k i j x = (frameDeriv (T.gauge k) j (w i) x - frameDeriv (T.gauge k) i (w j) x +
      (w i x * ∑ p, planeForm 0 1 j p * w p x - w j x * ∑ p, planeForm 0 1 i p * w p x)) •
        planeForm 0 1 := by
  have h1 (i j m l : Fin 4) : frameDeriv (T.gauge k) i (T.leviCivita k j m l) x =
      planeForm 0 1 m l * frameDeriv (T.gauge k) i (w j) x := by
    have h2 : T.leviCivita k j m l =ᶠ[𝓝 x]
        fun y => (planeForm 0 1 m l • ContinuousLinearMap.id ℝ ℝ) (w j y) := by
      filter_upwards [(T.isOpen_source k).mem_nhds hk] with y hy using h y hy j m l
    rw [frameDeriv, h2.mfderiv_eq]
    exact frameDeriv_clm_apply (T.gauge k) i _ (hw j)
  ext m l
  simp only [riemann, h1, ← T.leviCivita_sub, h x hk, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_four]
  ring

/-- The Levi-Civita connection is the metric connection without torsion. -/
private theorem leviCivita_eq_of_bracket {Γ : Fin 4 → Fin 4 → Fin 4 → ℝ}
    (h : ∀ i j m, Γ i j m = -Γ i m j) (hb : ∀ i j m, T.bracket k i j m x = Γ i j m - Γ j i m)
    (i j m : Fin 4) : T.leviCivita k i j m x = Γ i j m := by
  rw [leviCivita, hb, hb, hb, h m i j, h j i m, h i m j]
  ring

namespace HasPlaneFactor

/-- The factors of the vectors of the frame. -/
private abbrev factor (f : M → ℝ) (i : Fin 4) (x : M) : ℝ := ![1, 1, 1, f x] i

variable (hT : T.HasPlaneFactor κ)

section Gauge

include hT

/-- The rotations to the gauges do not move the last two vectors. -/
private theorem turn_eq (hk : x ∈ T.source k) (i : Fin 4) {j : Fin 4} (hj : 2 ≤ j) :
    T.turn k x j i = (1 : Matrix (Fin 4) (Fin 4) ℝ) i j := by
  rw [← T.transpose_mul_turn k x, Matrix.mul_apply]
  simp [hT.turn hk _ hj, Matrix.one_apply]

/-- The Levi-Civita connection turns the first plane. -/
private theorem leviCivita_eq (hk : x ∈ T.source k) (i j m : Fin 4) :
    T.leviCivita k i j m x = planeForm 0 1 j m * T.leviCivita k i 0 1 x := by
  have h1 (m : Fin 4) {j : Fin 4} (hj : 2 ≤ j) : T.leviCivita k i j m x = 0 := by
    simp [← T.sum_turn_mul_connection, hT.connection hk _ m hj]
  have h2 (j : Fin 4) {m : Fin 4} (hm : 2 ≤ m) : T.leviCivita k i j m x = 0 := by
    rw [T.leviCivita_swap, h1 j hm, neg_zero]
  have h3 (j : Fin 4) : T.leviCivita k i j j x = 0 := self_eq_neg.1 (T.leviCivita_swap k i j j x)
  have h4 := T.leviCivita_swap k i 1 0 x
  fin_cases j <;> fin_cases m <;> simp [planeForm, h1, h2, h3, h4]

end Gauge

variable (hG : ∀ x, G.toFun x = Matrix.diagonal ![1, 1, 1, f x])

include hG in
private theorem factor_ne_zero (i : Fin 4) (x : M) : factor f i x ≠ 0 := by
  have h := (G.det_pos x).ne'
  rw [hG, Matrix.det_diagonal, Fin.prod_univ_four] at h
  fin_cases i <;> simp_all

include hT

private theorem turn_mul_factor (hk : x ∈ T.source k) (i j : Fin 4) :
    T.turn k x i j * factor f j x = factor f i x * T.turn k x i j := by
  have h3 (i : Fin 4) := And.intro (hT.turn hk i (j := 3) (by decide))
    (hT.turn_eq hk i (j := 3) (by decide))
  fin_cases i <;> fin_cases j <;> simp [h3, mul_comm]

include hG

private theorem gauge_diagonal (hk : x ∈ T.source k) (i : Fin 4) :
    (T.stretch G).gauge k i x = factor f i x • T.gauge k i x :=
  gauge_stretch (hG x) (hT.turn_mul_factor hk) i

/-- The function is smooth. -/
theorem contMDiff_of_diagonal : ContMDiff I 𝓘(ℝ) ∞ f := fun x => by
  obtain ⟨k, hk⟩ := T.exists_mem_source x
  refine ((G.contMDiffOn k 3 3).congr fun y hy => ?_).contMDiffAt ((T.isOpen_source k).mem_nhds hk)
  have h3 (i : Fin 4) := hT.turn_eq hy i (j := 3) (by decide)
  simp [hG, Matrix.mul_apply, Matrix.diagonal_apply, h3, Matrix.one_apply]

private theorem mdifferentiableAt_factor (i : Fin 4) : MDifferentiableAt I 𝓘(ℝ) (factor f i) x := by
  fin_cases i
  exacts [mdifferentiableAt_const, mdifferentiableAt_const, mdifferentiableAt_const,
    (hT.contMDiff_of_diagonal hG).mdifferentiable (by simp) x]

variable (h0 : ∀ x (i : Fin 4), i ≠ 3 → frameDeriv T.frame i f x = 0)
include h0

omit hG in
private theorem frameDeriv_gauge (hk : x ∈ T.source k) (i j : Fin 4) (hij : ¬(i = 3 ∧ j = 3)) :
    frameDeriv (T.gauge k) i (factor f j) x = 0 := by
  have h (i : Fin 4) (hi : i ≠ 3) : frameDeriv (T.gauge k) i f x = 0 := by
    have h1 : frameDeriv (T.gauge k) i f x = ∑ m, T.turn k x i m • frameDeriv T.frame m f x :=
      (map_sum (mfderiv I 𝓘(ℝ) f x) (fun m => T.turn k x i m • T.frame m x) Finset.univ).trans
        (Finset.sum_congr rfl fun _ _ => map_smul _ _ _)
    rw [h1]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hm : m = 3
    · rw [hm, hT.turn hk i (by decide), Matrix.one_apply_ne hi, zero_smul]
    · rw [h0 x m hm, smul_zero]
  fin_cases j
  exacts [frameDeriv_fun_const _ _ _ _, frameDeriv_fun_const _ _ _ _, frameDeriv_fun_const _ _ _ _,
    h i fun hi => hij ⟨hi, rfl⟩]

variable [CompleteSpace E]

/-- The Levi-Civita connection of the new metric. -/
private theorem leviCivita_stretch (hk : x ∈ T.source k) (i j m : Fin 4) :
    (T.stretch G).leviCivita k i j m x =
      planeForm 0 1 j m * (factor f i x * T.leviCivita k i 0 1 x) := by
  refine leviCivita_eq_of_bracket (Γ := fun i j m => planeForm 0 1 j m *
    (factor f i x * T.leviCivita k i 0 1 x)) (fun i j m => ?_) (fun i j m => ?_) i j m
  · rw [planeForm_swap, neg_mul]
  · have hd := fun i j => hT.frameDeriv_gauge h0 hk i j
    rw [bracket_stretch (fun y hy i => hT.gauge_diagonal hG hy i) hk
      (fun i => factor_ne_zero hG i x)
      (fun i => hT.mdifferentiableAt_factor hG i),
      ← T.leviCivita_sub k, hT.leviCivita_eq hk i j m, hT.leviCivita_eq hk j i m]
    fin_cases i <;> fin_cases j <;> fin_cases m <;> simp [planeForm, hd]

omit h0 in
/-- The derivatives of the new Levi-Civita connection. -/
private theorem frameDeriv_stretch (hk : x ∈ T.source k) (i j : Fin 4) :
    frameDeriv ((T.stretch G).gauge k) j (fun y => factor f i y * T.leviCivita k i 0 1 y) x =
      factor f j x * (factor f i x * frameDeriv (T.gauge k) j (T.leviCivita k i 0 1) x +
        frameDeriv (T.gauge k) j (factor f i) x * T.leviCivita k i 0 1 x) := by
  rw [← frameDeriv_fun_mul _ _ (hT.mdifferentiableAt_factor hG i)
    ((T.contMDiffAt_leviCivita hk i 0 1).mdifferentiableAt (by simp)), frameDeriv,
    hT.gauge_diagonal hG hk, map_smul]
  rfl

/-- **The lengths in one direction of the plane** are divided by a function of the position in this
direction. -/
theorem stretch_diagonal : (T.stretch G).HasPlaneFactor κ := by
  refine ⟨hT.turn, fun {k x} hk i m j hj => Finset.sum_eq_zero fun a _ => ?_,
    fun {k x} hk i j => ?_⟩
  · rw [hT.leviCivita_stretch hG h0 hk, show planeForm 0 1 j m = 0 by
      fin_cases j <;> fin_cases m <;> simp [planeForm] at hj ⊢]
    simp
  · have h := congrFun (congrFun ((riemann_eq_of_leviCivita
      (fun y hy i j m => hT.leviCivita_eq hy i j m) hk
      (fun i => (T.contMDiffAt_leviCivita hk i 0 1).mdifferentiableAt (by simp)) i j).symm.trans
        (hT.riemann hk i j)) 0) 1
    have hd := fun i j => hT.frameDeriv_gauge h0 hk i j
    rw [riemann_eq_of_leviCivita (T := T.stretch G) (k := k)
      (w := fun i y => factor f i y * T.leviCivita k i 0 1 y)
      (fun y hy i j m => hT.leviCivita_stretch hG h0 hy i j m) hk
      (fun i => (hT.mdifferentiableAt_factor hG i).mul
        ((T.contMDiffAt_leviCivita hk i 0 1).mdifferentiableAt (by simp))) i j,
      hT.frameDeriv_stretch hG hk, hT.frameDeriv_stretch hG hk]
    congr 1
    fin_cases i <;> fin_cases j <;> simp [planeForm, hd, Fin.sum_univ_four] at h ⊢ <;>
      first | exact h | linear_combination f x * h

end HasPlaneFactor

end FurtherProofs.InstantonKnot.MetricFrame
