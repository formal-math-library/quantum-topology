/-
An instanton of a product cylinder in a temporal frame solves the flow equation.
-/
import Canon.Lemmas.GaugeAnalysis.WebCovariance
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Regular
import Canon.Lemmas.GaugeAnalysis.WebTemporalGauge.Basic

/-!
# The flow equation in a temporal frame

In a temporal frame the curvature of a connection on the product cylinder has the velocity of its
path as time part and the curvature of the path as space part.  So without perturbation an
instanton is a path that solves the equation of trajectories.

## Main results

* `GaugeAnalysis.WebTemporalGauge.curvature_gaugeForm`: the curvature.
* `GaugeAnalysis.WebTemporalGauge.flow_gaugePath`: the flow equation.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel
open FarTopology.Excision (EndOperators.pderiv_zero EndOperators.pderiv_succ)
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation isBundleIso_star)

noncomputable section

namespace GaugeAnalysis.WebTemporalGauge

open WebProductCylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M} {A : BifoldAtlas 3 I M S} {P : BifoldBundle A} {Q : BifoldBundle (atlas A)}
  {C : FrameOneForm (atlas A)} {K : FrameZeroForm (atlas A)}

/-- The curvature of a connection in a temporal frame: the velocity of the path and the curvature
of its values, in the frames of each chart. -/
theorem curvature_gaugeForm (hK : IsTemporalFrame P Q C K) (hC : Q.IsConnection C)
    {q : (atlas A).Index} {z : Coord 4} (hz : z ∈ (atlas A).domain q) :
    (∀ k : Fin 3, curvature C q z 0 k.succ = K q z *
        deriv (fun s => gaugePath K C s q.2 (spaceProj z) k) (z 0) * star (K q z)) ∧
      ∀ a b : Fin 3, curvature C q z a.succ b.succ = K q z *
        curvature (gaugePath K C (z 0)) q.2 (spaceProj z) a b * star (K q z) := by
  have hG := hK.isConnection_gaugeForm hC
  have hcurv : ∀ μ ν, curvature C q z μ ν =
      K q z * curvature (gaugeForm K C) q z μ ν * star (K q z) := fun μ ν => by
    have h := curvature_mul_of_carries (isBundleIso_star hK.isBundleIso).1 hC.1 hG.1
      (Marking.carries_carriedForm (isBundleIso_star hK.isBundleIso)) hz μ ν
    have hr := mul_star_of_isRotation (hK.isBundleIso.2.1 q z hz)
    calc curvature C q z μ ν = K q z * star (K q z) * curvature C q z μ ν := by rw [hr, one_mul]
      _ = K q z * (star (K q z) * curvature C q z μ ν) := mul_assoc _ _ _
      _ = _ := by rw [← h, mul_assoc]
  -- the components in the chart over all times
  have hev : ∀ᶠ y in 𝓝 z, y ∈ (atlas A).domain q := ((atlas A).isOpen_domain q).mem_nhds hz
  have e0 : (fun y => gaugeForm K C q y 0) =ᶠ[𝓝 z] fun _ => (0 : End3) :=
    hev.mono fun y _ => hK.gaugeForm_zero hC q y
  have es : ∀ k : Fin 3, (fun y => gaugeForm K C q y k.succ) =ᶠ[𝓝 z]
      fun y => gaugePath K C (y 0) q.2 (spaceProj y) k := fun k =>
    hev.mono fun y hy => hK.gaugeForm_succ hC hy k
  have hd : ∀ k : Fin 3, DifferentiableAt ℝ
      (fun y : Coord 4 => gaugePath K C (y 0) q.2 (spaceProj y) k) z := fun k =>
    ((contDiffOn_split (q := q) (hK.contDiffOn_gaugePath hC q.2 k)).contDiffAt
      (((atlas A).isOpen_domain q).mem_nhds hz)).differentiableAt (by simp)
  have hz' := joinTime_spaceProj z
  have p0 : ∀ k : Fin 3, pderiv 0 (fun y => gaugeForm K C q y k.succ) z =
      deriv (fun s => gaugePath K C s q.2 (spaceProj z) k) (z 0) := fun k => by
    rw [pderiv, (es k).fderiv_eq, ← pderiv]
    have h := EndOperators.pderiv_zero (t := z 0) (x := spaceProj z) (hz'.symm ▸ hd k)
    change pderiv 0 (fun y : Coord 4 => gaugePath K C (y 0) q.2 (spaceProj y) k)
      (joinTime (z 0) (spaceProj z)) = deriv (fun s => gaugePath K C (joinTime s (spaceProj z) 0) q.2
        (spaceProj (joinTime s (spaceProj z))) k) (z 0) at h
    simpa only [hz', spaceProj_joinTime, joinTime_time] using h
  have ps : ∀ a b : Fin 3, pderiv a.succ (fun y => gaugeForm K C q y b.succ) z =
      pderiv a (fun y => gaugePath K C (z 0) q.2 y b) (spaceProj z) := fun a b => by
    rw [pderiv, (es b).fderiv_eq, ← pderiv]
    have h := EndOperators.pderiv_succ (t := z 0) (x := spaceProj z) (hz'.symm ▸ hd b) a
    change pderiv a.succ (fun y : Coord 4 => gaugePath K C (y 0) q.2 (spaceProj y) b)
      (joinTime (z 0) (spaceProj z)) = pderiv a (fun y => gaugePath K C (joinTime (z 0) y 0) q.2
        (spaceProj (joinTime (z 0) y)) b) (spaceProj z) at h
    simpa only [hz', spaceProj_joinTime, joinTime_time] using h
  have d0 : ∀ ν, pderiv ν (fun y => gaugeForm K C q y 0) z = 0 := fun ν => by
    rw [pderiv, e0.fderiv_eq]
    simp
  refine ⟨fun k => ?_, fun a b => ?_⟩
  · rw [hcurv]
    congr 2
    simp only [curvature, p0, d0, hK.gaugeForm_zero hC q z, zero_mul, mul_zero, sub_zero, add_zero]
  · rw [hcurv]
    congr 2
    simp only [curvature, ps, hK.gaugeForm_succ hC hz]

variable (hA : A.IsOriented) {hD : ∀ i, Convex ℝ (A.domain i)} {g : BifoldMetric A}

/-- Rotations conjugate the equation of trajectories. -/
theorem eq_zero_of_conj {k a : End3} (hk : IsRotation k) (h : k * a * star k = 0) : a = 0 := by
  calc a = star k * (k * a * star k) * k := by
        rw [← mul_assoc, ← mul_assoc, hk.1, one_mul, mul_assoc, hk.1, mul_one]
    _ = 0 := by rw [h, mul_zero, zero_mul]

/-- The star of a conjugated curvature. -/
theorem star_conj (g : BifoldMetric A) {i : A.Index} {x : Coord 3} {F F' : Fin 3 → Fin 3 → End3}
    {k : End3} (h : ∀ a b, F' a b = k * F a b * star k) (μ : Fin 3) :
    (Real.sqrt (g.gram i x).det)⁻¹ • ∑ d, g.gram i x μ d • F' (d + 1) (d + 2) =
      k * ((Real.sqrt (g.gram i x).det)⁻¹ • ∑ d, g.gram i x μ d • F (d + 1) (d + 2)) * star k := by
  simp only [h, Finset.mul_sum, Finset.sum_mul, mul_smul_end3, GaugeAnalysis.smul_mul_end3]

/-- **Instantons are trajectories:** without perturbation an instanton of the product cylinder
solves the flow equation in a temporal frame. -/
theorem flow_gaugePath {T : (cobordism hA hD g (noPerturbation A U w)).Triple}
    (hT : (cobordism hA hD g (noPerturbation A U w)).IsInstanton T)
    (hK : IsTemporalFrame P T.1.bundle T.1.form K) (L : SpinLift P (U \ (S ∪ w))) (t : ℝ)
    (i : A.Index) (μ : Fin 3) {x : Coord 3} (hx : x ∈ A.domain i) :
    deriv (fun s => gaugePath K T.1.form s i x μ) t +
      vectorField g (noPerturbation A U w) L (gaugePath K T.1.form t) i x μ = 0 := by
  obtain ⟨-, -, -, -, hmid, hl, hr⟩ := hT
  obtain ⟨c, α, β⟩ := T
  change MarkedConnection (atlas A) (univ ×ˢ U) (univ ×ˢ w) at c
  change IsTemporalFrame P c.bundle c.form K at hK
  change deriv (fun s => gaugePath K c.form s i x μ) t + vectorField g (noPerturbation A U w) L
    (gaugePath K c.form t) i x μ = 0
  have hC := c.isConnection
  have hgrad : vectorField g (noPerturbation A U w) L (gaugePath K c.form t) i x μ =
      starTwo g (curvature (gaugePath K c.form t)) i x μ := by
    simp [vectorField, gradient_nil_eq]
  rw [hgrad]
  -- the equation in the chart of one window
  have key : ∀ o : Option Bool, t ∈ window o →
      curvature c.form (o, i) (joinTime t x) 0 μ.succ +
        (Real.sqrt (g.gram i x).det)⁻¹ • ∑ d, g.gram i x μ d •
          curvature c.form (o, i) (joinTime t x) (d + 1).succ (d + 2).succ = 0 →
      deriv (fun s => gaugePath K c.form s i x μ) t +
        starTwo g (curvature (gaugePath K c.form t)) i x μ = 0 := by
    intro o ht h
    have hz : joinTime t x ∈ (atlas A).domain (o, i) := ⟨ht, (spaceProj_joinTime t x).symm ▸ hx⟩
    obtain ⟨c0, cs⟩ := curvature_gaugeForm hK hC hz
    simp only [spaceProj_joinTime, joinTime_time] at c0 cs
    refine eq_zero_of_conj (hK.isBundleIso.2.1 _ _ hz) (Eq.trans ?_ h)
    refine Eq.trans ?_ (congrArg₂ (· + ·) (c0 μ) (star_conj g
      (F' := fun a b => curvature c.form (o, i) (joinTime t x) a.succ b.succ) cs μ)).symm
    beta_reduce
    rw [mul_add, add_mul]
    rfl
  have hend : ∀ (o : Option Bool) (dist : ℝ → ℝ) (α : MarkedConnection A U w), t ∈ window o →
      (productEnd g o).SolvesEquation (noPerturbation A U w) (endPerturbation A U w) dist c α →
      deriv (fun s => gaugePath K c.form s i x μ) t +
        starTwo g (curvature (gaugePath K c.form t)) i x μ = 0 := by
    intro o dist α ht h
    have hz : joinTime t x ∈ (atlas A).domain (o, i) := ⟨ht, (spaceProj_joinTime t x).symm ▸ hx⟩
    have hd : ∀ ν, DifferentiableAt ℝ (fun z => c.form (o, i) z ν) (joinTime t x) := fun ν =>
      ((hC.1 (o, i) ν).contDiffAt (((atlas A).isOpen_domain _).mem_nhds hz)).differentiableAt
        (by simp)
    have hsl : ∀ a b, curvature ((productEnd g o).slice c.form t) i x a b =
        curvature c.form (o, i) (joinTime t x) a.succ b.succ := fun a b => by
      have e1 := EndOperators.pderiv_succ (t := t) (x := x) (hd b.succ) a
      have e2 := EndOperators.pderiv_succ (t := t) (x := x) (hd a.succ) b
      exact congrArg₂ (· + ·) (congrArg₂ (· - ·) e1.symm e2.symm) rfl
    have hterm : (endPerturbation A U w).term g (noPerturbation A U w) α.spin (dist t)
        ((productEnd g o).slice c.form t) i x μ = 0 := by
      have h0 : (noPerturbation A U w).gradient g α.spin ((productEnd g o).slice c.form t) i x μ =
          0 := by
        rw [gradient_nil_eq]
        rfl
      simp [EndPerturbation.term, endPerturbation, h0, smul_zero_end]
    have h1 := h i t ht x hx μ
    rw [hterm, add_zero] at h1
    simp only [starTwo, hsl] at h1
    exact key o ht h1
  rcases lt_or_ge t 0 with h | h
  · exact hend (some false) _ _ h hl
  rcases le_or_gt t 1 with h' | h'
  · have hz : joinTime t x ∈ (atlas A).domain (none, i) :=
      ⟨trivial, (spaceProj_joinTime t x).symm ▸ hx⟩
    have h1 : selfDualPart (metric g) (curvature c.form) (none, i) (joinTime t x) 0 μ.succ = 0 :=
      hmid (none, i) _ hz (show t ∈ Icc (0 : ℝ) 1 from ⟨h, h'⟩) 0 μ.succ
    have hanti : ∀ a b, curvature c.form (none, i) (joinTime t x) b a =
        -curvature c.form (none, i) (joinTime t x) a b := fun a b => by
      simp only [curvature]
      abel
    refine key none trivial ?_
    have h2 := congrArg (fun a : End3 => (2 : ℝ) • a) h1
    simp only [selfDualPart, smul_smul] at h2
    rw [starFour_time (g := metric g) (i := (none, i)) (G := g.gram i x)
      (congrArg (fun y => blockOne (g.gram i y)) (spaceProj_joinTime t x)) hanti] at h2
    simpa [smul_zero_end] using h2
  · exact hend (some true) _ _ h' hr

end GaugeAnalysis.WebTemporalGauge

end
