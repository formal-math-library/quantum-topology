/-
The Chern-Simons functional under gauge transformations.
-/
import Canon.InstantonFloer.Closed.Grading
import Canon.Lemmas.InstantonFloer.Closed.DegreeAdditive
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac

/-!
# The Chern-Simons functional changes by the degree

For a gauge transformation `g` write `g · A = u + α` with `u = g⁻¹ A g` and `α = g⁻¹ dg`.  As
`dα = -α ∧ α` and the curvature is conjugated, the density at `g · A` less that at `A` is the
triple product of `α` plus the divergence of `⟨α ∧ u⟩`, whose integral vanishes on a closed
manifold.

* `InstantonFloer.Closed.chernSimons_gaugeTransform`: `CS (g · A) = CS A + deg g`.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set MeasureTheory

noncomputable section

namespace InstantonFloer.Closed

/-- The real components of an imaginary quaternion give the inner product. -/
theorem sum_inner_imUnit_mul (v w : ℍ[ℝ]) (hv : v.re = 0) :
    ∑ c, ⟪SingularInstanton.imUnit c, v⟫ * ⟪SingularInstanton.imUnit c, w⟫ = ⟪v, w⟫ := by
  simp [Fin.sum_univ_three, Quaternion.inner_def, SingularInstanton.imUnit, hv]

/-- The algebra behind the transformation law: the change of the density, pointwise. -/
theorem density_add_sub (u α p : Fin 3 → ℍ[ℝ]) (hu : ∀ a, (u a).re = 0)
    (hα : ∀ a, (α a).re = 0) :
    (∑ a, ⟪u a + α a, p a + ⁅u (a + 1), u (a + 2)⁆ + ⁅u (a + 1), α (a + 2)⁆ +
        ⁅α (a + 1), u (a + 2)⁆ -
        (1 / 3 : ℝ) • ⁅u (a + 1) + α (a + 1), u (a + 2) + α (a + 2)⁆⟫) -
      ∑ a, ⟪u a, p a + ⁅u (a + 1), u (a + 2)⁆ + ⁅u (a + 1), α (a + 2)⁆ +
        ⁅α (a + 1), u (a + 2)⁆ - (1 / 3 : ℝ) • ⁅u (a + 1), u (a + 2)⁆⟫ =
      (∑ a, ⟪α a, p a⟫) + (∑ a, ⟪u a, ⁅α (a + 1), α (a + 2)⁆⟫) - 2 * ⟪α 0, α 1 * α 2⟫ := by
  simp only [Fin.sum_univ_three, Ring.lie_def, show (1 : Fin 3) + 1 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl, zero_add]
  simp [Quaternion.inner_def, hu, hα]
  ring

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- The curvature of a connection is continuous. -/
theorem continuous_starCurvature {A : Form M} (hA : IsConnection A) (a : Fin 3) :
    Continuous (starCurvature e A a) := by
  have hA' : ∀ b, Continuous (A b) := fun b => (hA b).1.continuous
  have hd : ∀ b c, Continuous (e.deriv b (A c)) := fun b c =>
    (e.contMDiff_deriv b (hA c).1).continuous
  refine Continuous.add ?_ (by simp only [Ring.lie_def]; fun_prop)
  refine ((hd _ _).sub (hd _ _)).sub (continuous_finsetSum _ fun k _ => ?_)
  exact (Manifold.contMDiff_structureFunction e.isFrame _ _ k).continuous.smul (hA' k)

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

/-- **The Chern-Simons functional changes by the degree** under a gauge transformation. -/
theorem chernSimons_gaugeTransform {A : Form M} (hA : IsConnection A) {g : M → ℍ[ℝ]}
    (hg : g ∈ gaugeGroup M) :
    chernSimons e (gaugeTransform e g A) = chernSimons e A + gaugeDegree e g := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  set A' := gaugeTransform e g A with hA'def
  set α := gaugeTransform e g 0 with hαdef
  set u : Form M := fun a x => A' a x - α a x with hudef
  have hA' : IsConnection A' := isConnection_gaugeTransform e hg hA
  have hα : IsConnection α := isConnection_gaugeTransform e hg isConnection_trivial
  have hus : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (u a) := fun a => (hA' a).1.sub (hα a).1
  have hure : ∀ a x, (u a x).re = 0 := fun a x => by simp [hudef, (hA' a).2 x, (hα a).2 x]
  have hu : ∀ a x, u a x = star (g x) * A a x * g x := fun a x => by
    simp [hudef, hA'def, hαdef, gaugeTransform, inv_eq_star_of_mem_gaugeGroup hg]
  -- real components and their curls
  let C : Fin 3 → ℍ[ℝ] →L[ℝ] ℝ := fun c => innerSL ℝ (SingularInstanton.imUnit c)
  let curl : (Fin 3 → M → ℍ[ℝ]) → Fin 3 → M → ℍ[ℝ] := fun v k x =>
    e.deriv (k + 1) (v (k + 2)) x - e.deriv (k + 2) (v (k + 1)) x -
      ∑ l, Manifold.structureFunction e.isFrame (k + 1) (k + 2) l x • v l x
  have hcurl : ∀ (c : Fin 3) (v : Fin 3 → M → ℍ[ℝ]), (∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (v a)) →
      ∀ k x, Manifold.frameCurl e.isFrame (fun l y => C c (v l y)) k x = C c (curl v k x) := by
    intro c v hv k x
    have hd : ∀ a l, Manifold.frameDeriv e.toFun a (fun y => C c (v l y)) x =
        C c (e.deriv a (v l) x) := fun a l =>
      Manifold.frameDeriv_clm_apply e.toFun a (C c) ((hv l x).mdifferentiableAt (by simp))
    simp [Manifold.frameCurl, curl, hd, map_sum]
  have hαcurl : ∀ k x, curl α k x = -⁅α (k + 1) x, α (k + 2) x⁆ := fun k x => by
    have h0 := congrFun (congrFun (starCurvature_gaugeTransform_zero e hg) k) x
    exact eq_neg_of_add_eq_zero_left h0
  have hF : ∀ k x, starCurvature e A' k x = curl u k x + ⁅u (k + 1) x, u (k + 2) x⁆ +
      ⁅u (k + 1) x, α (k + 2) x⁆ + ⁅α (k + 1) x, u (k + 2) x⁆ := by
    intro k x
    have hsum : ∀ b, A' b = fun y => u b y + α b y := fun b => funext fun y => by simp [hudef]
    have hd : ∀ b c, e.deriv b (A' c) x = e.deriv b (u c) x + e.deriv b (α c) x := fun b c => by
      rw [hsum c, e.deriv_fun_add b ((hus c x).mdifferentiableAt (by simp))
        (((hα c).1 x).mdifferentiableAt (by simp))]
    have h0 := hαcurl k x
    simp only [curl, Ring.lie_def] at h0
    simp only [starCurvature, curl, hd, Ring.lie_def]
    simp only [hsum, smul_add, Finset.sum_add_distrib, add_mul, mul_add]
    linear_combination (norm := abel) h0
  have hstokes := fun c => integral_sum_mul_frameCurl_sub_eq_zero e
    (η := fun l y => C c (α l y)) (μ := fun l y => C c (u l y))
    (fun l => (C c).contMDiff.comp (hα l).1) (fun l => (C c).contMDiff.comp (hus l))
  -- the densities
  let density : Form M → M → ℝ := fun B x =>
    ∑ a, ⟪B a x, starCurvature e B a x - (1 / 3 : ℝ) • ⁅B (a + 1) x, B (a + 2) x⁆⟫
  let T : M → ℝ := fun x => ⟪(g x)⁻¹ * e.deriv 0 g x,
    ((g x)⁻¹ * e.deriv 1 g x) * ((g x)⁻¹ * e.deriv 2 g x)⟫
  have hid : ∀ x, density A' x = density A x + -2 * T x +
      ∑ c, (∑ k, C c (α k x) * Manifold.frameCurl e.isFrame (fun l y => C c (u l y)) k x -
        ∑ k, C c (u k x) * Manifold.frameCurl e.isFrame (fun l y => C c (α l y)) k x) := by
    intro x
    have hT : T x = ⟪α 0 x, α 1 x * α 2 x⟫ := by simp [T, hαdef, gaugeTransform]
    have hp := mul_star_of_mem_gaugeGroup hg x
    have hp' := star_mul_of_mem_gaugeGroup hg x
    have hlie : ∀ v w : ℍ[ℝ], ⁅star (g x) * v * g x, star (g x) * w * g x⁆ =
        star (g x) * ⁅v, w⁆ * g x := fun v w => by
      simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
      rw [← mul_assoc (g x) (star (g x)), ← mul_assoc (g x) (star (g x)), hp, one_mul, one_mul]
    have hA0 : density A x = ∑ a, ⟪u a x,
        starCurvature e A' a x - (1 / 3 : ℝ) • ⁅u (a + 1) x, u (a + 2) x⁆⟫ := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hu, hu, hu, hlie, hA'def, starCurvature_gaugeTransform e hg hA, ← smul_mul_assoc,
        ← mul_smul_comm, ← sub_mul, ← mul_sub, inner_star_mul_mul hp hp']
    have hA1 : density A' x = ∑ a, ⟪u a x + α a x, starCurvature e A' a x -
        (1 / 3 : ℝ) • ⁅u (a + 1) x + α (a + 1) x, u (a + 2) x + α (a + 2) x⁆⟫ := by
      simp [density, hudef]
    have key := density_add_sub (fun a => u a x) (fun a => α a x) (fun a => curl u a x)
      (fun a => hure a x) fun a => (hα a).2 x
    simp only [← hF] at key
    rw [← hA0, ← hA1] at key
    have hc : ∀ (v w : Fin 3 → M → ℍ[ℝ]), (∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (w a)) →
        (∀ a, (v a x).re = 0) →
        ∑ c, ∑ k, C c (v k x) * Manifold.frameCurl e.isFrame (fun l y => C c (w l y)) k x =
          ∑ k, ⟪v k x, curl w k x⟫ := fun v w hw hv => by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hcurl _ w hw]
      exact sum_inner_imUnit_mul _ _ (hv k)
    rw [Finset.sum_sub_distrib, hc α u hus fun a => (hα a).2 x,
      hc u α (fun a => (hα a).1) fun a => hure a x, hT]
    simp only [hαcurl, inner_neg_right, Finset.sum_neg_distrib]
    linear_combination key
  have hcd : ∀ {B : Form M}, IsConnection B →
      Integrable (density B) (Manifold.frameVolume e.toFun) := fun {B} hB => by
    have hB' : ∀ b, Continuous (B b) := fun b => (hB b).1.continuous
    refine Continuous.integrable_of_hasCompactSupport
      (continuous_finsetSum _ fun a _ => (hB' a).inner
        ((continuous_starCurvature e hB a).sub ?_)) (HasCompactSupport.of_compactSpace _)
    simp only [Ring.lie_def]
    fun_prop
  have hTi : Integrable (fun x => -2 * T x) (Manifold.frameVolume e.toFun) := by
    have h : ∀ a, Continuous fun x => (g x)⁻¹ * e.deriv a g x := fun a => by
      simp only [inv_eq_star_of_mem_gaugeGroup hg]
      exact (star_mem_gaugeGroup hg).1.continuous.mul (e.contMDiff_deriv a hg.1).continuous
    exact (continuous_const.mul ((h 0).inner ((h 1).mul (h 2)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hS := integrable_finsetSum (Finset.univ (α := Fin 3)) fun c _ => (hstokes c).1
  have hint : ∫ x, density A' x ∂Manifold.frameVolume e.toFun =
      (∫ x, density A x ∂Manifold.frameVolume e.toFun) +
        -2 * ∫ x, T x ∂Manifold.frameVolume e.toFun := by
    simp only [hid]
    rw [integral_add ((hcd hA).fun_add hTi) hS, integral_add (hcd hA) hTi, integral_const_mul,
      integral_finsetSum _ fun c _ => (hstokes c).1, Finset.sum_eq_zero fun c _ => (hstokes c).2,
      add_zero]
  have hcs : ∀ B : Form M, chernSimons e B =
      -(1 / (4 * Real.pi ^ 2)) * ∫ x, density B x ∂Manifold.frameVolume e.toFun := fun B => rfl
  rw [hcs, hcs, hint, show gaugeDegree e g =
    1 / (2 * Real.pi ^ 2) * ∫ x, T x ∂Manifold.frameVolume e.toFun from rfl]
  ring

end InstantonFloer.Closed
