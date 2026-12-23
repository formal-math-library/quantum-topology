/-
The critical set of a marked bifold by the derivative of the Chern-Simons functional.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.JointConnections
import Canon.Lemmas.GaugeAnalysis.WebElliptic.Divergence
import Canon.Lemmas.GaugeAnalysis.WebFloer.Bianchi
import Canon.Lemmas.GaugeAnalysis.WebHessianLinearisation
import Canon.Lemmas.Supplements.InstantonWeb.Curvature
import Canon.Lemmas.Manifold.AngularForm.ParametricIntegral

/-!
# The Chern-Simons functional of a marked bifold

Over a part of a chart the Chern-Simons functional of a connection `B` is the integral of
`⟨B ∧ (dB + 2/3 B ∧ B)⟩ / 2`.

* `InstantonWeb.hasDerivAt_chernSimons`: its gradient is `*F_B`.
* `InstantonWeb.exists_surjective_criticalSet`: the critical set.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory GaugeAnalysis

noncomputable section

namespace InstantonWeb

/-- The triple product of endomorphisms is cyclic if the last one is skew. -/
theorem innerEnd_bracket_cycle (x y : End3) {z : End3} (hz : star z = -z) :
    innerEnd x (y * z - z * y) = innerEnd y (z * x - x * z) := by
  have h := innerEnd_commutator hz y x
  have e : innerEnd x (y * z - z * y) = -innerEnd (z * y - y * z) x := by
    rw [innerEnd_comm, ← neg_sub (z * y)]
    exact map_neg (innerEndLeft x) _
  rw [e, h, neg_neg]

/-- The Chern-Simons form on a line of connections, by the values of the connections and of their
exterior derivatives. -/
theorem sum_innerEnd_line {a b : Fin 3 → End3} (c d : Fin 3 → End3) (ha : ∀ μ, star (a μ) = -a μ)
    (hb : ∀ μ, star (b μ) = -b μ) (s : ℝ) :
    ∑ μ, innerEnd (a μ + s • b μ) (c μ + s • d μ + (2 / 3 : ℝ) •
        ((a (μ + 1) + s • b (μ + 1)) * (a (μ + 2) + s • b (μ + 2)) -
          (a (μ + 2) + s • b (μ + 2)) * (a (μ + 1) + s • b (μ + 1)))) / 2 =
      ∑ μ, innerEnd (a μ) (c μ +
        (2 / 3 : ℝ) • (a (μ + 1) * a (μ + 2) - a (μ + 2) * a (μ + 1))) / 2 +
      s * (∑ μ, innerEnd (b μ) (c μ + (a (μ + 1) * a (μ + 2) - a (μ + 2) * a (μ + 1))) +
        ∑ μ, (innerEnd (a μ) (d μ) - innerEnd (b μ) (c μ)) / 2) +
      s ^ 2 * (∑ μ, innerEnd (b μ) (d μ) / 2 +
        ∑ μ, innerEnd (a μ) (b (μ + 1) * b (μ + 2) - b (μ + 2) * b (μ + 1))) +
      s ^ 3 * ∑ μ, innerEnd (b μ) (b (μ + 1) * b (μ + 2) - b (μ + 2) * b (μ + 1)) / 3 := by
  have hadd (x y z : End3) : innerEnd x (y + z) = innerEnd x y + innerEnd x z := by
    rw [innerEnd_comm, innerEnd_add_left, innerEnd_comm y, innerEnd_comm z]
  have hexp (y y' z z' : End3) : (y + s • y') * (z + s • z') - (z + s • z') * (y + s • y') =
      (y * z - z * y) + s • (y' * z - z * y') + s • (y * z' - z' * y) +
        (s ^ 2) • (y' * z' - z' * y') := by
    simp only [add_mul, mul_add, smul_mul_end3, mul_smul_end3, smul_smul, pow_two, smul_sub_end3]
    abel
  have h1 (f g : Fin 3 → End3) {h : Fin 3 → End3} (hh : ∀ μ, star (h μ) = -h μ) :
      innerEnd (g 1) (h 2 * f 0 - f 0 * h 2) = innerEnd (f 0) (g 1 * h 2 - h 2 * g 1) :=
    (innerEnd_bracket_cycle _ _ (hh 2)).symm
  have h2 (f h : Fin 3 → End3) {g : Fin 3 → End3} (hg : ∀ μ, star (g μ) = -g μ) :
      innerEnd (h 2) (f 0 * g 1 - g 1 * f 0) = innerEnd (f 0) (g 1 * h 2 - h 2 * g 1) :=
    innerEnd_bracket_cycle _ _ (hg 1)
  simp only [hexp, hadd, innerEnd_add_left, innerEnd_smul_left, innerEnd_smul_right,
    Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd, h1 _ _ ha, h1 _ _ hb, h2 _ _ ha, h2 _ _ hb]
  ring

/-- The derivative of the Chern-Simons functional on a line of connections, by the values `a` of the
connection and `b` of the direction and those of their exterior derivatives. -/
theorem hasDerivAt_setIntegral_line {K : Set (Coord 3)} (hK : IsCompact K)
    {a b c d : Fin 3 → Coord 3 → End3} (ha : ∀ x μ, star (a μ x) = -a μ x)
    (hb : ∀ x μ, star (b μ x) = -b μ x) (hac : ∀ μ, ContinuousOn (a μ) K)
    (hbc : ∀ μ, ContinuousOn (b μ) K) (hc : ∀ μ, ContinuousOn (c μ) K)
    (hd : ∀ μ, ContinuousOn (d μ) K) :
    HasDerivAt (fun s : ℝ => ∫ x in K, ∑ μ, innerEnd (a μ x + s • b μ x)
        (c μ x + s • d μ x + (2 / 3 : ℝ) •
          ((a (μ + 1) x + s • b (μ + 1) x) * (a (μ + 2) x + s • b (μ + 2) x) -
            (a (μ + 2) x + s • b (μ + 2) x) * (a (μ + 1) x + s • b (μ + 1) x))) / 2)
      ((∫ x in K, ∑ μ, innerEnd (b μ x) (c μ x + (a (μ + 1) x * a (μ + 2) x -
        a (μ + 2) x * a (μ + 1) x))) +
          ∫ x in K, ∑ μ, (innerEnd (a μ x) (d μ x) - innerEnd (b μ x) (c μ x)) / 2) 0 := by
  have hp {f h : Coord 3 → End3} (hf : ContinuousOn f K) (hh : ContinuousOn h K) :
      ContinuousOn (fun x => innerEnd (f x) (h x)) K := by
    unfold innerEnd
    fun_prop
  have hw {a : Fin 3 → Coord 3 → End3} (ha : ∀ μ, ContinuousOn (a μ) K) (μ : Fin 3) :
      ContinuousOn (fun x => a (μ + 1) x * a (μ + 2) x - a (μ + 2) x * a (μ + 1) x) K :=
    ((ha (μ + 1)).mul (ha (μ + 2))).sub ((ha (μ + 2)).mul (ha (μ + 1)))
  have hs {f : Fin 3 → Coord 3 → ℝ} (hf : ∀ μ, ContinuousOn (f μ) K) :
      IntegrableOn (fun x => ∑ μ, f μ x) K :=
    (continuousOn_finsetSum _ fun μ _ => hf μ).integrableOn_compact hK
  have h₀ := hs fun μ => (hp (hac μ) ((hc μ).add ((hw hac μ).const_smul (2 / 3 : ℝ)))).div_const 2
  have h₁ := hs fun μ => hp (hbc μ) ((hc μ).add (hw hac μ))
  have he := hs fun μ => ((hp (hac μ) (hd μ)).sub (hp (hbc μ) (hc μ))).div_const 2
  have h₂ := (hs fun μ => (hp (hbc μ) (hd μ)).div_const 2).add
    (hs fun μ => hp (hac μ) (hw hbc μ))
  have h₃ := hs fun μ => (hp (hbc μ) (hw hbc μ)).div_const 3
  have key (s : ℝ) : ∫ x in K, ∑ μ, innerEnd (a μ x + s • b μ x)
      (c μ x + s • d μ x + (2 / 3 : ℝ) •
        ((a (μ + 1) x + s • b (μ + 1) x) * (a (μ + 2) x + s • b (μ + 2) x) -
          (a (μ + 2) x + s • b (μ + 2) x) * (a (μ + 1) x + s • b (μ + 1) x))) / 2 = _ :=
    (integral_congr_ae (Eventually.of_forall fun x => sum_innerEnd_line (fun μ => c μ x)
      (fun μ => d μ x) (ha x) (hb x) s)).trans <|
    (integral_add ((h₀.add ((h₁.add he).const_mul s)).add (h₂.const_mul (s ^ 2)))
      (h₃.const_mul (s ^ 3))).trans <| congrArg₂ (· + ·)
    ((integral_add (h₀.add ((h₁.add he).const_mul s)) (h₂.const_mul (s ^ 2))).trans <|
      congrArg₂ (· + ·) ((integral_add h₀ ((h₁.add he).const_mul s)).trans <|
        congrArg₂ (· + ·) rfl ((integral_const_mul _ _).trans
          (congrArg (s * ·) (integral_add h₁ he)))) (integral_const_mul _ _))
      (integral_const_mul _ _)
  simp only [key]
  have poly (p q r t : ℝ) :
      HasDerivAt (fun s : ℝ => p + s * q + s ^ 2 * r + s ^ 3 * t) q 0 :=
    (((((hasDerivAt_id (0 : ℝ)).mul_const q).const_add p).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const r)).add
        ((hasDerivAt_pow 3 (0 : ℝ)).mul_const t)).congr_deriv (by simp)
  exact poly _ _ _ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {S U w : Set M} {A : BifoldAtlas 3 I M S} {P : BifoldBundle A}
  {B b : FrameOneForm A} {i : A.Index} {K : Set (Coord 3)}

/-- A form over a compact set of free points, on which the chart is injective, is near this set a
smooth form with support in it. -/
theorem eventuallyEq_indicator (hK : IsCompact K) (hreg : ∀ x ∈ K, A.IsRegularPoint i x)
    (hinj : InjOn (A.chart i) K)
    (hb : ∀ j y, y ∈ A.domain j → A.chart j y ∉ A.chart i '' K → b j y = 0) {x : Coord 3}
    (hx : x ∈ K) : b i =ᶠ[𝓝 x] K.indicator (b i) := by
  obtain ⟨V, τ, hV, hxV, -, -, hτ, -⟩ := exists_chartInverse A (hreg x hx)
  have hc : ContinuousOn (A.chart i) (K \ V) :=
    (A.continuousOn_chart i).mono fun y hy => (hreg y hy.1).1
  have hZ : IsClosed (A.chart i '' (K \ V)) :=
    ((hK.diff hV).image_of_continuousOn hc).isClosed
  have hxZ : A.chart i x ∉ A.chart i '' (K \ V) := by
    rintro ⟨z, hz, e⟩
    exact hz.2 (hinj hz.1 hx e ▸ hxV)
  have hcx : ContinuousAt (A.chart i) x :=
    (A.continuousOn_chart i).continuousAt ((A.isOpen_domain i).mem_nhds (hreg x hx).1)
  filter_upwards [hV.mem_nhds hxV, (A.isOpen_domain i).mem_nhds (hreg x hx).1,
    hcx.eventually (hZ.isOpen_compl.mem_nhds hxZ)] with y hyV hyd hyZ
  by_cases hy : y ∈ K
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy]
    refine hb i y hyd ?_
    rintro ⟨z, hz, e⟩
    by_cases hzV : z ∈ V
    · exact hy (by rwa [← hτ y hyV, ← e, hτ z hzV])
    · exact hyZ ⟨z, ⟨hz, hzV⟩, e⟩

/-- A divergence over the support of `b` has integral zero. -/
theorem setIntegral_pderiv_innerEnd (hB : P.IsConnection B) (hb : P.IsOneForm b)
    (hK : IsCompact K) (hreg : ∀ x ∈ K, A.IsRegularPoint i x) (hinj : InjOn (A.chart i) K)
    (hb0 : ∀ j y, y ∈ A.domain j → A.chart j y ∉ A.chart i '' K → b j y = 0) (ν μ κ : Fin 3) :
    ∫ x in K, pderiv ν (fun y => innerEnd (B i y μ) (b i y κ)) x = 0 := by
  let u : Coord 3 → ℝ := fun y => innerEnd (B i y μ) (K.indicator (b i) y κ)
  have hu {x : Coord 3} (hx : x ∈ K) : (fun y => innerEnd (B i y μ) (b i y κ)) =ᶠ[𝓝 x] u :=
    (eventuallyEq_indicator hK hreg hinj hb0 hx).mono fun y hy => by
      simp only [u, hy]
  have hu0 {x : Coord 3} (hx : x ∉ K) : u =ᶠ[𝓝 x] 0 := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
    simp only [u, indicator_of_notMem hy]
    exact (innerEnd_comm _ _).trans (map_zero (innerEndLeft _))
  have hsmooth : ContDiff ℝ 1 u := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ K
    · have hd := (A.isOpen_domain i).mem_nhds (hreg x hx).1
      have h1 := ((hB.1 i μ).contDiffAt hd).of_le (m := 1) (by simp)
      have h2 := ((hb.1 i κ).contDiffAt hd).of_le (m := 1) (by simp)
      refine ContDiffAt.congr_of_eventuallyEq ?_ (hu hx).symm
      unfold innerEnd
      exact (ContDiffAt.sum fun k _ => (h1.clm_apply contDiffAt_const).inner ℝ
        (h2.clm_apply contDiffAt_const)).div_const _
    · exact contDiffAt_const.congr_of_eventuallyEq (hu0 hx)
  have hs : HasCompactSupport u := HasCompactSupport.intro hK fun x hx => (hu0 hx).self_of_nhds
  have h1 : ∫ x in K, pderiv ν (fun y => innerEnd (B i y μ) (b i y κ)) x =
      ∫ x in K, fderiv ℝ u x (EuclideanSpace.single ν 1) :=
    setIntegral_congr_fun hK.measurableSet fun x hx =>
      congrArg (fun L : Coord 3 →L[ℝ] ℝ => L (EuclideanSpace.single ν 1)) (hu hx).fderiv_eq
  rw [h1, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    rw [(hu0 hx).fderiv_eq]
    simp]
  exact AngularForm.integral_fderiv_apply_eq_zero hsmooth hs _

/-- **The gradient of the Chern-Simons functional** at a connection `B` is `*F_B`. -/
theorem hasDerivAt_chernSimons (g : BifoldMetric A) (hB : P.IsConnection B) (hb : P.IsOneForm b)
    (hK : IsCompact K) (hreg : ∀ x ∈ K, A.IsRegularPoint i x) (hinj : InjOn (A.chart i) K)
    (hb0 : ∀ j y, y ∈ A.domain j → A.chart j y ∉ A.chart i '' K → b j y = 0) :
    HasDerivAt (fun s : ℝ => ∫ x in K, ∑ μ, innerEnd ((B + s • b) i x μ)
        (pderiv (μ + 1) (fun y => (B + s • b) i y (μ + 2)) x -
          pderiv (μ + 2) (fun y => (B + s • b) i y (μ + 1)) x + (2 / 3 : ℝ) •
            ((B + s • b) i x (μ + 1) * (B + s • b) i x (μ + 2) -
              (B + s • b) i x (μ + 2) * (B + s • b) i x (μ + 1))) / 2)
      (∫ x in K, Perturbation.innerDensity g i (starTwo g (curvature B)) b x) 0 := by
  have hd {x : Coord 3} (hx : x ∈ K) : A.domain i ∈ 𝓝 x :=
    (A.isOpen_domain i).mem_nhds (hreg x hx).1
  let c (B : FrameOneForm A) (μ : Fin 3) (x : Coord 3) : End3 :=
    pderiv (μ + 1) (fun y => B i y (μ + 2)) x - pderiv (μ + 2) (fun y => B i y (μ + 1)) x
  have hp {B : FrameOneForm A} (hB : ∀ μ, ContDiffOn ℝ ∞ (fun x => B i x μ) (A.domain i))
      (μ ν : Fin 3) : ContinuousOn (pderiv μ fun y => B i y ν) K := fun x hx =>
    ((((hB ν).contDiffAt (hd hx)).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  have hc {B : FrameOneForm A} (hB : ∀ μ, ContDiffOn ℝ ∞ (fun x => B i x μ) (A.domain i))
      (μ : Fin 3) : ContinuousOn (c B μ) K :=
    (hp hB _ _).sub (hp hB _ _)
  have hv {B : FrameOneForm A} (hB : ∀ μ, ContDiffOn ℝ ∞ (fun x => B i x μ) (A.domain i))
      (μ : Fin 3) : ContinuousOn (fun x => B i x μ) K :=
    (hB μ).continuousOn.mono fun x hx => (hreg x hx).1
  have hD {B : FrameOneForm A} (hB : ∀ μ, ContDiffOn ℝ ∞ (fun x => B i x μ) (A.domain i))
      {x : Coord 3} (hx : x ∈ K) (μ : Fin 3) : DifferentiableAt ℝ (fun y => B i y μ) x :=
    ((hB μ).contDiffAt (hd hx)).differentiableAt (by simp)
  have hB' := hB.1 i
  have hb' := hb.1 i
  have h := hasDerivAt_setIntegral_line hK (a := fun μ x => B i x μ) (b := fun μ x => b i x μ)
    (fun x μ => hB.2.2.1 i x μ) (fun x μ => hb.2.2.1 i x μ) (hv hB') (hv hb') (hc hB') (hc hb')
  have e1 (s : ℝ) {x : Coord 3} (hx : x ∈ K) (μ ν : Fin 3) :
      pderiv ν (fun y => (B + s • b) i y μ) x =
        pderiv ν (fun y => B i y μ) x + s • pderiv ν (fun y => b i y μ) x :=
    pderiv_line (hD hB' hx μ) (hD hb' hx μ) ν s
  have e2 {x : Coord 3} (hx : x ∈ K) (ν μ κ : Fin 3) :
      pderiv ν (fun y => innerEnd (B i y μ) (b i y κ)) x =
        innerEnd (pderiv ν (fun y => B i y μ) x) (b i x κ) +
          innerEnd (B i x μ) (pderiv ν (fun y => b i y κ) x) :=
    hasFDerivAt_innerEnd (hD hB' hx μ) (hD hb' hx κ) _
  have hdiv : ∫ x in K, ∑ μ, (innerEnd (B i x μ) (c b μ x) - innerEnd (b i x μ) (c B μ x)) / 2 =
      0 := by
    have hi (ν μ κ : Fin 3) :
        IntegrableOn (pderiv ν fun y => innerEnd (B i y μ) (b i y κ)) K := by
      refine (ContinuousOn.congr ?_ fun x hx => e2 hx ν μ κ).integrableOn_compact hK
      have h1 := hp hB' ν μ
      have h2 := hp hb' ν κ
      have h3 := hv hB' μ
      have h4 := hv hb' κ
      unfold innerEnd
      fun_prop
    have e3 : EqOn (fun x => ∑ μ, (innerEnd (B i x μ) (c b μ x) - innerEnd (b i x μ) (c B μ x)) / 2)
        (fun x => ∑ μ, (pderiv (μ + 1) (fun y => innerEnd (B i y μ) (b i y (μ + 2))) x -
          pderiv (μ + 2) (fun y => innerEnd (B i y μ) (b i y (μ + 1))) x) / 2) K := fun x hx => by
      have hs (x y z : End3) : innerEnd x (y - z) = innerEnd x y - innerEnd x z := by
        rw [innerEnd_comm, innerEnd_comm x, innerEnd_comm x]
        exact map_sub (innerEndLeft x) y z
      simp only [e2 hx, c, hs, Fin.sum_univ_three, Fin.isValue, Fin.reduceAdd,
        innerEnd_comm (b i x _)]
      ring
    have hi2 (μ : Fin 3) : IntegrableOn (fun x =>
        (pderiv (μ + 1) (fun y => innerEnd (B i y μ) (b i y (μ + 2))) x -
          pderiv (μ + 2) (fun y => innerEnd (B i y μ) (b i y (μ + 1))) x) / 2) K :=
      ((hi _ _ _).sub (hi _ _ _)).div_const 2
    rw [setIntegral_congr_fun hK.measurableSet e3, integral_finsetSum _ fun μ _ => hi2 μ]
    refine Finset.sum_eq_zero fun μ _ => ?_
    rw [integral_div, integral_sub (hi _ _ _) (hi _ _ _),
      setIntegral_pderiv_innerEnd hB hb hK hreg hinj hb0,
      setIntegral_pderiv_innerEnd hB hb hK hreg hinj hb0]
    simp
  rw [hdiv, add_zero] at h
  refine (h.congr_deriv (setIntegral_congr_fun hK.measurableSet
    fun x hx => ?_)).congr_of_eventuallyEq (Eventually.of_forall fun s =>
      setIntegral_congr_fun hK.measurableSet fun x hx => Finset.sum_congr rfl fun μ _ => ?_)
  · have hx' := (hreg x hx).1
    have h1 (ν : Fin 3) : innerEnd (b i x ν) (curvature B i x (ν + 1) (ν + 2)) =
        ∑ μ, Real.sqrt (g.gram i x).det * ((g.gram i x)⁻¹ μ ν *
          innerEnd (starTwo g (curvature B) i x μ) (b i x ν)) := by
      rw [← raised_starTwo g (curvature B) hx' ν, raised, innerEnd_smul_right,
        innerEnd_sum_right, Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ _ => by
        rw [innerEnd_smul_right, inv_gram_symm g hx', innerEnd_comm]
    change ∑ ν, innerEnd (b i x ν) (curvature B i x (ν + 1) (ν + 2)) = _
    simp only [h1, Perturbation.innerDensity, Finset.mul_sum]
    exact Finset.sum_comm
  · have e3 : pderiv (μ + 1) (fun y => (B + s • b) i y (μ + 2)) x -
        pderiv (μ + 2) (fun y => (B + s • b) i y (μ + 1)) x = c B μ x + s • c b μ x := by
      simp only [e1 s hx, c, smul_sub_end3]
      abel
    rw [e3]
    rfl

/-- **The critical points of the perturbed Chern-Simons functional**: a connection `B` satisfies
`*F_B + V(B) = 0` if and only if the functional has derivative `0` at `B` in the direction of every
1-form with support in a part of a chart. -/
theorem mem_criticalForms_iff (g : BifoldMetric A) (ho : A.IsOriented) (π : Perturbation A U w)
    (L : SpinLift P (U \ (S ∪ w))) (hB : P.IsConnection B) :
    B ∈ criticalForms g π L ↔ ∀ (i : A.Index) (K : Set (Coord 3)), IsCompact K →
      (∀ x ∈ K, A.IsRegularPoint i x) → InjOn (A.chart i) K → ∀ b, P.IsOneForm b →
        (∀ j y, y ∈ A.domain j → A.chart j y ∉ A.chart i '' K → b j y = 0) →
          HasDerivAt (fun s : ℝ => (∫ x in K, ∑ μ, innerEnd ((B + s • b) i x μ)
            (pderiv (μ + 1) (fun y => (B + s • b) i y (μ + 2)) x -
              pderiv (μ + 2) (fun y => (B + s • b) i y (μ + 1)) x + (2 / 3 : ℝ) •
                ((B + s • b) i x (μ + 1) * (B + s • b) i x (μ + 2) -
                  (B + s • b) i x (μ + 2) * (B + s • b) i x (μ + 1))) / 2) +
            π.eval L (B + s • b)) 0 0 := by
  have hν := isGradient_gradient π g L hB
  have hV := Supplements.isOneForm_vectorField g ho π L hB
  have hd {i : A.Index} {K : Set (Coord 3)} (hK : IsCompact K)
      (hreg : ∀ x ∈ K, A.IsRegularPoint i x) {b : FrameOneForm A} (hb : P.IsOneForm b) :
      (∫ x in K, Perturbation.innerDensity g i (starTwo g (curvature B)) b x) +
        ∫ x in K, Perturbation.innerDensity g i (π.gradient g L B) b x =
          ∫ x in K, Perturbation.innerDensity g i
            (fun i => (A.domain i).indicator (vectorField g π L B i)) b x := by
    have hK' : K ⊆ A.domain i := fun x hx => (hreg x hx).1
    rw [← eq_sub_iff_add_eq, ← integral_sub (integrableOn_innerDensity g hV hb hK hK')
      (integrableOn_innerDensity g hν.1 hb hK hK')]
    refine setIntegral_congr_fun hK.measurableSet fun x hx => eq_sub_of_add_eq ?_
    rw [← innerDensity_add_left]
    simp only [Perturbation.innerDensity, indicator_of_mem (hK' hx), vectorField]
  refine ⟨fun h i K hK hreg hinj b hb hb0 => ?_, fun h => ⟨hB, fun i x hx => ?_⟩⟩
  · refine ((hasDerivAt_chernSimons g hB hb hK hreg hinj hb0).add
      (hν.2 i K hK hreg hinj b hb hb0)).congr_deriv ((hd hK hreg hb).trans ?_)
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => innerDensity_eq_zero_left g ?_
    rw [indicator_of_mem (hreg x hx).1, h.2 i x (hreg x hx).1]
  · have h0 := eq_zero_of_forall_setIntegral_eq_zero g hV fun i K hK hreg hinj b hb hb0 =>
      (hd hK hreg hb).symm.trans (((hasDerivAt_chernSimons g hB hb hK hreg hinj hb0).add
        (hν.2 i K hK hreg hinj b hb hb0)).unique (h i K hK hreg hinj b hb hb0))
    exact (indicator_of_mem hx _).symm.trans (congrFun (congrFun h0 i) x)

/-- **The critical set of the perturbed Chern-Simons functional** consists of the isomorphism
classes of the marked connections at which this functional has derivative `0` in the direction of
every 1-form with support in a part of a chart. -/
theorem exists_surjective_criticalSet (g : BifoldMetric A) (ho : A.IsOriented)
    (π : Perturbation A U w) :
    ∃ f : {c : MarkedConnection A U w // ∀ (i : A.Index) (K : Set (Coord 3)), IsCompact K →
      (∀ x ∈ K, A.IsRegularPoint i x) → InjOn (A.chart i) K → ∀ b, c.bundle.IsOneForm b →
        (∀ j y, y ∈ A.domain j → A.chart j y ∉ A.chart i '' K → b j y = 0) →
          HasDerivAt (fun s : ℝ => (∫ x in K, ∑ μ, innerEnd ((c.form + s • b) i x μ)
            (pderiv (μ + 1) (fun y => (c.form + s • b) i y (μ + 2)) x -
              pderiv (μ + 2) (fun y => (c.form + s • b) i y (μ + 1)) x + (2 / 3 : ℝ) •
                ((c.form + s • b) i x (μ + 1) * (c.form + s • b) i x (μ + 2) -
                  (c.form + s • b) i x (μ + 2) * (c.form + s • b) i x (μ + 1))) / 2) +
            π.eval c.spin (c.form + s • b)) 0 0} → criticalSet g π,
      Function.Surjective f ∧ ∀ c c', f c = f c' ↔ ∃ τ, c.1.IsIso c'.1 τ := by
  refine ⟨fun c => Quot.mk _ ⟨c.1, (mem_criticalForms_iff g ho π c.1.spin c.1.isConnection).2 c.2⟩,
    fun q => ?_, fun c c' => ?_⟩
  · obtain ⟨c, rfl⟩ := Quot.exists_rep q
    exact ⟨⟨c.1, (mem_criticalForms_iff g ho π c.1.spin c.1.isConnection).1 c.2⟩, rfl⟩
  · exact (MarkedConnection.equivalence_isIso.comap Subtype.val).quot_mk_eq_iff _ _

end InstantonWeb
