/-
The singularities of holomorphic curves in a symplectisation.
-/
import Canon.Lemmas.EmbeddedContact.Ends.EndCylinder
import Canon.Lemmas.EmbeddedContact.Flat.FiniteOrbits
import Canon.Lemmas.FloerApplications.Taubes.Regularity.CylinderGerms
import Canon.Lemmas.FloerApplications.Taubes.Regularity.SingularMaps
import Canon.Lemmas.FloerApplications.Taubes.Regularity.TangentPlanes

/-!
# Singularities of holomorphic curves

A holomorphic curve in the symplectisation of a closed contact manifold, with a smooth immersion of
the manifold in a vector space, has singularities of countably many types at its critical points and
at its punctures.

## Main definitions

* `FarFloer.Taubes.immersedMap ι v`: the map of the surface to the vector space.

## Main results

* `FarFloer.Taubes.exists_hasGermType_of_mem_interior`: the critical points.
* `FarFloer.Taubes.exists_hasGermType_of_isEnd`: the punctures.
* `FarFloer.Taubes.exists_germTypes`: there are countably many types.
-/

universe u

open EmbeddedContact EmbeddedContact.Ends Filter Function HeegaardFloer HolomorphicCurve Manifold3
  Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The map of the surface of `v` to the product of the line with the vector space to which `M` is
mapped by `ι`. -/
def immersedMap (ι : M → F) (v : Parametrisation M) (z : v.Domain) : ℝ × F :=
  ((v.map z).1, ι (v.map z).2)

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {ι : M → F}
  (hι : ContMDiff (𝓡 3) 𝓘(ℝ, F) ∞ ι)
  (hι' : ∀ x, Injective (mfderiv (𝓡 3) 𝓘(ℝ, F) ι x))
include hι hι'

/-- The immersion in a chart. -/
theorem injective_fderiv_chart (x₀ : M) {q : ℝ × Space} (hq : q.2 ∈ (extChartAt (𝓡 3) x₀).target) :
    ContDiffAt ℝ ∞ (fun q : ℝ × Space => (q.1, ι ((extChartAt (𝓡 3) x₀).symm q.2))) q ∧
      Injective (fderiv ℝ (fun q : ℝ × Space => (q.1, ι ((extChartAt (𝓡 3) x₀).symm q.2))) q) := by
  have h1 : ContMDiffAt 𝓘(ℝ, Space) (𝓡 3) ∞ (extChartAt (𝓡 3) x₀).symm q.2 :=
    (contMDiffOn_extChartAt_symm x₀).contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hq)
  have h2 : ContDiffAt ℝ ∞ (ι ∘ (extChartAt (𝓡 3) x₀).symm) q.2 :=
    (hι.contMDiffAt.comp q.2 h1).contDiffAt
  refine ⟨contDiffAt_fst.prodMk (h2.comp q contDiffAt_snd), ?_⟩
  have h3 : HasFDerivAt (fun q : ℝ × Space => (q.1, ι ((extChartAt (𝓡 3) x₀).symm q.2))) _ q :=
    hasFDerivAt_fst.prodMk ((h2.differentiableAt (by simp)).hasFDerivAt.comp q hasFDerivAt_snd)
  have h4 := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 3) hq
  rw [ModelWithCorners.Boundaryless.range_eq_univ, mfderivWithin_univ] at h4
  have h5 : Injective (fderiv ℝ (ι ∘ (extChartAt (𝓡 3) x₀).symm) q.2) := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp q.2 (hι.mdifferentiableAt (by simp))
      (h1.mdifferentiableAt (by simp))]
    exact (hι' _).comp h4.injective
  rw [h3.fderiv]
  exact fun w w' h => Prod.ext (congrArg (fun q : ℝ × F => q.1) h)
    (h5 (congrArg (fun q : ℝ × F => q.2) h))

/-- **The interior points of a curve**: the map is a singularity of a type without pole. -/
theorem exists_hasGermType_of_mem_interior (hα : IsContactForm o α) (hv : v.IsCurve α J.1)
    {p : v.Domain} (hp : p ∈ v.interior) :
    ∃ n : ℕ, HasGermType 0 n 0 (germAt (immersedMap ι v) p) := by
  have := hv.2.1
  have := hv.2.2.2.1
  have hΩ := hv.isOpen_chartDomain p (v.map p).2
  have ha := Parametrisation.mem_chartDomain hp
  have hf := (hv.isHolomorphicOn hα J.2 p (v.map p).2).1
  obtain ⟨n, t, ht, ht0, hft⟩ := exists_fderiv_inCharts_eq hα hv hp
  set ζ₀ := chartAt ℂ p p
  set x₀ := (v.map p).2
  set f := v.inCharts p x₀
  let Λ (q : ℝ × Space) : ℝ × F := (q.1, ι ((extChartAt (𝓡 3) x₀).symm q.2))
  have hΛ {ζ : ℂ} (hζ : ζ ∈ v.chartDomain p x₀) := injective_fderiv_chart hι hι' x₀
    (Parametrisation.mapsTo_inCharts p x₀ hζ).2
  let K (ζ : ℂ) : ℝ × Space →L[ℝ] ℝ × Space := structureInChart α J.1 x₀ (f ζ).2
  have hfa : ContinuousAt f ζ₀ := hf.continuousOn.continuousAt (hΩ.mem_nhds ha)
  have hK : ContinuousAt K ζ₀ := ContinuousAt.comp (g := structureInChart α J.1 x₀)
    ((contDiffOn_structureInChart hα J.2 x₀).continuousOn.continuousAt
      ((isOpen_extChartAt_target x₀).mem_nhds (Parametrisation.mapsTo_inCharts p x₀ ha).2)) hfa.snd
  let B (ζ : ℂ) : ℂ →L[ℝ] ℝ × Space :=
    Complex.reCLM.smulRight (t ζ) + Complex.imCLM.smulRight (K ζ (t ζ))
  have hta := ht.self_of_nhds.continuousAt
  have hB : ContinuousAt B ζ₀ :=
    ((ContinuousLinearMap.smulRightL ℝ ℂ (ℝ × Space) Complex.reCLM).continuous.continuousAt.comp
      hta).add ((ContinuousLinearMap.smulRightL ℝ ℂ (ℝ × Space)
        Complex.imCLM).continuous.continuousAt.comp (hK.clm_apply hta))
  have hB0 : Injective (B ζ₀) := (injective_iff_map_eq_zero _).2 fun c hc => by
    have h1 : c.re • t ζ₀ + c.im • K ζ₀ (t ζ₀) = 0 := hc
    have h2 := congrArg (K ζ₀) h1
    rw [map_add, map_smul, map_smul, map_zero, structureInChart_structureInChart hα J.2
      (Parametrisation.mapsTo_inCharts p x₀ ha).2] at h2
    have h3 : (c.re ^ 2 + c.im ^ 2) • t ζ₀ = 0 := by
      have h4 := congrArg₂ (fun x y => c.re • x - c.im • y) h1 h2
      simp only [smul_zero, sub_zero] at h4
      rw [← h4]
      module
    refine Complex.normSq_eq_zero.1 ((Complex.normSq_apply c).trans ?_)
    rw [← sq, ← sq]
    exact (smul_eq_zero.1 h3).resolve_right ht0
  have h0 : Tendsto (fun ζ : ℂ => ζ₀ + ζ) (𝓝 0) (𝓝 ζ₀) :=
    Continuous.tendsto' (by fun_prop) _ _ (add_zero ζ₀)
  have hG : germAt (immersedMap ι v) p =ᶠ[𝓝 0] fun ζ => Λ (f (ζ₀ + ζ)) := by
    filter_upwards [h0.eventually (hΩ.eventually_mem ha)] with ζ hζ
    exact Prod.ext rfl (congrArg ι ((extChartAt (𝓡 3) x₀).left_inv hζ.2.2).symm)
  have hc {Y : Type _} [TopologicalSpace Y] {g : ℂ → Y} (hg : ContinuousAt g ζ₀) :
      ContinuousAt (fun ζ => g (ζ₀ + ζ)) 0 := by
    rw [ContinuousAt, add_zero]
    exact hg.tendsto.comp h0
  refine ⟨n, hasGermType_of_fderiv_eq (A := fun ζ => (fderiv ℝ Λ (f (ζ₀ + ζ))).comp (B (ζ₀ + ζ)))
    ((hc ((hΛ ha).1.continuousAt.comp hfa)).congr hG.symm)
    (hc ((((hΛ ha).1.fderiv_right (m := 0) (by simp)).continuousAt.comp hfa).clm_comp hB)) ?_ ?_⟩
  · rw [add_zero]
    exact (hΛ ha).2.comp hB0
  · filter_upwards [nhdsWithin_le_nhds (h0.eventually (hft.and (hΩ.eventually_mem ha))),
      nhdsWithin_le_nhds hG.eventuallyEq_nhds] with ζ ⟨h1, h2⟩ h3 b
    have h4 := (((hΛ h2).1.differentiableAt (by simp)).hasFDerivAt.comp _
      ((hf.contDiffAt (hΩ.mem_nhds h2)).differentiableAt (by simp)).hasFDerivAt).fderiv
    have h5 := h1 b
    rw [add_sub_cancel_left] at h5
    rw [h3.fderiv_eq, fderiv_comp_add_left (f := fun ζ => Λ (f ζ))]
    exact (congrArg (fun L : ℂ →L[ℝ] ℝ × F => L b) h4).trans (congrArg _ h5)

omit [IsManifold (𝓡 3) ∞ M] hι' in
/-- The map to the vector space is smooth where the curve is. -/
theorem contMDiffAt_immersedMap {z : v.Domain}
    (hv : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map z) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × F) ∞ (immersedMap ι v) z :=
  hv.fst.prodMk_space (hι.contMDiffAt.comp z hv.snd)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The map to the vector space is an immersion where the curve is. -/
theorem injective_mfderiv_immersedMap {z : v.Domain}
    (hv : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map z) (hz : Injective (curveDeriv v z)) :
    Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × F) (immersedMap ι v) z) := by
  have h1 := hv.mdifferentiableAt (by simp)
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z => (v.map z).1) z (v.heightDeriv z) :=
    (mdifferentiableAt_fst.comp z h1).hasMFDerivAt
  have h3 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 3) (fun z => (v.map z).2) z (v.projDeriv z) :=
    (mdifferentiableAt_snd.comp z h1).hasMFDerivAt
  have h4 := (hι.mdifferentiableAt (x := (v.map z).2) (by simp)).hasMFDerivAt.comp z h3
  have h5 := ((contMDiffAt_immersedMap hι hv).mdifferentiableAt (by simp)).hasMFDerivAt
  have h6 := hasMFDerivAt_unique ((ContinuousLinearMap.fst ℝ ℝ F).hasMFDerivAt.comp z h5) h2
  have h7 := hasMFDerivAt_unique ((ContinuousLinearMap.snd ℝ ℝ F).hasMFDerivAt.comp z h5) h4
  refine fun a a' h => hz (Prod.ext ?_ (hι' (v.map z).2 ?_))
  · exact (congrArg (fun L : ℂ →L[ℝ] ℝ => L a) h6).symm.trans
      ((congrArg (fun q : ℝ × F => q.1) h).trans (congrArg (fun L : ℂ →L[ℝ] ℝ => L a') h6))
  · exact (congrArg (fun L : ℂ →L[ℝ] F => L a) h7).symm.trans
      ((congrArg (fun q : ℝ × F => q.2) h).trans (congrArg (fun L : ℂ →L[ℝ] F => L a') h7))

omit hι hι' in
theorem discPoint_mul_discPoint (z z' : ℝ × ℝ) :
    discPoint z * discPoint z' = discPoint (z + z') := by
  simp only [discPoint, ← Complex.exp_add, Prod.fst_add, Prod.snd_add]
  congr 1
  push_cast
  ring

omit hι hι' [IsManifold (𝓡 3) ∞ M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M] in
theorem endPoint_eq_discPoint (p : v.Domain) (s t : ℝ) :
    v.endPoint p 1 (Real.exp (-(2 * Real.pi * s)), t) =
      (chartAt ℂ p).symm (chartAt ℂ p p + discPoint (s, t)) := by
  have h1 : -(2 * Real.pi * (s + t * Complex.I)) = ((-(2 * Real.pi * s) : ℝ) : ℂ) +
      -((1 : ℤˣ) : ℤ) * ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [Parametrisation.endPoint, discPoint, h1, Complex.exp_add, ← Complex.ofReal_exp]

/-- **The punctures of a curve**: after a rotation and a dilation the map is a singularity of the
type of the cylinder over the orbit. -/
theorem exists_hasGermType_of_isEnd [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hv : v.IsCurve α J.1) {p : v.Domain} {σ : ℤˣ} {C : Set M} {m : ℕ}
    (he : v.IsEnd α p σ C m) {γ : ℝ → M} {T : ℝ} (hγ : IsReebOrbit α γ T) (hC : range γ = C) :
    let μ := cylinderGerm ((σ : ℤ) * (m * T)) fun t => ι (γ ((σ : ℤ) * (m * T) * t))
    ContDiffOn ℝ ∞ μ {0}ᶜ ∧ ∃ a ≠ 0, ∀ᶠ r in 𝓝[>] (0 : ℝ),
      HasGermType μ (-1) r fun ζ => germAt (immersedMap ι v) p (a * ζ) := by
  have := hv.2.1
  have := hv.2.2.2.1
  obtain ⟨Ψ, w, t₀, c, s₀, δ, hδ, hΨ, hΨ1, hΨ0, hw, h⟩ :=
    exists_endCylinder_of_isReebOrbit hα hn J.2 hv.2.2.2.2.1 hv.2.2.2.2.2.1 he hγ hC
  set k : ℝ := (σ : ℤ) * (m * T) with hk
  set β : ℝ → F := fun t => ι (γ (k * t))
  have hk0 : k ≠ 0 := mul_ne_zero (by exact_mod_cast σ.ne_zero)
    (mul_pos (Nat.cast_pos.2 he.1) hγ.1).ne'
  have hβΨ (t : ℝ) : β t = ι (Ψ (t, 0)) := by
    rw [hΨ0, ← mul_assoc]
  have hιΨ : ContDiff ℝ ∞ fun y => ι (Ψ y) := (hι.comp hΨ).contDiff
  have hβ : ContDiff ℝ ∞ β := by
    rw [funext hβΨ]
    exact hιΨ.comp (contDiff_id.prodMk contDiff_const)
  have hβ1 : Periodic β 1 := fun t => by rw [hβΨ, hβΨ, hΨ1]
  have hβ0 (t : ℝ) : deriv β t ≠ 0 := fun h0 => by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => k * t) t (k • ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id t).const_mul k).hasMFDerivAt
    have h2 := (hι.mdifferentiableAt (by simp)).hasMFDerivAt.comp t
      ((hγ.2.1.1 (k * t)).hasMFDerivAt.comp t h1)
    let A : ℝ →L[ℝ] Space := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ (k * t)
    let B : Space →L[ℝ] F := mfderiv (𝓡 3) 𝓘(ℝ, F) ι (γ (k * t))
    have h3 : HasFDerivAt β (B.comp (A.comp (k • ContinuousLinearMap.id ℝ ℝ))) t :=
      hasMFDerivAt_iff_hasFDerivAt.1 h2
    have h4 : A (k * 1) = 0 :=
      hι' _ ((h3.hasDerivAt.deriv.symm.trans h0).trans (map_zero B).symm)
    have h5 : A 1 = 0 := by
      rw [← smul_eq_mul, map_smul] at h4
      exact (smul_eq_zero.1 h4).resolve_left hk0
    exact zero_ne_one (((α _).map_coord_zero 0 h5).symm.trans (hγ.2.1.2 (k * t)).1)
  refine ⟨contDiffOn_cylinderGerm hβ1 hβ, discPoint (-c, t₀), Complex.exp_ne_zero _, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (div_pos hδ Real.two_pi_pos)] with r hr
  refine hasGermType_cylinderGerm hk0 hβ1 hβ hβ0 ?_ hr.1 ((lt_div_iff₀' Real.two_pi_pos).1 hr.2) ?_
  · have : IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain := HeegaardFloer.SmoothEmbedding.isManifold_real v.Domain
    obtain ⟨ρ, hρ, hb⟩ := exists_closedBall_germAt v.punctures.finite_toSet p
    have h1 : Tendsto (fun ζ => discPoint (-c, t₀) * ζ) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (mul_zero _)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (h1.eventually_mem (Metric.closedBall_mem_nhds _ hρ))] with ζ h2 h3
    obtain ⟨h4, h5⟩ := hb _ h3
    have h6 := h5 (mul_ne_zero (Complex.exp_ne_zero _) h2)
    exact ((contDiffAt_germAt h4 le_rfl (contMDiffAt_immersedMap hι (hv.2.2.2.2.1.contMDiffAt
      (hv.isOpen_interior.mem_nhds h6)))).differentiableAt (by simp)).comp ζ (by fun_prop)
  · have h1 : HasDecay δ fun z : ℝ × ℝ => z + (-c, 0) - (z + (-c, 0)) :=
      (hw.clm (0 : ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ)).congr (.of_forall fun z => by simp)
    have h2 := h1.comp_translation hw hδ.le
    have h3 := (h2.clm (.snd ℝ ℝ (ℝ × ℂ))).comp_periodic hδ.le
      (Φ := fun q => ι (Ψ ((q.1, 0) + q.2)) - ι (Ψ (q.1, 0)))
      ((hιΨ.comp ((contDiff_fst.prodMk contDiff_const).add contDiff_snd)).sub
        (hιΨ.comp (contDiff_fst.prodMk contDiff_const)))
      (fun t y => by
        have h3 (y : ℝ × ℂ) : ((t + 1, 0) + y : ℝ × ℂ) = (t + y.1 + 1, y.2) :=
          Prod.ext (add_right_comm t 1 y.1) (zero_add y.2)
        have h4 (y : ℝ × ℂ) : ((t, 0) + y : ℝ × ℂ) = (t + y.1, y.2) := Prod.ext rfl (zero_add y.2)
        rw [h3, h4, hΨ1, hΨ1]) fun t => by simp
    refine ((h2.clm (k • .fst ℝ ℝ (ℝ × ℂ))).prodMk h3).congr ?_
    filter_upwards [eventually_lt_fst (s₀ + c)] with z hz
    have h4 := h (z + (-c, 0)) (by simpa [← sub_eq_add_neg, lt_sub_iff_add_lt] using hz)
    rw [endPoint_eq_discPoint] at h4
    rw [discPoint_mul_discPoint, cylinderGerm_discPoint hβ1, hβΨ]
    have h5 : ((z + (-c, 0)).1, (z + (-c, 0)).2 + t₀) = (-c, t₀) + z :=
      Prod.ext (add_comm _ _) (by simp [add_comm])
    rw [h5] at h4
    have h6 : germAt (immersedMap ι v) p (discPoint ((-c, t₀) + z)) = _ :=
      congrArg (fun q : ℝ × M => (q.1, ι q.2)) h4
    rw [h6]
    refine Prod.ext ?_ ?_
    · simp [hk]
      ring
    · simp

/-- **The singularities of curves** have countably many types. -/
theorem exists_germTypes [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) :
    ∃ L : Set ((ℂ → ℝ × F) × ℤ × ℝ), L.Countable ∧ (∀ l ∈ L, ContDiffOn ℝ ∞ l.1 {0}ᶜ) ∧
      ∀ (J : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}) (v : Parametrisation M),
        v.IsCurve α J.1 → ∀ p : v.Domain, ∃ l ∈ L, ∃ a ≠ 0,
          HasGermType l.1 l.2.1 l.2.2 fun ζ => germAt (immersedMap ι v) p (a * ζ) := by
  have hc : Countable (reebOrbits α) := by
    refine ((countable_iUnion fun n : ℕ =>
      (Flat.finite_setOf_isReebOrbit hα hn n).countable).mono ?_).to_subtype
    rintro C ⟨γ, T, hγ, hC⟩
    obtain ⟨n, h⟩ := exists_nat_gt T
    exact mem_iUnion.2 ⟨n, γ, T, hγ, h, hC⟩
  choose γ T hγ using fun C : reebOrbits α => C.2
  let f (C : reebOrbits α) (q : ℤˣ × ℕ × ℕ) : (ℂ → ℝ × F) × ℤ × ℝ :=
    (cylinderGerm ((q.1 : ℤ) * (q.2.1 * T C)) fun t => ι (γ C ((q.1 : ℤ) * (q.2.1 * T C) * t)),
      -1, 1 / (q.2.2 + 1))
  refine ⟨(range (fun n : ℕ => (0, (n : ℤ), 0)) ∪ ⋃ C, range (f C)) ∩
    {l | ContDiffOn ℝ ∞ l.1 {0}ᶜ}, ((countable_range _).union
      (countable_iUnion fun C => countable_range (f C))).mono inter_subset_left, fun l hl => hl.2,
    fun J v hv p => ?_⟩
  by_cases hp : p ∈ v.interior
  · obtain ⟨n, hn⟩ := exists_hasGermType_of_mem_interior hι hι' hα hv hp
    exact ⟨_, ⟨.inl ⟨n, rfl⟩, contDiffOn_const⟩, 1, one_ne_zero, by simpa using hn⟩
  · obtain ⟨σ, C, m, he⟩ := hv.2.2.2.2.2.2.1 p (not_not.1 hp)
    obtain ⟨C, rfl⟩ : ∃ C' : reebOrbits α, C' = C := by
      obtain ⟨-, γ, T, -, hγ, hC, -⟩ := he
      exact ⟨⟨C, γ, T, hγ, hC⟩, rfl⟩
    obtain ⟨hs, a, ha, h⟩ := exists_hasGermType_of_isEnd hι hι' hα hn hv he (hγ C).1 (hγ C).2
    obtain ⟨n, hn⟩ := ((tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n => Nat.one_div_pos_of_nat⟩).eventually h).exists
    exact ⟨f C (σ, m, n), ⟨.inr (mem_iUnion.2 ⟨C, _, rfl⟩), hs⟩, a, ha, hn⟩

end FarFloer.Taubes
