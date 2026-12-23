/-
Functions on a punctured surface that decay at a given rate, and operators with weights.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.RealisedIndex
import Canon.Lemmas.FloerApplications.Taubes.Surface.Closable
import Canon.Lemmas.FloerApplications.Taubes.Surface.Potentials
import Canon.Lemmas.FloerApplications.Taubes.Surface.WeightedSpace

/-!
# Decaying functions on a punctured surface

The product with the exponential of a height carries functions that decay at the positive ends to
functions that vanish at the punctures.  So an operator of Cauchy-Riemann type acts between Banach
spaces, as an operator whose limits at the ends are shifted by the slope of the height.

## Main definitions

* `FarFloer.Taubes.decayingSpace v σ δ`: the functions that decay at the rate `δ`.
* `FarFloer.Taubes.weightedSpaces`: their products with an exponential.

## Main results

* `FarFloer.Taubes.mem_decayingSpace`: solutions decay as fast as their right-hand sides.
* `FarFloer.Taubes.realises_surfaceOperator`: the operator between Banach spaces.
-/

universe u

open Asymptotics Complex EmbeddedContact Filter Set
open FurtherProofs.InstantonKnot (WeakSpaces)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
  {H : v.Domain → ℝ} {f g : v.Domain → ℂ} {p : v.Domain} {r δ : ℝ}

variable (v σ δ) in
/-- The fields that decay at the rate `δ` at the positive ends. -/
def decayingSpace : Submodule ℝ (v.Domain → ℂ) where
  carrier := {f | f ∈ surfaceSpace v σ ∧ ∀ p ∈ v.punctures, σ p = 1 →
    f =O[𝓝[≠] p] fun z => Real.exp (-δ * (endCoordinate v p (σ p) z).re)}
  add_mem' hf hg := ⟨add_mem hf.1 hg.1, fun p hp h => (hf.2 p hp h).add (hg.2 p hp h)⟩
  zero_mem' := ⟨zero_mem _, fun _ _ _ => isBigO_zero _ _⟩
  smul_mem' c _ hf := ⟨(surfaceSpace v σ).smul_mem c hf.1, fun p hp h =>
    (hf.2 p hp h).const_smul_left c⟩

/-- Fast exponential decay implies slow decay. -/
theorem isBigO_exp_exp {a b : ℝ} {s : ℤˣ} (h : s * a ≤ s * b) :
    (fun z => Real.exp (-b * (endCoordinate v p s z).re)) =O[𝓝[≠] p]
      fun z => Real.exp (-a * (endCoordinate v p s z).re) := by
  refine .of_bound 1 ?_
  filter_upwards [(tendsto_re_endCoordinate p s).eventually_ge_atTop 0] with z hz
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul,
    Real.exp_le_exp]
  have h1 := mul_le_mul_of_nonneg_right h hz
  have h2 : ((s : ℤ) : ℝ) * (s : ℤ) = 1 := by
    rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
  have h3 (c : ℝ) : (s : ℤ) * c * ((s : ℤ) * (endCoordinate v p s z).re) =
      c * (endCoordinate v p s z).re := by
    linear_combination c * (endCoordinate v p s z).re * h2
  rw [h3, h3] at h1
  linarith

theorem monotone_decayingSpace {δ' : ℝ} (h : δ' ≤ δ) : decayingSpace v σ δ ≤ decayingSpace v σ δ' :=
  fun _ hf => ⟨hf.1, fun p hp hσ => (hf.2 p hp hσ).trans (isBigO_exp_exp (by simpa [hσ] using h))⟩

/-- A function that decays faster than an exponential grows tends to zero after the product. -/
theorem tendsto_exp_smul {s : ℤˣ} (hr : s * δ < s * r)
    (hf : f =O[𝓝[≠] p] fun z => Real.exp (-r * (endCoordinate v p s z).re)) :
    Tendsto (fun z => Real.exp (δ * (endCoordinate v p s z).re) • f z) (𝓝[≠] p) (𝓝 0) := by
  have h1 : (fun z => Real.exp (δ * (endCoordinate v p s z).re) • f z) =O[𝓝[≠] p]
      fun z => Real.exp (-(s * r - s * δ) * (s * (endCoordinate v p s z).re)) := by
    refine ((isBigO_refl _ _).smul hf).congr_right fun z => ?_
    have h2 : ((s : ℤ) : ℝ) * (s : ℤ) = 1 := by
      rw [← Int.cast_mul, Int.units_coe_mul_self, Int.cast_one]
    rw [smul_eq_mul, ← Real.exp_add]
    congr 1
    linear_combination (r - δ) * (endCoordinate v p s z).re * h2
  exact h1.trans_tendsto (Real.tendsto_exp_atBot.comp
    ((tendsto_re_endCoordinate p s).const_mul_atTop_of_neg (by linarith)))

/-- Decaying functions vanish at the punctures after the product with an exponential. -/
theorem isVanishing_expWeight [T1Space v.Domain] (hH : IsHeight v σ (fun _ => -r) H) (hr : 0 < r)
    (hδ : r < δ) (hf : f ∈ decayingSpace v σ δ) : IsVanishing (expWeight H f) := by
  have hs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (expWeight H f) v.interior :=
    (Real.contDiff_exp.contMDiff.comp_contMDiffOn hH.contMDiffOn.neg).smul hf.1.2.1
  have h0 (p) (hp : p ∈ v.punctures) : expWeight H f p = 0 := by
    rw [expWeight_apply, hf.1.1 p hp, smul_zero]
  refine ⟨continuous_iff_continuousAt.2 fun z => ?_, h0, hs⟩
  by_cases hz : z ∈ v.punctures
  · rw [continuousAt_iff_punctured_nhds, h0 z hz]
    have h1 : Tendsto (fun y => Real.exp (r * (endCoordinate v z (σ z) y).re) • f y) (𝓝[≠] z)
        (𝓝 0) := by
      rcases Int.units_eq_one_or (σ z) with h | h
      · exact tendsto_exp_smul (by simpa [h] using hδ) (hf.2 z hz h)
      · exact tendsto_exp_smul (by simpa [h] using half_lt_self hr)
          ((hf.1.2.2 z hz).2 h _ (half_pos hr))
    refine h1.congr' ?_
    filter_upwards [hH.eventually_eq z hz] with y hy
    rw [expWeight_apply, hy, neg_mul, neg_neg]
  · exact hs.continuousOn.continuousAt (isOpen_punctured.mem_nhds hz)

theorem expWeight_exp_smul (H : v.Domain → ℝ) (f : v.Domain → ℂ) :
    expWeight H (fun z => Real.exp (H z) • f z) = f := funext fun z => by
  rw [expWeight_apply, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

/-- Test functions decay at all rates. -/
theorem mem_decayingSpace_of_mem_surfaceTests (hf : f ∈ surfaceTests v) :
    f ∈ decayingSpace v σ δ := by
  have h1 (p) (hp : p ∈ v.punctures) (h : v.Domain → ℝ) : f =O[𝓝[≠] p] h :=
    (isBigO_zero h _).congr' ((hf.2 p hp).filter_mono nhdsWithin_le_nhds).symm .rfl
  exact ⟨⟨fun p hp => (hf.2 p hp).eq_of_nhds, hf.1, fun p hp =>
    ⟨fun _ => ⟨1, one_pos, h1 p hp _⟩, fun _ _ _ => h1 p hp _⟩⟩, fun p hp _ => h1 p hp _⟩

/-- **Decay.**  Solutions decay as fast as their right-hand sides. -/
theorem mem_decayingSpace [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
    (hX : IsSurfaceField v σ l X) (hT : IsSurfacePotential v σ l T A)
    (hA : ∀ p ∈ v.punctures, ∀ c ∈ Ioc 0 δ, IsNondegeneratePotential fun t => A p t - c • .id ℝ ℂ)
    (hδ : 0 < δ) (hf : f ∈ surfaceSpace v σ) (hg : surfaceOperator v X T f ∈ decayingSpace v σ δ) :
    f ∈ decayingSpace v σ δ := by
  refine ⟨hf, fun p hp h => ?_⟩
  obtain ⟨r, hr, h1⟩ := (hf.2.2 p hp).1 h
  refine isBigO_exp_of_surfaceOperator hX hp (hT.isSymmetricLoop p hp) (hT.tendsto p hp)
    (a := min r δ) (by simp [h]) (fun c hc => hA p hp c ?_) hf.2.1
    (h1.trans (isBigO_exp_exp (by simp [h]))) (hg.2 p hp h)
  rw [uIcc_of_le (min_le_right _ _)] at hc
  exact ⟨(lt_min hr hδ).trans_le hc.1, hc.2⟩

variable [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain]
  (hX : IsSurfaceField v σ l X)

/-- Functions that decay at higher rates are dense. -/
theorem denseRange_expWeight (hH : IsHeight v σ (fun _ => -r) H) (hr : 0 < r) (hδ : r < δ) {δ' : ℝ}
    (h : δ ≤ δ') : DenseRange fun f : decayingSpace v σ δ' =>
      (⟨_, (isVanishing_expWeight hH hr hδ (monotone_decayingSpace h f.2)).mem_values hX⟩ :
        (testSpace hX).values) := by
  refine (TestSpace.denseRange_value (𝒳 := testSpace hX)).mono ?_
  rintro _ ⟨f, rfl⟩
  have h1 : (fun z => Real.exp (H z) • f.1 z) ∈ surfaceTests v :=
    ⟨(Real.contDiff_exp.contMDiff.comp_contMDiffOn hH.contMDiffOn).smul f.2.1,
      fun p hp => (f.2.2 p hp).mono fun z hz => by
        simp only [hz, Pi.zero_apply, smul_zero]⟩
  exact ⟨⟨_, mem_decayingSpace_of_mem_surfaceTests h1⟩,
    Subtype.ext (BoundedMap.ext fun z => congrFun (expWeight_exp_smul H f.1) z)⟩

/-- Decaying functions, after the product with an exponential, in the Banach spaces of fields. -/
def weightedSpaces (hH : IsHeight v σ (fun _ => -r) H) (hr : 0 < r) (hδ : r < δ) :
    WeakSpaces (decayingSpace v σ δ) (testSpace hX).fields (testSpace hX).values where
  value :=
    { toFun := fun f => ⟨_, (isVanishing_expWeight hH hr hδ f.2).mem_values hX⟩
      map_add' := fun f g => Subtype.ext (BoundedMap.ext fun z =>
        smul_add (Real.exp (-H z)) (f.1 z) (g.1 z))
      map_smul' := fun c f => Subtype.ext (BoundedMap.ext fun z =>
        smul_comm (Real.exp (-H z)) c (f.1 z)) }
  incl := (testSpace hX).incl
  value_injective _ _ h := Subtype.ext <| (expWeight H).injective <| funext fun z =>
    congrArg (fun w : (testSpace hX).values => w.1 z) h
  incl_injective := injective_incl hX
  denseRange_value := denseRange_expWeight hX hH hr hδ le_rfl

omit [IsManifold 𝓘(ℂ) ω v.Domain] in
/-- The part of order zero of a function that vanishes at the punctures. -/
theorem IsSurfacePotential.isVanishing_apply (hT : IsSurfacePotential v σ l T A)
    (hf : IsVanishing f) : IsVanishing fun z => T z (f z) := by
  have h0 (p) (hp : p ∈ v.punctures) : T p (f p) = 0 := by rw [hf.eq_zero p hp, map_zero]
  have hs := hT.contMDiffOn.clm_apply hf.contMDiffOn
  obtain ⟨C, hC⟩ := hT.exists_norm_le
  refine ⟨continuous_iff_continuousAt.2 fun z => ?_, h0, hs⟩
  by_cases hz : z ∈ v.punctures
  · rw [ContinuousAt, h0 z hz]
    refine squeeze_zero_norm (fun y => (T y).le_of_opNorm_le (hC y) (f y)) ?_
    have h1 := (hf.continuous.tendsto z).norm.const_mul C
    rwa [hf.eq_zero z hz, norm_zero, mul_zero] at h1
  · exact hs.continuousOn.continuousAt (isOpen_punctured.mem_nhds hz)

/-- **Solutions in the Banach space** give solutions on the surface. -/
theorem exists_solution_of_fields (hT : IsSurfacePotential v σ l T A)
    (hA : ∀ p ∈ v.punctures, ∀ c ∈ Ioc 0 r, IsNondegeneratePotential fun t => A p t - c • .id ℝ ℂ)
    (hH : IsHeight v σ (fun _ => -r) H) (hr : 0 < r) {x : (testSpace hX).fields}
    (hg : g ∈ surfaceSpace v σ) (hx : ∀ z ∈ v.interior, ((testSpace hX).operator
      ((hT.add_height hX hH).toPotential hX) x).1 z = expWeight H g z) :
    ∃ u ∈ surfaceSpace v σ, surfaceOperator v X T u = g ∧ ∀ z, expWeight H u z = x.1.1 z := by
  obtain ⟨hw, hw'⟩ := isVanishing_of_mem_fields hX x.2 (hT.add_height hX hH).contMDiffOn
    ((hT.add_height hX hH).exists_norm_le.imp fun C hC z _ => hC z) hx
    ((Real.contDiff_exp.contMDiff.comp_contMDiffOn hH.contMDiffOn.neg).smul hg.2.1)
  set u : v.Domain → ℂ := fun z => Real.exp (H z) • x.1.1 z
  have hs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ u v.interior :=
    (Real.contDiff_exp.contMDiff.comp_contMDiffOn hH.contMDiffOn).smul hw.contMDiffOn
  have hu : expWeight H u = fun z => x.1.1 z := expWeight_exp_smul H _
  have h1 : surfaceOperator v X T u = g := by
    refine (expWeight H).injective ?_
    rw [← surfaceOperator_expWeight hH.contMDiffOn hs, hu]
    funext z
    by_cases hz : z ∈ v.punctures
    · rw [surfaceOperator_of_mem_punctures hz, expWeight_apply, hg.1 z hz, smul_zero]
    · exact hw' z hz
  have h2 (p) (hp : p ∈ v.punctures) : u =O[𝓝[≠] p]
      fun z => Real.exp (-r * (endCoordinate v p (σ p) z).re) := by
    have h3 := (hw.continuous.continuousAt (x := p)).isBigO_one ℝ
    refine ((isBigO_refl _ _).smul (h3.mono nhdsWithin_le_nhds)).congr' .rfl ?_
    filter_upwards [hH.eventually_eq p hp] with z hz
    rw [hz, smul_eq_mul, mul_one]
  refine ⟨u, ⟨fun p hp => by simp only [u, hw.eq_zero p hp, smul_zero], hs, fun p hp =>
    ⟨fun h => ⟨r, hr, h2 p hp⟩, fun h ε hε => ?_⟩⟩, h1, congrFun hu⟩
  rcases le_total r ε with h3 | h3
  · exact (h2 p hp).trans (isBigO_exp_exp (by simpa [h] using h3))
  · refine isBigO_exp_of_surfaceOperator hX hp (hT.isSymmetricLoop p hp) (hT.tendsto p hp)
      (by simpa [h] using h3) (fun c hc => hA p hp c ?_) hs (h2 p hp) ?_
    · rw [uIcc_of_ge h3] at hc
      exact ⟨hε.trans_le hc.1, hc.2⟩
    · rw [h1]
      exact (hg.2.2 p hp).2 h ε hε

/-- **The operator between Banach spaces.** -/
theorem realises_surfaceOperator (hT : IsSurfacePotential v σ l T A)
    (hA : ∀ p ∈ v.punctures, ∀ c ∈ Ioc 0 δ, IsNondegeneratePotential fun t => A p t - c • .id ℝ ℂ)
    (hH : IsHeight v σ (fun _ => -r) H) (hr : 0 < r) (hδ : r < δ) :
    (weightedSpaces hX hH hr hδ).Realises (surfaceOperator v X T)
      ((testSpace hX).operator ((hT.add_height hX hH).toPotential hX)) where
  isLinearMap := isLinearMap_surfaceOperator fun _ hf => hf.1.2.1
  exists_weak u f h := by
    have hu := isVanishing_expWeight hH hr hδ u.2
    have hf := isVanishing_expWeight hH hr hδ f.2
    have hu' := (hT.add_height hX hH).isVanishing_apply hu
    have h1 := surfaceOperator_expWeight (X := X) (T := T) hH.contMDiffOn u.2.1.2.1
    rw [h] at h1
    have h2 : surfaceOperator v X 0 (expWeight H u) = fun z => expWeight H f z -
        (T z + ContinuousLinearMap.mul ℝ ℂ (surfaceOperator v X 0 (fun z => (H z : ℂ)) z))
          (expWeight H u z) := by
      funext z
      by_cases hz : z ∈ v.punctures
      · rw [surfaceOperator_of_mem_punctures hz, hf.eq_zero z hz, hu'.eq_zero z hz, sub_zero]
      · have h3 := surfaceOperator_eq_add (X := X) (f := expWeight H u) (fun z => T z +
          ContinuousLinearMap.mul ℝ ℂ (surfaceOperator v X 0 (fun z => (H z : ℂ)) z)) hz
        rw [h1] at h3
        exact eq_sub_of_add_eq h3.symm
    have h3 : Continuous (surfaceOperator v X 0 (expWeight H u)) :=
      h2 ▸ hf.continuous.sub hu'.continuous
    refine ⟨⟨_, hu.mem_fields hX h3⟩, rfl, Subtype.ext (BoundedMap.ext fun z => ?_)⟩
    exact (congrArg (· + _) (congrFun h2 z)).trans (sub_add_cancel _ _)
  exists_good x f h := by
    obtain ⟨u, h1, h2, h3⟩ := exists_solution_of_fields hX hT
      (fun p hp c hc => hA p hp c ⟨hc.1, hc.2.trans hδ.le⟩) hH hr f.2.1
      (fun z _ => congrArg (fun w : (testSpace hX).values => w.1 z) h)
    exact ⟨⟨u, mem_decayingSpace hX hT hA (hr.trans hδ) h1 (h2 ▸ f.2)⟩, Subtype.ext
      (BoundedMap.ext fun z => (h3 z).symm), h2⟩

end FarFloer.Taubes
