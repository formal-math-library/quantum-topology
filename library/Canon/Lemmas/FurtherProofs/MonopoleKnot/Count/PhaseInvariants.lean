/-
Invariant functions of the pairs on a slice.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Superposition
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.PhaseIntegral
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.SliceExtension
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.OrbitFunction

/-!
# Invariant functions from phases

The functions of pairs from which tame perturbations are made are of class `C²` in the norm of `L²`.
So there are invariant functions which tell the orbits of pairs apart.

## Main results

* `FurtherProofs.MonopoleKnot.IsPhaseFunction.exists_contDiff`: phase functions.
* `FurtherProofs.MonopoleKnot.IsCosineFamily.exists_contDiff`: integrals of cosines.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isInvariantFunction_ne`: the functions tell pairs
  apart.
-/

open scoped Manifold ContDiff ENNReal Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot (contDiff_comp_continuousMap contDiff_integral_comp)

/-- Pairs of a constant with a fixed continuous function depend smoothly on the constant. -/
private theorem contDiff_prodMk_const {K X Z : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z] (f : C(K, Z))
    {n : ℕ∞ω} : ContDiff ℝ n fun x : X => (ContinuousMap.const K x).prodMk f := by
  let J : X →L[ℝ] C(K, X × Z) := LinearMap.mkContinuous
    { toFun x := .const K (x, 0)
      map_add' v w := by ext1; simp
      map_smul' r w := by ext1; simp } 1 fun x =>
        (ContinuousMap.norm_le _ (by positivity)).2 fun s => by simp
  have h : (fun x : X => (ContinuousMap.const K x).prodMk f) =
      fun x => J x + (ContinuousMap.const K 0).prodMk f := by
    ext1 x
    ext1 s
    simp [J]
  rw [h]
  exact J.contDiff.add contDiff_const

variable {D : SliceDatum}

private instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private instance : IsFiniteMeasure D.metric.volume :=
  SeibergWitten.isFiniteMeasure_frameVolume D.isLocalFrameOn

/-- Integrals of products with bounded functions of an operator, for coefficients with a
parameter. -/
theorem SliceDatum.exists_contDiff_integral {φ : ℝ → ℝ} (hφ : IsBoundedSmooth φ)
    (T : Lp SlicePair 2 D.metric.volume →L[ℝ] Lp ℝ 4 D.metric.volume) {ι : Type} [Fintype ι]
    (l : ι → Lp SlicePair 2 D.metric.volume →L[ℝ] Lp ℝ 2 D.metric.volume) {K : Type*}
    [TopologicalSpace K] [CompactSpace K] (m : ι → C(K, C(D.Slice, ℝ))) (β : C(K, C(D.Slice, ℝ))) :
    ∃ F : Lp SlicePair 2 D.metric.volume → C(K, ℝ), ContDiff ℝ 2 F ∧ ∀ w s,
      F w s = ∫ y, φ (T w y) * (∑ i, m i s y * l i w y + β s y) ∂D.metric.volume := by
  let N : C(D.Slice, ℝ) →L[ℝ] Lp ℝ 2 D.metric.volume := ContinuousMap.toLp 2 D.metric.volume ℝ
  let M : C(D.Slice, ℝ) →L[ℝ] Lp ℝ 2 D.metric.volume →L[ℝ] Lp ℝ 2 D.metric.volume :=
    (ContinuousLinearMap.mul ℝ ℝ).holderL D.metric.volume ∞ 2 2 ∘L
      ContinuousMap.toLp ∞ D.metric.volume ℝ
  have hM (f : C(D.Slice, ℝ)) (g : Lp ℝ 2 D.metric.volume) :
      M f g =ᵐ[D.metric.volume] fun y => f y * g y := by
    filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2)
      (ContinuousMap.toLp (E := ℝ) ∞ D.metric.volume ℝ f) g,
      ContinuousMap.coeFn_toLp (E := ℝ) (p := ∞) (𝕜 := ℝ) D.metric.volume f] with y h1 h2
    exact h1.trans (by rw [h2]; rfl)
  let c (q : Lp SlicePair 2 D.metric.volume × (ι → C(D.Slice, ℝ)) × C(D.Slice, ℝ)) : ℝ :=
    ∫ y, φ (T q.1 y) * (∑ i, M (q.2.1 i) (l i q.1) + N q.2.2 : Lp ℝ 2 D.metric.volume) y
      ∂D.metric.volume
  have hc : ContDiff ℝ 2 c := by
    refine hφ.contDiff_integral_mul.comp (ContDiff.prodMk (.add (.sum fun i _ => ?_) ?_)
      (T.contDiff.comp contDiff_fst))
    · exact (M.contDiff.comp ((contDiff_apply ℝ _ i).comp
        (contDiff_fst.comp contDiff_snd))).clm_apply ((l i).contDiff.comp contDiff_fst)
    · exact N.contDiff.comp (contDiff_snd.comp contDiff_snd)
  refine ⟨fun w => (⟨c, hc.continuous⟩ : C(_, ℝ)).comp ((ContinuousMap.const K w).prodMk
    ⟨fun s => (fun i => m i s, β s), by fun_prop⟩),
    (contDiff_comp_continuousMap 2 hc).comp (contDiff_prodMk_const _), fun w s =>
      integral_congr_ae ?_⟩
  have h1 : ∀ᵐ y ∂D.metric.volume, ∀ i, M (m i s) (l i w) y = m i s y * l i w y :=
    ae_all_iff.2 fun i => hM _ _
  filter_upwards [h1, ContinuousMap.coeFn_toLp (E := ℝ) (p := 2) (𝕜 := ℝ) D.metric.volume (β s),
    Lp.coeFn_add (∑ i, M (m i s) (l i w)) (N (β s)),
    Lp.coeFn_finsetSum (s := Finset.univ) fun i => M (m i s) (l i w)] with y h1 h2 h3 h4
  simp only [ContinuousMap.prod_eval, ContinuousMap.const_apply, ContinuousMap.coe_mk, h3,
    Pi.add_apply, h4, Finset.sum_apply, h1, N, h2]

/-- Integrals which are affine in the spinor are of class `C²` in the norm of `L²`, for continuous
coefficients with a parameter. -/
theorem SliceDatum.exists_contDiff_affine {A : (D.Slice → Fin 3 → ℝ) → D.Slice → ℝ}
    (hA : IsSmoothing D.frame A) {φ : ℝ → ℝ} (hφ : IsBoundedSmooth φ) {K : Type*}
    [TopologicalSpace K] [CompactSpace K] {U : K → D.Slice → ℍ[ℝ]} {β : K → D.Slice → ℝ}
    (hU : Continuous fun p : K × D.Slice => U p.1 p.2)
    (hβ : Continuous fun p : K × D.Slice => β p.1 p.2) :
    ∃ F : Lp SlicePair 2 D.metric.volume → C(K, ℝ), ContDiff ℝ 2 F ∧ ∀ x, IsSmoothField x →
      ∀ w : Lp SlicePair 2 D.metric.volume, w =ᵐ[D.metric.volume] D.toSection (0, x) →
        ∀ s, ∫ y, φ (A x.1 y) * (⟪U s y, x.2 y⟫ + β s y) ∂D.metric.volume = F w s := by
  obtain ⟨T, hT⟩ := exists_clm_form hA
  let v : Fin 4 → ℍ[ℝ] := ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]
  choose q hq using fun j => exists_clm_spinor (D := D) (contMDiff_const (c := v j))
  obtain ⟨F, hF, h⟩ := exists_contDiff_integral hφ ((2 : ℝ) • T)
    (fun j => Complex.reCLM.compLpL 2 D.metric.volume ∘L q j)
    (fun j => .curry ⟨fun p : K × D.Slice => ⟪v j, U p.1 p.2⟫, by fun_prop⟩) (.curry ⟨_, hβ⟩)
  refine ⟨F, hF, fun x hx w hw s => ?_⟩
  rw [h]
  refine integral_congr_ae ?_
  have h1 : ∀ᵐ y ∂D.metric.volume, ∀ j, (Complex.reCLM.compLpL 2 D.metric.volume ∘L q j) w y =
      ⟪x.2 y, v j⟫ := ae_all_iff.2 fun j => by
    filter_upwards [Complex.reCLM.coeFn_compLpL (q j w), hq j x w hw] with y h1 h2
    exact h1.trans ((congrArg Complex.re h2).trans (by
      simp [SeibergWitten.spinorInner, Quaternion.inner_def]))
  filter_upwards [h1, hT x hx w hw, Lp.coeFn_smul (2 : ℝ) (T w)] with y h2 h3 h4
  have h5 : A x.1 y = 2 * A (fun y i => x.1 y i / 2) y := by
    rw [← congrFun (hA.map_smul D.isLocalFrameOn (contMDiff_pi_space.2 fun i =>
      (contMDiff_pi_space.1 hx.1 i).div_const 2) 2) y]
    exact congrArg (A · y) (funext fun y => funext fun i => (mul_div_cancel₀ _ two_ne_zero).symm)
  change _ = φ (((2 : ℝ) • T w : Lp ℝ 4 _) y) * _
  rw [h4, Pi.smul_apply, h3, smul_eq_mul, ← h5]
  simp only [h2]
  simp [v, Quaternion.inner_def, Fin.sum_univ_four]

/-- **Phase functions** are of class `C²` in the norm of `L²`, uniformly on compact sets of
parameters. -/
theorem IsPhaseFunction.exists_contDiff {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {c : L → MonopoleFloer.Field D.Slice → ℝ}
    {G : L → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (hc : IsPhaseFunction D.frame c G) (K : Set L) [CompactSpace K] :
    ∃ F : Lp SlicePair 2 D.metric.volume → C(K, ℝ), ContDiff ℝ 2 F ∧ ∀ x, IsSmoothField x →
      ∀ w : Lp SlicePair 2 D.metric.volume, w =ᵐ[D.metric.volume] D.toSection (0, x) →
        ∀ s : K, c s x = F w s := by
  have hK {g : L → D.Slice → ℝ} (hg : IsSmoothFunctionFamily g) :
      Continuous fun p : K × D.Slice => g p.1 p.2 :=
    hg.continuous.comp (continuous_subtype_val.prodMap continuous_id)
  induction hc with
  | const hr =>
    exact ⟨fun _ => ⟨fun s => _, hr.continuous.comp continuous_subtype_val⟩, contDiff_const,
      fun _ _ _ _ _ => rfl⟩
  | @form ν hν =>
    let P (k : Fin 3) : SlicePair →L[ℝ] ℝ :=
      2 • PiLp.proj 2 (fun _ : Fin 3 => ℝ) k ∘L sndL 2 ℝ ℝ (PiLp 2 fun _ : Fin 3 => ℝ) ∘L
        fstL 2 ℝ (WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ)) ℍ[ℝ]
    obtain ⟨F, hF, h⟩ := D.exists_contDiff_integral (isBoundedSmooth_cos 0 0) 0
      (fun k => (P k).compLpL 2 D.metric.volume)
      (fun k => .curry ⟨_, hK (g := fun s y => ν s y k) (contMDiff_pi_space.1 hν k)⟩)
      (0 : C(K, C(D.Slice, ℝ)))
    refine ⟨F, hF, fun x hx w hw s => ?_⟩
    rw [h]
    refine integral_congr_ae ?_
    have h1 : ∀ᵐ y ∂D.metric.volume, ∀ k, (P k).compLpL 2 D.metric.volume w y = P k (w y) :=
      ae_all_iff.2 fun k => (P k).coeFn_compLpL w
    filter_upwards [h1, hw] with y h2 h3
    simp only [Real.cos_zero, zero_mul, add_zero, one_mul, ContinuousMap.curry_apply,
      ContinuousMap.coe_mk, h2, h3, ContinuousMap.zero_apply]
    exact Finset.sum_congr rfl fun k _ => by simp [P, SliceDatum.toSection]; ring
  | @affine _ _ _ U _ hA _ _ hφ hU hβ =>
    exact SliceDatum.exists_contDiff_affine hA hφ (U := fun s : K => U s)
      (hU.continuous.comp (continuous_subtype_val.prodMap continuous_id)) (hK hβ)
  | add _ _ ihc ihc' =>
    obtain ⟨F, hF, h⟩ := ihc
    obtain ⟨F', hF', h'⟩ := ihc'
    exact ⟨fun w => F w + F' w, hF.add hF', fun x hx w hw s =>
      congrArg₂ (· + ·) (h x hx w hw s) (h' x hx w hw s)⟩
  | congr _ h ih =>
    obtain ⟨F, hF, h'⟩ := ih
    exact ⟨F, hF, fun x hx w hw s => (h s x hx).1.trans (h' x hx w hw s)⟩

/-- **Integrals of cosines** are of class `C²` in the norm of `L²`. -/
theorem IsCosineFamily.exists_contDiff {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {f : L → MonopoleFloer.Field D.Slice → ℝ} (hf : IsCosineFamily D.frame f) (p : L) :
    ∃ c : Lp SlicePair 2 D.metric.volume → ℝ, ContDiff ℝ 2 c ∧ ∀ x, IsSmoothField x →
      ∀ w : Lp SlicePair 2 D.metric.volume, w =ᵐ[D.metric.volume] D.toSection (0, x) →
        f p x = c w := by
  obtain ⟨n, m, K, c, G, hm, hK, hc, hf⟩ := hf
  have := isCompact_iff_compactSpace.1 hK
  obtain ⟨F, hF, h⟩ := (hc.comp_left (g := fun s => (p, s)) (by fun_prop)).exists_contDiff K
  have : IsFiniteMeasure (m.comap ((↑) : K → Fin n → ℝ)) := ⟨by
    rw [comap_subtype_coe_apply hK.measurableSet, image_univ, Subtype.range_coe]
    exact hK.measure_lt_top⟩
  refine ⟨_, (contDiff_integral_comp (m.comap ((↑) : K → Fin n → ℝ)) (n := 2)
    Real.contDiff_cos).comp hF, fun x hx w hw => ?_⟩
  rw [hf p x hx, ← integral_subtype_comap hK.measurableSet]
  exact integral_congr_ae (ae_of_all _ fun s => congrArg Real.cos (h x hx w hw s))

/-- **Invariant functions tell pairs apart** which are not gauge equivalent. -/
theorem SliceDatum.exists_isInvariantFunction_ne {x y : MonopoleFloer.Field D.Slice}
    (hx : IsSmoothField x) (hy : IsSmoothField y)
    (h : ∀ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g x ≠ y) :
    ∃ f, D.IsInvariantFunction f ∧ f x ≠ f y := by
  obtain ⟨H, hH, hg, h0⟩ := exists_orbitFunction D.isLocalFrameOn
    ⟨D.contMDiff_field, D.field_ne_zero⟩ {x} (by simpa using hx)
  refine ⟨H, ⟨fun hx hg' => hg _ hg' _ hx, hH.exists_contDiff 0⟩, fun hxy => ?_⟩
  obtain ⟨r, hr, g, hg, rfl⟩ := (h0 y hy).2.1 (hxy.symm.trans ((h0 x hx).2.2
    ⟨x, Finset.mem_singleton_self x, _, const_mem_gaugeGroup norm_one, (gaugeField_one x).symm⟩))
  exact h g hg (by rw [Finset.mem_singleton.1 hr])

end FurtherProofs.MonopoleKnot
