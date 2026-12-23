/-
Generic combinations of holomorphic functions on a complex surface have nondegenerate critical
points.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Generic coefficients

Where two of finitely many holomorphic functions have independent differentials, the coefficients
of a combination with a critical point at a given point are determined by the others.  So the
coefficients with a degenerate critical point are the critical values of a map of the space of
coefficients, and by Sard's theorem they have measure zero.

## Main results

* `FurtherProofs.ContactClass.exists_nondegenerate_combination`: the critical points on a compact
  set are nondegenerate after a small change of the coefficients.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory

namespace FurtherProofs.ContactClass

/-- **Sard's theorem for coefficients.**  Let `D y` be linear maps of a space of coefficients that
are invertible on a complement, the image of `A`.  Then almost no coefficients are a zero of `D y`
at a point where the derivative in `y` is singular. -/
theorem measure_degenerate_eq_zero {C Y Z : Type*} [NormedAddCommGroup C] [NormedSpace ℂ C]
    [FiniteDimensional ℂ C] [MeasurableSpace C] [BorelSpace C] [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [CompleteSpace Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z] (μ : Measure C)
    [μ.IsAddHaarMeasure] {D : Y → C →L[ℂ] Z} {U : Set Y} (hU : IsOpen U)
    (hD : DifferentiableOn ℂ D U) {A : Y →L[ℂ] C} {Q : C →L[ℂ] Y} (hQA : ∀ v, Q (A v) = v)
    (hA : ∀ y ∈ U, ((D y).comp A).IsInvertible) :
    μ {c | ∃ y ∈ U, D y c = 0 ∧ ∃ v, v ≠ 0 ∧ fderiv ℂ D y v c = 0} = 0 := by
  set Γ : C → Y := fun z => -((D (Q z)).comp A).inverse (D (Q z) (z - A (Q z)))
  set ψ : C → C := fun z => z - A (Q z) + A (Γ z)
  have hO : IsOpen (Q ⁻¹' U) := hU.preimage Q.continuous
  have hDQ : ∀ z ∈ Q ⁻¹' U, DifferentiableAt ℂ (fun z => D (Q z)) z := fun z hz =>
    (hD.differentiableAt (hU.mem_nhds hz)).comp z Q.differentiableAt
  have hΓ : ∀ z ∈ Q ⁻¹' U, DifferentiableAt ℂ Γ z := fun z hz => by
    have h1 : DifferentiableAt ℂ (fun z => ((D (Q z)).comp A).inverse) z :=
      DifferentiableAt.comp z (g := ContinuousLinearMap.inverse)
        ((hA _ hz).contDiffAt_map_inverse.differentiableAt (n := 1) one_ne_zero)
        ((hDQ z hz).clm_comp (differentiableAt_const A))
    exact (h1.clm_apply ((hDQ z hz).clm_apply (by fun_prop))).neg
  have hψ : ∀ z ∈ Q ⁻¹' U, DifferentiableAt ℂ ψ z := fun z hz =>
    DifferentiableAt.add (by fun_prop) (A.differentiableAt.comp z (hΓ z hz))
  have hzero : ∀ z ∈ Q ⁻¹' U, D (Q z) (ψ z) = 0 := fun z hz => by
    have h1 := (hA _ hz).self_apply_inverse (D (Q z) (z - A (Q z)))
    simp only [ψ, Γ, map_add, map_neg]
    rw [← ContinuousLinearMap.comp_apply (D (Q z)) A, h1, add_neg_cancel]
  refine measure_mono_null (t := ψ '' {z | Q z ∈ U ∧
    ((fderiv ℂ ψ z).restrictScalars ℝ).det = 0}) ?_
    (addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (fun z hz => ((hψ z hz.1).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) fun z hz => hz.2)
  rintro c ⟨y, hy, hc, v, hv, hvc⟩
  set z : C := c - A (Q c) + A y
  have hQz : Q z = y := by simp [z, hQA]
  have hψz : ψ z = c := by
    have h1 : Γ z = Q c := (hA y hy).bijective.1 <| by
      have h2 := (hA y hy).self_apply_inverse (D y (z - A y))
      simp only [Γ, hQz, map_neg]
      rw [h2]
      simp [z, hc]
    simp only [ψ, hQz, h1]
    simp [z]
  refine ⟨z, ⟨hQz ▸ hy, LinearMap.det_eq_zero_iff_ker_ne_bot.2 fun h0 => hv ?_⟩, hψz⟩
  -- the derivative of `ψ` kills `A v`
  have hz : z ∈ Q ⁻¹' U := by rwa [mem_preimage, hQz]
  have h1 : HasFDerivAt (fun z => D (Q z) (ψ z)) _ z :=
    (hDQ z hz).hasFDerivAt.clm_apply (hψ z hz).hasFDerivAt
  have h2 := h1.unique ((hasFDerivAt_const (0 : Z) z).congr_of_eventuallyEq
    (eventually_of_mem (hO.mem_nhds hz) hzero))
  have h3 := DFunLike.congr_fun h2 (A v)
  have h4 : fderiv ℂ (fun z => D (Q z)) z (A v) = fderiv ℂ D y v := by
    have h := (hD.differentiableAt (hU.mem_nhds hz)).hasFDerivAt.comp z Q.hasFDerivAt
    rw [show fderiv ℂ (fun z => D (Q z)) z = _ from h.fderiv, ContinuousLinearMap.comp_apply, hQA,
      hQz]
  have h5 : fderiv ℂ ψ z (A v) = A (fderiv ℂ Γ z (A v)) := by
    have h := ((hasFDerivAt_id z).sub (A.hasFDerivAt.comp z Q.hasFDerivAt)).add
      (A.hasFDerivAt.comp z (hΓ z hz).hasFDerivAt)
    rw [show fderiv ℂ ψ z = _ from h.fderiv]
    simp [hQA]
  have h6 : D y (A (fderiv ℂ Γ z (A v))) = 0 := by
    rw [← h5, ← hQz]
    simpa [h4, hψz, hvc] using h3
  have h7 : fderiv ℂ Γ z (A v) = 0 := (hA y hy).bijective.1 (h6.trans (map_zero _).symm)
  have h8 : A v ∈ LinearMap.ker
      (((fderiv ℂ ψ z).restrictScalars ℝ : C →L[ℝ] C) : C →ₗ[ℝ] C) := by
    rw [LinearMap.mem_ker]
    exact h5.trans (by rw [h7, map_zero])
  rw [← hQA v, (Submodule.eq_bot_iff _).1 h0 _ h8, map_zero]

/-- A degenerate critical point in one chart is one in every chart. -/
theorem exists_fderiv_fderiv_eq_zero {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℂ, E) ω V] {F : V → ℂ}
    {e e' : OpenPartialHomeomorph V E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ω V)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ω V) {x : V} (hx : x ∈ e.source)
    (hx' : x ∈ e'.source) (hF : ContDiffAt ℂ 2 (F ∘ e'.symm) (e' x))
    (h0 : fderiv ℂ (F ∘ e'.symm) (e' x) = 0) {v : E} (hv : v ≠ 0)
    (hvw : fderiv ℂ (fderiv ℂ (F ∘ e'.symm)) (e' x) v = 0) :
    fderiv ℂ (F ∘ e.symm) (e x) = 0 ∧
      ∃ u, u ≠ 0 ∧ fderiv ℂ (fderiv ℂ (F ∘ e.symm)) (e x) u = 0 := by
  have hsm : ∀ {e e' : OpenPartialHomeomorph V E}, e ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ω V →
      e' ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ω V → x ∈ e.source → x ∈ e'.source →
      ContDiffAt ℂ ω (e' ∘ e.symm) (e x) := fun {e e'} he he' hx hx' => by
    have h1 := (contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hx))
    have h2 := (contMDiffOn_of_mem_maximalAtlas he').contMDiffAt (e'.open_source.mem_nhds hx')
    exact (ContMDiffAt.comp_of_eq h2 h1 (e.left_inv hx)).contDiffAt
  have hφ := hsm he he' hx hx'
  have hφx : (e' ∘ e.symm) (e x) = e' x := congrArg e' (e.left_inv hx)
  have hev : F ∘ e.symm =ᶠ[𝓝 (e x)] (F ∘ e'.symm) ∘ (e' ∘ e.symm) := by
    have h1 := (e.continuousAt_symm (e.map_source hx)).eventually_mem
      (e'.open_source.mem_nhds (by rwa [e.left_inv hx]))
    filter_upwards [h1] with z hz
    exact congrArg F (e'.left_inv hz).symm
  have hd : fderiv ℂ (F ∘ e.symm) =ᶠ[𝓝 (e x)] fun z =>
      (fderiv ℂ (F ∘ e'.symm) ((e' ∘ e.symm) z)).comp (fderiv ℂ (e' ∘ e.symm) z) := by
    filter_upwards [hev.eventuallyEq_nhds, hφ.eventually (by simp),
      hφ.continuousAt.eventually (hφx.symm ▸ hF.eventually (by simp))] with z h1 h2 h3
    rw [h1.fderiv_eq]
    exact fderiv_comp z (h3.differentiableAt (by simp)) (h2.differentiableAt (by simp))
  refine ⟨by rw [hd.eq_of_nhds, hφx, h0, ContinuousLinearMap.zero_comp], ?_⟩
  -- the change of charts has a right inverse
  have hχ := (hsm he' he hx' hx).differentiableAt (by simp)
  have hinv : ∀ w, fderiv ℂ (e' ∘ e.symm) (e x) (fderiv ℂ (e ∘ e'.symm) (e' x) w) = w := by
    have h1 : (e' ∘ e.symm) ∘ (e ∘ e'.symm) =ᶠ[𝓝 (e' x)] id := by
      have h2 := (e'.continuousAt_symm (e'.map_source hx')).eventually_mem
        (e.open_source.mem_nhds (by rwa [e'.left_inv hx']))
      filter_upwards [h2, e'.open_target.mem_nhds (e'.map_source hx')] with z hz hzt
      simp only [Function.comp_apply, e.left_inv hz, e'.right_inv hzt, id]
    have hχx : (e ∘ e'.symm) (e' x) = e x := congrArg e (e'.left_inv hx')
    have h3 := fderiv_comp (e' x) (g := e' ∘ e.symm) (hχx.symm ▸ hφ.differentiableAt (by simp)) hχ
    rw [h1.fderiv_eq, fderiv_id, hχx] at h3
    exact fun w => (DFunLike.congr_fun h3 w).symm
  refine ⟨fderiv ℂ (e ∘ e'.symm) (e' x) v, fun h => hv (by rw [← hinv v, h, map_zero]), ?_⟩
  have hg : HasFDerivAt (fderiv ℂ (F ∘ e'.symm)) (fderiv ℂ (fderiv ℂ (F ∘ e'.symm)) (e' x))
      ((e' ∘ e.symm) (e x)) := hφx.symm ▸
    ((hF.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt
  have h4 := (hg.comp (e x) (hφ.differentiableAt (by simp)).hasFDerivAt).clm_comp
    ((hφ.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  rw [hd.fderiv_eq]
  refine (DFunLike.congr_fun h4.fderiv _).trans (ContinuousLinearMap.ext fun w => ?_)
  have h5 : fderiv ℂ (F ∘ e'.symm) (e' (e.symm (e x))) = 0 := by rw [e.left_inv hx, h0]
  simp [h5, hinv, hvw]

/-- The combinations of finitely many maps, as a family of linear maps of the coefficients. -/
theorem hasFDerivAt_sum_smulRight {ι Y Z : Type*} [Fintype ι] [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z] {g : ι → Y → Z} {y : Y}
    (hg : ∀ l, DifferentiableAt ℂ (g l) y) :
    HasFDerivAt (fun y => ∑ l, ContinuousLinearMap.smulRight
      (ContinuousLinearMap.proj l : (ι → ℂ) →L[ℂ] ℂ) (g l y))
      (∑ l, (ContinuousLinearMap.smulRightL ℂ (ι → ℂ) Z (ContinuousLinearMap.proj l)).comp
        (fderiv ℂ (g l) y)) y :=
  HasFDerivAt.fun_sum fun l _ => HasFDerivAt.comp y (g := fun z =>
    ContinuousLinearMap.smulRight (ContinuousLinearMap.proj l : (ι → ℂ) →L[ℂ] ℂ) z)
    (ContinuousLinearMap.smulRightL ℂ (ι → ℂ) Z (ContinuousLinearMap.proj l)).hasFDerivAt
    (hg l).hasFDerivAt

/-- Near a point at which two of finitely many maps of `ℂ²` into a plane are independent, almost no
combination has a zero with a singular derivative. -/
theorem exists_volume_degenerate_eq_zero {ι Z : Type*} [Fintype ι] [NormedAddCommGroup Z]
    [NormedSpace ℂ Z] [FiniteDimensional ℂ Z] (hZ : Module.finrank ℂ Z = 2) {g : ι → ℂ × ℂ → Z}
    {U₀ : Set (ℂ × ℂ)} (hU₀ : IsOpen U₀) (hg : ∀ l, DifferentiableOn ℂ (g l) U₀) {y₀ : ℂ × ℂ}
    (hy₀ : y₀ ∈ U₀) {i j : ι} (hij : LinearIndependent ℂ ![g i y₀, g j y₀]) :
    ∃ U ∈ 𝓝 y₀, volume {c : ι → ℂ | ∃ y ∈ U, ∑ l, c l • g l y = 0 ∧
      ∃ v, v ≠ 0 ∧ ∑ l, c l • fderiv ℂ (g l) y v = 0} = 0 := by
  classical
  set D : ℂ × ℂ → (ι → ℂ) →L[ℂ] Z := fun y =>
    ∑ l, ContinuousLinearMap.smulRight (ContinuousLinearMap.proj l : (ι → ℂ) →L[ℂ] ℂ) (g l y)
  have hDa : ∀ y (c : ι → ℂ), D y c = ∑ l, c l • g l y := fun y c => by simp [D]
  have hD : ∀ y ∈ U₀, HasFDerivAt D _ y := fun y hy =>
    hasFDerivAt_sum_smulRight fun l => (hg l).differentiableAt (hU₀.mem_nhds hy)
  have hij' : i ≠ j := by
    rintro rfl
    exact absurd (hij.injective (a₁ := 0) (a₂ := 1) rfl) (by decide)
  set A : ℂ × ℂ →L[ℂ] (ι → ℂ) :=
    (ContinuousLinearMap.single ℂ (fun _ : ι => ℂ) i).comp (ContinuousLinearMap.fst ℂ ℂ ℂ) +
      (ContinuousLinearMap.single ℂ (fun _ : ι => ℂ) j).comp (ContinuousLinearMap.snd ℂ ℂ ℂ)
  set Q : (ι → ℂ) →L[ℂ] ℂ × ℂ := (ContinuousLinearMap.proj i).prod (ContinuousLinearMap.proj j)
  have hQA : ∀ v, Q (A v) = v := fun v => by simp [Q, A, hij', hij'.symm]
  have hDA : ∀ y v, ((D y).comp A) v = v.1 • g i y + v.2 • g j y := fun y v => by
    simp [hDa, A, Pi.single_apply]
  have hinj : Function.Injective ((D y₀).comp A) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    rw [hDA] at hv
    exact Prod.ext_iff.2 (LinearIndependent.pair_iff.1 hij _ _ hv)
  have hinv : ((D y₀).comp A).IsInvertible :=
    ⟨(LinearEquiv.ofInjectiveOfFinrankEq ((D y₀).comp A).toLinearMap hinj
      (by simp [hZ])).toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ => rfl⟩
  set U := U₀ ∩ {y | ((D y).comp A).IsInvertible}
  have hU : IsOpen U := by
    refine ContinuousOn.isOpen_inter_preimage (f := fun y => (D y).comp A) (fun y hy => ?_) hU₀
      ContinuousLinearEquiv.isOpen
    exact ((hD y hy).continuousAt.clm_comp continuousAt_const).continuousWithinAt
  refine ⟨U, hU.mem_nhds ⟨hy₀, hinv⟩, ?_⟩
  refine measure_mono_null ?_ (measure_degenerate_eq_zero volume hU
    (fun y hy => (hD y hy.1).differentiableAt.differentiableWithinAt) hQA fun y hy => hy.2)
  rintro c ⟨y, hy, hc, v, hv, hvc⟩
  refine ⟨y, hy, (hDa y c).trans hc, v, hv, ?_⟩
  rw [(hD y hy.1).fderiv]
  simpa using hvc

/-- **Generic coefficients.**  Let finitely many functions on a complex surface be holomorphic near
a compact set, with two independent differentials at each of its points.  Then arbitrarily small
changes of the coefficients make all critical points of their combination on the compact set
nondegenerate. -/
theorem exists_nondegenerate_combination {V : Type*} [TopologicalSpace V]
    [ChartedSpace (ℂ × ℂ) V] [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V] {ι : Type*} [Fintype ι] {T : ι → V → ℂ}
    {K : Set V} (hK : IsCompact K)
    (hT : ∀ i, ∀ x ∈ K, ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) (T i) y)
    (hspan : ∀ x ∈ K, ∃ i j, LinearIndependent ℂ
      ![mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) (T i) x, mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) (T j) x])
    (c : ι → ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c' : ι → ℂ, ‖c' - c‖ < ε ∧ ∀ x ∈ K,
      mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) (fun y => ∑ i, c' i * T i y) x = 0 →
        ∀ v : ℂ × ℂ, v ≠ 0 → ∃ w : ℂ × ℂ, fderiv ℂ (fderiv ℂ
          ((fun y => ∑ i, c' i * T i y) ∘ (chartAt (ℂ × ℂ) x).symm))
            (chartAt (ℂ × ℂ) x x) v w ≠ 0 := by
  set F : (ι → ℂ) → V → ℂ := fun c y => ∑ i, c i * T i y
  set P : (ι → ℂ) → V → Prop := fun c x => mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) (F c) x = 0 ∧
    ∃ v, v ≠ 0 ∧ fderiv ℂ (fderiv ℂ (F c ∘ (chartAt (ℂ × ℂ) x).symm)) (chartAt (ℂ × ℂ) x x) v = 0
  have hnull : volume {c | ∃ x ∈ K, P c x} = 0 := by
    refine hK.induction_on (p := fun s => volume {c | ∃ x ∈ s, P c x} = 0) (by simp)
      (fun s t hst ht => measure_mono_null ?_ ht)
      (fun s t hs ht => measure_mono_null ?_ (measure_union_null hs ht)) fun x₀ hx₀ => ?_
    · exact fun c ⟨x, hx, h⟩ => ⟨x, hst hx, h⟩
    · rintro c ⟨x, hx | hx, h⟩
      exacts [Or.inl ⟨x, hx, h⟩, Or.inr ⟨x, hx, h⟩]
    obtain ⟨i, j, hij⟩ := hspan x₀ hx₀
    obtain ⟨N, hNT, hN, hx₀N⟩ := eventually_nhds_iff.1 (eventually_all.2 fun i => hT i x₀ hx₀)
    have hmf : ∀ {G : V → ℂ} {x : V}, MDifferentiableAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) G x →
        mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) G x =
          fderiv ℂ (G ∘ (chartAt (ℂ × ℂ) x).symm) (chartAt (ℂ × ℂ) x x) := fun h => by
      rw [h.mfderiv, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
      rfl
    have hTs : ∀ i, ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) ω (T i) N := fun i =>
      StableMappingClass.Moduli.contMDiffOn_omega_of_mdifferentiableOn hN fun y hy =>
        (hNT y hy i).mdifferentiableWithinAt
    have hFs : ∀ c, ContMDiffOn 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) ω (F c) N := fun c =>
      contMDiffOn_finsetSum fun i _ => ContMDiff.comp_contMDiffOn (g := fun z => c i * z)
        (contDiff_const.mul contDiff_id).contMDiff (hTs i)
    set e := chartAt (ℂ × ℂ) x₀
    set U₀ := e.target ∩ e.symm ⁻¹' N
    have hU₀ : IsOpen U₀ := e.isOpen_inter_preimage_symm hN
    have hy₀ : e x₀ ∈ U₀ := ⟨e.map_source (mem_chart_source _ x₀), by
      rwa [mem_preimage, e.left_inv (mem_chart_source _ x₀)]⟩
    have hf : ∀ i, ContDiffOn ℂ ω (T i ∘ e.symm) U₀ := fun i => contMDiffOn_iff_contDiffOn.1
      ((hTs i).comp ((contMDiffOn_chart_symm (x := x₀)).mono inter_subset_left) fun y hy => hy.2)
    have hfd : ∀ i, DifferentiableOn ℂ (fderiv ℂ (T i ∘ e.symm)) U₀ := fun i =>
      ((hf i).fderiv_of_isOpen hU₀ (m := 1) (by simp)).differentiableOn one_ne_zero
    obtain ⟨U, hU, hnull⟩ := exists_volume_degenerate_eq_zero (i := i) (j := j)
      (g := fun l => fderiv ℂ (T l ∘ e.symm)) ((LinearMap.toContinuousLinearMap (𝕜 := ℂ)
        (E := ℂ × ℂ) (F' := ℂ)).finrank_eq.symm.trans (by simp)) hU₀ hfd hy₀ (by
        rw [hmf (hNT x₀ hx₀N i), hmf (hNT x₀ hx₀N j)] at hij
        exact hij)
    refine ⟨e.source ∩ e ⁻¹' (U ∩ U₀), mem_nhdsWithin_of_mem_nhds (inter_mem
      (e.open_source.mem_nhds (mem_chart_source _ x₀)) ((e.continuousAt (mem_chart_source _
        x₀)).preimage_mem_nhds (inter_mem hU (hU₀.mem_nhds hy₀)))), measure_mono_null ?_ hnull⟩
    rintro c ⟨x, ⟨hxe, hxU, hxU₀⟩, h0, v, hv, hvc⟩
    have hxN : x ∈ N := e.left_inv hxe ▸ hxU₀.2
    have hFc := (hFs c).contMDiffAt (hN.mem_nhds hxN)
    have hFx : ContDiffAt ℂ ω (F c ∘ (chartAt (ℂ × ℂ) x).symm) (chartAt (ℂ × ℂ) x x) :=
      (ContMDiffAt.comp_of_eq hFc ((contMDiffOn_chart_symm (x := x)).contMDiffAt
        ((chartAt (ℂ × ℂ) x).open_target.mem_nhds (mem_chart_target _ x)))
          ((chartAt (ℂ × ℂ) x).left_inv (mem_chart_source _ x))).contDiffAt
    obtain ⟨h1, u, hu, h2⟩ := exists_fderiv_fderiv_eq_zero
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ × ℂ)) (n := ω) x₀)
      (IsManifold.chart_mem_maximalAtlas x) hxe (mem_chart_source _ x) (F := F c)
      (hFx.of_le le_top) ((hmf (hFc.mdifferentiableAt (by simp))).symm.trans h0) hv hvc
    have hsum : ∀ z ∈ U₀, fderiv ℂ (F c ∘ e.symm) z = ∑ l, c l • fderiv ℂ (T l ∘ e.symm) z :=
      fun z hz => (HasFDerivAt.fun_sum fun l _ => ((((hf l).differentiableOn
        (by simp)).differentiableAt (hU₀.mem_nhds hz)).hasFDerivAt.const_mul (c l))).fderiv
    refine ⟨e x, hxU, (hsum _ hxU₀).symm.trans h1, u, hu, ?_⟩
    have hev : fderiv ℂ (F c ∘ e.symm) =ᶠ[𝓝 (e x)] fun z =>
        ∑ l, c l • fderiv ℂ (T l ∘ e.symm) z := eventually_of_mem (hU₀.mem_nhds hxU₀) hsum
    rw [hev.fderiv_eq] at h2
    have h3 : HasFDerivAt (fun z => ∑ l, c l • fderiv ℂ (T l ∘ e.symm) z)
        (∑ l, c l • fderiv ℂ (fderiv ℂ (T l ∘ e.symm)) (e x)) (e x) :=
      HasFDerivAt.fun_sum fun l _ =>
        ((hfd l).differentiableAt (hU₀.mem_nhds hxU₀)).hasFDerivAt.const_smul (c l)
    rw [h3.fderiv] at h2
    simpa using h2
  obtain ⟨c', hc', hP⟩ := Set.not_subset.1 fun h : Metric.ball c ε ⊆ {c | ∃ x ∈ K, P c x} =>
    (Metric.measure_ball_pos volume c hε).ne' (measure_mono_null h hnull)
  refine ⟨c', mem_ball_iff_norm.1 hc', fun x hx h0 v hv => ?_⟩
  by_contra! hw
  exact hP ⟨x, hx, h0, v, hv, ContinuousLinearMap.ext hw⟩

end FurtherProofs.ContactClass
