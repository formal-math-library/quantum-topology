/-
The derivative of the equations over a family of cobordisms in the parameter.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.GaugeRange
import Canon.Lemmas.FurtherProofs.SingularCobordism.TranslatedEquation
import Canon.Lemmas.FurtherProofs.SingularSigns.StaticContraction
import Canon.Lemmas.FurtherProofs.SingularSigns.VariedTerms

/-!
# The equations over translated pieces

Over a family of cobordisms whose pieces are translated against each other, the equations at a
solution which is carried along change with the parameter.  Over the orbifold of one of the
cobordisms the pieces stand still, and the metrics and the times of the perturbations change.  The
two derivatives agree up to a translation of the solution in the time.

## Main results

* `FurtherProofs.Orbifold.IsFamilyReading.hasDerivAt_equation`: the self-dual part of the
  curvature.
* `FurtherProofs.Orbifold.IsFamilyReading.exists_hasDerivAt`: **the equations.**
-/

open scoped Manifold ContDiff Quaternion Topology
open SingularInstanton TranslationFamily Set MeasureTheory Filter
open FurtherProofs.InstantonKnot (readPath readValue scalarPart scalarPart_apply valueSymbol)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {R : Gram4} {r : X → ℝ × ℍ[ℝ]}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {n : ℕ} {K : Finset (Fin n)}
  {W : (Fin n → ℝ) → ℝ → Set ℍ[ℝ]} {G : (Fin n → ℝ) → Gram4} {A₀ : (Fin n → ℝ) → PairPath}
  {P : (Fin n → ℝ) → ℝ → Form → Form} {χ : Fin n → ℍ[ℝ] → ℝ} {τ : parameterSpace K}
  {e : parameterSpace K ≃L[ℝ] Λ} {Q : Family F Λ} {θ : Λ → X → ℝ}

namespace IsFamilyReading

variable (h : IsCobordism (W τ) (G τ) (A₀ τ) R F r) (hQ : IsFamilyReading W G P χ τ r e Q θ)
  {a : X → FormSpace} {A : PairPath} (v : parameterSpace K) {γ : X → ℝ}
  (hγ : IsSmoothFunction I γ)
  (hγ' : ∀ x, γ x = fderiv ℝ (fun l => θ l x) (e τ) (e v) - displacement χ v (r x).2)
include h hQ hγ hγ'

/-- Where the time over the orbifold moves along with the pieces, nothing changes. -/
private theorem eq_zero_of_moves (ha : F.IsConnection a) {x : X} (hx : (r x).2 ∈ W τ (r x).1)
    (hx' : ∀ᶠ z : parameterSpace K × X in 𝓝 (τ, x), θ (e z.1) z.2 =
      (r z.2).1 + displacement χ (z.1 - τ : parameterSpace K) (r z.2).2 ∧
        ∀ i, χ i (r z.2).2 = χ i (r x).2) :
    HasDerivAt (fun s : ℝ => F.theory.equation (Q.metric (e τ + s • e v)) a x) 0 0 ∧ γ x = 0 ∧
      F.deformation a (fun x => γ x • F.contraction (fun x => (r x).1) a x) x = 0 ∧
        ∀ l, frameDeriv l (displacement χ v) (r x).2 = 0 := by
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hx'
  have hr : IsSmoothFunction I fun x => (r x).1 :=
    (ContinuousLinearMap.fst ℝ ℝ ℍ[ℝ]).contMDiff.comp h.isReading.contMDiff
  have h1 : Tendsto (fun s : ℝ => τ + s • v) (𝓝 0) (𝓝 τ) :=
    (Continuous.tendsto (by fun_prop) 0).trans_eq (by simp)
  have h2 : ∀ᶠ s : ℝ in 𝓝 0, ∀ y ∈ V, θ (e τ + s • e v) y =
      (r y).1 + s * displacement χ v (r x).2 := by
    filter_upwards [h1 hU] with s hs y hy
    obtain ⟨h3, h4⟩ := hUV (mk_mem_prod hs hy)
    rw [← map_smul, ← map_add, h3]
    simp [displacement, h4, Finset.mul_sum, mul_assoc]
  have h3 : γ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hV] with y hy
    have h4 := (hQ.contMDiff.comp (contMDiff_id.prodMk (contMDiff_const (c := lift y)))).contDiff
    have h5 : DifferentiableAt ℝ (fun l => θ l y) (e τ) := by
      simpa [Function.comp_def, proj_lift] using h4.differentiable (by simp) (e τ)
    have h6 : HasDerivAt (fun s : ℝ => e τ + s • e v) (e v) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (e v)).const_add (e τ)
    have h7 := (h5.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h6 (by simp)).unique
      ((((hasDerivAt_id (0 : ℝ)).mul_const (displacement χ v (r x).2)).const_add
        (r y).1).congr_of_eventuallyEq (h2.mono fun s hs => hs y hy))
    rw [hγ', h7, displacement, displacement]
    simp [(hUV (mk_mem_prod (mem_of_mem_nhds hU) hy)).2]
  refine ⟨(hasDerivAt_const (0 : ℝ)
    (F.theory.equation (Q.metric (e τ)) a x)).congr_of_eventuallyEq ?_, h3.self_of_nhds, ?_,
      fun l => ?_⟩
  · have h4 : Tendsto (fun s : ℝ => e τ + s • e v) (𝓝 0) (𝓝 (e τ)) :=
      (Continuous.tendsto (by fun_prop) 0).trans_eq (by simp)
    filter_upwards [h4.eventually hQ.isClock, h2] with s hs hs'
    refine QuaternionBundle.equation_congr (ha.1.isSmoothAt x) ?_
    rw [hQ.metric_eq_one, hs.toFun_eq_one (mem_univ x) fun i => ?_]
    rw [T.frameDeriv_congr i (eventually_of_mem hV hs'), T.frameDeriv_fun_add i
      (hr.isDiffFunctionAt x) ((isSmoothFunction_const _).isDiffFunctionAt x),
      T.frameDeriv_fun_const, add_zero]
  · rw [QuaternionBundle.deformation_smul a hγ ((ha.contraction hr).1.isDiffAt x),
      h3.self_of_nhds, zero_smul, zero_add]
    exact Finset.sum_eq_zero fun k _ => by
      rw [T.frameDeriv_congr k h3, T.frameDeriv_fun_const, zero_smul]
  · have h4 := h.eventually_exists_eq hx (p := fun y => ∀ i, χ i (r y).2 = χ i (r x).2)
      (eventually_of_mem hV fun y hy => (hUV (mk_mem_prod (mem_of_mem_nhds hU) hy)).2)
    obtain ⟨O, hO, hO', hxO⟩ := eventually_nhds_iff.1
      ((Continuous.prodMk_right (r x).1).continuousAt.eventually h4)
    refine (frameDeriv_congr_of_eqOn hO' rfl l (f' := fun _ => displacement χ v (r x).2)
      (fun q hq => ?_) ⟨hxO, mem_sphere_zero_iff_norm.2 (h.norm_eq_one x)⟩).trans
        (frameDeriv_const ..)
    obtain ⟨-, y, h5, h6⟩ := hO q hq.1 (mem_sphere_zero_iff_norm.1 hq.2)
    simp only [h5] at h6
    simp [displacement, h6]

variable (hA : ∀ x, (r x).2 ∈ W τ (r x).1 → a x = readPath R r (A - A₀ τ) x)
include hA

/-- **The self-dual part of the curvature.**  When the pieces are translated, it changes over the
cobordism and over the orbifold in the same way, up to a translation of the connection in the
time. -/
theorem hasDerivAt_equation (ha : F.IsConnection a) :
    ∀ᵐ x ∂T.volume, (r x).2 ∈ W τ (r x).1 ∧ ∃ w,
      HasDerivAt (fun s : ℝ => F.theory.equation (Q.metric (e τ + s • e v)) a x) w 0 ∧
      ∀ i : Fin 3, (w + F.deformation a
          (fun x => γ x • F.contraction (fun x => (r x).1) a x) x) i.succ =
        readValue R r (fun t => (0, fun k q =>
          starElectric (G τ t q) 0 (fun l => frameDeriv (l + 2) (displacement χ v) q •
            curvatureElectric A t (l + 1) q - frameDeriv (l + 1) (displacement χ v) q •
              curvatureElectric A t (l + 2) q) k +
          γ x • (deriv (fun s => selfDualPart (G τ) (curvatureElectric A)
            (fun r => curvatureForm (A r).2) s k q) t + ⁅(A t).1 q, selfDualPart (G τ)
              (curvatureElectric A) (fun r => curvatureForm (A r).2) t k q⁆))) x i.succ := by
  filter_upwards [h.ae_mem, hQ.ae_moves_or_static] with x hx hx'
  refine ⟨hx, ?_⟩
  rcases hx' with hx' | ⟨g, hg⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hQ.eq_zero_of_moves h v hγ hγ' ha hx hx'
    exact ⟨0, h1, fun i => by simp [h2, h3, h4, readValue, starElectric]⟩
  obtain ⟨h1, h2, h3, h4⟩ := h.apply_of_productGram hx (hg.self_of_nhds hx)
  have h5 : ∑ i, T.frameDeriv i (fun x => (r x).1) x ^ 2 = 1 := by
    simp [h.frameDeriv_time hx, Fin.sum_univ_succ (n := 3), h1, h2]
  refine ⟨_, MetricFrame.hasDerivAt_equation_of_isClock hQ.contMDiff (funext hQ.time_eq) hQ.isClock
    ha (e v) h5 rfl, fun i => ?_⟩
  have h6 : (fun y => fderiv ℝ (fun l => θ l y) (e τ) (e v)) =
      fun y => γ y + displacement χ v (r y).2 := funext fun y => by rw [hγ', sub_add_cancel]
  rw [h6]
  set w := ∑ k, T.frameDeriv k (fun y => γ y + displacement χ v (r y).2) x •
    valueSymbol ℍ[ℝ] k (F.contraction (fun y => (r y).1) a x)
  set D := F.deformation a (fun x => γ x • F.contraction (fun x => (r x).1) a x) x
  have h7 : (scalarPart w - w + D) i.succ = (D - w) i.succ := by
    rw [PiLp.add_apply, PiLp.sub_apply, PiLp.sub_apply, scalarPart_apply]
    exact (congrArg (· + _) (zero_sub _)).trans (neg_add_eq_sub _ _)
  rw [h7, h.deformation_sub_apply_succ hx ha hA hg
    (SingularCobordism.smoothOn_displacement hQ.isTrivialisation.1 v) hγ i]
  refine congrArg (R (r x).1 (r x).2 0 0 • ·) (Finset.sum_congr rfl fun k _ =>
    congrArg _ (congrArg (· + _) ?_))
  rw [hg.self_of_nhds hx]
  exact (EndFraming.starElectric_productGram_apply h3 h4 0 (fun l q =>
    frameDeriv (l + 2) (displacement χ v) q • curvatureElectric A (r x).1 (l + 1) q -
      frameDeriv (l + 1) (displacement χ v) q • curvatureElectric A (r x).1 (l + 2) q) k).symm

/-- **The equations at a solution.**  When the pieces are translated, they change over the cobordism
and over the orbifold in the same way, up to the linearised equations at a translation of the
solution in the time. -/
theorem exists_hasDerivAt (ha : (Q.problem fun _ _ => ()).IsSolution (e τ, a)) :
    (∀ t k, ∀ y ∈ W τ t, DifferentiableAt ℝ (familyEquation K G P χ τ A t k y) 0) ∧
    ∀ᵐ x ∂T.volume, ∃ w₁ w₂,
      HasDerivAt (fun s : ℝ => (Q.problem fun _ _ => ()).equation (e τ + s • e v, a) x) w₁ 0 ∧
      HasDerivAt (fun s : ℝ => Q.term (e τ)
        (a + s • fun x => γ x • F.contraction (fun x => (r x).1) a x) x) w₂ 0 ∧
      ∀ i : Fin 3, (w₁ + (F.deformation a
          (fun x => γ x • F.contraction (fun x => (r x).1) a x) x + w₂)) i.succ =
        readValue R r (variationField K W G P χ τ A v) x i.succ := by
  have ha' := ha.isField.1
  have h1 {x : X} (hx : (r x).2 ∈ W τ (r x).1) (k : Fin 3) :=
    SingularCobordism.fderiv_familyEquation hQ.isTrivialisation.1 (h.norm_eq_one x)
      (hQ.metric_translate hx) ((hQ.hasDerivAt_term h ha' hA v hγ hγ' hx).1 k)
  refine ⟨fun t k y hy => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := h.mem_range hy
    have h2 := (h1 (x := x) (by rwa [hx]) k).1
    rwa [hx] at h2
  obtain ⟨S, -, hS, -⟩ := Q.exists_perturbation (e τ)
  have h2 := Family.isSolution_of_metric_eq_one hQ.metric_eq_one hS ha
  rw [h.isSolution_iff ha' hA (h.isSmoothOver_of_readPath ha' hA) (hS ▸ hQ.isPathTermOf h)
    (S.isSmooth ha')] at h2
  filter_upwards [hQ.hasDerivAt_equation h v hγ hγ' hA ha'] with x ⟨hx, w, hw, hw'⟩
  obtain ⟨-, w₁, w₂, h3, h4, h5⟩ := hQ.hasDerivAt_term h ha' hA v hγ hγ' hx
  refine ⟨w + w₁, w₂, hw.add h3, h4, fun i => ?_⟩
  set D := F.deformation a (fun x => γ x • F.contraction (fun x => (r x).1) a x) x
  set Φ := selfDualPart (G τ) (curvatureElectric A) fun r => curvatureForm (A r).2
  have h6 : ∀ᶠ s in 𝓝 (r x).1, (r x).2 ∈ W τ s := by
    filter_upwards [(Continuous.prodMk_left (r x).2).continuousAt.eventually
      (h.eventually_exists_eq hx (p := fun _ => True) (.of_forall fun _ => trivial))] with s hs
      using (hs (h.norm_eq_one x)).1
  have h7 (k : Fin 3) : (fun s => P τ s (A s).2 k (r x).2) =ᶠ[𝓝 (r x).1]
      fun s => -Φ s k (r x).2 := by
    filter_upwards [h6] with s hs using eq_neg_of_add_eq_zero_right (h2 s k _ hs)
  have h8 (k : Fin 3) : (variationField K W G P χ τ A v (r x).1).2 k (r x).2 = _ :=
    (indicator_of_mem hx _).trans ((h1 hx k).2 v)
  have h9 : (w + w₁ + (D + w₂)) i.succ = (w + D) i.succ + (w₁ + w₂) i.succ := by
    simp only [PiLp.add_apply]
    abel
  rw [h9, hw', h5]
  simp only [readValue, PiLp.add_apply, PiLp.smul_apply, Fin.cons_succ, h8, (h7 _).deriv_eq,
    (h7 _).self_of_nhds, deriv.fun_neg, Ring.lie_def, mul_neg, neg_mul, Fin.sum_univ_three]
  module

end IsFamilyReading

end FurtherProofs.Orbifold
