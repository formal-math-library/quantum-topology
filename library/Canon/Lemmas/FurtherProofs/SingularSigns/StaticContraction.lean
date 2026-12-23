/-
The linearised equations on multiples of the curvature over a cobordism, contracted with the time.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.PathForm
import Canon.Lemmas.FurtherProofs.SingularCobordism.StaticCurvature
import Canon.Lemmas.FurtherProofs.SingularSigns.BordismLinearised
import Canon.Lemmas.FurtherProofs.SingularSigns.PieceSpeed

/-!
# The contracted curvature over a static part of a cobordism

Over a part of a cobordism where the metric is that of a product and does not depend on the time,
the contraction of the curvature with the time is the electric part of the curvature over the
complement of the surface and the sheet.

## Main results

* `FurtherProofs.Orbifold.IsCobordism.deformation_apply_succ`: the deformation operator at a point
  of the complement.
* `FurtherProofs.Orbifold.IsCobordism.contraction_eq_readPath`: the contraction.
* `FurtherProofs.Orbifold.IsCobordism.deformation_sub_apply_succ`: the deformation operator on
  multiples of the contraction.
-/

open scoped Manifold ContDiff Matrix Quaternion Topology
open SingularInstanton Set MeasureTheory Filter
open FurtherProofs.InstantonKnot (IsSmoothOver component readPath readValue valueSymbol)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- The covariant exterior derivative of a one-form only depends on its values near the point. -/
private theorem covCurl_congr {A u u' : PairPath} {t : ℝ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1)
    (e : ∀ᶠ q : ℝ × ℍ[ℝ] in 𝓝 (t, x), ‖q.2‖ = 1 →
      ∀ ν, component u ν q.1 q.2 = component u' ν q.1 q.2) (k : Fin 3) :
    electric A u t k x = electric A u' t k x ∧
      covCurl (A t).2 (u t).2 k x = covCurl (A t).2 (u' t).2 k x := by
  have h1 : (fun s => (u s).2 k x) =ᶠ[𝓝 t] fun s => (u' s).2 k x := by
    filter_upwards [(Continuous.prodMk_left x).continuousAt.eventually e] with s hs
      using hs hx k.succ
  obtain ⟨O, hO, hO', hxO⟩ := eventually_nhds_iff.1
    ((Continuous.prodMk_right t).continuousAt.eventually e)
  have h2 (ν : Fin 4) (a : Fin 3) :
      frameDeriv a (component u ν t) x = frameDeriv a (component u' ν t) x :=
    frameDeriv_congr_of_eqOn hO' rfl a (fun y hy => hO y hy.1 (mem_sphere_zero_iff_norm.1 hy.2) ν)
      ⟨hxO, mem_sphere_zero_iff_norm.2 hx⟩
  have h3 (ν : Fin 4) : component u ν t x = component u' ν t x := hO x hxO hx ν
  have h4 (a b : Fin 3) : frameDeriv a ((u t).2 b) x = frameDeriv a ((u' t).2 b) x := h2 b.succ a
  have h5 (a : Fin 3) : frameDeriv a (u t).1 x = frameDeriv a (u' t).1 x := h2 0 a
  have h6 (a : Fin 3) : (u t).2 a x = (u' t).2 a x := h3 a.succ
  have h7 : (u t).1 x = (u' t).1 x := h3 0
  constructor
  · rw [electric, electric, h1.deriv_eq, SingularInstanton.covDeriv, SingularInstanton.covDeriv,
      h5, h6, h7]
  · rw [covCurl, covCurl, h4, h4, h6, h6, h6]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 4}
  {F : QuaternionBundle T} {W : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]}

namespace IsCobordism

variable (h : IsCobordism W G A₀ R F r)
include h

section Frame

variable {x : X} (hx : (r x).2 ∈ W (r x).1)
include hx

/-- The derivatives of the time along the frame. -/
theorem frameDeriv_time (k : Fin 4) :
    T.frameDeriv k (fun x => (r x).1) x = R (r x).1 (r x).2 k 0 := by
  have h0 : IsSmoothFunction I r := h.isReading.contMDiff
  refine (T.frameDeriv_clm_apply k (.fst ℝ ℝ ℍ[ℝ]) (h0.isDiffFunctionAt x)).trans ?_
  have h2 := h.isReading.mfderiv_frame (y := lift x) k (by rwa [Function.comp_apply, proj_lift])
  refine (congrArg Prod.fst h2).trans ?_
  simp only [Function.comp_apply, proj_lift]

/-- Over a product the frame consists of the time and of the frame of the slice. -/
theorem apply_of_productGram {g : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : G (r x).1 (r x).2 = productGram g) : R (r x).1 (r x).2 0 0 ^ 2 = 1 ∧
      (∀ i : Fin 3, R (r x).1 (r x).2 i.succ 0 = 0) ∧ g.IsSymm ∧ 0 < g.det := by
  have h1 := h.isReading.mul_mul_transpose hx
  have h3 := fun a => h.isReading.apply_zero_succ (t := (r x).1) a hx
  simp only [hg] at h1 h3
  set M := R (r x).1 (r x).2
  have h4 : M 0 0 ^ 2 = 1 := by
    have h4 := congrFun₂ h1 0 0
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, h3, productGram, sq] using h4
  have h5 : M 0 0 ≠ 0 := fun h5 => by simp [h5] at h4
  have h6 (i : Fin 3) : M i.succ 0 = 0 := by
    have h6 := congrFun₂ h1 i.succ 0
    simpa [Matrix.mul_apply, Fin.sum_univ_succ, h3, productGram, h5] using h6
  set B : Matrix (Fin 3) (Fin 3) ℝ := fun i a => M i.succ a.succ
  have h7 : B * (g * Bᵀ) = 1 := by
    ext i j
    have h7 := congrFun₂ h1 i.succ j.succ
    rw [show (1 : Matrix (Fin 3) (Fin 3) ℝ) i j = (1 : Matrix (Fin 4) (Fin 4) ℝ) i.succ j.succ by
      simp [Matrix.one_apply], ← h7, ← Matrix.mul_assoc]
    simp [Matrix.mul_apply, Fin.sum_univ_succ (n := 3), productGram, h6]
    rfl
  have h8 := Matrix.isUnit_det_of_right_inverse h7
  have h9 : g = B⁻¹ * B⁻¹ᵀ := by
    rw [← one_mul B⁻¹ᵀ, ← h7, Matrix.transpose_nonsing_inv, Matrix.mul_assoc B,
      Matrix.nonsing_inv_mul_cancel_left _ _ h8,
      Matrix.mul_nonsing_inv_cancel_right _ _ (B.isUnit_det_transpose h8)]
  refine ⟨h4, h6, ?_, ?_⟩
  · rw [Matrix.IsSymm, h9, Matrix.transpose_mul, Matrix.transpose_transpose]
  · rw [h9, Matrix.det_mul, Matrix.det_transpose]
    exact mul_self_pos.2 (B.isUnit_nonsing_inv_det h8).ne_zero

end Frame

variable [I.Boundaryless] {A φ : PairPath} {a z : X → FormSpace}

/-- One-forms over the complement which are smooth over the orbifold are smooth. -/
theorem isSmoothOver_of_readPath (hz : F.IsConnection z)
    (e : ∀ y, (r y).2 ∈ W (r y).1 → z y = readPath R r φ y) (μ : Fin 4) :
    IsSmoothOver W (component φ μ) := by
  have h1 := h.isSmoothSection_ofPath hz
  have h2 (ν : Fin 4) : IsSmoothOver W (component (ofPath W R r z) ν) := ν.cases h1.1 h1.2.1
  refine (h2 μ).congr fun q hq => ?_
  obtain ⟨y, hy⟩ := h.mem_range hq
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 hy
  have hy' : (r y).2 ∈ W (r y).1 := by rwa [h3, h4]
  have h5 := h.component_eq hy' ((e y hy').symm.trans (h.readPath_ofPath hy').symm) μ
  rwa [h3, h4] at h5

/-- The connection over the complement is smooth. -/
theorem isSmoothOver_connection (ha : F.IsConnection a)
    (hA : ∀ y, (r y).2 ∈ W (r y).1 → a y = readPath R r (A - A₀) y) (μ : Fin 4) :
    IsSmoothOver W (component A μ) := by
  refine (ContDiffOn.add (h.isSmoothOver μ) (h.isSmoothOver_of_readPath ha hA μ)).congr
    fun q _ => ?_
  have h1 := InstantonKnot.component_add A₀ (A - A₀) μ q.1 (‖q.2‖⁻¹ • q.2)
  rwa [add_sub_cancel] at h1

variable {x : X} (hx : (r x).2 ∈ W (r x).1)
include hx

/-- Points of the sphere near a point of the complement are points of the orbifold near it. -/
theorem eventually_exists_eq {p : X → Prop} (hp : ∀ᶠ y in 𝓝 x, p y) :
    ∀ᶠ q : ℝ × ℍ[ℝ] in 𝓝 (r x), ‖q.2‖ = 1 → q.2 ∈ W q.1 ∧ ∃ y, r y = q ∧ p y := by
  have h1 : ∀ᶠ q : ℝ × ℍ[ℝ] in 𝓝 (r x), ‖q.2‖⁻¹ • q.2 ∈ W q.1 :=
    h.isReading.isOpen.mem_nhds (by simpa [h.norm_eq_one] using hx)
  filter_upwards [h1, eventually_comap.1 (h.comap_nhds_le hx hp)] with q h2 h3 hq
  rw [hq, inv_one, one_smul] at h2
  obtain ⟨y, hy⟩ := h.mem_range h2
  exact ⟨h2, y, hy, h3 y hy⟩

/-- **The deformation operator** at a point of the complement only depends on the one-form near this
point. -/
theorem deformation_apply_succ (hz : F.IsConnection z)
    (e : ∀ᶠ y in 𝓝 x, (r y).2 ∈ W (r y).1 → z y = readPath R r φ y)
    (hA : a x = readPath R r (A - A₀) x) (i : Fin 3) :
    F.deformation a z x i.succ = readValue R r (fun t => (0,
      selfDualPart G (electric A φ) (fun s => covCurl (A s).2 (φ s).2) t)) x i.succ := by
  have h1 := h.isSmoothSection_ofPath hz
  have h2 := h.deformation_eq_readValue (A := A) (φ := ofPath W R r z)
    (Fin.cases h1.1 h1.2.1) hz.1 (fun y hy => (h.readPath_ofPath hy).symm) hx hA
  have h3 : ∀ᶠ q : ℝ × ℍ[ℝ] in 𝓝 ((r x).1, (r x).2), ‖q.2‖ = 1 →
      ∀ ν, component (ofPath W R r z) ν q.1 q.2 = component φ ν q.1 q.2 := by
    filter_upwards [h.eventually_exists_eq hx e] with q hq hq' ν
    obtain ⟨h4, y, rfl, h5⟩ := hq hq'
    exact h.component_eq h4 ((h.readPath_ofPath h4).trans (h5 h4)) ν
  have h4 := covCurl_congr (A := A) (h.norm_eq_one x) h3
  rw [h2]
  simp only [readValue, selfDualPart, h4]
  rfl

variable (ha : F.IsConnection a)
  (hA : ∀ y, (r y).2 ∈ W (r y).1 → a y = readPath R r (A - A₀) y)
include ha hA

/-- **The contraction with the time** where the metric is that of a product. -/
theorem contraction_eq_readPath {g : Matrix (Fin 3) (Fin 3) ℝ}
    (hg : G (r x).1 (r x).2 = productGram g) : F.contraction (fun y => (r y).1) a x =
      readPath R r (fun t => (0, curvatureElectric A t)) x := by
  obtain ⟨h1, h2, -⟩ := h.apply_of_productGram hx hg
  have hx' : (r (proj (lift x : Cover I X))).2 ∈ W (r (proj (lift x : Cover I X))).1 := by
    rwa [proj_lift]
  have h3 : a ∘ proj =ᶠ[𝓝 (lift x : Cover I X)] readPath R (r ∘ proj) (A - A₀) := by
    filter_upwards [h.isThin_complement.isClosed.isOpen_compl.mem_nhds (not_not.2 hx')] with z hz
      using hA _ (not_not.1 hz)
  have h4 (i : Fin 4) := h.isReading.curvature_readPath h.isSmoothOver
    (h.isSmoothOver_of_readPath ha hA) hx' 0 i
  have h5 (i : Fin 4) : F.curvature a 0 i x = R (r x).1 (r x).2 0 0 •
      ∑ k : Fin 3, R (r x).1 (r x).2 i k.succ • curvatureElectric A (r x).1 k (r x).2 := by
    have h5 := QuaternionBundle.curvature_proj (ha.1.isDiffAt (proj (lift x : Cover I X))) 0 i
    rw [InstantonKnot.QuaternionBundle.curvature_congr h3, h4] at h5
    simp only [proj_lift, Function.comp_apply, add_sub_cancel] at h5
    rw [← h5, InstantonKnot.twoForm]
    simp [h.isReading.apply_zero_succ _ hx, Finset.smul_sum, mul_smul]
  refine PiLp.ext fun i => ?_
  simp only [QuaternionBundle.contraction, h.frameDeriv_time hx, Fin.sum_univ_succ (n := 3), h2,
    zero_smul, Finset.sum_const_zero, add_zero]
  refine (congrArg (R (r x).1 (r x).2 0 0 • ·) (h5 i)).trans ?_
  rw [smul_smul, ← sq, h1, one_smul]
  simp [readPath, Fin.sum_univ_succ (n := 3), component]

/-- **The deformation operator on multiples of the contraction** where the metric does not depend on
the time. -/
theorem deformation_smul_contraction [MeasurableSpace X] [BorelSpace X] {g : Gram}
    (hg : ∀ᶠ y in 𝓝 x, (r y).2 ∈ W (r y).1 → G (r y).1 (r y).2 = productGram (g (r y).2))
    {f : ℍ[ℝ] → ℝ} (hf : SmoothOn f (Metric.sphere 0 1)) (i : Fin 3) :
    F.deformation a (fun y => f (r y).2 • F.contraction (fun y => (r y).1) a y) x i.succ =
      readValue R r (fun t => (0, fun k q =>
        starTwo g (fun l y => frameDeriv (l + 1) f y • curvatureElectric A t (l + 2) y -
          frameDeriv (l + 2) f y • curvatureElectric A t (l + 1) y) k q +
        f q • (deriv (fun s => selfDualPart G (curvatureElectric A)
          (fun r => curvatureForm (A r).2) s k q) t + ⁅(A t).1 q, selfDualPart G
            (curvatureElectric A) (fun r => curvatureForm (A r).2) t k q⁆))) x i.succ := by
  have hr : IsSmoothFunction I fun x => (r x).1 :=
    (ContinuousLinearMap.fst ℝ ℝ ℍ[ℝ]).contMDiff.comp h.isReading.contMDiff
  have hZ : F.IsConnection fun y => f (r y).2 • F.contraction (fun x => (r x).1) a y :=
    ⟨(ha.contraction hr).1.smul (h.isSmoothFunction_comp hf), fun x i =>
      InstantonKnot.imaginary.smul_mem _ ((ha.contraction hr).2 x i)⟩
  have h1 := h.deformation_apply_succ (A := A)
    (φ := fun t => (0, fun l y => f y • curvatureElectric A t l y)) hx hZ
    (hg.mono fun y hy hy' => ?_) (hA x hx) i
  · rw [h1]
    have h2 := h.isSmoothOver_connection ha hA
    have h3 := h.eventually_exists_eq hx hg
    have h4 (μ : Fin 4) : ContDiffAt ℝ 2 (fun q : ℝ × ℍ[ℝ] => component A μ q.1 (‖q.2‖⁻¹ • q.2))
        (r x) := (ContDiffOn.contDiffAt (h2 μ) (h.isReading.isOpen.mem_nhds
          (by simpa [h.norm_eq_one] using hx))).of_le (by exact ENat.LEInfty.out)
    have h5 : ∀ᶠ s in 𝓝 (r x).1, G s (r x).2 = productGram (g (r x).2) := by
      filter_upwards [(Continuous.prodMk_left (r x).2).continuousAt.eventually h3] with s hs
      obtain ⟨h6, y, h7, h8⟩ := hs (h.norm_eq_one x)
      simpa only [h7] using h8 (by rwa [h7])
    obtain ⟨-, -, h6, h7⟩ := h.apply_of_productGram hx h5.self_of_nhds
    have h8 : DifferentiableAt ℝ (fun q : ℝ × ℍ[ℝ] => f (‖q.2‖⁻¹ • q.2)) (r x) :=
      ((hf.contDiffAt_radial isOpen_univ (univ_inter _).symm (mem_sphere_zero_iff_norm.2
        (h.norm_eq_one x))).differentiableAt (by simp)).comp (r x) differentiableAt_snd
    have h9 (k : Fin 3) := SingularCobordism.selfDualPart_smul_curvatureElectric (A := A)
      (t := (r x).1) (γ := fun _ => f) (h.norm_eq_one x) (h4 0) (fun k => h4 k.succ) h8 h5 h6 h7 k
    simp only [deriv_const, zero_smul, zero_add] at h9
    refine congrArg (R (r x).1 (r x).2 0 0 • ·) (Finset.sum_congr rfl fun k _ => ?_)
    exact congrArg _ (h9 k)
  · rw [h.contraction_eq_readPath hy' ha hA (hy hy')]
    refine PiLp.ext fun μ => ?_
    simp [readPath, component, Fin.sum_univ_succ (n := 3), Finset.smul_sum, smul_comm (f (r y).2)]

/-- **The deformation operator and the metrics of a clock** where the metric does not depend on the
time. -/
theorem deformation_sub_apply_succ [MeasurableSpace X] [BorelSpace X] {g : Gram}
    (hg : ∀ᶠ y in 𝓝 x, (r y).2 ∈ W (r y).1 → G (r y).1 (r y).2 = productGram (g (r y).2))
    {f : ℍ[ℝ] → ℝ} (hf : SmoothOn f (Metric.sphere 0 1)) {γ : X → ℝ} (hγ : IsSmoothFunction I γ)
    (i : Fin 3) :
    (F.deformation a (fun y => γ y • F.contraction (fun y => (r y).1) a y) x -
      ∑ k, T.frameDeriv k (fun y => γ y + f (r y).2) x •
        valueSymbol ℍ[ℝ] k (F.contraction (fun y => (r y).1) a x)) i.succ =
      readValue R r (fun t => (0, fun k q =>
        starTwo g (fun l y => frameDeriv (l + 2) f y • curvatureElectric A t (l + 1) y -
          frameDeriv (l + 1) f y • curvatureElectric A t (l + 2) y) k q +
        γ x • (deriv (fun s => selfDualPart G (curvatureElectric A)
          (fun r => curvatureForm (A r).2) s k q) t + ⁅(A t).1 q, selfDualPart G
            (curvatureElectric A) (fun r => curvatureForm (A r).2) t k q⁆))) x i.succ := by
  have hr : IsSmoothFunction I fun x => (r x).1 :=
    (ContinuousLinearMap.fst ℝ ℝ ℍ[ℝ]).contMDiff.comp h.isReading.contMDiff
  have hf' := h.isSmoothFunction_comp hf
  set Ξ := F.contraction (fun y => (r y).1) a
  have hΞ : F.forms.IsDiffAt Ξ x := (ha.contraction hr).1.isDiffAt x
  have h1 := h.deformation_smul_contraction hx ha hA hg hf i
  have h2 := h.deformation_smul_contraction hx ha hA hg (f := fun _ => 1) contDiffOn_const i
  have h3 := congrArg (fun v : FormSpace => v i.succ) (QuaternionBundle.deformation_smul a hf' hΞ)
  have h4 (k : Fin 4) : T.frameDeriv k (fun y => γ y + f (r y).2) x =
      T.frameDeriv k γ x + T.frameDeriv k (fun y => f (r y).2) x :=
    T.frameDeriv_fun_add k (hγ.isDiffFunctionAt _) (hf'.isDiffFunctionAt _)
  rw [QuaternionBundle.deformation_smul a hγ hΞ]
  simp only [h4, add_smul, Finset.sum_add_distrib]
  simp only [one_smul, frameDeriv_const, zero_smul, sub_zero] at h2
  set S := ∑ k, T.frameDeriv k (fun y => f (r y).2) x • valueSymbol ℍ[ℝ] k (Ξ x)
  set D := F.deformation a Ξ x
  have h6 : S i.succ = F.deformation a (fun y => f (r y).2 • Ξ y) x i.succ - f (r x).2 • D i.succ :=
    eq_sub_of_add_eq' h3.symm
  have h7 : (γ x • D + ∑ k, T.frameDeriv k γ x • valueSymbol ℍ[ℝ] k (Ξ x) -
      (∑ k, T.frameDeriv k γ x • valueSymbol ℍ[ℝ] k (Ξ x) + S)) i.succ =
        γ x • D i.succ - S i.succ := by
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]
    abel
  rw [h7, h6, h1, h2]
  simp only [readValue, Fin.cons_succ, starTwo, smul_zero, Finset.sum_const_zero, zero_add,
    Fin.sum_univ_three]
  module

end IsCobordism

end FurtherProofs.Orbifold
