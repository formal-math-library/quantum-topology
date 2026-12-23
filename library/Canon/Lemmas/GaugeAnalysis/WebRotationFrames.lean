/-
The frames of a bifold bundle as a system of frames, and holonomy as its transport.
-/
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Canon.InstantonFloer.Webs.HolonomyPerturbation
import Canon.Lemmas.GaugeAnalysis.WebFrameTransport
import Canon.Lemmas.GaugeAnalysis.WebRegularChart

/-!
# The rotation frames of a bifold bundle

The regular points of the charts with the changes of frames of a bifold bundle form a system of
frames, a connection gives a potential on it, and holonomy is its transport over `[0, 2π]`.

## Main results

* `GaugeAnalysis.rotationFrames`: the system of frames.
* `GaugeAnalysis.isPotential_formPotential`: connections give potentials.
* `GaugeAnalysis.isHolonomy_iff`: holonomy as transport.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {S : Set M} {A : BifoldAtlas n I M S}

/-- The operators on `ℝ³` as an algebra over the norm of their ring. -/
@[reducible] def normedAlgebraEnd3 : @NormedAlgebra ℝ End3 _ NormedRing.toSeminormedRing :=
  ContinuousLinearMap.toNormedAlgebra

/-- The adjoints as the star of the ring of operators on `ℝ³`. -/
@[reducible] def starRingEnd3 : @StarRing End3
    NormedRing.toRing.toNonAssocRing.toNonUnitalNonAssocRing.toNonUnitalNonAssocSemiring :=
  ContinuousLinearMap.instStarRingId

/-- The linear maps from velocities to an algebra. -/
abbrev VelocityForm (n : ℕ) (𝔸 : Type) [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] : Type :=
  Coord n →L[ℝ] 𝔸

/-- Near two regular points over one point, a change of charts gives all pairs over one point. -/
theorem eventually_eq_lift {i j : A.Index} {x y : Coord n} (hx : A.IsRegularPoint i x)
    (hy : y ∈ A.domain j) (h : A.chart i x = A.chart j y) {ψ : Coord n → Coord n}
    (hψ : ContinuousAt ψ x) (hψx : ψ x = y)
    (hl : ∀ᶠ r in 𝓝 x, A.chart j (ψ r) = A.chart i r) :
    ∀ᶠ p in 𝓝 (x, y), A.chart i p.1 = A.chart j p.2 → p.2 = ψ p.1 := by
  obtain ⟨V, τ, hVo, hyV, -, -, hτ, -⟩ :=
    exists_chartInverse A (isRegularPoint_of_chart_eq hx hy h)
  filter_upwards [continuousAt_fst.eventually hl,
    continuousAt_snd.preimage_mem_nhds (hVo.mem_nhds hyV),
    (hψ.comp (x := (x, y)) continuousAt_fst).preimage_mem_nhds
      (hVo.mem_nhds (show ψ x ∈ V by rwa [hψx]))] with p hp hp2 hp1 he
  rw [← hτ _ hp2, ← he, ← hp]
  exact hτ _ hp1

/-- The regular points with the changes of frames of a bundle, as a system of frames. -/
def rotationFrames (P : BifoldBundle A) :
    @FrameSystem n E _ _ H _ I M _ _ A.Index End3 _ normedAlgebraEnd3 starRingEnd3 where
  dom i := {x | A.IsRegularPoint i x}
  chart := A.chart
  trans := P.transition
  exists_inverse _ _ hx := exists_chartInverse A hx
  star_mul_trans i j x hx y hy h := (P.isRotation i j x y hx hy h).1
  trans_comp i j l x hx y hy z hz h h' := P.transition_comp i j l x y z hx hy hz h h'
  exists_change i j x hx y hy hc := by
    obtain ⟨W, ψ, hψ, hxW, hψx, hreg⟩ := exists_lift_regular hx hy.1 hc
    obtain ⟨h, hh, he⟩ := P.exists_extension i j W ψ hψ
    have hψs := hψ.2.2.2.1.contDiffAt (hψ.1.mem_nhds hxW)
    refine ⟨ψ, h, hψs, hh.contDiffAt (hψ.1.mem_nhds hxW), hψx, ?_, ?_⟩
    · filter_upwards [hψ.1.mem_nhds hxW] with r hr using ⟨(hreg r hr).2, hψ.2.2.2.2 r hr⟩
    · filter_upwards [eventually_eq_lift hx hy.1 hc hψs.continuousAt hψx
        (eventually_of_mem (hψ.1.mem_nhds hxW) hψ.2.2.2.2),
        continuousAt_fst.preimage_mem_nhds (hψ.1.mem_nhds hxW)] with p hp hp1 h1 _ h2
      refine ⟨hp h2, ?_⟩
      rw [hp h2, he p.1 hp1 h1.2]

/-- A one-form as coefficients on velocities. -/
def formPotential (B : FrameOneForm A) (i : A.Index) (x : Coord n) :
    @VelocityForm n End3 _ normedAlgebraEnd3 :=
  ∑ μ, (EuclideanSpace.proj (𝕜 := ℝ) μ).smulRight (B i x μ)

omit [IsManifold I ∞ M] in
/-- The value of the coefficients. -/
theorem formPotential_apply (B : FrameOneForm A) (i : A.Index) (x v : Coord n) :
    formPotential B i x v = ∑ μ, v μ • B i x μ := by
  simp [formPotential]

omit [IsManifold I ∞ M] in
/-- The coefficients are linear in the form. -/
theorem formPotential_add_smul (B b : FrameOneForm A) (s : ℝ) (i : A.Index) (x : Coord n) :
    formPotential (B + s • b) i x = formPotential B i x + s • formPotential b i x := by
  ext1 v
  simp [formPotential_apply, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_comm s]

omit [IsManifold I ∞ M] in
/-- The coefficients of a smooth form are smooth. -/
theorem contDiffOn_formPotential {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {B : Z → FrameOneForm A} {i : A.Index} {s : Set Z} {f : Z → Coord n}
    (h : ∀ μ, ContDiffOn ℝ ∞ (fun z => B z i (f z) μ) s) :
    ContDiffOn ℝ ∞ (fun z => formPotential (B z) i (f z)) s :=
  ContDiffOn.sum fun μ _ => (ContinuousLinearMap.smulRightL ℝ (Coord n) End3
    (EuclideanSpace.proj μ)).contDiff.comp_contDiffOn (h μ)

/-- **A connection gives a potential.** -/
theorem isPotential_formPotential {P : BifoldBundle A} {B : FrameOneForm A}
    (hB : P.IsConnection B) : (rotationFrames P).IsPotential (formPotential B) := by
  refine ⟨fun i => (contDiffOn_formPotential (B := fun _ => B) (f := id) (hB.1 i)).mono
    (fun x hx => hx.1), fun i x _ v => ?_, fun i j x hx y hy ψ h hψ _ hψx hl heq v => ?_⟩
  · simp only [formPotential_apply]
    refine (star_sum (R := End3) _ _).trans ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun μ _ => by rw [star_smul, star_trivial, hB.2.2.1, smul_neg]
  have hc : A.chart i x = A.chart j y := by
    have := hl.self_of_nhds.2
    rw [hψx] at this
    exact this.symm
  obtain ⟨W, φ, hφ, hxW, hφx, hreg⟩ := exists_lift_regular hx hy.1 hc
  have hφs := hφ.2.2.2.1.contDiffAt (hφ.1.mem_nhds hxW)
  have hψφ : ψ =ᶠ[𝓝 x] φ := by
    have hp := eventually_eq_lift hx hy.1 hc hφs.continuousAt hφx
      (eventually_of_mem (hφ.1.mem_nhds hxW) hφ.2.2.2.2)
    have hpair : Tendsto (fun r => (r, ψ r)) (𝓝 x) (𝓝 (x, y)) := by
      rw [← hψx]
      exact continuousAt_id.prodMk hψ.continuousAt
    filter_upwards [hl, hpair.eventually hp] with r hr hr' using hr' hr.2.symm
  have hhe : h =ᶠ[𝓝 x] fun t => P.transition i j t (φ t) := by
    filter_upwards [heq, hψφ, (isOpen_isRegularPoint A i).mem_nhds hx] with r hr hr' hri
    rw [← hr']
    exact (hr hri).symm
  have hhx : h x = P.transition i j x y := by rw [hhe.self_of_nhds]; simp only [hφx]
  have key : ∀ μ, fderiv ℝ h x (EuclideanSpace.single μ 1) =
      P.transition i j x y * B i x μ -
        (∑ ν, jacobian φ x ν μ • B j y ν) * P.transition i j x y := by
    intro μ
    have := hB.2.2.2 i j W φ hφ x hxW hx.2 μ
    rw [hφx] at this
    rw [this, pderiv, hhe.fderiv_eq, sub_sub_cancel]
  have hv : v = ∑ μ, v μ • EuclideanSpace.single μ (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  have hJ : ∀ ν, fderiv ℝ ψ x v ν = ∑ μ, v μ * jacobian φ x ν μ := fun ν => by
    rw [hψφ.fderiv_eq]
    conv_lhs => rw [hv]
    simp [map_sum, jacobian]
  simp only [formPotential_apply, hhx, hJ]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, key, smul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.sum_mul, Finset.smul_sum, Finset.sum_smul, smul_smul, smul_mul_assoc, mul_smul_comm]
  rw [Finset.sum_comm]

omit [IsManifold I ∞ M] in
/-- The velocity value of the coefficients is the expression in the definition of holonomy. -/
theorem formPotential_deriv (B : FrameOneForm A) (i : A.Index) (γ : ℝ → Coord n) (t : ℝ) :
    formPotential B i (γ t) (deriv γ t) = ∑ μ, deriv γ t μ • B i (γ t) μ :=
  formPotential_apply B i _ _

/-- **Holonomy is transport over a period.** -/
theorem isHolonomy_iff {P : BifoldBundle A} {B : FrameOneForm A} {c : ℝ → M} {i : A.Index}
    {x : Coord n} {v : End3} :
    IsHolonomy P B c i x v ↔ ∃ u : ℝ → A.Index → Coord n → End3,
      (rotationFrames P).IsTransport (formPotential B) c 0 (2 * Real.pi) u ∧
        u 0 i x = 1 ∧ u (2 * Real.pi) i x = v := by
  simp only [IsHolonomy, FrameSystem.IsTransport, rotationFrames, formPotential_deriv,
    mem_ofPred_eq]
  constructor
  · rintro ⟨u, h0, h1, hc, hd⟩
    exact ⟨u, ⟨fun t ht j k y hy z hz => hc t ht j k y z hy hz, hd⟩, h0, h1⟩
  · rintro ⟨u, ⟨hc, hd⟩, h0, h1⟩
    exact ⟨u, h0, h1, fun t ht j k y z hy hz => hc t ht j k y hy z hz, hd⟩

end GaugeAnalysis

end
