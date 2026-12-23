/-
The connection form of a Hamiltonian frame on a manifold.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Deformation
import Canon.Lemmas.FurtherTheory.Faithful.Operator.FrameGerm

/-!
# The connection form of a Hamiltonian frame

On a Kähler manifold with a Hamiltonian frame the divergences `a i` of the parts of type `(1, 0)` of
the dual fields give a connection form `∑ a i dH i` of the canonical bundle.

## Main definitions

* `FurtherTheory.Faithful.complexPart`: the part of type `(1, 0)` of a real linear form.
* `FurtherTheory.Faithful.frameDiv`: the divergence of a vector field.

## Main results

* `FurtherTheory.Faithful.IsHitchinChart.curvature`: the curvature of the connection form.
* `FurtherTheory.Faithful.IsHitchinChart.sum_variation`: the part of type `(0, 1)` of its variation.
-/

open Filter Matrix QuantumRep.SUn Disproofs
open scoped Manifold Topology ContDiff ComplexConjugate

noncomputable section

namespace FurtherTheory.Faithful

/-- The part of type `(1, 0)`, for the complex structure `J`, of a real linear form. -/
def complexPart {E : Type*} (J : E → E) (L : E → ℝ) (v : E) : ℂ :=
  2⁻¹ * ((L v : ℂ) + -Complex.I * (L (J v) : ℂ))

variable {m n : ℕ} {M P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin n)) P] {ι κ : Type*} [Fintype ι]

/-- The divergence, for the density `exp φ` times the volume form, of the vector field whose
contractions with the dual fields of a Hamiltonian frame with the Hamiltonian fields `X j` are
`z j`. -/
def frameDiv (X : ι → M → EuclideanSpace ℝ (Fin m)) (φ : M → ℝ) (z : ι → M → ℂ) (x : M) : ℂ :=
  ∑ j, (rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (z j) x (X j x) + (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) φ x (X j x) : ℂ) * z j x)

variable [IsManifold (𝓡 m) ∞ M] [IsManifold (𝓡 n) ∞ P] [Fintype κ] [DecidableEq κ]
  {r : ℝ → P → P} {π : P → M} {θ : Π p : P, TangentSpace (𝓡 n) p →L[ℝ] ℝ}
  {Ω : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ} {H : ι → M → ℝ}
  {X Y : ι → M → EuclideanSpace ℝ (Fin m)} {W : ι → Π p : P, TangentSpace (𝓡 n) p}
  {J J' : M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {φ : M → ℝ} {ψ : M → ℂ}
  {l : ℕ} {c : OpenPartialHomeomorph M (κ → ℂ)} {G : Matrix κ κ ((κ → ℂ) → ℂ)}

/-- A field in a chart. -/
def coordField (c : OpenPartialHomeomorph M (κ → ℂ)) (X : M → EuclideanSpace ℝ (Fin m))
    (x : κ → ℂ) : κ → ℂ :=
  rawDeriv (𝓡 m) 𝓘(ℝ, κ → ℂ) c (c.symm x) (X (c.symm x))

namespace IsHitchinChart

variable (h : IsHitchinChart Ω J J' φ ψ l c G) (hF : IsHamiltonianFrame π θ Ω H X Y W)
include h

omit [IsManifold (𝓡 m) ∞ M] in
/-- The derivative of a smooth function, in a chart. -/
theorem rawDeriv_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F}
    (hf : ContMDiff (𝓡 m) 𝓘(ℝ, F) ∞ f) {x : M} (hx : x ∈ c.source) (v : EuclideanSpace ℝ (Fin m)) :
    rawDeriv (𝓡 m) 𝓘(ℝ, F) f x v =
      fderiv ℝ (fun y => f (c.symm y)) (c x) (rawDeriv (𝓡 m) 𝓘(ℝ, κ → ℂ) c x v) :=
  rawDeriv_eq_fderiv_chart h.contMDiffOn hx ((hf.contMDiffAt.comp _
    (h.contMDiffOn_symm.contMDiffAt
      (c.open_target.mem_nhds (c.map_source hx)))).contDiffAt.differentiableAt (by simp)) v

omit [IsManifold (𝓡 m) ∞ M] in
/-- The derivative of a smooth function in a chart along a vector of the manifold. -/
theorem fderiv_chart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F}
    (hf : ContMDiff (𝓡 m) 𝓘(ℝ, F) ∞ f) {x : κ → ℂ} (hx : x ∈ c.target)
    (v : EuclideanSpace ℝ (Fin m)) :
    fderiv ℝ (fun y => f (c.symm y)) x (rawDeriv (𝓡 m) 𝓘(ℝ, κ → ℂ) c (c.symm x) v) =
      rawDeriv (𝓡 m) 𝓘(ℝ, F) f (c.symm x) v := by
  rw [h.rawDeriv_eq hf (c.map_target hx), c.right_inv hx]

omit [IsManifold (𝓡 m) ∞ M] in
/-- The symplectic form in a chart on vectors of the manifold. -/
theorem chartForm_chart {x : κ → ℂ} (hx : x ∈ c.target) (v w : EuclideanSpace ℝ (Fin m)) :
    chartForm Ω c x (rawDeriv (𝓡 m) 𝓘(ℝ, κ → ℂ) c (c.symm x) v)
      (rawDeriv (𝓡 m) 𝓘(ℝ, κ → ℂ) c (c.symm x) w) = Ω (c.symm x) v w := by
  have h1 := rawDeriv_symm_chart h.contMDiffOn h.contMDiffOn_symm (c.map_target hx)
  rw [c.right_inv hx] at h1
  rw [chartForm, ContinuousLinearMap.bilinearComp_apply, h1, h1]

/-- A Hamiltonian frame in a chart. -/
theorem frame_chart [T2Space M] (hF : IsHamiltonianFrame π θ Ω H X Y W) {x : κ → ℂ}
    (hx : x ∈ c.target) :
    (∀ i, ContDiffAt ℝ ∞ (fun y => H i (c.symm y)) x) ∧
      (∀ i a, ContDiffAt ℝ ∞ (fun y => coordField c (X i) y a) x) ∧
      (∀ i a, ContDiffAt ℝ ∞ (fun y => coordField c (Y i) y a) x) ∧
      (∀ i v, chartForm Ω c x (coordField c (X i) x) v =
        fderiv ℝ (fun y => H i (c.symm y)) x v) ∧
      ∀ v, ∑ i, fderiv ℝ (fun y => H i (c.symm y)) x v • coordField c (Y i) x = v := by
  have hinv := rawDeriv_chart_symm h.contMDiffOn h.contMDiffOn_symm hx
  have hinv' : ∀ v, rawDeriv 𝓘(ℝ, κ → ℂ) (𝓡 m) c.symm x
      (rawDeriv (𝓡 m) 𝓘(ℝ, κ → ℂ) c (c.symm x) v) = v := by
    have h1 := rawDeriv_symm_chart h.contMDiffOn h.contMDiffOn_symm (c.map_target hx)
    rwa [c.right_inv hx] at h1
  have hdH : ∀ i v, fderiv ℝ (fun y => H i (c.symm y)) x v =
      rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H i) (c.symm x) (rawDeriv 𝓘(ℝ, κ → ℂ) (𝓡 m) c.symm x v) :=
    fun i v => by
      rw [h.rawDeriv_eq (hF.contMDiff_function i) (c.map_target hx), hinv, c.right_inv hx]
  refine ⟨fun i => ((hF.contMDiff_function i).contMDiffAt.comp _ (h.contMDiffOn_symm.contMDiffAt
    (c.open_target.mem_nhds hx))).contDiffAt, fun i a => ?_, fun i a => ?_, fun i v => ?_,
      fun v => ?_⟩
  · exact contDiffAt_pi.1 (contDiffAt_chart_field h.contMDiffOn h.contMDiffOn_symm
      (hF.contMDiff_hamiltonian i) hx) a
  · exact contDiffAt_pi.1 (contDiffAt_chart_field h.contMDiffOn h.contMDiffOn_symm
      (hF.contMDiff_dual i) hx) a
  · rw [chartForm, ContinuousLinearMap.bilinearComp_apply, coordField, hinv', hF.form_hamiltonian,
      hdH]
  · have h1 := congrArg (rawDeriv (𝓡 m) 𝓘(ℝ, κ → ℂ) c (c.symm x))
      (hF.sum_smul_dual (c.symm x) (rawDeriv 𝓘(ℝ, κ → ℂ) (𝓡 m) c.symm x v))
    rw [map_sum, hinv] at h1
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1
    rw [map_smul, hdH]
    rfl

omit [Fintype ι] in
/-- Near every point of a chart the symplectic form is the curvature of a connection form. -/
theorem exists_connectionForm [T2Space M] [T2Space P]
    (hc : IsCircleConnection (E := EuclideanSpace ℝ (Fin m)) r π θ)
    {Ω₀ : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ}
    (hΩ₀ : HasCurvatureForm (𝓡 n) θ fun p v w =>
      Ω₀ (π p) (rawDeriv (𝓡 n) (𝓡 m) π p v) (rawDeriv (𝓡 n) (𝓡 m) π p w))
    (hΩ : ∀ x v w, Ω x v w = 2 * Real.pi * Ω₀ x v w) {p : P} (hp : π p ∈ c.source) :
    ∃ (N : ℕ) (y : EuclideanSpace ℝ (Fin N) × (κ → ℂ))
      (ϑ : EuclideanSpace ℝ (Fin N) × (κ → ℂ) → EuclideanSpace ℝ (Fin N) × (κ → ℂ) →L[ℝ] ℝ),
      y.2 = c (π p) ∧ ContDiffAt ℝ ∞ ϑ y ∧ ∀ᶠ z in 𝓝 y, ∀ v w,
        fderiv ℝ ϑ z (0, v) (0, w) - fderiv ℝ ϑ z (0, w) (0, v) = -chartForm Ω c z.2 v w := by
  obtain ⟨e, hpe, he⟩ := exists_isChartOver hc.contMDiff_proj (hc.surjective_proj p) h.contMDiffOn
    h.contMDiffOn_symm hp
  refine ⟨_, e p, pullForm θ e.symm, he.snd_eq p hpe,
    (contDiffOn_pullForm hc.contMDiff_form he.contMDiffOn he.contMDiffOn_symm).contDiffAt
      (e.open_target.mem_nhds (e.map_source hpe)), ?_⟩
  filter_upwards [e.open_target.mem_nhds (e.map_source hpe)] with z hz v w
  refine (fderiv_pullForm_sub hc.contMDiff_form he.contMDiffOn he.contMDiffOn_symm hΩ₀ hz
    (0, v) (0, w)).trans ?_
  change -(2 * Real.pi) * Ω₀ (π (e.symm z)) (rawDeriv (𝓡 n) (𝓡 m) π (e.symm z)
    (rawDeriv 𝓘(ℝ, _ × (κ → ℂ)) (𝓡 n) e.symm z (0, v))) (rawDeriv (𝓡 n) (𝓡 m) π (e.symm z)
      (rawDeriv 𝓘(ℝ, _ × (κ → ℂ)) (𝓡 n) e.symm z (0, w))) = _
  rw [he.rawDeriv_proj hz hc.contMDiff_proj, he.rawDeriv_proj hz hc.contMDiff_proj,
    he.proj_symm hz, chartForm, ContinuousLinearMap.bilinearComp_apply, hΩ]
  ring

variable [T2Space M] [T2Space P] (hF : IsHamiltonianFrame π θ Ω H X Y W)
  (hc : IsCircleConnection (E := EuclideanSpace ℝ (Fin m)) r π θ) (hπ : Function.Surjective π)
  {Ω₀ : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ}
  (hΩ₀ : HasCurvatureForm (𝓡 n) θ fun p v w =>
    Ω₀ (π p) (rawDeriv (𝓡 n) (𝓡 m) π p v) (rawDeriv (𝓡 n) (𝓡 m) π p w))
  (hΩ : ∀ x v w, Ω x v w = 2 * Real.pi * Ω₀ x v w) (hφ : ContMDiff (𝓡 m) 𝓘(ℝ, ℝ) ∞ φ)
  {A : ι → ι → M → ℂ} (hA : ∀ i j, ContMDiff (𝓡 m) 𝓘(ℝ, ℂ) ∞ (A i j))
  (hAe : ∀ i j x, A i j x = complexPart (J x) (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H i) x) (Y j x))

include hF hc hπ hΩ₀ hΩ hφ hA hAe in
/-- **The curvature of the connection form** `∑ a i dH i` of the canonical bundle. -/
theorem curvature {z : ι → ι → M → ℂ} (hz : ∀ i j, ContMDiff (𝓡 m) 𝓘(ℝ, ℂ) ∞ (z i j))
    (hze : ∀ i j x, z i j x = complexPart (J x) (fun v => Ω x v (Y j x)) (Y i x)) {x : M}
    (hx : x ∈ c.source) (v w : EuclideanSpace ℝ (Fin m)) :
    ∑ i, (rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (frameDiv X φ (z i)) x v * (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H i) x w : ℂ) -
      rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (frameDiv X φ (z i)) x w * (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H i) x v : ℂ)) =
      -(2 * Complex.I * l * Ω x v w) - (of (fun i j => A i j x) *
        (of (fun i j => rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (A i j) x v) *
            of (fun i j => rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (A i j) x w) -
          of (fun i j => rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (A i j) x w) *
            of fun i j => rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (A i j) x v)).trace := by
  obtain ⟨p, rfl⟩ := hπ x
  obtain ⟨N, y, ϑ, hy, hϑ, hB⟩ := h.exists_connectionForm hc hΩ₀ hΩ hx
  have hyU : y.2 ∈ c.target := hy ▸ c.map_source hx
  obtain ⟨hH, hX, hY, hXH, hYH⟩ := h.frame_chart hF hyU
  have hev : ∀ᶠ x in 𝓝 y.2, x ∈ c.target := c.open_target.mem_nhds hyU
  have ha : ∀ i, ContMDiff (𝓡 m) 𝓘(ℝ, ℂ) ∞ (frameDiv X φ (z i)) := fun i =>
    contMDiff_finsetSum fun j _ =>
      (contMDiff_mfderiv_apply (hz i j) (hF.contMDiff_hamiltonian j)).add
        (contMDiff_complex_mul (Complex.ofRealCLM.contDiff.contMDiff.comp
          (contMDiff_mfderiv_apply hφ (hF.contMDiff_hamiltonian j))) (hz i j))
  have key := h.datum.curvature hyU hϑ hB hH hX hY
    (hev.mono fun x hx => (h.frame_chart hF hx).2.2.2.1)
    (hev.mono fun x hx => (h.frame_chart hF hx).2.2.2.2) (P := fun i j x => A i j (c.symm x))
    (z := fun i j x => z i j (c.symm x)) (a := fun i x => frameDiv X φ (z i) (c.symm x))
    (by
      filter_upwards [hev] with x hx i j
      simp only [hAe, complexPart, typePart, coordField, ← h.complexStructure _ (c.map_target hx),
        h.fderiv_chart (hF.contMDiff_function i) hx])
    (by
      filter_upwards [hev] with x hx i j
      simp only [hze, complexPart, typePart, coordField, ← h.complexStructure _ (c.map_target hx),
        h.chartForm_chart hx])
    (by
      filter_upwards [hev] with x hx i
      simp only [frameDiv, coordField, h.fderiv_chart (hz i _) hx, h.fderiv_chart hφ hx])
    (rawDeriv (𝓡 m) 𝓘(ℝ, κ → ℂ) c (π p) v) (rawDeriv (𝓡 m) 𝓘(ℝ, κ → ℂ) c (π p) w)
  have h1 := h.chartForm_chart (c.map_source hx) v w
  rw [c.left_inv hx] at h1
  simpa only [hy, ← h.rawDeriv_eq (ha _) hx, ← h.rawDeriv_eq (hA _ _) hx,
    ← h.rawDeriv_eq (hF.contMDiff_function _) hx, h1, c.left_inv hx] using key

include hF hc hπ hΩ₀ hΩ hφ hAe in
/-- **The part of type `(0, 1)` of the variation of the connection form** `∑ a i dH i`, for the
variation `T` of the complex structure with the matrix `μ`. -/
theorem sum_variation {T : M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {μ : κ → κ → (κ → ℂ) → ℂ} (hμ : ∀ a d, ContDiffOn ℝ ∞ (μ a d) c.target)
    (hT : ∀ x ∈ c.source, ∀ v d, rawDeriv (𝓡 m) 𝓘(ℝ, κ → ℂ) c x (T x v) d =
      ∑ a, conj (rawDeriv (𝓡 m) 𝓘(ℝ, κ → ℂ) c x v a) * μ a d (c x))
    {z : ι → ι → M → ℂ} (hz : ∀ i j, ContMDiff (𝓡 m) 𝓘(ℝ, ℂ) ∞ (z i j))
    (hze : ∀ i j x, z i j x = (Ω x (T x (Y i x)) (Y j x) : ℂ)) {x : κ → ℂ} (hx : x ∈ c.target)
    (b : κ) :
    ∑ i, frameDiv X φ (z i) (c.symm x) *
        typePart Complex.I (fun v => (fderiv ℝ (fun y => H i (c.symm y)) x v : ℂ))
          (Pi.single b 1) +
      ((of (fun i j => A i j (c.symm x)) *
          of (fun i j => (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H i) (c.symm x)
            (T (c.symm x) (Y j (c.symm x))) : ℂ)) -
        of (fun i j => (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H i) (c.symm x)
          (T (c.symm x) (Y j (c.symm x))) : ℂ)) * of (fun i j => A i j (c.symm x))) *
        of fun i j => typePart Complex.I (fderiv ℝ (fun y => A i j (c.symm y)) x)
          (Pi.single b 1)).trace =
      ∑ e, (typePart (-Complex.I) (fderiv ℝ (μ b e) x) (Pi.single e 1) +
        densityForm (chartForm Ω c) (fun y => φ (c.symm y)) e x * μ b e x) := by
  obtain ⟨p, hp⟩ := hπ (c.symm x)
  obtain ⟨N, y, ϑ, hy, hϑ, hB⟩ := h.exists_connectionForm hc hΩ₀ hΩ (p := p)
    (hp ▸ c.map_target hx)
  rw [hp, c.right_inv hx] at hy
  subst hy
  obtain ⟨hH, hX, hY, hXH, hYH⟩ := h.frame_chart hF hx
  have hev : ∀ᶠ x in 𝓝 y.2, x ∈ c.target := c.open_target.mem_nhds hx
  have key := h.datum.variation hx hϑ hB hH hX hY
    (hev.mono fun x hx => (h.frame_chart hF hx).2.2.2.1)
    (hev.mono fun x hx => (h.frame_chart hF hx).2.2.2.2)
    (T := fun x v => rawDeriv (𝓡 m) 𝓘(ℝ, κ → ℂ) c (c.symm x) (T (c.symm x)
      (rawDeriv 𝓘(ℝ, κ → ℂ) (𝓡 m) c.symm x v)))
    (fun a d => (hμ a d).contDiffAt (c.open_target.mem_nhds hx))
    (P := fun i j x => A i j (c.symm x))
    (P' := fun i j x =>
      (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H i) (c.symm x) (T (c.symm x) (Y j (c.symm x))) : ℂ))
    (z := fun i j x => z i j (c.symm x))
    (by
      filter_upwards [hev] with x hx v d
      rw [hT _ (c.map_target hx), rawDeriv_chart_symm h.contMDiffOn h.contMDiffOn_symm hx,
        c.right_inv hx])
    (by
      filter_upwards [hev] with x hx i j
      simp only [hAe, complexPart, typePart, coordField, ← h.complexStructure _ (c.map_target hx),
        h.fderiv_chart (hF.contMDiff_function i) hx])
    (by
      have h1 := rawDeriv_symm_chart h.contMDiffOn h.contMDiffOn_symm (c.map_target hx)
      rw [c.right_inv hx] at h1
      intro i j
      rw [h.fderiv_chart (hF.contMDiff_function i) hx, coordField, h1])
    (by
      filter_upwards [hev] with x hx i j
      have h1 := rawDeriv_symm_chart h.contMDiffOn h.contMDiffOn_symm (c.map_target hx)
      rw [c.right_inv hx] at h1
      simp only [hze, coordField, h1, h.chartForm_chart hx]) b
  have h1 : ∀ i, frameDiv X φ (z i) (c.symm y.2) =
      ∑ j, (fderiv ℝ (fun x => z i j (c.symm x)) y.2 (coordField c (X j) y.2) +
        (fderiv ℝ (fun x => φ (c.symm x)) y.2 (coordField c (X j) y.2) : ℂ) *
          z i j (c.symm y.2)) := fun i => by
    simp only [frameDiv, coordField, h.fderiv_chart (hz i _) hx, h.fderiv_chart hφ hx]
  simp only [h1]
  exact key

end IsHitchinChart

end FurtherTheory.Faithful
