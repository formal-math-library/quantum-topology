import Canon.Lemmas.FurtherTheory.Faithful.Operator.Chart
import Canon.Lemmas.FurtherTheory.Faithful.Operator.HitchinFamily
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Local

/-!
# The equation of Hitchin's operator

Hitchin's operator on the sections of a line bundle solves on holomorphic sections the equation that
makes it the connection of the bundle of holomorphic sections over a family of complex structures.

## Main definitions

* `FurtherTheory.Faithful.IsHitchinChart`: what is asked of the data of the operator in a
  holomorphic chart.

## Main results

* `FurtherTheory.Faithful.IsHitchinChart.satisfiesDeformationEquation`: the equation.
-/

open Filter Module Set QuantumRep.SUn Disproofs
open scoped Manifold Topology ContDiff ComplexConjugate

noncomputable section

namespace FurtherTheory.Faithful

section Vertical

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {P M : Type*} [TopologicalSpace P] [ChartedSpace F P]
  [IsManifold 𝓘(ℝ, F) ∞ P] [TopologicalSpace M] [ChartedSpace E M] {r : ℝ → P → P} {π : P → M}
  {θ : Π p : P, TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ}

/-- The covariant derivative of a section along the fibres is zero. -/
theorem IsCircleConnection.covDeriv_eq_zero [FiniteDimensional ℝ F] [FiniteDimensional ℝ E]
    (h : IsCircleConnection (E := E) r π θ) (hdim : finrank ℝ F = finrank ℝ E + 1) {k : ℕ}
    {f : P → ℂ} {p : P} (hf : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) f p)
    (hk : ∀ t, f (r t p) * Complex.exp (k * t * Complex.I) = f p) {v : F}
    (hv : rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v = 0) : covDeriv 𝓘(ℝ, F) θ k f p v = 0 := by
  obtain ⟨t, ht⟩ := (h.proj_eq_iff p p).1 rfl
  have hr : ContMDiff 𝓘(ℝ) 𝓘(ℝ, F) ∞ fun s => r s p :=
    h.contMDiff_rotation.comp (contMDiff_id.prodMk contMDiff_const)
  -- the value on the rotation
  have key : ∀ q, r t p = q → ∃ w : F, rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π q w = 0 ∧ θ q w = 1 ∧
      (MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) f q → covDeriv 𝓘(ℝ, F) θ k f q w = 0) := by
    rintro q rfl
    have h1 := mfderiv_comp t (h.contMDiff_proj.mdifferentiableAt (by simp) (x := r t p))
      (hr.mdifferentiableAt (by simp))
    have h2 : π ∘ (fun s => r s p) = fun _ => π p :=
      funext fun s => ((h.proj_eq_iff _ _).2 ⟨s, rfl⟩).symm
    rw [h2, mfderiv_const] at h1
    refine ⟨mfderiv 𝓘(ℝ) 𝓘(ℝ, F) (fun s => r s p) t (1 : ℝ),
      congrArg (fun L : ℝ →L[ℝ] E => L (1 : ℝ)) h1.symm, h.form_rotation t p, fun hf => ?_⟩
    refine (covDeriv_mfderiv θ (hr.mdifferentiableAt (by simp)) hf k (1 : ℝ)).trans ?_
    have h3 : f ∘ (fun s => r s p) = fun s : ℝ => f p * Complex.exp (-(k * s * Complex.I)) :=
      funext fun s => by
        rw [Function.comp_apply, ← hk s, mul_assoc, ← Complex.exp_add, add_neg_cancel,
          Complex.exp_zero, mul_one]
    have h4 : HasDerivAt (fun s : ℝ => f p * Complex.exp (-(k * s * Complex.I)))
        (f p * (Complex.exp (-(k * t * Complex.I)) * -(k * 1 * Complex.I))) t :=
      ((((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (k : ℂ)).mul_const
        Complex.I).neg.cexp).const_mul (f p)
    have h5 : pullForm θ (fun s => r s p) t (1 : ℝ) = 1 := h.form_rotation t p
    have h6 : fderiv ℝ (f ∘ fun s => r s p) t (1 : ℝ) =
        f p * (Complex.exp (-(k * t * Complex.I)) * -(k * 1 * Complex.I)) := by
      rw [h3, h4.hasFDerivAt.fderiv]
      simp
    have h7 : (f ∘ fun s => r s p) t = f p * Complex.exp (-(k * t * Complex.I)) := congrFun h3 t
    rw [frameCov, add_apply, h6, smul_apply, h7]
    simp only [ContinuousLinearMap.comp_apply, h5, Complex.ofRealCLM_apply, smul_eq_mul]
    push_cast
    ring
  obtain ⟨w, hw, hw', hw''⟩ := key p ht
  have h1 : v = (show F →L[ℝ] ℝ from θ p) v • w := by
    refine sub_eq_zero.1 (h.eq_zero hdim (p := p) ?_ ?_)
    · rw [map_sub, map_smul, hv, hw, smul_zero, sub_zero]
    · refine (map_sub (show F →L[ℝ] ℝ from θ p) _ _).trans ?_
      rw [map_smul, show (show F →L[ℝ] ℝ from θ p) w = 1 from hw', smul_eq_mul, mul_one, sub_self]
  rw [h1, ← covDerivL_apply, map_smul, covDerivL_apply, hw'' hf, smul_zero]

end Vertical

section Charts

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {c : OpenPartialHomeomorph M V}

/-- A smooth vector field has smooth coordinates. -/
theorem contDiffAt_chart_field [T2Space M] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
    (hc : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ c c.source)
    (hci : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ c.symm c.target) {X : M → E}
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M)) {x : V}
    (hx : x ∈ c.target) :
    ContDiffAt ℝ ∞ (fun x => rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, V) c (c.symm x) (X (c.symm x))) x := by
  obtain ⟨ζ, hζ, hζc⟩ := exists_contMDiff_eventuallyEq_of_eventually (I := 𝓘(ℝ, E)) (f := c)
    (x := c.symm x) (by
      filter_upwards [c.open_source.mem_nhds (c.map_target hx)] with m hm
      exact hc.contMDiffAt (c.open_source.mem_nhds hm))
  have h1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ fun m => rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, V) ζ m (X m) :=
    contMDiff_mfderiv_apply hζ hX
  have h2 := hci.contMDiffAt (c.open_target.mem_nhds hx)
  refine (h1.contMDiffAt.comp x h2).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [h2.continuousAt.eventually hζc.eventuallyEq_nhds] with z hz
  exact congrArg (fun L : E →L[ℝ] V => L (X (c.symm z))) hz.mfderiv_eq.symm

end Charts

variable {m n : ℕ} {M P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin n)) P]
  [IsManifold (𝓡 n) ∞ P] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] {r : ℝ → P → P}
  {π : P → M} {θ : Π p : P, TangentSpace (𝓡 n) p →L[ℝ] ℝ}
  {Ω : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ} {H : ι → M → ℝ}
  {X Y : ι → M → EuclideanSpace ℝ (Fin m)} {W : ι → Π p : P, TangentSpace (𝓡 n) p}
  {J J' : M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {φ : M → ℝ} {ψ : M → ℂ}

/-- The derivative of a section along a lift is a section. -/
theorem IsHamiltonianFrame.fieldDeriv_rotation (hF : IsHamiltonianFrame π θ Ω H X Y W)
    (hc : IsCircleConnection (E := EuclideanSpace ℝ (Fin m)) r π θ) (hn : n = m + 1)
    (hnd : ∀ x v, (∀ w, Ω x v w = 0) → v = 0) {f : P → ℂ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ f)
    {t : ℝ} {a : ℂ} (ha : ∀ p, f (r t p) = a * f p) (i : ι) (p : P) :
    fieldDeriv (W i) f (r t p) = a * fieldDeriv (W i) f p := by
  have hid : ∀ x v, rawDeriv (𝓡 m) (𝓡 m) (id : M → M) x v = v := fun x v =>
    congrArg (fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) => L v)
      (mfderiv_id (I := 𝓡 m) (x := x))
  have hr : ContMDiff (𝓡 n) (𝓡 n) ∞ (r t) :=
    hc.contMDiff_rotation.comp (contMDiff_const.prodMk contMDiff_id)
  have h1 := (hF.map_fields hc hn hnd contMDiff_id (fun x v => ⟨v, hid x v⟩)
    (fun x v w => by rw [hid, hid]; rfl) (σ := Equiv.refl ι) (fun _ _ => rfl) hr
    (fun p v => hc.form_invariant t p v) (fun p => ((hc.proj_eq_iff _ _).2 ⟨t, rfl⟩).symm) i).2.2 p
  refine (FurtherTheory.Faithful.fieldDeriv_comp (W := W i) (W' := W i)
    (hf.mdifferentiableAt (by simp)) (hr.mdifferentiableAt (by simp)) h1).symm.trans ?_
  rw [funext ha, fieldDeriv_mul (W i) mdifferentiableAt_const (hf.mdifferentiableAt (by simp)),
    fieldDeriv_const, zero_mul, add_zero]

/-- The two-form `Ω` read in a chart. -/
def chartForm (Ω : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (c : OpenPartialHomeomorph M (κ → ℂ)) (x : κ → ℂ) : (κ → ℂ) →L[ℝ] (κ → ℂ) →L[ℝ] ℝ :=
  (Ω (c.symm x)).bilinearComp (rawDeriv 𝓘(ℝ, κ → ℂ) (𝓡 m) c.symm x)
    (rawDeriv 𝓘(ℝ, κ → ℂ) (𝓡 m) c.symm x)

/-- In the holomorphic chart `c` for the complex structure `J` the two-form `Ω`, the variation `J'`
of `J` and the functions `φ` and `ψ` give Hitchin's operators. -/
structure IsHitchinChart (Ω : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (J J' : M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (φ : M → ℝ) (ψ : M → ℂ) (l : ℕ)
    (c : OpenPartialHomeomorph M (κ → ℂ)) (G : Matrix κ κ ((κ → ℂ) → ℂ)) : Prop where
  contMDiffOn : ContMDiffOn (𝓡 m) 𝓘(ℝ, κ → ℂ) ∞ c c.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, κ → ℂ) (𝓡 m) ∞ c.symm c.target
  complexStructure : ∀ x ∈ c.source, ∀ v, rawDeriv (𝓡 m) 𝓘(ℝ, κ → ℂ) c x (J x v) =
    Complex.I • rawDeriv (𝓡 m) 𝓘(ℝ, κ → ℂ) c x v
  variation : ∀ x ∈ c.source, ∀ v d, rawDeriv (𝓡 m) 𝓘(ℝ, κ → ℂ) c x (J' x v) d =
    ∑ a, conj (rawDeriv (𝓡 m) 𝓘(ℝ, κ → ℂ) c x v a) * variationMatrix (chartForm Ω c) G (c x) a d
  datum : IsHitchinDatum (chartForm Ω c) G (fun x => φ (c.symm x)) l c.target fun x => ψ (c.symm x)

namespace IsHitchinChart

variable {l : ℕ} {c : OpenPartialHomeomorph M (κ → ℂ)} {G : Matrix κ κ ((κ → ℂ) → ℂ)}
  (h : IsHitchinChart Ω J J' φ ψ l c G)
include h

omit [IsManifold (𝓡 m) ∞ M] in
/-- The complex structure preserves the two-form. -/
theorem form_complexStructure {x : M} (hx : x ∈ c.source) (v w : EuclideanSpace ℝ (Fin m)) :
    Ω x (J x v) (J x w) = Ω x v w := by
  have h1 := h.datum.invariant (c x) (c.map_source hx) (rawDeriv (𝓡 m) 𝓘(ℝ, κ → ℂ) c x v)
    (rawDeriv (𝓡 m) 𝓘(ℝ, κ → ℂ) c x w)
  rw [← h.complexStructure x hx, ← h.complexStructure x hx] at h1
  simp only [chartForm, ContinuousLinearMap.bilinearComp_apply,
    rawDeriv_symm_chart h.contMDiffOn h.contMDiffOn_symm hx] at h1
  rwa [c.left_inv hx] at h1

omit [IsManifold (𝓡 m) ∞ M] in
/-- The complex structure is a square root of `-1`. -/
theorem complexStructure_complexStructure {x : M} (hx : x ∈ c.source)
    (v : EuclideanSpace ℝ (Fin m)) : J x (J x v) = -v := by
  have h1 : rawDeriv (𝓡 m) 𝓘(ℝ, κ → ℂ) c x (J x (J x v)) = rawDeriv (𝓡 m) 𝓘(ℝ, κ → ℂ) c x (-v) := by
    rw [h.complexStructure x hx, h.complexStructure x hx, smul_smul, Complex.I_mul_I, map_neg,
      neg_one_smul]
  have h2 := congrArg (rawDeriv 𝓘(ℝ, κ → ℂ) (𝓡 m) c.symm (c x)) h1
  rwa [rawDeriv_symm_chart h.contMDiffOn h.contMDiffOn_symm hx,
    rawDeriv_symm_chart h.contMDiffOn h.contMDiffOn_symm hx] at h2

/-- The second order part of Hitchin's operator, with one derivative left out. -/
theorem sum_hitchinCoeff (hF : IsHamiltonianFrame π θ Ω H X Y W)
    (hnd : ∀ x v, (∀ w, Ω x v w = 0) → v = 0) {x : M} (hx : x ∈ c.source)
    (L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] ℂ) (i : ι) :
    ∑ j, hitchinCoeff Ω Y J J' i j x * L (X j x) =
      2⁻¹ * (L (J' x (Y i x)) - Complex.I * L (J x (J' x (Y i x)))) := by
  have h1 : ∀ v, ∑ j, (Ω x v (Y j x) : ℂ) * L (X j x) = L v := fun v => by
    conv_rhs => rw [← hF.sum_form_smul (hnd x) v]
    simp only [map_sum, map_smul, Complex.real_smul]
  have h2 : ∀ v w, Ω x v (J x w) = -Ω x (J x v) w := fun v w => by
    rw [← h.form_complexStructure hx v (J x w), h.complexStructure_complexStructure hx, map_neg]
  rw [← h1 (J' x (Y i x)), ← h1 (J x (J' x (Y i x))), Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hitchinCoeff, hitchinTensor, h2]
  push_cast
  ring

variable [T2Space M] [T2Space P] {k : ℕ}
  (hc : IsCircleConnection (E := EuclideanSpace ℝ (Fin m)) r π θ) (hn : n = m + 1)
  (hF : IsHamiltonianFrame π θ Ω H X Y W) (hnd : ∀ x v, (∀ w, Ω x v w = 0) → v = 0)
  {Ω₀ : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ}
  (hΩ₀ : HasCurvatureForm (𝓡 n) θ fun p v w =>
    Ω₀ (π p) (rawDeriv (𝓡 n) (𝓡 m) π p v) (rawDeriv (𝓡 n) (𝓡 m) π p w))
  (hΩ : ∀ x v w, Ω x v w = 2 * Real.pi * Ω₀ x v w)
  (hA : ∀ i j, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ fun p => hitchinCoeff Ω Y J J' i j (π p)) {s : P → ℂ}
  (hs : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ s)
  (hsr : ∀ t p, s (r t p) * Complex.exp (k * t * Complex.I) = s p)
  (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ (hitchinOperator Ω X Y J J' φ π W ψ k l s))
  (hur : ∀ t p, hitchinOperator Ω X Y J J' φ π W ψ k l s (r t p) *
    Complex.exp (k * t * Complex.I) = hitchinOperator Ω X Y J J' φ π W ψ k l s p)

include hc hn hF hnd hΩ₀ hΩ hA hs hsr hu hur in
/-- The equation, with a chart of the total space over the chart of the base. -/
theorem satisfiesDeformationEquation_of_isChartOver (hk : k + l ≠ 0) {N : Type*}
    [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    {e : OpenPartialHomeomorph P (N × (κ → ℂ))}
    (he : IsChartOver (𝓡 n) (EuclideanSpace ℝ (Fin m)) π e c) {p : P} (hpe : p ∈ e.source)
    (hol : ∀ᶠ q in 𝓝 p, IsComplexLinearOver (rawDeriv (𝓡 n) (𝓡 m) π q) (J (π q))
      (covDeriv (𝓡 n) θ k s q)) :
    SatisfiesDeformationEquation (rawDeriv (𝓡 n) (𝓡 m) π p) (J (π p)) (J' (π p))
      (covDeriv (𝓡 n) θ k s p)
      (covDeriv (𝓡 n) θ k (hitchinOperator Ω X Y J J' φ π W ψ k l s) p) := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin n)) = finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 := by
    simp [hn]
  have hp : π p ∈ c.source := he.mem_source p hpe
  have hcv := fun {f : P → ℂ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ f)
    (hr : ∀ t p, f (r t p) * Complex.exp (k * t * Complex.I) = f p) {q : P} (hq : q ∈ e.source) =>
      he.covDeriv_eq hc.contMDiff_proj (θ := θ) (k := k) hq (hf.mdifferentiableAt (by simp))
        fun v => hc.covDeriv_eq_zero hdim (hf.mdifferentiableAt (by simp)) fun t => hr t q
  -- the fields in the chart
  have hpc : c (π p) ∈ c.target := c.map_source hp
  have hy2 : (e p).2 = c (π p) := he.snd_eq p hpe
  have hsymm : ∀ x ∈ c.target, ContMDiffAt 𝓘(ℝ, κ → ℂ) (𝓡 m) ∞ c.symm x := fun x hx =>
    h.contMDiffOn_symm.contMDiffAt (c.open_target.mem_nhds hx)
  have hdf : ∀ {f : M → ℝ}, (∀ x ∈ c.target, ContDiffAt ℝ ∞ (fun x => f (c.symm x)) x) →
      ∀ x ∈ c.target, ∀ v, rawDeriv (𝓡 m) 𝓘(ℝ) f (c.symm x) v = fderiv ℝ (fun x => f (c.symm x)) x
        (rawDeriv (𝓡 m) 𝓘(ℝ, κ → ℂ) c (c.symm x) v) := fun hf x hx v => by
    have h1 := rawDeriv_eq_fderiv_chart h.contMDiffOn (c.map_target hx)
      (f := _) (by rw [c.right_inv hx]; exact (hf x hx).differentiableAt (by simp)) v
    rwa [c.right_inv hx] at h1
  have hHs : ∀ i, ∀ x ∈ c.target, ContDiffAt ℝ ∞ (fun x => H i (c.symm x)) x := fun i x hx =>
    ((hF.contMDiff_function i).contMDiffAt.comp x (hsymm x hx)).contDiffAt
  have hφs : ∀ x ∈ c.target, ContDiffAt ℝ ∞ (fun x => φ (c.symm x)) x := fun x hx =>
    h.datum.contDiffOn_density.contDiffAt (c.open_target.mem_nhds hx)
  have hinv := fun x (hx : x ∈ c.target) => rawDeriv_chart_symm h.contMDiffOn h.contMDiffOn_symm hx
  have hinv' : ∀ x ∈ c.target, ∀ v, rawDeriv 𝓘(ℝ, κ → ℂ) (𝓡 m) c.symm x
      (rawDeriv (𝓡 m) 𝓘(ℝ, κ → ℂ) c (c.symm x) v) = v := fun x hx v => by
    have h1 := rawDeriv_symm_chart h.contMDiffOn h.contMDiffOn_symm (c.map_target hx) v
    rwa [c.right_inv hx] at h1
  -- the connection form in the chart
  have het : ∀ᶠ z in 𝓝 (e p), z ∈ e.target := e.open_target.mem_nhds (e.map_source hpe)
  have hϑ : ContDiffAt ℝ ∞ (pullForm θ e.symm) (e p) :=
    (contDiffOn_pullForm hc.contMDiff_form he.contMDiffOn he.contMDiffOn_symm).contDiffAt
      (e.open_target.mem_nhds (e.map_source hpe))
  have hB : ∀ᶠ z in 𝓝 (e p), ∀ v w, fderiv ℝ (pullForm θ e.symm) z (0, v) (0, w) -
      fderiv ℝ (pullForm θ e.symm) z (0, w) (0, v) = -chartForm Ω c z.2 v w := by
    filter_upwards [het] with z hz v w
    refine (fderiv_pullForm_sub hc.contMDiff_form he.contMDiffOn he.contMDiffOn_symm hΩ₀ hz
      (0, v) (0, w)).trans ?_
    change -(2 * Real.pi) * Ω₀ (π (e.symm z)) (rawDeriv (𝓡 n) (𝓡 m) π (e.symm z)
      (rawDeriv 𝓘(ℝ, N × (κ → ℂ)) (𝓡 n) e.symm z (0, v))) (rawDeriv (𝓡 n) (𝓡 m) π (e.symm z)
        (rawDeriv 𝓘(ℝ, N × (κ → ℂ)) (𝓡 n) e.symm z (0, w))) = _
    rw [he.rawDeriv_proj hz hc.contMDiff_proj, he.rawDeriv_proj hz hc.contMDiff_proj,
      he.proj_symm hz, chartForm, ContinuousLinearMap.bilinearComp_apply, hΩ]
    ring
  -- the first derivatives
  let b : ι → P → ℂ := fun i q =>
    ∑ j, hitchinCoeff Ω Y J J' i j (π q) * fieldDeriv (W j) s q
  have hrot : ∀ t p, s (r t p) = Complex.exp (-(k * t * Complex.I)) * s p := fun t p => by
    rw [← hsr t p, mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hb : ∀ i, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ (b i) := fun i => contMDiff_finsetSum fun j _ =>
    contMDiff_complex_mul (hA i j) (contMDiff_fieldDeriv hs (hF.contMDiff_lift j))
  have hbr : ∀ i t p, b i (r t p) * Complex.exp (k * t * Complex.I) = b i p := fun i t p => by
    have h1 : π (r t p) = π p := ((hc.proj_eq_iff _ _).2 ⟨t, rfl⟩).symm
    simp only [b, h1, hF.fieldDeriv_rotation hc hn hnd hs (hrot t), Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, mul_right_comm (Complex.exp _), ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, one_mul]
  have hW : ∀ (f : P → ℂ) i q, fieldDeriv (W i) f q = covDeriv (𝓡 n) θ k f q (W i q) :=
    fun f i q => by
      have h1 : covDeriv (𝓡 n) θ k f q (W i q) =
        fieldDeriv (W i) f q + ((k : ℕ) * θ q (W i q) : ℝ) * Complex.I * f q := rfl
      rw [h1, hF.form_lift, mul_zero, Complex.ofReal_zero, zero_mul, zero_mul, add_zero]
  -- derivatives along the lifts, in the chart
  have hWc : ∀ {f : P → ℂ}, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ f →
      (∀ t p, f (r t p) * Complex.exp (k * t * Complex.I) = f p) → ∀ z ∈ e.target, ∀ i,
        fieldDeriv (W i) f (e.symm z) = frameCov (pullForm θ e.symm) k (f ∘ e.symm) z
          (0, rawDeriv (𝓡 m) 𝓘(ℝ, κ → ℂ) c (c.symm z.2) (X i (c.symm z.2))) :=
    fun hf hr z hz i => by
      refine (hW _ i _).trans ((hcv hf hr (e.map_target hz) (W i (e.symm z))).trans ?_)
      have h1 : rawDeriv (𝓡 n) (𝓡 m) π (e.symm z) (W i (e.symm z)) = X i (c.symm z.2) :=
        (hF.proj_lift i (e.symm z)).trans (by rw [he.proj_symm hz])
      rw [h1, e.right_inv hz, he.proj_symm hz]
  have key := h.datum.deformation (y := e p) (hy2 ▸ hpc) hϑ k hB (H := fun i x => H i (c.symm x))
    (X := fun i x => rawDeriv (𝓡 m) 𝓘(ℝ, κ → ℂ) c (c.symm x) (X i (c.symm x)))
    (Y := fun i x => rawDeriv (𝓡 m) 𝓘(ℝ, κ → ℂ) c (c.symm x) (Y i (c.symm x)))
    (T := fun x v => rawDeriv (𝓡 m) 𝓘(ℝ, κ → ℂ) c (c.symm x) (J' (c.symm x)
      (rawDeriv 𝓘(ℝ, κ → ℂ) (𝓡 m) c.symm x v)))
    (σ := s ∘ e.symm) (υ := hitchinOperator Ω X Y J J' φ π W ψ k l s ∘ e.symm)
    (β := fun i => b i ∘ e.symm) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hk
  · intro w w' w'' hw' hw''
    have h1 := key (rawDeriv (𝓡 m) 𝓘(ℝ, κ → ℂ) c (π p) (rawDeriv (𝓡 n) (𝓡 m) π p w))
    rw [hcv hs hsr hpe, hcv hu hur hpe, hcv hu hur hpe, hw', hw'', h.complexStructure _ hp]
    refine Eq.trans ?_ h1
    rw [hy2, c.left_inv hp, rawDeriv_symm_chart h.contMDiffOn h.contMDiffOn_symm hp]
  · rw [hy2]
    exact fun i => hHs i _ hpc
  · rw [hy2]
    exact fun i a => contDiffAt_pi.1 (contDiffAt_chart_field h.contMDiffOn h.contMDiffOn_symm
      (hF.contMDiff_hamiltonian i) hpc) a
  · rw [hy2]
    exact fun i a => contDiffAt_pi.1 (contDiffAt_chart_field h.contMDiffOn h.contMDiffOn_symm
      (hF.contMDiff_dual i) hpc) a
  · rw [hy2]
    filter_upwards [c.open_target.mem_nhds hpc] with x hx i v
    rw [chartForm, ContinuousLinearMap.bilinearComp_apply, hinv' x hx, hF.form_hamiltonian,
      hdf (hHs i) x hx, hinv x hx]
  · rw [hy2]
    filter_upwards [c.open_target.mem_nhds hpc] with x hx v
    have h1 := congrArg (rawDeriv (𝓡 m) 𝓘(ℝ, κ → ℂ) c (c.symm x))
      (hF.sum_smul_dual (c.symm x) (rawDeriv 𝓘(ℝ, κ → ℂ) (𝓡 m) c.symm x v))
    rw [map_sum, hinv x hx] at h1
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1
    rw [map_smul, hdf (hHs i) x hx, hinv x hx]
  · rw [hy2]
    filter_upwards [c.open_target.mem_nhds hpc] with x hx v d
    rw [h.variation _ (c.map_target hx), hinv x hx, c.right_inv hx]
  · exact (hs.contMDiffAt.comp (e p) (he.contMDiffOn_symm.contMDiffAt
      (e.open_target.mem_nhds (e.map_source hpe)))).contDiffAt
  · have h1 : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := e.tendsto_symm hpe
    filter_upwards [het, h1.eventually hol] with z hz hzol v
    have hz2 := he.snd_mem_target hz
    have h2 : ∀ v, covDeriv (𝓡 n) θ k s (e.symm z) (rawDeriv 𝓘(ℝ, N × (κ → ℂ)) (𝓡 n) e.symm z
        (0, v)) = frameCov (pullForm θ e.symm) k (s ∘ e.symm) z (0, v) := fun v =>
      covDeriv_mfderiv θ ((he.contMDiffOn_symm.contMDiffAt
        (e.open_target.mem_nhds hz)).mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp)) k
          (0, v)
    rw [← h2, ← h2]
    refine hzol _ _ ?_
    rw [he.rawDeriv_proj hz hc.contMDiff_proj, he.rawDeriv_proj hz hc.contMDiff_proj,
      he.proj_symm hz, ← hinv' _ hz2 (J (c.symm z.2) _), h.complexStructure _ (c.map_target hz2),
      hinv _ hz2]
  · filter_upwards [het] with z hz i
    have hz2 := he.snd_mem_target hz
    have hz3 := c.map_target hz2
    have h1 := h.sum_hitchinCoeff hF hnd hz3 (((frameCov (pullForm θ e.symm) k (s ∘ e.symm) z).comp
      (ContinuousLinearMap.inr ℝ N (κ → ℂ))).comp (rawDeriv (𝓡 m) 𝓘(ℝ, κ → ℂ) c
        (c.symm z.2))).toLinearMap i
    have h2 : (b i ∘ e.symm) z = ∑ j, hitchinCoeff Ω Y J J' i j (c.symm z.2) *
        frameCov (pullForm θ e.symm) k (s ∘ e.symm) z
          (0, rawDeriv (𝓡 m) 𝓘(ℝ, κ → ℂ) c (c.symm z.2) (X j (c.symm z.2))) :=
      Finset.sum_congr rfl fun j _ => by rw [hWc hs hsr z hz, he.proj_symm hz]
    rw [h2]
    refine h1.trans ?_
    rw [hinv' _ hz2, typePart, ← h.complexStructure _ hz3, neg_mul, ← sub_eq_add_neg]
    rfl
  · filter_upwards [het] with z hz
    have hz2 := he.snd_mem_target hz
    have h1 : ∑ j, hitchinDrift Ω X Y J J' φ j (π (e.symm z)) * fieldDeriv (W j) s (e.symm z) =
        ∑ i, (rawDeriv (𝓡 m) 𝓘(ℝ) φ (π (e.symm z)) (X i (π (e.symm z))) : ℂ) * b i (e.symm z) := by
      simp only [hitchinDrift, b, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h2 : secondOrderOperator W (fun i j p => hitchinCoeff Ω Y J J' i j (π p))
        (fun j p => hitchinDrift Ω X Y J J' φ j (π p)) (fun p => k * ψ (π p)) s (e.symm z) =
        ∑ i, fieldDeriv (W i) (b i) (e.symm z) +
          ∑ i, (rawDeriv (𝓡 m) 𝓘(ℝ) φ (π (e.symm z)) (X i (π (e.symm z))) : ℂ) * b i (e.symm z) +
            k * ψ (π (e.symm z)) * s (e.symm z) := by
      rw [← h1]
      rfl
    rw [Function.comp_apply, hitchinOperator, h2, he.proj_symm hz, ← Finset.sum_add_distrib,
      neg_div, div_eq_inv_mul, ← neg_mul]
    refine congrArg (fun x : ℂ => -(4 * (k + l) : ℂ)⁻¹ * x) (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ => congrArg₂ (· + ·) ?_ ?_) rfl)
    · exact hWc (hb i) (hbr i) z hz i
    · rw [hdf hφs _ hz2]
      rfl

include hc hn hF hnd hΩ₀ hΩ hA hs hsr hu hur in
/-- **Hitchin's operator solves the equation of Hitchin's connection** on the sections that are
holomorphic near a point. -/
theorem satisfiesDeformationEquation (hk : k + l ≠ 0) {p : P} (hp : π p ∈ c.source)
    (hol : ∀ᶠ q in 𝓝 p, IsComplexLinearOver (rawDeriv (𝓡 n) (𝓡 m) π q) (J (π q))
      (covDeriv (𝓡 n) θ k s q)) :
    SatisfiesDeformationEquation (rawDeriv (𝓡 n) (𝓡 m) π p) (J (π p)) (J' (π p))
      (covDeriv (𝓡 n) θ k s p)
      (covDeriv (𝓡 n) θ k (hitchinOperator Ω X Y J J' φ π W ψ k l s) p) := by
  obtain ⟨e, hpe, he⟩ := exists_isChartOver hc.contMDiff_proj (hc.surjective_proj p) h.contMDiffOn
    h.contMDiffOn_symm hp
  exact h.satisfiesDeformationEquation_of_isChartOver hc hn hF hnd hΩ₀ hΩ hA hs hsr hu hur hk he hpe
    hol

end IsHitchinChart

end FurtherTheory.Faithful
