/-
The function of order zero of Hitchin's operator.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Operator.FamilyPrimitive
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Transgression

/-!
# The function of order zero of Hitchin's operator

On a Kähler manifold whose closed one-forms are exact, the closed one-form of the variation of the
connection form of a Hamiltonian frame is the differential of a function.  Twice this function
solves the equation of type `(0, 1)` for the function of order zero of Hitchin's operator.

## Main results

* `FurtherTheory.Faithful.IsHamiltonianFamily.exists_potential`
-/

open Filter Manifold Matrix QuantumRep.SUn Disproofs
open scoped Manifold Topology ContDiff ComplexConjugate

noncomputable section

namespace FurtherTheory.Faithful

/-- The differential of a real function as a complex function. -/
theorem rawDeriv_ofReal_comp {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ) f x) (v : E) :
    rawDeriv I 𝓘(ℝ, ℂ) (fun x => (f x : ℂ)) x v = (rawDeriv I 𝓘(ℝ) f x v : ℂ) :=
  congrArg (fun L : E →L[ℝ] ℂ => L v)
    (Complex.ofRealCLM.hasMFDerivAt.comp x hf.hasMFDerivAt).mfderiv

/-- The parts of a combination of linear forms. -/
theorem typePart_sum_add_trace {V ι : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι] (c : ℂ)
    (a : ι → ℂ) (L : ι → V → ℂ) (N : Matrix ι ι ℂ) (K : ι → ι → V → ℂ) (v : V) :
    typePart c (fun v => ∑ i, a i * L i v + (N * of fun i j => K i j v).trace) v =
      ∑ i, a i * typePart c (L i) v + (N * of fun i j => typePart c (K i j) v).trace := by
  simp only [typePart, Matrix.trace, diag_apply, mul_apply, of_apply, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_add, mul_add, mul_add, mul_add]
  simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
  have h1 : ∀ j, N i j * (2⁻¹ * (c * K j i (Complex.I • v))) =
      2⁻¹ * (c * (N i j * K j i (Complex.I • v))) := fun j => by ring
  have h2 : ∀ j, N i j * (2⁻¹ * K j i v) = 2⁻¹ * (N i j * K j i v) := fun j => by ring
  simp only [h1, h2]
  ring

namespace IsHamiltonianFamily

variable {m n : ℕ} {M T : Type} {P : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [TopologicalSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) P] {ι : Type*} [Fintype ι] [IsManifold (𝓡 m) ∞ M]
  [IsManifold (𝓡 n) ∞ P] [NormedAddCommGroup T] [NormedSpace ℝ T]
  {r : ℝ → P → P} {π : P → M} {θ : Π p : P, TangentSpace (𝓡 n) p →L[ℝ] ℝ}
  {Ω : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ} {H : ι → M → ℝ}
  {X Y : ι → M → EuclideanSpace ℝ (Fin m)} {W : ι → Π p : P, TangentSpace (𝓡 n) p}
  {J J' : T → M → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {φ φ' : T → M → ℝ} {e : T}
  (h : IsHamiltonianFamily π θ Ω H X Y W J J' φ φ' e)
  [T2Space M] [T2Space P] {κ : Type*} [Fintype κ] [DecidableEq κ] {l : ℕ}
  (hc : IsCircleConnection (E := EuclideanSpace ℝ (Fin m)) r π θ) (hπ : Function.Surjective π)
  {Ω₀ : M → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ}
  (hΩ₀ : HasCurvatureForm (𝓡 n) θ fun p v w =>
    Ω₀ (π p) (rawDeriv (𝓡 n) (𝓡 m) π p v) (rawDeriv (𝓡 n) (𝓡 m) π p w))
  (hΩ : ∀ x v w, Ω x v w = 2 * Real.pi * Ω₀ x v w)
  (hchart : ∀ y x, ∃ c : OpenPartialHomeomorph M (κ → ℂ), x ∈ c.source ∧
    IsHitchinChart Ω (J y) 0 (φ y) 0 l c 0)

include h hc hπ hΩ₀ hΩ hchart

/-- The closed one-form of the variation of the connection form has a primitive. -/
theorem exists_primitive [PreconnectedSpace M]
    (hexact : ∀ γ : (x : M) → TangentSpace (𝓡 m) x [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothForm (𝓡 m) γ →
      Manifold.extDeriv (𝓡 m) γ = 0 → ∃ f : M → ℝ, MDifferentiable (𝓡 m) 𝓘(ℝ) f ∧
        ∀ x w, mfderiv (𝓡 m) 𝓘(ℝ) f x w = γ x ![w]) :
    ∃ F : T → M → ℂ, ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ, ℂ) ∞ (fun q : T × M => F q.1 q.2) ∧
      ∀ y x v, rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (F y) x v =
        ∑ i, connVariation Ω X Y (J y) (J' y) (φ y) (φ' y) i x *
            (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H i) x v : ℂ) +
          (projVariation H Y (J y) (J' y) x * of fun i j =>
            rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (fun x => projMatrix H Y (J y) x i j) x v).trace := by
  have hH : ∀ i x v, rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (fun x => (H i x : ℂ)) x v =
      (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H i) x v : ℂ) := fun i x v =>
    rawDeriv_ofReal_comp ((h.frame.contMDiff_function i).mdifferentiableAt (by simp)) v
  let f : ι ⊕ ι × ι → T → M → ℂ := fun j y x => j.elim
    (fun i => connVariation Ω X Y (J y) (J' y) (φ y) (φ' y) i x)
    fun p => projVariation H Y (J y) (J' y) x p.1 p.2
  let g : ι ⊕ ι × ι → T → M → ℂ := fun j y x => j.elim (fun i => (H i x : ℂ))
    fun p => projMatrix H Y (J y) x p.2 p.1
  have hf : ∀ j, ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ, ℂ) ∞ fun q : T × M => f j q.1 q.2 := by
    intro j
    rcases j with i | p
    · exact h.contMDiff_connVariation i
    · exact h.contMDiff_projVariation p.1 p.2
  have hg : ∀ j, ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ, ℂ) ∞ fun q : T × M => g j q.1 q.2 := by
    intro j
    rcases j with i | p
    · exact Complex.ofRealCLM.contDiff.comp_contMDiff
        ((h.frame.contMDiff_function i).comp contMDiff_snd)
    · exact h.contMDiff_projMatrix p.2 p.1
  obtain ⟨F, hF, hF'⟩ := exists_primitive_sum hexact hf hg fun y x v w => by
    have h1 := h.sum_deriv_variation hc hπ hΩ₀ hΩ hchart y x v w
    simp only [← hH] at h1
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    exact h1
  refine ⟨F, hF, fun y x v => ?_⟩
  rw [hF', Fintype.sum_sum_type, Fintype.sum_prod_type]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (hH i x v)) rfl

omit hchart in
/-- The primitive of the closed one-form solves an equation of type `(0, 1)`. -/
theorem typePart_primitive {y : T} {c : OpenPartialHomeomorph M (κ → ℂ)}
    (hcy : IsHitchinChart Ω (J y) 0 (φ y) 0 l c 0) {F : M → ℂ} (hFs : ContMDiff (𝓡 m) 𝓘(ℝ, ℂ) ∞ F)
    (hF : ∀ x v, rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) F x v =
      ∑ i, connVariation Ω X Y (J y) (J' y) (φ y) (φ' y) i x *
          (rawDeriv (𝓡 m) 𝓘(ℝ, ℝ) (H i) x v : ℂ) +
        (projVariation H Y (J y) (J' y) x *
          of fun i j => rawDeriv (𝓡 m) 𝓘(ℝ, ℂ) (fun x => projMatrix H Y (J y) x i j) x v).trace)
    {μ : κ → κ → (κ → ℂ) → ℂ} (hμ : ∀ a d, ContDiffOn ℝ ∞ (μ a d) c.target)
    (hT : ∀ x ∈ c.source, ∀ v d, rawDeriv (𝓡 m) 𝓘(ℝ, κ → ℂ) c x (J' y x v) d =
      ∑ a, conj (rawDeriv (𝓡 m) 𝓘(ℝ, κ → ℂ) c x v a) * μ a d (c x)) {x : κ → ℂ}
    (hx : x ∈ c.target) (b : κ) :
    typePart Complex.I (fderiv ℝ (fun x => F (c.symm x)) x) (Pi.single b 1) =
      -(Complex.I / 2) * ∑ e, (typePart (-Complex.I) (fderiv ℝ (μ b e) x) (Pi.single e 1) +
        densityForm (chartForm Ω c) (fun x => φ y (c.symm x)) e x * μ b e x) := by
  have hφ : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ (φ y) :=
    h.contMDiff_density.comp (contMDiff_const.prodMk contMDiff_id)
  have hfd : ∀ v', fderiv ℝ (fun x => F (c.symm x)) x v' =
      ∑ i, connVariation Ω X Y (J y) (J' y) (φ y) (φ' y) i (c.symm x) *
          (fderiv ℝ (fun x => H i (c.symm x)) x v' : ℂ) +
        (projVariation H Y (J y) (J' y) (c.symm x) *
          of fun i j => fderiv ℝ (fun x => projMatrix H Y (J y) (c.symm x) i j) x v').trace :=
    fun v' => by
      obtain ⟨v, rfl⟩ : ∃ v, rawDeriv (𝓡 m) 𝓘(ℝ, κ → ℂ) c (c.symm x) v = v' :=
        ⟨_, rawDeriv_chart_symm hcy.contMDiffOn hcy.contMDiffOn_symm hx v'⟩
      rw [hcy.fderiv_chart hFs hx, hF]
      simp only [hcy.fderiv_chart (h.frame.contMDiff_function _) hx,
        hcy.fderiv_chart (h.contMDiff_projMatrix_apply y _ _) hx]
  have key := hcy.sum_variation h.frame hc hπ hΩ₀ hΩ hφ
    (A := fun i j x => projMatrix H Y (J y) x i j) (fun _ _ _ => rfl) (T := J' y) hμ hT
    (z := fun i j x => endForm Ω Y (J' y) x i j) (fun i j =>
      (h.contMDiff_endForm i j).comp (f := fun x : M => (y, x))
        (contMDiff_const.prodMk contMDiff_id)) (fun _ _ _ => rfl) hx b
  obtain ⟨s, hs⟩ : ∃ s : ι → ℂ, ∀ i, s i =
      typePart Complex.I (fun v => (fderiv ℝ (fun x => H i (c.symm x)) x v : ℂ)) (Pi.single b 1) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Matrix ι ι ℂ, D = of fun i j =>
      typePart Complex.I (fderiv ℝ (fun x => projMatrix H Y (J y) (c.symm x) i j) x)
        (Pi.single b 1) := ⟨_, rfl⟩
  -- the projections have no part of type `(0, 1)`
  have hz : ∀ j, ∑ i, projForm Ω Y (J y) (c.symm x) i j * s i = 0 := fun j => by
    let L : (κ → ℂ) →ₗ[ℝ] ℂ :=
      (Complex.ofRealCLM.comp ((chartForm Ω c x).flip (coordField c (Y j) x))).toLinearMap
    have h1 : ∀ i, projForm Ω Y (J y) (c.symm x) i j =
        ∑ a, coordField c (Y i) x a * typePart (-Complex.I) L (Pi.single a 1) := fun i => by
      rw [← (typePart_eq_sum L _).1]
      change _ = typePart (-Complex.I) (fun v => (chartForm Ω c x v (coordField c (Y j) x) : ℂ)) _
      simp only [projForm, complexPart, typePart, coordField,
        ← hcy.complexStructure _ (c.map_target hx), hcy.chartForm_chart hx]
    simp only [h1, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h2 := (sum_mul_typePart (hcy.frame_chart h.frame hx).2.2.2.2 a b).2
    simp only [← hs] at h2
    simp only [mul_right_comm _ _ (s _), ← Finset.sum_mul, h2, zero_mul]
  have h1 : typePart Complex.I (fderiv ℝ (fun x => F (c.symm x)) x) (Pi.single b 1) =
      ∑ i, connVariation Ω X Y (J y) (J' y) (φ y) (φ' y) i (c.symm x) * s i +
        (projVariation H Y (J y) (J' y) (c.symm x) * D).trace := by
    rw [funext hfd, typePart_sum_add_trace, hD]
    simp only [hs]
  have h2 : projVariation H Y (J y) (J' y) (c.symm x) = (-(Complex.I / 2)) •
      (projMatrix H Y (J y) (c.symm x) * endMatrix H Y (J' y) (c.symm x) -
        endMatrix H Y (J' y) (c.symm x) * projMatrix H Y (J y) (c.symm x)) := by
    rw [projVariation, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  simp only [← hs] at key
  rw [← hD] at key
  rw [h1, h2, ← key, Matrix.smul_mul, trace_smul, smul_eq_mul, mul_add, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ rfl
  simp only [connVariation, add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm (γ := ι)]
  simp only [← Finset.mul_sum, hz, mul_zero, Finset.sum_const_zero, add_zero]

/-- **The function of order zero of Hitchin's operator** over a family of complex structures. -/
theorem exists_potential [PreconnectedSpace M]
    (hexact : ∀ γ : (x : M) → TangentSpace (𝓡 m) x [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothForm (𝓡 m) γ →
      Manifold.extDeriv (𝓡 m) γ = 0 → ∃ f : M → ℝ, MDifferentiable (𝓡 m) 𝓘(ℝ) f ∧
        ∀ x w, mfderiv (𝓡 m) 𝓘(ℝ) f x w = γ x ![w]) :
    ∃ ψ : T → M → ℂ, ContMDiff (𝓘(ℝ, T).prod (𝓡 m)) 𝓘(ℝ, ℂ) ∞ (fun q : T × M => ψ q.1 q.2) ∧
      ∀ y (c : OpenPartialHomeomorph M (κ → ℂ)), IsHitchinChart Ω (J y) 0 (φ y) 0 l c 0 →
        ∀ μ : κ → κ → (κ → ℂ) → ℂ, (∀ a d, ContDiffOn ℝ ∞ (μ a d) c.target) →
          (∀ x ∈ c.source, ∀ v d, rawDeriv (𝓡 m) 𝓘(ℝ, κ → ℂ) c x (J' y x v) d =
            ∑ a, conj (rawDeriv (𝓡 m) 𝓘(ℝ, κ → ℂ) c x v a) * μ a d (c x)) →
          ∀ x ∈ c.target, ∀ b,
            typePart Complex.I (fderiv ℝ (fun x => ψ y (c.symm x)) x) (Pi.single b 1) =
              -Complex.I * ∑ e, (typePart (-Complex.I) (fderiv ℝ (μ b e) x) (Pi.single e 1) +
                densityForm (chartForm Ω c) (fun x => φ y (c.symm x)) e x * μ b e x) := by
  obtain ⟨F, hF, hF'⟩ := h.exists_primitive hc hπ hΩ₀ hΩ hchart hexact
  refine ⟨fun y x => 2 * F y x, contMDiff_complex_mul contMDiff_const hF,
    fun y c hcy μ hμ hT x hx b => ?_⟩
  have hFy : ContMDiff (𝓡 m) 𝓘(ℝ, ℂ) ∞ (F y) :=
    hF.comp (f := fun x : M => (y, x)) (contMDiff_const.prodMk contMDiff_id)
  have h1 := h.typePart_primitive hc hπ hΩ₀ hΩ hcy hFy (hF' y) hμ hT hx b
  have h2 : DifferentiableAt ℝ (fun x => F y (c.symm x)) x :=
    (hFy.contMDiffAt.comp _ (hcy.contMDiffOn_symm.contMDiffAt
      (c.open_target.mem_nhds hx))).contDiffAt.differentiableAt (by simp)
  have h3 : ∀ v, fderiv ℝ (fun x => 2 * F y (c.symm x)) x v =
      2 * fderiv ℝ (fun x => F y (c.symm x)) x v := fun v => by
    rw [(h2.hasFDerivAt.const_mul (2 : ℂ)).fderiv]
    rfl
  rw [typePart, h3, h3]
  rw [typePart] at h1
  linear_combination 2 * h1

end IsHamiltonianFamily

end FurtherTheory.Faithful
