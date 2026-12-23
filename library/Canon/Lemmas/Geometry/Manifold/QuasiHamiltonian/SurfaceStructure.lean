/-
The fusion product of doubles and classes has one smooth structure and one form.
-/
import Canon.Geometry.Manifold.QuasiHamiltonian.Moduli
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.ModuliSpace
import Canon.Lemmas.Manifold.SmoothStructureUnique

/-!
# Uniqueness of the fusion product of doubles and classes

A manifold structure on `G^{2g} × C₁ × ⋯ × Cᵣ` for which the projections to `G` are smooth and
jointly immersive is determined by this, and for a compact group with positive form every two-form
of the fusion product on it is the same and makes it quasi-Hamiltonian with moment map
`∏ ⁅aᵢ, bᵢ⁆ ∏ cⱼ`.

## Main results

* `LieGroup.contMDiff_id_of_jointly_immersive`.
* `LieGroup.isQuasiHamiltonian_of_isSurfaceFusionForm`.
-/

open Set Function
open scoped Manifold ContDiff commutatorElement

universe u w

noncomputable section

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G] {g r : ℕ} {κ : Fin r → G}

/-- Two manifold structures on `G^{2g} × C₁ × ⋯ × Cᵣ`: if the projections are smooth for both and
form an immersion for the second, which has no boundary, the identity is smooth from the first to
the second. -/
theorem contMDiff_id_of_jointly_immersive
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
    (J : ModelWithCorners ℝ F K)
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {K' : Type*} [TopologicalSpace K']
    (J' : ModelWithCorners ℝ F' K') [J'.Boundaryless]
    [ChartedSpace K ((Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j)))]
    [ChartedSpace K' ((Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j)))]
    (h₁ : ∀ i, ContMDiff J (I.prod I) ∞
      fun p : (Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j)) => p.1 i)
    (h₂ : ∀ j, ContMDiff J I ∞
      fun p : (Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j)) => (p.2 j).1)
    (h₁' : ∀ i, ContMDiff J' (I.prod I) ∞
      fun p : (Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j)) => p.1 i)
    (h₂' : ∀ j, ContMDiff J' I ∞
      fun p : (Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j)) => (p.2 j).1)
    (h₃' : ∀ (p : (Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j)))
      (v : TangentSpace J' p), (∀ i, mfderiv J' (I.prod I) (fun q => q.1 i) p v = 0) →
        (∀ j, mfderiv J' I (fun q => (q.2 j).1) p v = 0) → v = 0) :
    ContMDiff J J' ∞
      fun p : (Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j)) => p := by
  intro p
  let φ : (Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j)) →
      (Fin g → E × E) × (Fin r → E) := fun q =>
    (fun i => extChartAt (I.prod I) (p.1 i) (q.1 i), fun j => extChartAt I (p.2 j).1 (q.2 j).1)
  have hφ : ContMDiffAt J 𝓘(ℝ, (Fin g → E × E) × (Fin r → E)) ∞ φ p :=
    (contMDiffAt_pi_space.2 fun i =>
      (contMDiffAt_extChartAt (I := I.prod I)).comp p (h₁ i p)).prodMk_space
      (contMDiffAt_pi_space.2 fun j => (contMDiffAt_extChartAt (I := I)).comp p (h₂ j p))
  have hφ' : ContMDiffAt J' 𝓘(ℝ, (Fin g → E × E) × (Fin r → E)) ∞ φ p :=
    (contMDiffAt_pi_space.2 fun i =>
      (contMDiffAt_extChartAt (I := I.prod I)).comp p (h₁' i p)).prodMk_space
      (contMDiffAt_pi_space.2 fun j => (contMDiffAt_extChartAt (I := I)).comp p (h₂' j p))
  refine Manifold.contMDiffAt_id_of_injective_mfderiv hφ hφ'
    ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
  refine h₃' p v (fun i => ?_) fun j => ?_
  · let π : ((Fin g → E × E) × (Fin r → E)) →L[ℝ] E × E :=
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)
    have c₁ := mfderiv_comp_apply (I'' := 𝓘(ℝ, E × E)) p π.mdifferentiableAt
      (hφ'.mdifferentiableAt (by simp)) v
    rw [hv, map_zero] at c₁
    have c₂ := mfderiv_comp_apply (I'' := 𝓘(ℝ, E × E)) p
      ((contMDiffAt_extChartAt (I := I.prod I) (x := p.1 i) (n := ∞)).mdifferentiableAt (by simp))
      ((h₁' i).mdifferentiableAt (by simp)) v
    refine (isInvertible_mfderiv_extChartAt (mem_extChartAt_source (p.1 i))).injective ?_
    rw [map_zero]
    exact c₂.symm.trans c₁
  · let π : ((Fin g → E × E) × (Fin r → E)) →L[ℝ] E :=
      (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ _ _)
    have c₁ := mfderiv_comp_apply (I'' := 𝓘(ℝ, E)) p π.mdifferentiableAt
      (hφ'.mdifferentiableAt (by simp)) v
    rw [hv, map_zero] at c₁
    have c₂ := mfderiv_comp_apply (I'' := 𝓘(ℝ, E)) p
      ((contMDiffAt_extChartAt (I := I) (x := (p.2 j).1) (n := ∞)).mdifferentiableAt (by simp))
      ((h₂' j).mdifferentiableAt (by simp)) v
    refine (isInvertible_mfderiv_extChartAt (mem_extChartAt_source (p.2 j).1)).injective ?_
    rw [map_zero]
    exact c₂.symm.trans c₁

/-- The action of `G` on `G^{2g} × C₁ × ⋯ × Cᵣ` by conjugation of all coordinates. -/
abbrev conjugationAction :
    MulAction G ((Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j))) :=
  MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom

attribute [local instance] conjugationAction

variable [I.Boundaryless] [T2Space G] [CompactSpace G] (m : OrthogonalStructure I G)

/-- **The fusion product of fused doubles and classes is quasi-Hamiltonian**, whatever manifold
without boundary carries its form, with moment map `∏ ⁅aᵢ, bᵢ⁆ ∏ cⱼ`, and it has one such form:
for a compact group with a positive form. -/
theorem isQuasiHamiltonian_of_isSurfaceFusionForm (hm : ∀ X, X ≠ 0 → 0 < m.form X X)
    {F K : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
    {J : ModelWithCorners ℝ F K} [J.Boundaryless]
    [ChartedSpace K ((Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j)))]
    [IsManifold J ∞ ((Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j)))]
    {ν : (p : (Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j))) →
      TangentSpace J p [⋀^Fin 2]→L[ℝ] ℝ}
    (h : m.IsSurfaceFusionForm J ν) :
    (IsQuasiHamiltonian J m ν fun p =>
      (List.ofFn fun i => ⁅(p.1 i).1, (p.1 i).2⁆).prod * (List.ofFn fun j => (p.2 j).1).prod) ∧
    ∀ ν' : (p : (Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j))) →
      TangentSpace J p [⋀^Fin 2]→L[ℝ] ℝ, m.IsSurfaceFusionForm J ν' → ν' = ν := by
  let P := (Fin g → G × G) × ((j : Fin r) → MulAction.orbit (ConjAct G) (κ j))
  obtain ⟨k, cs, hk, τ₀, h₁, h₂, h₃, -, hrange, h₄, hq⟩ := exists_moduliSpace (g := g) m hm κ
  obtain ⟨h₁', h₂', h₃'⟩ := h.isImmersion
  have hf : ContMDiff J (𝓡 k) ∞ fun p : P => p :=
    contMDiff_id_of_jointly_immersive J (𝓡 k) h₁' h₂' h₁ h₂ h₃
  have hf' : ContMDiff (𝓡 k) J ∞ fun p : P => p :=
    contMDiff_id_of_jointly_immersive (𝓡 k) J h₁ h₂ h₁' h₂' h₃'
  have hfd : MDifferentiable J (𝓡 k) fun p : P => p := hf.mdifferentiable (by simp)
  let τ₁ : Fin r → (p : P) → TangentSpace J p [⋀^Fin 2]→L[ℝ] ℝ := fun j =>
    Manifold.pullback J (𝓡 k) (fun p : P => p) (τ₀ j)
  have key : ∀ ν', m.IsSurfaceFusionForm (κ := κ) J ν' →
      ν' = Manifold.pullback J (𝓡 k) (fun p : P => p) (m.fusionProductForm (𝓡 k)
        ((List.ofFn fun i => (Manifold.pullback (𝓡 k) (I.prod I) (fun p : P => p.1 i)
            m.fusedDoubleForm, fun p : P => ⁅(p.1 i).1, (p.1 i).2⁆)) ++
          List.ofFn fun j => (τ₀ j, fun p : P => (p.2 j).1))) := fun ν' h' => by
    obtain ⟨τ, hτ, rfl⟩ := h'.exists_classForms
    have hττ : ∀ j, τ j = τ₁ j := fun j => funext fun p => by
      ext z
      rw [show z = ![z 0, z 1] from funext fun i => by fin_cases i <;> rfl]
      have hd : ∀ v : TangentSpace J p, mfderiv J I (fun q : P => (q.2 j).1) p v =
          mfderiv (𝓡 k) I (fun q : P => (q.2 j).1) p
            (mfderiv J (𝓡 k) (fun q : P => q) p v) := fun v =>
        mfderiv_comp_apply (I'' := I) p ((h₂ j).mdifferentiableAt (by simp)) (hfd p) v
      obtain ⟨ξ, hξ⟩ := hrange p (mfderiv J (𝓡 k) (fun q : P => q) p (z 0)) j
      obtain ⟨η, hη⟩ := hrange p (mfderiv J (𝓡 k) (fun q : P => q) p (z 1)) j
      rw [hτ j p (z 0) (z 1) ξ η ((hd _).trans hξ) ((hd _).trans hη)]
      refine Eq.trans (h₄ j p _ _ ξ η hξ hη).symm ?_
      rw [show τ₁ j p ![z 0, z 1] = Manifold.pullback J (𝓡 k) (fun p : P => p) (τ₀ j) p ![z 0, z 1]
        from rfl, Manifold.pullback_apply]
      exact congrArg (τ₀ j p) (funext fun i => by fin_cases i <;> rfl)
    rw [pullback_fusionProductForm m hfd]
    · simp only [List.map_append, List.map_ofFn]
      refine congrArg (m.fusionProductForm J) (congrArg₂ (· ++ ·)
        (List.ofFn_inj.2 (funext fun i => Prod.ext ?_ rfl))
        (List.ofFn_inj.2 (funext fun j => Prod.ext (hττ j) rfl)))
      exact Manifold.pullback_comp_form (g := fun p : P => p.1 i) (f := fun p : P => p)
        ((h₁ i).mdifferentiable (by simp)) hfd m.fusedDoubleForm
    · simp only [List.mem_append, List.mem_ofFn]
      rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · have a : ContMDiff (𝓡 k) I ∞ fun p : P => (p.1 i).1 :=
          (contMDiff_fst (I := I) (J := I)).comp (h₁ i)
        have b : ContMDiff (𝓡 k) I ∞ fun p : P => (p.1 i).2 :=
          (contMDiff_snd (I := I) (J := I)).comp (h₁ i)
        exact (((a.mul b).mul a.inv).mul b.inv).mdifferentiable (by simp)
      · exact (h₂ j).mdifferentiable (by simp)
  refine ⟨?_, fun ν' h' => (key ν' h').trans (key ν h).symm⟩
  have := hq.comap hf hf' (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  rw [key ν h]
  exact this

end LieGroup

end
