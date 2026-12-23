/-
Internal fusion and fusion products of quasi-Hamiltonian spaces.
-/
import Canon.Geometry.Manifold.QuasiHamiltonian
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.CartanForm
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Fusion

/-!
# Fusion of quasi-Hamiltonian spaces

The exterior derivative comes from the identity for `χ` at a product of two maps, the moment map
condition and the non-degeneracy from linear algebra at each point.

## Main results

* `LieGroup.isQuasiHamiltonian_internalFusion`.
* `LieGroup.isQuasiHamiltonian_fusionProduct`.
-/

open Set Function
open scoped Manifold ContDiff

universe u v w

noncomputable section

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- Internal fusion of a quasi-Hamiltonian space of `G × G × G'`. -/
theorem isQuasiHamiltonian_internalFusion {E' H' G' : Type u} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] [TopologicalSpace G'] [ChartedSpace H' G']
    [Group G'] [LieGroup I' ∞ G']
    (m : OrthogonalStructure I G) (hm : ∀ X, X ≠ 0 → 0 < m.form X X)
    (m' : OrthogonalStructure I' G') (hm' : ∀ X, X ≠ 0 → 0 < m'.form X X)
    {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
    (J : ModelWithCorners ℝ F K) [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M]
    [MulAction (G × G × G') M] (σ : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ)
    (Φ₁ Φ₂ : M → G) (Φ₃ : M → G')
    (h : IsQuasiHamiltonian J (m.prod (m.prod m')) σ (fun x => (Φ₁ x, Φ₂ x, Φ₃ x))) :
    letI : MulAction (G × G') M := MulAction.compHom M
      ((MonoidHom.fst G G').prod ((MonoidHom.fst G G').prod (MonoidHom.snd G G')))
    IsQuasiHamiltonian J (m.prod m') (m.fusionForm J σ Φ₁ Φ₂)
      (fun x => (Φ₁ x * Φ₂ x, Φ₃ x)) := by
  let act : MulAction (G × G') M := MulAction.compHom M
    ((MonoidHom.fst G G').prod ((MonoidHom.fst G G').prod (MonoidHom.snd G G')))
  have := h.contMDiffSMul
  have hφ : ContMDiff (I.prod I') (I.prod (I.prod I')) ∞
      ((MonoidHom.fst G G').prod ((MonoidHom.fst G G').prod (MonoidHom.snd G G'))) :=
    contMDiff_fst.prodMk (contMDiff_fst.prodMk contMDiff_snd)
  have h₁ : ContMDiff J I ∞ Φ₁ := contMDiff_fst.comp h.contMDiff_momentMap
  have h₂ : ContMDiff J I ∞ Φ₂ :=
    contMDiff_fst.comp (contMDiff_snd.comp h.contMDiff_momentMap)
  have h₃ : ContMDiff J I' ∞ Φ₃ :=
    contMDiff_snd.comp (contMDiff_snd.comp h.contMDiff_momentMap)
  have d₁ := h₁.mdifferentiable (by simp)
  have d₂ := h₂.mdifferentiable (by simp)
  have d₃ := h₃.mdifferentiable (by simp)
  refine isQuasiHamiltonian_of_disjoint (m.prod_pos m' hm hm')
    (MulAction.contMDiffSMul_compHom hφ) (isSmoothForm_fusionForm m h.isSmoothForm h₁ h₂)
    ((h₁.mul h₂).prodMk h₃) (fun g x => ?_) (fun g => ?_) ?_
    (fusion_moment_apply h h₁ h₂ h₃) (fusion_disjoint_apply h h₁ h₂ h₃ hm)
  · have e := h.momentMap_smul (g.1, g.1, g.2) x
    refine Prod.ext ?_ (congrArg (fun z : G × G × G' => z.2.2) e)
    show Φ₁ ((g.1, g.1, g.2) • x) * Φ₂ ((g.1, g.1, g.2) • x) = g.1 * (Φ₁ x * Φ₂ x) * g.1⁻¹
    rw [show Φ₁ ((g.1, g.1, g.2) • x) = g.1 * Φ₁ x * g.1⁻¹ from congrArg Prod.fst e,
      show Φ₂ ((g.1, g.1, g.2) • x) = g.1 * Φ₂ x * g.1⁻¹ from
        congrArg (fun z : G × G × G' => z.2.1) e]
    simp [mul_assoc]
  · refine pullback_smul_fusionForm (g := g.1) (h.pullback_smul (g.1, g.1, g.2))
      (fun x => mdifferentiableAt_const_smul (I.prod (I.prod I')) (g.1, g.1, g.2) x) d₁ d₂
      (fun x => congrArg Prod.fst (h.momentMap_smul (g.1, g.1, g.2) x))
      fun x => congrArg (fun z : G × G × G' => z.2.1) (h.momentMap_smul (g.1, g.1, g.2) x)
  · rw [extDeriv_fusionForm m h.isSmoothForm h₁ h₂, h.extDeriv_eq,
      pullback_cartanThreeForm_prodMk m m' (f := fun y => Φ₁ y * Φ₂ y)
        ((h₁.mul h₂).mdifferentiable (by simp)) d₃,
      pullback_cartanThreeForm_prodMk m (m.prod m') d₁ (d₂.prodMk d₃),
      pullback_cartanThreeForm_prodMk m m' d₂ d₃]
    abel

set_option maxHeartbeats 1600000 in
/-- The fusion product of two quasi-Hamiltonian `G`-spaces. -/
theorem isQuasiHamiltonian_fusionProduct
    (m : OrthogonalStructure I G) (hm : ∀ X, X ≠ 0 → 0 < m.form X X)
    {F₁ K₁ F₂ K₂ : Type w} {M₁ M₂ : Type v}
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [TopologicalSpace K₁] (J₁ : ModelWithCorners ℝ F₁ K₁) [TopologicalSpace M₁]
    [ChartedSpace K₁ M₁] [IsManifold J₁ ∞ M₁] [MulAction G M₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [TopologicalSpace K₂] (J₂ : ModelWithCorners ℝ F₂ K₂) [TopologicalSpace M₂]
    [ChartedSpace K₂ M₂] [IsManifold J₂ ∞ M₂] [MulAction G M₂]
    (σ₁ : (x : M₁) → TangentSpace J₁ x [⋀^Fin 2]→L[ℝ] ℝ) (Ψ₁ : M₁ → G)
    (σ₂ : (x : M₂) → TangentSpace J₂ x [⋀^Fin 2]→L[ℝ] ℝ) (Ψ₂ : M₂ → G)
    (h₁ : IsQuasiHamiltonian J₁ m σ₁ Ψ₁) (h₂ : IsQuasiHamiltonian J₂ m σ₂ Ψ₂) :
    IsQuasiHamiltonian (J₁.prod J₂) m
      (m.fusionForm (J₁.prod J₂)
        (fun p : M₁ × M₂ =>
          (σ₁ p.1).compContinuousLinearMap (mfderiv (J₁.prod J₂) J₁ Prod.fst p) +
            (σ₂ p.2).compContinuousLinearMap (mfderiv (J₁.prod J₂) J₂ Prod.snd p))
        (fun p : M₁ × M₂ => Ψ₁ p.1) (fun p => Ψ₂ p.2))
      (fun p : M₁ × M₂ => Ψ₁ p.1 * Ψ₂ p.2) := by
  have := h₁.contMDiffSMul
  have := h₂.contMDiffSMul
  set σ₀ := Manifold.pullback (J₁.prod J₂) J₁ (Prod.fst : M₁ × M₂ → M₁) σ₁ +
    Manifold.pullback (J₁.prod J₂) J₂ (Prod.snd : M₁ × M₂ → M₂) σ₂ with hσ₀
  show IsQuasiHamiltonian (J₁.prod J₂) m (m.fusionForm (J₁.prod J₂) σ₀ _ _) _
  have c₁ : ContMDiff (J₁.prod J₂) I ∞ fun p : M₁ × M₂ => Ψ₁ p.1 :=
    h₁.contMDiff_momentMap.comp contMDiff_fst
  have c₂ : ContMDiff (J₁.prod J₂) I ∞ fun p : M₁ × M₂ => Ψ₂ p.2 :=
    h₂.contMDiff_momentMap.comp contMDiff_snd
  have e₁ := h₁.contMDiff_momentMap.mdifferentiable (by simp)
  have e₂ := h₂.contMDiff_momentMap.mdifferentiable (by simp)
  have hs₀ : Manifold.IsSmoothForm (J₁.prod J₂) σ₀ :=
    (h₁.isSmoothForm.pullback contMDiff_fst).add (h₂.isSmoothForm.pullback contMDiff_snd)
  have hval : ∀ (p : M₁ × M₂) (u w : F₁ × F₂),
      (σ₀ p).toBilin u w = (σ₁ p.1).toBilin u.1 w.1 + (σ₂ p.2).toBilin u.2 w.2 := fun p u w => by
    have f₁ : (fun i => (ContinuousLinearMap.fst ℝ F₁ F₂) (![u, w] i)) = ![u.1, w.1] :=
      funext fun i => by fin_cases i <;> rfl
    have f₂ : (fun i => (ContinuousLinearMap.snd ℝ F₁ F₂) (![u, w] i)) = ![u.2, w.2] :=
      funext fun i => by fin_cases i <;> rfl
    show Manifold.pullback (J₁.prod J₂) J₁ Prod.fst σ₁ p ![u, w] +
      Manifold.pullback (J₁.prod J₂) J₂ Prod.snd σ₂ p ![u, w] = _
    rw [Manifold.pullback_apply, Manifold.pullback_apply, mfderiv_fst, mfderiv_snd]
    exact congrArg₂ (fun a b : ℝ => a + b) (congrArg (σ₁ p.1) f₁) (congrArg (σ₂ p.2) f₂)
  have ha₁ : ∀ (p : M₁ × M₂) (u : F₁ × F₂), momentDeriv I (J₁.prod J₂) (fun p => Ψ₁ p.1) p u =
      momentDeriv I J₁ Ψ₁ p.1 u.1 := fun p u => by
    have e := momentDeriv_comp (J := J₁.prod J₂) (f := Prod.fst) (x := p) (e₁ p.1)
      mdifferentiableAt_fst u
    rw [mfderiv_fst] at e
    exact e
  have ha₂ : ∀ (p : M₁ × M₂) (u : F₁ × F₂), momentDeriv I (J₁.prod J₂) (fun p => Ψ₂ p.2) p u =
      momentDeriv I J₂ Ψ₂ p.2 u.2 := fun p u => by
    have e := momentDeriv_comp (J := J₁.prod J₂) (f := Prod.snd) (x := p) (e₂ p.2)
      mdifferentiableAt_snd u
    rw [mfderiv_snd] at e
    exact e
  let v₁ : (p : M₁ × M₂) → E →ₗ[ℝ] F₁ × F₂ := fun p =>
    LinearMap.inl ℝ F₁ F₂ ∘ₗ infinitesimalAt (G := G) I J₁ p.1
  let v₂ : (p : M₁ × M₂) → E →ₗ[ℝ] F₁ × F₂ := fun p =>
    LinearMap.inr ℝ F₁ F₂ ∘ₗ infinitesimalAt (G := G) I J₂ p.2
  have hv : ∀ (p : M₁ × M₂) (ξ : E),
      infinitesimalAt (G := G) I (J₁.prod J₂) p ξ = v₁ p ξ + v₂ p ξ := fun p ξ =>
    (mfderiv_orbitMap_prod p ξ).trans (Prod.ext (add_zero _).symm (zero_add _).symm)
  have hm₁ : ∀ (p : M₁ × M₂) (ξ : E) (w : F₁ × F₂), (σ₀ p).toBilin (v₁ p ξ) w =
      2⁻¹ * m.bilin ξ (momentDeriv I (J₁.prod J₂) (fun p => Ψ₁ p.1) p w +
        adjointEquiv I (Ψ₁ p.1) (momentDeriv I (J₁.prod J₂) (fun p => Ψ₁ p.1) p w)) :=
    fun p ξ w => by
      refine (hval p _ w).trans (Eq.trans ?_ ((h₁.moment p.1 ξ w.1).trans (by rw [ha₁])))
      show _ + (σ₂ p.2).toBilin 0 w.2 = _
      rw [map_zero]
      exact add_zero _
  have hm₂ : ∀ (p : M₁ × M₂) (ξ : E) (w : F₁ × F₂), (σ₀ p).toBilin (v₂ p ξ) w =
      2⁻¹ * m.bilin ξ (momentDeriv I (J₁.prod J₂) (fun p => Ψ₂ p.2) p w +
        adjointEquiv I (Ψ₂ p.2) (momentDeriv I (J₁.prod J₂) (fun p => Ψ₂ p.2) p w)) :=
    fun p ξ w => by
      refine (hval p _ w).trans (Eq.trans ?_ ((h₂.moment p.2 ξ w.2).trans (by rw [ha₂])))
      show (σ₁ p.1).toBilin 0 w.1 + _ = _
      rw [map_zero]
      exact zero_add _
  have h₁₁ : ∀ (p : M₁ × M₂) ξ, momentDeriv I (J₁.prod J₂) (fun p => Ψ₁ p.1) p (v₁ p ξ) =
      (adjointEquiv I (Ψ₁ p.1)).symm ξ - ξ := fun p ξ =>
    (ha₁ p _).trans (momentDeriv_infinitesimalAt (e₁ p.1) (fun g => h₁.momentMap_smul g p.1) ξ)
  have h₁₂ : ∀ (p : M₁ × M₂) ξ, momentDeriv I (J₁.prod J₂) (fun p => Ψ₁ p.1) p (v₂ p ξ) = 0 :=
    fun p ξ => (ha₁ p _).trans (map_zero _)
  have h₂₁ : ∀ (p : M₁ × M₂) ξ, momentDeriv I (J₁.prod J₂) (fun p => Ψ₂ p.2) p (v₁ p ξ) = 0 :=
    fun p ξ => (ha₂ p _).trans (map_zero _)
  have h₂₂ : ∀ (p : M₁ × M₂) ξ, momentDeriv I (J₁.prod J₂) (fun p => Ψ₂ p.2) p (v₂ p ξ) =
      (adjointEquiv I (Ψ₂ p.2)).symm ξ - ξ := fun p ξ =>
    (ha₂ p _).trans (momentDeriv_infinitesimalAt (e₂ p.2) (fun g => h₂.momentMap_smul g p.2) ξ)
  have hprod : ∀ (p : M₁ × M₂) w,
      momentDeriv I (J₁.prod J₂) (fun p => Ψ₁ p.1 * Ψ₂ p.2) p w =
        (adjointEquiv I (Ψ₂ p.2)).symm (momentDeriv I (J₁.prod J₂) (fun p => Ψ₁ p.1) p w) +
          momentDeriv I (J₁.prod J₂) (fun p => Ψ₂ p.2) p w := fun p w =>
    momentDeriv_mul ((c₁ p).mdifferentiableAt (by simp)) ((c₂ p).mdifferentiableAt (by simp)) w
  have hF := fusionForm_toBilin (J := J₁.prod J₂) (m := m) (σ := σ₀)
    (Φ₁ := fun p : M₁ × M₂ => Ψ₁ p.1) (Φ₂ := fun p : M₁ × M₂ => Ψ₂ p.2)
  refine isQuasiHamiltonian_of_disjoint hm inferInstance (isSmoothForm_fusionForm m hs₀ c₁ c₂)
    (c₁.mul c₂) (fun g p => ?_) (fun g => ?_) ?_ (fun p ξ w => ?_) (fun p u hu hau => ?_)
  · show Ψ₁ (g • p.1) * Ψ₂ (g • p.2) = _
    rw [h₁.momentMap_smul, h₂.momentMap_smul]
    simp [mul_assoc]
  · refine pullback_smul_fusionForm (g := g) ?_
      (fun p => mdifferentiableAt_const_smul I g p) (c₁.mdifferentiable (by simp))
      (c₂.mdifferentiable (by simp)) (fun p => h₁.momentMap_smul g p.1)
      (fun p => h₂.momentMap_smul g p.2)
    have hg : MDifferentiable (J₁.prod J₂) (J₁.prod J₂) fun p : M₁ × M₂ => g • p :=
      mdifferentiableAt_const_smul I g
    rw [hσ₀, Manifold.pullback_add, ← Manifold.pullback_comp_form mdifferentiable_fst hg,
      ← Manifold.pullback_comp_form mdifferentiable_snd hg]
    exact congrArg₂ (· + ·)
      ((Manifold.pullback_comp_form (mdifferentiableAt_const_smul I g) mdifferentiable_fst σ₁).trans
        (by rw [h₁.pullback_smul]))
      ((Manifold.pullback_comp_form (mdifferentiableAt_const_smul I g) mdifferentiable_snd σ₂).trans
        (by rw [h₂.pullback_smul]))
  · rw [extDeriv_fusionForm m hs₀ c₁ c₂, hσ₀,
      Manifold.extDeriv_add (h₁.isSmoothForm.pullback contMDiff_fst)
        (h₂.isSmoothForm.pullback contMDiff_snd),
      Manifold.extDeriv_pullback h₁.isSmoothForm contMDiff_fst,
      Manifold.extDeriv_pullback h₂.isSmoothForm contMDiff_snd, h₁.extDeriv_eq, h₂.extDeriv_eq,
      ← neg_one_smul ℝ (Manifold.pullback J₁ I Ψ₁ m.cartanThreeForm),
      ← neg_one_smul ℝ (Manifold.pullback J₂ I Ψ₂ m.cartanThreeForm), Manifold.pullback_smul,
      Manifold.pullback_smul, ← Manifold.pullback_comp_form e₁ mdifferentiable_fst,
      ← Manifold.pullback_comp_form e₂ mdifferentiable_snd]
    show _ = -Manifold.pullback (J₁.prod J₂) I (fun p : M₁ × M₂ => Ψ₁ p.1 * Ψ₂ p.2) _
    simp only [Function.comp_def]
    module
  · rw [hv, hprod]
    refine (QuasiHamiltonian.fusion_moment m.bilin_comm (m.bilin_adjointEquiv (Ψ₁ p.1))
      (m.bilin_adjointEquiv (Ψ₂ p.2)) (hm₁ p) (hm₂ p) (h₁₁ p) (h₁₂ p) (h₂₁ p) (h₂₂ p)
      (hF p) ξ w).trans ?_
    have hmul : ∀ z : E, adjointEquiv I (Ψ₁ p.1 * Ψ₂ p.2) z =
        adjointEquiv I (Ψ₁ p.1) (adjointEquiv I (Ψ₂ p.2) z) := fun z => adjointRep_mul _ _ z
    simp only [hmul]
    rfl
  · rw [hprod] at hau
    refine QuasiHamiltonian.fusion_disjoint (A₃ := LinearEquiv.refl ℝ PUnit.{1}) (a₃ := 0) (v₃ := 0)
        m.bilin_comm (m.bilin_eq_zero hm)
      (m.bilin_adjointEquiv (Ψ₁ p.1)) (m.bilin_adjointEquiv (Ψ₂ p.2)) (σ₀ p).isAlt_toBilin
      (hm₁ p) (hm₂ p) (h₁₁ p) (h₁₂ p) (h₂₁ p) (h₂₂ p) (fun _ => rfl) (fun _ => rfl)
      (fun η => Subsingleton.elim _ _) (fun u hu => ?_) (hF p) hu hau rfl
    obtain ⟨ξ₁, k₁, rfl₁⟩ := (h₁.kernel p.1 u.1).1 fun a => by
      have e := (hval p u (a, 0)).symm.trans (hu ((a, 0) : F₁ × F₂))
      have z : (σ₂ p.2).toBilin u.2 (0 : F₂) = 0 := map_zero _
      exact (add_zero _).symm.trans ((congrArg (fun r : ℝ => _ + r) z.symm).trans e)
    obtain ⟨ξ₂, k₂, rfl₂⟩ := (h₂.kernel p.2 u.2).1 fun b => by
      have e := (hval p u (0, b)).symm.trans (hu ((0, b) : F₁ × F₂))
      have z : (σ₁ p.1).toBilin u.1 (0 : F₁) = 0 := map_zero _
      exact (zero_add _).symm.trans ((congrArg (fun r : ℝ => r + _) z.symm).trans e)
    refine ⟨ξ₁, ξ₂, 0, k₁, k₂, Subsingleton.elim _ _, ?_⟩
    exact Prod.ext ((add_zero _).trans ((add_zero _).trans rfl₁))
      ((add_zero _).trans ((zero_add _).trans rfl₂))

end LieGroup

end
