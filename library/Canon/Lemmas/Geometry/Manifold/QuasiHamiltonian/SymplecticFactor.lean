import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.FusionProductSpace
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Product

/-!
# A quasi-Hamiltonian space times a symplectic manifold

With the trivial action on the second factor the product is quasi-Hamiltonian, with the moment map
of the first factor.

## Main results

* `LieGroup.IsQuasiHamiltonian.prod_symplectic`.
-/

open Set Function
open scoped Manifold ContDiff

universe u v w

noncomputable section

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G] {F K F' K' : Type w} {M N : Type v}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [MulAction G M]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace K'] {J' : ModelWithCorners ℝ F' K'}
  [TopologicalSpace N] [ChartedSpace K' N] [IsManifold J' ∞ N] [MulAction G N]

/-- **The product with a symplectic manifold on which the group acts trivially** is
quasi-Hamiltonian. -/
theorem IsQuasiHamiltonian.prod_symplectic {m : OrthogonalStructure I G}
    {σ : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ} {Φ : M → G}
    (h : IsQuasiHamiltonian J m σ Φ) (htriv : ∀ (g : G) (y : N), g • y = y)
    {β : (y : N) → TangentSpace J' y [⋀^Fin 2]→L[ℝ] ℝ} (hs : Manifold.IsSmoothForm J' β)
    (hclosed : Manifold.extDeriv J' β = 0)
    (hnd : ∀ (y : N) (v : TangentSpace J' y), (∀ w, β y ![v, w] = 0) → v = 0) :
    IsQuasiHamiltonian (J.prod J') m
      (Manifold.pullback (J.prod J') J Prod.fst σ + Manifold.pullback (J.prod J') J' Prod.snd β)
      (fun p : M × N => Φ p.1) := by
  have := h.contMDiffSMul
  have hN : ContMDiffSMul I J' ∞ G N := ⟨contMDiff_snd.congr fun p => htriv p.1 p.2⟩
  have hgen₂ : ∀ (ξ : GroupLieAlgebra I G) (y : N), generatingVectorField I J' (G := G) ξ y = 0 :=
    fun ξ y => by
      show mfderiv I J' (fun g : G => g • y) 1 ξ = 0
      rw [show (fun g : G => g • y) = fun _ : G => y from funext fun g => htriv g y, mfderiv_const]
      rfl
  have hgen : ∀ (ξ : GroupLieAlgebra I G) (p : M × N),
      generatingVectorField I (J.prod J') (G := G) ξ p =
        ((generatingVectorField I J (G := G) ξ p.1, 0) : F × F') := fun ξ p =>
    (mfderiv_orbitMap_prod (I := I) (J := J) (J' := J') p ξ).trans (Prod.ext rfl (hgen₂ ξ p.2))
  have hval : ∀ (p : M × N) (u w : F × F'),
      (Manifold.pullback (J.prod J') J (Prod.fst : M × N → M) σ +
          Manifold.pullback (J.prod J') J' (Prod.snd : M × N → N) β) p ![u, w] =
        σ p.1 ![u.1, w.1] + β p.2 ![u.2, w.2] := fun p u w => by
    have f₁ : (fun i => (ContinuousLinearMap.fst ℝ F F') (![u, w] i)) = ![u.1, w.1] :=
      funext fun i => by fin_cases i <;> rfl
    have f₂ : (fun i => (ContinuousLinearMap.snd ℝ F F') (![u, w] i)) = ![u.2, w.2] :=
      funext fun i => by fin_cases i <;> rfl
    show Manifold.pullback (J.prod J') J Prod.fst σ p ![u, w] +
      Manifold.pullback (J.prod J') J' Prod.snd β p ![u, w] = _
    rw [Manifold.pullback_apply, Manifold.pullback_apply, mfderiv_fst, mfderiv_snd]
    exact congrArg₂ (fun a b : ℝ => a + b) (congrArg (σ p.1) f₁) (congrArg (β p.2) f₂)
  have hzero : ∀ (y : N) (w : F'), β y ![(0 : F'), w] = 0 := fun y w =>
    (β y).map_coord_zero (0 : Fin 2) rfl
  have hΦ := h.contMDiff_momentMap.mdifferentiable (by simp)
  refine ⟨inferInstance, (h.isSmoothForm.pullback contMDiff_fst).add (hs.pullback contMDiff_snd),
    h.contMDiff_momentMap.comp contMDiff_fst, fun g p => h.momentMap_smul g p.1, fun g => ?_, ?_,
    fun ξ p v => ?_, fun p v => ?_⟩
  · have hg : MDifferentiable (J.prod J') (J.prod J') fun p : M × N => g • p :=
      mdifferentiableAt_const_smul I g
    rw [Manifold.pullback_add, ← Manifold.pullback_comp_form mdifferentiable_fst hg,
      ← Manifold.pullback_comp_form mdifferentiable_snd hg]
    refine congrArg₂ (· + ·) ((Manifold.pullback_comp_form (mdifferentiableAt_const_smul I g)
      mdifferentiable_fst σ).trans (by rw [h.pullback_smul])) ?_
    rw [show Prod.snd ∘ (fun p : M × N => g • p) = Prod.snd from funext fun p => htriv g p.2]
  · rw [Manifold.extDeriv_add (h.isSmoothForm.pullback contMDiff_fst) (hs.pullback contMDiff_snd),
      Manifold.extDeriv_pullback h.isSmoothForm contMDiff_fst,
      Manifold.extDeriv_pullback hs contMDiff_snd, h.extDeriv_eq, hclosed,
      Manifold.pullback_zero, add_zero]
    funext p
    ext z
    show -(Manifold.pullback J I Φ m.cartanThreeForm p.1
        fun i => mfderiv (J.prod J') J Prod.fst p (z i)) =
      -(Manifold.pullback (J.prod J') I (Φ ∘ Prod.fst) m.cartanThreeForm p z)
    rw [Manifold.pullback_comp_form hΦ mdifferentiable_fst]
    rfl
  · refine (hval p _ v).trans ?_
    rw [hgen]
    refine (congrArg (_ + ·) (hzero p.2 _)).trans ((add_zero _).trans ?_)
    refine (h.apply_generatingVectorField ξ p.1 (v : F × F').1).trans ?_
    rw [Manifold.pullback_apply, Manifold.pullback_apply]
    refine congrArg (fun z : E => 1 / 2 * m.form z ξ) (congrArg
      (fun t => (leftMaurerCartan I (G := G) + rightMaurerCartan I (G := G)) (Φ p.1) t)
      (funext fun i => ?_))
    fin_cases i
    exact (DFunLike.congr_fun (((hΦ p.1).hasMFDerivAt.comp p
      (hasMFDerivAt_fst p)).mfderiv) v).symm
  · constructor
    · intro hv
      obtain ⟨ξ, hξ, hξv⟩ := (h.kernel_eq p.1 (v : F × F').1).1 fun w => by
        have h' := (hval p v ((w, 0) : F × F')).symm.trans (hv _)
        rwa [(β p.2).map_coord_zero (1 : Fin 2) rfl, add_zero] at h'
      have h2 : (v : F × F').2 = 0 := hnd p.2 _ fun w => by
        have h' := (hval p v ((0, w) : F × F')).symm.trans (hv _)
        rwa [(σ p.1).map_coord_zero (1 : Fin 2) rfl, zero_add] at h'
      exact ⟨ξ, hξ, (hgen ξ p).trans (Prod.ext hξv h2.symm)⟩
    · rintro ⟨ξ, hξ, rfl⟩ w
      refine (hval p _ w).trans ?_
      rw [hgen]
      exact (congrArg₂ (· + ·) ((h.kernel_eq p.1 _).2 ⟨ξ, hξ, rfl⟩ _) (hzero p.2 _)).trans
        (add_zero _)

end LieGroup
