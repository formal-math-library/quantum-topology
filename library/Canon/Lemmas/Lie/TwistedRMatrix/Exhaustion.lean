import Canon.Lemmas.Lie.TrigonometricRMatrix.CartanPartExists
import Canon.Lemmas.Lie.TrigonometricRMatrix.PoleMonodromy
import Canon.Lemmas.Lie.TrigonometricRMatrix.Reduction
import Canon.Lemmas.Lie.TwistedRMatrix.CoxeterTriple
import Canon.Lemmas.Lie.TwistedRMatrix.Regrade
import Canon.Lemmas.Lie.TwistedRMatrix.SimpleTriple

/-!
# Trigonometric solutions and Coxeter automorphisms

A tensor with the kernel of a family of operators, on the eigenspaces of an automorphism of finite
order, is holomorphically equivalent to the r-matrix of a triple of the Coxeter automorphism of the
family. So every nondegenerate trigonometric solution is equivalent to one of a Coxeter
automorphism.

## Main results

* `FurtherNotions.IsCoxeterFrame.exists_equivalent`: the r-matrix of a family.
* `FurtherNotions.exists_equivalent_coxeterRMatrix`: the r-matrix of a solution.
-/

noncomputable section

open TensorProduct Module Module.End Complex LieAlgebra LieAlgebra.BelavinDrinfeld

namespace FurtherNotions

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {B : LinearMap.BilinForm ℂ g} {A C : g ≃ₗ⁅ℂ⁆ g} {N M : ℕ}
  {F : ℤ → Module.End ℂ g} {h : LieSubalgebra ℂ g} {f : g × ℤ →+ ℚ} {x : g}

/-- The Coxeter number is greater than one. -/
theorem IsCoxeterFrame.one_lt (hS : IsCoxeterFrame A C N M F h f x) : (1 : ℤ) < M := by
  by_contra hM
  obtain rfl : M = 1 := by have := hS.coxeter.ne_zero; omega
  obtain ⟨q, hq⟩ := hS.order.order.exists_isSimpleWeight
  obtain ⟨v, hv, hv0⟩ := hq.2.1.1.exists_mem
  have h1 := hS.bidegree_le q.2 1 (hS.principal.loopWeight_le_bidegree
    (by simpa using hS.principal.apply_simple q hq) hv)
  rw [mem_coxeterDegree, zpow_one, Nat.cast_one, div_one, exp_two_pi_mul_I, one_smul] at h1
  refine hq.1 (hS.order.order.torus.eq_zero_of_forall_killingForm hq.2.1.1.1 fun k hk ↦ ?_)
  have h2 := (mem_loopWeight.1 hv).2 k hk
  rw [hS.coxeter.lie_eq_zero k hk v ((hS.coxeter.mem_iff v).2 h1)] at h2
  exact (smul_eq_zero.1 h2.symm).resolve_right hv0

/-- A tensor with the kernel of a family is equivalent to the r-matrix of a triple of the Coxeter
automorphism. -/
theorem IsCoxeterFrame.exists_equivalent (hS : IsCoxeterFrame A C N M F h f x)
    (hB : B.Nondegenerate) (hB_symm : B.IsSymm) (hB_inv : B.lieInvariant g) {r : ℂ → g ⊗[ℂ] g}
    (hr : ∀ u, LinearMap.BilinForm.tensorOperator (killingForm ℂ g)
      (TensorProduct.comm ℂ g g (r u)) = loopKernel N (coxeterDegree A N) F u) :
    ∃ (T : BelavinDrinfeldTriple (h.dualForm B) ((↑) : simpleWeights hS.coxeter → Dual ℂ h))
      (θ : Module.End ℂ g) (r₀ : h ⊗[ℂ] h), IsTripleExtension T θ ∧ IsCompatibleCartanPart T r₀ ∧
        IsHolomorphicallyEquivalent r (coxeterRMatrix B C M θ r₀) := by
  have : Nontrivial g := IsSimple.nontrivial ℂ g
  have hC := hS.coxeter
  have hF := hS.order.cayley
  have hV := hS.order.order.torus
  obtain ⟨c, hc, hBκ⟩ := IsSimple.exists_eq_mul_killingForm hB hB_inv
  have hsmul : ∀ {K : ℕ} {W : ℤ → Submodule ℂ g} {G : ℤ → Module.End ℂ g},
      IsLoopCayley (killingForm ℂ g) K W G → IsLoopCayley B K W G := fun h ↦ by
    rw [show B = c • killingForm ℂ g from LinearMap.ext₂ fun x y ↦ by simpa using hBκ x y]
    exact h.smul c
  -- the triple and its isomorphism
  obtain ⟨q, e, hq⟩ := hS.exists_isSimpleFrame
  obtain ⟨T, y, hy, hout⟩ := hS.exists_triple hq hB hB_inv
  obtain ⟨θ, hθ, hθe⟩ := hC.exists_isTripleExtension_apply_eq hB hB_inv T (e := fun γ ↦ e γ)
    (e' := y) (fun γ ↦ by rw [hq.space_eq]; exact hq.mem _) (fun γ ↦ hq.ne_zero _)
    (fun γ ↦ by rw [hq.space_eq]; exact (hy γ).2.2.2.1) fun γ ↦ (hy γ).2.2.1
  -- the Cartan part
  have hmap : ∀ t : h, F 0 (t : g) ∈ h := fun t ↦ hV.map_mem hS.order.framed hF t.2
  let f₀ : h →ₗ[ℂ] h :=
    { toFun := fun t ↦ ⟨(t : g) - F 0 t, sub_mem t.2 (hmap t)⟩
      map_add' := fun t t' ↦ Subtype.ext (by
        simp only [AddMemClass.coe_add, map_add]; abel)
      map_smul' := fun a t ↦ Subtype.ext (by
        simp only [SetLike.val_smul, map_smul, smul_sub, RingHom.id_apply]) }
  have hdual : ∀ (γ : simpleWeights hS.coxeter) (t : h), (∀ k : h, B (t : g) (k : g) = γ.1 k) →
      (t : g) = c⁻¹ • (q γ).1 := fun γ t ht ↦
    hV.eq_of_forall_killingForm t.2 (h.smul_mem _ (hq.isSimpleWeight γ).2.1.1.1) fun z hz ↦ by
      have h1 := ht ⟨z, hz⟩
      rw [hBκ, ← hq.killingForm_eq] at h1
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ← h1, inv_mul_cancel_left₀ hc]
  obtain ⟨r₀, hr₀, hop⟩ := exists_isCompatibleCartanPart_of_bijective
    (hC.bijective_restrict hB hB_inv) hB_symm T f₀
    (fun x y ↦ by
      have h := (hsmul hF).form_map (n := 0) (hV.le_zero x x.2)
        (by rw [neg_zero]; exact hV.le_zero y y.2)
      rw [neg_zero] at h
      simp only [f₀, LinearMap.coe_mk, AddHom.coe_mk, map_sub, LinearMap.sub_apply]
      linear_combination -h)
    (fun γ t t' ht ht' ↦ by
      have h := (hy γ).2.1.smul c⁻¹
      rw [← hdual _ t ht, ← hdual _ t' ht'] at h
      refine Subtype.ext ?_
      change ((t : g) - t') - F 0 ((t : g) - t') = -(t' : g)
      rw [h.2, sub_sub_cancel_left])
  refine ⟨T, θ, r₀, hθ, hr₀, ?_⟩
  -- the family of the triple
  obtain ⟨K, θ', hK0, hK, hθ', hθC, hs⟩ := hC.exists_isGradedStep hB hB_inv hB_symm hθ hr₀
  have hG := hs.isLoopCayley (IsKilling.killingForm_nondegenerate ℂ g)
    ⟨LieModule.traceForm_comm ℂ g g⟩ (LieModule.traceForm_lieInvariant ℂ g g)
  have hsame : IsSameFamily N M (coxeterDegree A N) (coxeterDegree C M) F
      (coxeterFamily M K θ θ' (cartanOperator B r₀)) h f x := by
    refine ⟨hS.order, hS.principal, hG, hS.bidegree_le, fun t ht ↦ ?_, fun p hp v hv ↦ ?_⟩
    · rw [coxeterFamily, stepFamily, if_neg (lt_irrefl _), if_neg (lt_irrefl _),
        LinearMap.sub_apply, Module.End.one_apply, hop ⟨t, ht⟩]
      exact (sub_sub_cancel t (F 0 t)).symm
    obtain ⟨γ, rfl⟩ := hS.exists_eq hq hp
    obtain ⟨a, rfl⟩ := hV.exists_eq_smul hp.2.1.1.1 hp.1 (hq.mem γ) (hq.ne_zero γ) hv
    have hdeg : ∀ δ : simpleWeights hS.coxeter, loopWeight (coxeterDegree A N) h (q δ).1 (q δ).2 ≤
        bidegree N M (coxeterDegree A N) x (q δ).2 1 := fun δ ↦
      hS.principal.loopWeight_le_bidegree
        (by simpa using hS.principal.apply_simple _ (hq.isSimpleWeight δ))
    have hpair : ∀ w ∈ coxeterDegree C M 1, IsLoopPair (coxeterDegree C M)
        (coxeterFamily M K θ θ' (cartanOperator B r₀)) 1 w (θ w) := fun w hw ↦
      ⟨sub_mem hw (hθC 1 w hw), hs.stepFamily_sub (IsKilling.killingForm_nondegenerate ℂ g)
        ⟨LieModule.traceForm_comm ℂ g g⟩ hw (hθC 1 w hw)
          ⟨fun _ ↦ by simp only [if_pos hS.one_lt], fun h ↦ by omega, fun h ↦ by omega⟩⟩
    have hθγ := (hpair _ (hS.bidegree_le _ _ (hdeg γ (hq.mem γ)))).smul a
    by_cases hγ : γ ∈ T.source
    · have h1 := hy ⟨γ, hγ⟩
      refine ⟨a • y ⟨γ, hγ⟩, Submodule.smul_mem _ a ?_, h1.2.2.2.2.smul a, ?_⟩
      · have h2 := hdeg _ h1.2.2.2.1
        rwa [h1.1] at h2
      · rwa [show θ (e γ) = y ⟨γ, hγ⟩ from hθe ⟨γ, hγ⟩] at hθγ
    · refine ⟨0, zero_mem _, by simpa using (hout γ hγ).smul a, ?_⟩
      obtain ⟨γ', e', θ'', hγ', hstep⟩ := hC.exists_isLabelStep hB hB_inv hθ
      rwa [hstep.map_eq_zero_of_notMem (l := γ) (by rintro ⟨i, rfl⟩; exact hγ i.2)
        (by rw [← coxeterWeightSpace_eq (hγ' γ), hq.space_eq]; exact hq.mem γ), smul_zero] at hθγ
  -- the equivalences
  have hscale : ∀ t : g ⊗[ℂ] g, B.tensorOperator (TensorProduct.comm ℂ g g t) =
      c • LinearMap.BilinForm.tensorOperator (killingForm ℂ g) (TensorProduct.comm ℂ g g t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => exact LinearMap.ext fun z ↦ by simp [hBκ, mul_smul]
    | add s t hs ht => simp only [map_add, smul_add, hs, ht]
  have hr' : ∀ u, B.tensorOperator (TensorProduct.comm ℂ g g (c⁻¹ • r u)) =
      loopKernel N (coxeterDegree A N) F u := fun u ↦ by
    rw [map_smul, map_smul, hscale, hr, inv_smul_smul₀ hc]
  have h0 : IsHolomorphicallyEquivalent r fun u ↦ c⁻¹ • r u :=
    isHolomorphicallyEquivalent_smul_map LieEquiv.refl (inv_ne_zero hc) one_ne_zero fun w _ _ ↦ by
      rw [one_mul, show ((LieEquiv.refl : g ≃ₗ⁅ℂ⁆ g) : g →ₗ[ℂ] g) = LinearMap.id from rfl,
        TensorProduct.map_id, LinearMap.id_apply]
  refine h0.trans (isHolomorphicallyEquivalent_regrade (hsmul hF) (hsmul hG) hB hsame.isRegradingBy
    hB_inv (fun u _ ↦ hr' u) fun u _ ↦ ?_)
    ((hsmul hF).isTrigonometric_solution hB hB_symm hB_inv hr').1.1
  exact tensorOperator_comm_coxeterRMatrix (hsmul hG).grading hB hB_symm
    (fun x hx ↦ (hC.mem_iff x).1 hx) hθ' hθC hK0 hK r₀ u

/-- **Exhaustion.** Every nondegenerate trigonometric solution is equivalent to the r-matrix of a
triple of a Coxeter automorphism. The last hypothesis is the trichotomy for the solution. -/
theorem exists_equivalent_coxeterRMatrix (hB : B.Nondegenerate) (hB_symm : B.IsSymm)
    (hB_inv : B.lieInvariant g) {r R : ℂ → g ⊗[ℂ] g}
    (hr : IsDifferenceYangBaxterSolution r Set.univ) (hnd : IsNondegenerateOn r Set.univ)
    (htrig : IsTrigonometric r) (hR : IsMeromorphicMapOn R Set.univ)
    (hrR : r =ᶠ[Filter.codiscrete ℂ] R)
    (htri : (∃ (ω₁ ω₂ : ℂ) (A₁ A₂ : g ≃ₗ⁅ℂ⁆ g), LinearIndependent ℝ ![ω₁, ω₂] ∧
        (fun u => R (u + ω₁)) =ᶠ[Filter.codiscrete ℂ]
          (fun u => LinearMap.rTensor g (A₁ : g →ₗ[ℂ] g) (R u)) ∧
        (fun u => R (u + ω₂)) =ᶠ[Filter.codiscrete ℂ]
          (fun u => LinearMap.rTensor g (A₂ : g →ₗ[ℂ] g) (R u))) ∨
      (∃ (k : ℂ) (f : ℂ → g ⊗[ℂ] g), k ≠ 0 ∧ IsRationalMap f ∧
        IsGaugeStep R fun u => f (exp (k * u))) ∨
      ∃ f : ℂ → g ⊗[ℂ] g, IsRationalMap f ∧ IsGaugeStep R f) :
    ∃ (C : g ≃ₗ⁅ℂ⁆ g) (h : ℕ) (H : LieSubalgebra ℂ g)
      (hC : IsCoxeterAutomorphism C h H)
      (T : BelavinDrinfeldTriple (H.dualForm B) ((↑) : simpleWeights hC → Dual ℂ H))
      (θ : Module.End ℂ g) (r₀ : H ⊗[ℂ] H), IsTripleExtension T θ ∧ IsCompatibleCartanPart T r₀ ∧
        IsHolomorphicallyEquivalent r (coxeterRMatrix B C h θ r₀) := by
  have : Nontrivial g := IsSimple.nontrivial ℂ g
  obtain ⟨p, -, hpole⟩ := htrig.2
  obtain ⟨A₁, hA₁⟩ := exists_monodromy_of_mem_poleSet hr hnd (γ := p)
    (by rw [hpole]; exact AddSubgroup.mem_zmultiples p)
  obtain ⟨N, F, A, σ, φ, r', hF, hA, -, -, -, hr', heq⟩ :=
    exists_isLoopCayley_of_monodromy hr hnd htrig hpole hA₁ hR hrR htri
  obtain ⟨C, M, h, f, x, hS⟩ := exists_isCoxeterFrame hA hF
  obtain ⟨T, θ, r₀, hθ, hr₀, heq'⟩ := hS.exists_equivalent hB hB_symm hB_inv hr'
  exact ⟨C, M, h, hS.coxeter, T, θ, r₀, hθ, hr₀, heq.trans heq'
    (hF.isTrigonometric_solution (IsKilling.killingForm_nondegenerate ℂ g)
      ⟨LieModule.traceForm_comm ℂ g g⟩ (LieModule.traceForm_lieInvariant ℂ g g) hr').1.1⟩

end FurtherNotions
