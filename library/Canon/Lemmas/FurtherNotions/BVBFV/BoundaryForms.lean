/-
Exact forms with given restriction to the boundary of a polarised manifold.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.ResidualShape
import Canon.Lemmas.Manifold.BoundaryFormExtension

/-!
# Exact forms and their restriction to the boundary

The derivative of a form on one part of the boundary of a polarised manifold is the restriction of
an exact form that vanishes near the other part.  If it is not zero, some form there pairs with it.
Two components of `∂₁M` in one component of `M` give a class of degree one relative to `∂₁M`.

## Main results

* `FurtherNotions.BVBFV.exists_exact_of_boundary_form`
* `FurtherNotions.BVBFV.exists_boundaryWedgeIntegral_extDeriv_ne_zero`
* `FurtherNotions.BVBFV.nontrivial_cohomologyA_one`
-/

open Set Filter Module
open scoped Manifold ContDiff Topology
open Manifold BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- **An exact form, zero near a part of the boundary, with given restriction to the rest**, which
is the derivative of a form there. -/
theorem exists_exact_of_boundary_form {s : Set P.N} (hs : IsClopen s) {q : ℕ}
    {θ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ} (hθ : IsSmoothForm (𝓡 n) θ)
    (hθs : ∀ y ∈ s, θ y = 0) :
    ∃ φ : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s (q + 1)),
      P.dirichletClass ⟨s, hs.isOpen⟩ (q + 1) φ = 0 ∧
        (∀ z ∈ P.incl '' s, ∀ᶠ y in 𝓝 z, φ.1.1 y = 0) ∧
        pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl φ.1.1 = Manifold.extDeriv (𝓡 n) θ := by
  have hinj := P.incl_spec.1.injective
  obtain ⟨Φ, hΦ, hpull⟩ := exists_isSmoothForm_boundary_pullback_eq P.smooth_incl hinj
    (fun x => show P.incl x ∈ (𝓡∂ (n + 1)).boundary P.M from
      P.incl_spec.2.1 ▸ Set.mem_range_self x) P.incl_spec.2.2 hθ
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡∂ (n + 1)) (n := ⊤)
    (hs.isClosed.isCompact.image P.smooth_incl.continuous).isClosed
    (hs.compl.isClosed.isCompact.image P.smooth_incl.continuous).isClosed
    ((disjoint_image_iff hinj).2 disjoint_compl_right)
  have hν : IsSmoothForm (𝓡∂ (n + 1)) fun x => χ x • Φ x := hΦ.fun_smul χ.contMDiff
  have hνθ : pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (fun x => χ x • Φ x) = θ := by
    refine Eq.trans (funext fun y => ?_) hpull
    show χ (P.incl y) • pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl Φ y = _
    by_cases hy : y ∈ s
    · rw [hpull, hθs y hy, smul_zero]
    · rw [hχ1.self_of_nhdsSet _ (mem_image_of_mem _ hy), one_smul]
  have hdν : pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl
      (Manifold.extDeriv (𝓡∂ (n + 1)) fun x => χ x • Φ x) = Manifold.extDeriv (𝓡 n) θ := by
    rw [← extDeriv_pullback hν P.smooth_incl, hνθ]
  refine ⟨⟨⟨_, hν.extDeriv, fun y hy => ?_⟩, LinearMap.mem_ker.2 (extDeriv_extDeriv hν)⟩,
    (Submodule.Quotient.mk_eq_zero _).2
      ⟨⟨_, hν, fun y hy => (congrFun hνθ y).trans (hθs y hy)⟩, rfl⟩,
    ?_, hdν⟩
  · rw [hdν]
    exact extDeriv_eq_zero_off hs.compl (fun z hz => hθs z (not_not.1 hz)) (not_not.2 hy)
  · rintro _ ⟨y, hy, rfl⟩
    filter_upwards [(eventually_nhdsSet_iff_forall.1 hχ0 _ (mem_image_of_mem _ hy)).eventually_nhds]
      with x hx
    refine (extDeriv_congr_of_eventuallyEq (η' := 0) (hx.mono fun z hz => ?_)).trans
      (congrFun (Manifold.extDerivLinear (𝓡∂ (n + 1)) P.M q).map_zero x)
    show χ z • Φ z = 0
    rw [hz, zero_smul]

/-- A form whose derivative does not vanish at a point, cut off to a part of the boundary. -/
theorem exists_formsOn_extDeriv_ne_zero {t : Set P.N} (ht : IsClopen t) {q : ℕ}
    {γ : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ} (hγ : IsSmoothForm (𝓡 n) γ) {y : P.N}
    (hy : y ∈ t) (h : Manifold.extDeriv (𝓡 n) γ y ≠ 0) :
    ∃ θ : formsOn P t q, Manifold.extDeriv (𝓡 n) θ.1 ≠ 0 := by
  classical
  refine ⟨⟨_, isSmoothForm_piecewise ht hγ, fun z hz => by rw [if_neg hz, zero_smul]⟩,
    fun h0 => h ((extDeriv_congr_of_eqOn ht.isOpen (fun z hz => ?_) hy).trans (congrFun h0 y))⟩
  show γ z = (if z ∈ t then (1 : ℝ) else 0) • γ z
  rw [if_pos hz, one_smul]

/-- A derivative of a form on a part of the boundary that is not zero is seen by a form there. -/
theorem exists_boundaryWedgeIntegral_extDeriv_ne_zero {t : Set P.N} (ht : IsClopen t) {p q : ℕ}
    (hpq : p + (q + 1) = n) (θ : formsOn P t q) (hθ : Manifold.extDeriv (𝓡 n) θ.1 ≠ 0) :
    ∃ β : formsOn P t p, boundaryWedgeIntegral β.1 (Manifold.extDeriv (𝓡 n) θ.1) ≠ 0 := by
  classical
  by_contra! h
  refine hθ (eq_zero_of_forall_integral_wedge_eq_zero P.boundaryOrientation hpq θ.2.1.extDeriv
    fun κ hκ => Eq.trans ?_ (h ⟨_, isSmoothForm_piecewise ht hκ, fun z hz => by simp [hz]⟩))
  refine congrArg (Manifold.integral (𝓡 n) P.boundaryOrientation) (funext fun z => ?_)
  by_cases hz : z ∈ t
  · simp only [Manifold.wedgeForms, if_pos hz, one_smul]
    rfl
  · have h0 := extDeriv_eq_zero_off ht θ.2.2 hz
    rw [BoundaryKernel.wedgeForms_eq_zero_right h0, BoundaryKernel.wedgeForms_eq_zero_right h0]

/-- **Two components of `∂₁M` joined in `M`** give a non-zero class of degree one. -/
theorem nontrivial_cohomologyA_one {c : Set P.N} (hc : IsClopen c) {x y : P.N} (hx : x ∈ c)
    (hy : y ∉ c) (hxa : x ∈ P.aPart) (hya : y ∈ P.aPart) {S : Set P.M} (hS : IsPreconnected S)
    (hxS : P.incl x ∈ S) (hyS : P.incl y ∈ S) : Nontrivial (P.cohomologyA 1) := by
  classical
  let one : (z : P.N) → TangentSpace (𝓡 n) z [⋀^Fin 0]→L[ℝ] ℝ := fun z =>
    ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 n) z) (Fin 0) 1
  have hθ : IsSmoothForm (𝓡 n) fun z => (if z ∈ c then (1 : ℝ) else 0) • one z :=
    isSmoothForm_piecewise hc (isSmoothForm_constOfIsEmpty_const 1)
  have hdθ : Manifold.extDeriv (𝓡 n) (fun z => (if z ∈ c then (1 : ℝ) else 0) • one z) = 0 := by
    funext z
    by_cases hz : z ∈ c
    · rw [extDeriv_congr_of_eqOn (η' := one) hc.isOpen (fun w hw => by rw [if_pos hw, one_smul]) hz,
        extDeriv_constOfIsEmpty_const]
    · exact extDeriv_eq_zero_off hc (fun w hw => by rw [if_neg hw, zero_smul]) hz
  obtain ⟨Φ, hΦ, hpull⟩ := exists_isSmoothForm_boundary_pullback_eq P.smooth_incl
    P.incl_spec.1.injective (fun x => show P.incl x ∈ (𝓡∂ (n + 1)).boundary P.M from
      P.incl_spec.2.1 ▸ Set.mem_range_self x) P.incl_spec.2.2 hθ
  let α : P.closedA 1 := ⟨⟨_, hΦ.extDeriv, fun z _ => by
    rw [← extDeriv_pullback hΦ P.smooth_incl, hpull, hdθ]
    rfl⟩, LinearMap.mem_ker.2 (extDeriv_extDeriv hΦ)⟩
  refine ⟨P.classA 1 α, 0, fun h => ?_⟩
  obtain ⟨σ, hσ⟩ : α.1.1 ∈ relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart 1 :=
    (Submodule.Quotient.mk_eq_zero _ (x := α)).1 h
  have hF : IsSmoothForm (𝓡∂ (n + 1)) (Φ + (-1 : ℝ) • σ.1) := hΦ.add (σ.2.1.const_smul _)
  have hdF : Manifold.extDeriv (𝓡∂ (n + 1)) (Φ + (-1 : ℝ) • σ.1) = 0 := by
    rw [extDeriv_add hΦ (σ.2.1.const_smul _), Manifold.extDeriv_smul,
      show Manifold.extDeriv (𝓡∂ (n + 1)) σ.1 = Manifold.extDeriv (𝓡∂ (n + 1)) Φ from hσ,
      neg_one_smul, add_neg_cancel]
  have hval : ∀ z ∈ P.aPart, (Φ + (-1 : ℝ) • σ.1) (P.incl z) ![] = if z ∈ c then 1 else 0 := by
    intro z hz
    have h0 (η : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin 0]→L[ℝ] ℝ) :
        η (P.incl z) ![] = pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl η z ![] :=
      congrArg (η (P.incl z)) (Subsingleton.elim _ _)
    rw [h0, pullback_add, pullback_smul, hpull, Pi.add_apply, Pi.smul_apply, σ.2.2 z hz, smul_zero,
      add_zero]
    split_ifs <;> simp [one]
  have heq := (IsLocallyConstant.iff_eventually_eq _).2
    (eventually_eq_of_extDeriv_eq_zero hF hdF) |>.apply_eq_of_isPreconnected hS hxS hyS
  rw [hval x hxa, hval y hya, if_pos hx, if_neg hy] at heq
  exact one_ne_zero heq

end FurtherNotions.BVBFV
