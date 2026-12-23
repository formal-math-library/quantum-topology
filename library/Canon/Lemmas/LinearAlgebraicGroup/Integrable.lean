/-
Integrable modules of the Lie algebra of a connected linear algebraic group: their closure
properties.
-/
import Mathlib.RepresentationTheory.Basic
import Canon.Lemmas.LinearAlgebraicGroup.Differential
import Canon.Lemmas.LinearAlgebraicGroup.ExpDensity
import Canon.Lemmas.LinearAlgebraicGroup.GroupClosure
import Canon.Lemmas.LinearAlgebraicGroup.Representation

/-!
# Integrable modules of the Lie algebra of a linear algebraic group

A finite-dimensional module of the Lie algebra of a closed subgroup `G` of `GL n ℂ` is integrable
when it is the differential of a rational representation of `G`.  Integrable modules are closed
under products, tensor products and duals, and, if `G` is connected, under submodules and
quotients: a subspace stable under the Lie algebra is stable under `G`, as the exponentials are
dense.

## Main results

* `LinearAlgebraicGroup.IsStable.le_comap_of_isConnected`: a subspace stable under the Lie algebra
  is stable under a connected group.
* `LinearAlgebraicGroup.IsIntegrable.of_surjective`, `IsIntegrable.of_injective`: quotients and
  submodules of integrable modules are integrable.
-/

open scoped Matrix.Norms.L2Operator Topology TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

namespace LinearAlgebraicGroup

section Module

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {V : Type*} [AddCommGroup V] [Module ℂ V]
  {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- A subspace is stable under an action of a Lie algebra. -/
def IsStable (σ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (S : Submodule ℂ V) : Prop :=
  ∀ A, ∀ v ∈ S, σ A v ∈ S

/-- The action on a stable subspace. -/
def IsStable.restrict {σ : L →ₗ⁅ℂ⁆ Module.End ℂ V} {S : Submodule ℂ V} (hS : IsStable σ S) :
    L →ₗ⁅ℂ⁆ Module.End ℂ S where
  toFun A := (σ A).restrict (hS A)
  map_add' A B := LinearMap.ext fun v => Subtype.ext (by simp)
  map_smul' c A := LinearMap.ext fun v => Subtype.ext (by simp)
  map_lie' {A B} := LinearMap.ext fun v => Subtype.ext (by
    simp [LieRing.of_associative_ring_bracket, Module.End.mul_apply])

@[simp]
theorem IsStable.coe_restrict_apply {σ : L →ₗ⁅ℂ⁆ Module.End ℂ V} {S : Submodule ℂ V}
    (hS : IsStable σ S) (A : L) (v : S) : (hS.restrict A v : V) = σ A v :=
  rfl

/-- The action on a product of two modules. -/
def prodHom (σ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (τ : L →ₗ⁅ℂ⁆ Module.End ℂ W) :
    L →ₗ⁅ℂ⁆ Module.End ℂ (V × W) where
  toFun A := (σ A).prodMap (τ A)
  map_add' A B := LinearMap.ext fun v => by simp
  map_smul' c A := LinearMap.ext fun v => by simp
  map_lie' {A B} := LinearMap.ext fun v => by
    simp [LieRing.of_associative_ring_bracket, Module.End.mul_apply]

@[simp]
theorem prodHom_apply (σ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (τ : L →ₗ⁅ℂ⁆ Module.End ℂ W) (A : L)
    (v : V × W) : prodHom σ τ A v = (σ A v.1, τ A v.2) :=
  rfl

/-- The action on a tensor product of two modules. -/
def tensorHom (σ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (τ : L →ₗ⁅ℂ⁆ Module.End ℂ W) :
    L →ₗ⁅ℂ⁆ Module.End ℂ (V ⊗[ℂ] W) where
  toFun A := (σ A).rTensor W + (τ A).lTensor V
  map_add' A B := by simp only [map_add, LinearMap.rTensor_add, LinearMap.lTensor_add]; abel
  map_smul' c A := by
    simp only [map_smul, LinearMap.rTensor_smul, LinearMap.lTensor_smul, RingHom.id_apply,
      smul_add]
  map_lie' {A B} := TensorProduct.ext' fun v w => by
    simp only [LieHom.map_lie, LieRing.of_associative_ring_bracket, LinearMap.add_apply,
      LinearMap.sub_apply, Module.End.mul_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      map_add, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    abel

@[simp]
theorem tensorHom_tmul (σ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (τ : L →ₗ⁅ℂ⁆ Module.End ℂ W) (A : L) (v : V)
    (w : W) : tensorHom σ τ A (v ⊗ₜ[ℂ] w) = σ A v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] τ A w :=
  rfl

/-- The action on the dual of a module. -/
def dualHom (σ : L →ₗ⁅ℂ⁆ Module.End ℂ V) : L →ₗ⁅ℂ⁆ Module.End ℂ (Module.Dual ℂ V) where
  toFun A := -(σ A).dualMap
  map_add' A B := LinearMap.ext fun φ => LinearMap.ext fun v => by simp; abel
  map_smul' c A := LinearMap.ext fun φ => LinearMap.ext fun v => by simp
  map_lie' {A B} := LinearMap.ext fun φ => LinearMap.ext fun v => by
    simp [LieRing.of_associative_ring_bracket, Module.End.mul_apply]

@[simp]
theorem dualHom_apply (σ : L →ₗ⁅ℂ⁆ Module.End ℂ V) (A : L) (φ : Module.Dual ℂ V) (v : V) :
    dualHom σ A φ v = -φ (σ A v) :=
  rfl

end Module

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}
  {V : Type*} [AddCommGroup V] [Module ℂ V] {W : Type*} [AddCommGroup W] [Module ℂ W]
  {σ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V} {τ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ W}

/-- The module is the differential of a rational representation of the group. -/
def IsIntegrable (σ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop :=
  ∃ R : Representation ℂ G V, IsRational G R ∧ IsDifferential G R σ

section Closed

variable (hG : IsClosed[zariskiTopology n ℂ] (G : Set (GL n ℂ)))

include hG

/-- A map of representations is a map of their differentials. -/
theorem IsDifferential.apply_comp_eq {R : Representation ℂ G V} {S : Representation ℂ G W}
    {r : lieAlgebra G → Module.End ℂ V} {s : lieAlgebra G → Module.End ℂ W}
    (hR : IsDifferential G R r) (hS : IsDifferential G S s) (f : V →ₗ[ℂ] W)
    (hf : ∀ g v, f (R g v) = S g (f v)) (A : lieAlgebra G) (v : V) : f (r A v) = s A (f v) := by
  obtain ⟨γ, hγ⟩ := exists_oneParameter_of_isClosed_zariski hG A
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  rw [map_sub, sub_eq_zero]
  have h := hR A γ hγ v (φ ∘ₗ f)
  simp only [LinearMap.comp_apply, hf] at h
  exact h.unique (hS A γ hγ (f v) φ)

omit hG in
/-- A subspace stable under the differential of a rational representation is stable under the
exponentials of the Lie algebra. -/
theorem IsStable.apply_oneParameter_mem [Module.Finite ℂ V] {R : Representation ℂ G V}
    (hR : IsDifferential G R σ) {S : Submodule ℂ V} (hS : IsStable σ S) (A : lieAlgebra G)
    (γ : ℝ → G)
    (hγ : ∀ t : ℝ, ((γ t : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (t • (A : Matrix n n ℂ)))
    (t : ℝ) {v : V} (hv : v ∈ S) : R (γ t) v ∈ S := by
  classical
  let b := Module.Free.chooseBasis ℂ (V ⧸ S)
  let rA : Module.End ℂ (V ⧸ S) := S.mapQ S (σ A) fun x hx => hS A x hx
  let L : (Module.Free.ChooseBasisIndex ℂ (V ⧸ S) → ℂ) →L[ℂ]
      (Module.Free.ChooseBasisIndex ℂ (V ⧸ S) → ℂ) :=
    LinearMap.toContinuousLinearMap (b.equivFun.toLinearMap ∘ₗ rA ∘ₗ b.equivFun.symm.toLinearMap)
  have hL : ∀ w : V, L (b.equivFun (S.mkQ w)) = b.equivFun (S.mkQ (σ A w)) := fun w => by
    change b.equivFun (rA (b.equivFun.symm (b.equivFun (S.mkQ w)))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have hx : ∀ s : ℝ, HasDerivAt (fun u : ℝ => b.equivFun (S.mkQ (R (γ u) v)))
      (L (b.equivFun (S.mkQ (R (γ s) v)))) s := by
    intro s
    refine hasDerivAt_pi.2 fun i => ?_
    have h1 := hR A γ hγ (R (γ s) v) (b.coord i ∘ₗ S.mkQ)
    have h2 := HasDerivAt.comp_sub_const s s (by rwa [sub_self])
    rw [hL]
    refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
    simp only [LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul,
      ← oneParameter_add (A : Matrix n n ℂ) γ hγ, sub_add_cancel]
    rfl
  have h0 : b.equivFun (S.mkQ (R (γ 0) v)) = 0 := by
    rw [oneParameter_zero (A : Matrix n n ℂ) γ hγ, map_one, Module.End.one_apply,
      Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).2 hv, map_zero]
  have hxy := ODE_solution_unique_univ (v := fun _ => L) (s := fun _ => Set.univ)
    (K := ‖L‖₊) (t₀ := 0) (fun _ => L.lipschitz.lipschitzOnWith)
    (g := 0) (fun s => ⟨hx s, trivial⟩)
    (fun s => ⟨by
      simp, trivial⟩)
    h0
  have h := congrFun hxy t
  rw [Pi.zero_apply] at h
  rwa [LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h

variable (hconn : @IsConnected _ (zariskiTopology n ℂ) (G : Set (GL n ℂ)))

include hconn

/-- **A subspace stable under the Lie algebra is stable under the connected group.** -/
theorem IsStable.le_comap_of_isConnected [Module.Finite ℂ V] {R : Representation ℂ G V}
    (hR : IsRational G R) (hd : IsDifferential G R σ) {S : Submodule ℂ V} (hS : IsStable σ S)
    (g : G) {v : V} (hv : v ∈ S) : R g v ∈ S := by
  have key : ∀ h ∈ Subgroup.closure (expUnit '' (lieAlgebra G : Set (Matrix n n ℂ))),
      ∃ hh : h ∈ G, ∀ w ∈ S, R ⟨h, hh⟩ w ∈ S := by
    intro h hh
    induction hh using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨X, hX, rfl⟩ := hx
      obtain ⟨γ, hγ⟩ := exists_oneParameter_of_isClosed_zariski hG ⟨X, hX⟩
      refine ⟨expUnit_mem_of_mem_lieAlgebra hG hX, fun w hw => ?_⟩
      convert hS.apply_oneParameter_mem hd ⟨X, hX⟩ γ hγ 1 hw using 3
      exact Subtype.ext (Units.ext (by simp [hγ]))
    | one => exact ⟨one_mem G, fun w hw => by simpa [show (⟨1, _⟩ : G) = 1 from rfl] using hw⟩
    | mul x y _ _ hx hy =>
      obtain ⟨hxG, hx⟩ := hx
      obtain ⟨hyG, hy⟩ := hy
      refine ⟨mul_mem hxG hyG, fun w hw => ?_⟩
      rw [show (⟨x * y, mul_mem hxG hyG⟩ : G) = ⟨x, hxG⟩ * ⟨y, hyG⟩ from rfl, map_mul]
      exact hx _ (hy w hw)
    | inv x _ hx =>
      obtain ⟨hxG, hx⟩ := hx
      refine ⟨inv_mem hxG, fun w hw => ?_⟩
      have e : S.map (R ⟨x, hxG⟩) = S := Submodule.eq_of_le_of_finrank_eq
        (Submodule.map_le_iff_le_comap.2 hx)
        (Submodule.equivMapOfInjective _ (R.apply_bijective ⟨x, hxG⟩).1 S).finrank_eq.symm
      rw [← e] at hw
      obtain ⟨w', hw', rfl⟩ := hw
      rw [← Module.End.mul_apply, ← map_mul,
        show (⟨x⁻¹, inv_mem hxG⟩ : G) * ⟨x, hxG⟩ = 1 from Subtype.ext (inv_mul_cancel x), map_one]
      exact hw'
  by_contra hne
  obtain ⟨φ, hφ, hφS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hne inferInstance
  obtain ⟨f, hf, hfR⟩ := hR v φ
  refine hφ ((hfR g).trans (eq_zero_of_forall_mem_closure_exp hG hconn hf (fun h hh => ?_) g.2))
  obtain ⟨hhG, hst⟩ := key h hh
  rw [← hfR ⟨h, hhG⟩, ← Submodule.mem_bot ℂ, ← hφS]
  exact Submodule.mem_map_of_mem (hst v hv)

/-- A quotient of an integrable module is integrable. -/
theorem IsIntegrable.of_surjective [Module.Finite ℂ V] (hσ : IsIntegrable σ) (f : V →ₗ[ℂ] W)
    (hf : Function.Surjective f) (hfσ : ∀ A v, f (σ A v) = τ A (f v)) : IsIntegrable τ := by
  obtain ⟨R, hR, hd⟩ := hσ
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hf)
  have hs' : ∀ w, f (s w) = w := fun w => LinearMap.congr_fun hs w
  have hker : IsStable σ (LinearMap.ker f) := fun A v hv => by
    simp [LinearMap.mem_ker, hfσ, LinearMap.mem_ker.1 hv]
  have key : ∀ g v, f (R g (s (f v))) = f (R g v) := fun g v => by
    rw [← sub_eq_zero, ← map_sub, ← map_sub, ← LinearMap.mem_ker]
    exact hker.le_comap_of_isConnected hG hconn hR hd g (by simp [LinearMap.mem_ker, hs'])
  refine ⟨{ toFun := fun g => f ∘ₗ R g ∘ₗ s
            map_one' := LinearMap.ext fun w => by simp [hs']
            map_mul' := fun g h => LinearMap.ext fun w => by simp [key] },
    fun w φ => hR (s w) (φ ∘ₗ f), fun A γ hγ w φ => ?_⟩
  have h := hd A γ hγ (s w) (φ ∘ₗ f)
  rwa [LinearMap.comp_apply, hfσ, hs'] at h

/-- A submodule of an integrable module is integrable. -/
theorem IsIntegrable.of_injective [Module.Finite ℂ W] (hτ : IsIntegrable τ) (f : V →ₗ[ℂ] W)
    (hf : Function.Injective f) (hfσ : ∀ A v, f (σ A v) = τ A (f v)) : IsIntegrable σ := by
  obtain ⟨R, hR, hd⟩ := hτ
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hf)
  have hr' : ∀ v, r (f v) = v := fun v => LinearMap.congr_fun hr v
  have hrange : IsStable τ (LinearMap.range f) := fun A => by
    rintro _ ⟨v, rfl⟩
    exact ⟨σ A v, hfσ A v⟩
  have key : ∀ g v, f (r (R g (f v))) = R g (f v) := fun g v => by
    obtain ⟨u, hu⟩ := hrange.le_comap_of_isConnected hG hconn hR hd g ⟨v, rfl⟩
    rw [← hu, hr']
  refine ⟨{ toFun := fun g => r ∘ₗ R g ∘ₗ f
            map_one' := LinearMap.ext fun v => by simp [hr']
            map_mul' := fun g h => LinearMap.ext fun v => by simp [key] },
    fun v φ => hR (f v) (φ ∘ₗ r), fun A γ hγ v φ => ?_⟩
  have h := hd A γ hγ (f v) (φ ∘ₗ r)
  rwa [LinearMap.comp_apply, ← hfσ, hr'] at h

end Closed

/-- A product of integrable modules is integrable. -/
protected theorem IsIntegrable.prodHom (hσ : IsIntegrable σ) (hτ : IsIntegrable τ) :
    IsIntegrable (prodHom σ τ) := by
  obtain ⟨R, hR, hd⟩ := hσ
  obtain ⟨S, hS, hd'⟩ := hτ
  refine ⟨{ toFun := fun g => (R g).prodMap (S g)
            map_one' := LinearMap.ext fun v => by simp
            map_mul' := fun g h => LinearMap.ext fun v => by simp }, fun v φ => ?_,
    fun A γ hγ v φ => ?_⟩
  · obtain ⟨f, hf, hfR⟩ := hR v.1 (φ ∘ₗ LinearMap.inl ℂ V W)
    obtain ⟨f', hf', hfS⟩ := hS v.2 (φ ∘ₗ LinearMap.inr ℂ V W)
    refine ⟨f + f', add_mem hf hf', fun g => ?_⟩
    rw [Pi.add_apply, ← hfR, ← hfS]
    simp [← map_add]
  · have h := (hd A γ hγ v.1 (φ ∘ₗ LinearMap.inl ℂ V W)).add
      (hd' A γ hγ v.2 (φ ∘ₗ LinearMap.inr ℂ V W))
    simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply, ← map_add,
      Prod.mk_add_mk, add_zero, zero_add] at h
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp [← map_add]

/-- A tensor product of integrable modules is integrable. -/
protected theorem IsIntegrable.tensorHom [Module.Finite ℂ V] [Module.Finite ℂ W]
    (hσ : IsIntegrable σ) (hτ : IsIntegrable τ) : IsIntegrable (tensorHom σ τ) := by
  obtain ⟨R, hR, hd⟩ := hσ
  obtain ⟨S, hS, hd'⟩ := hτ
  exact ⟨R.tprod S, isRational_tprod G hR hS, isDifferential_tprod G hd hd'⟩

/-- The dual of an integrable module is integrable. -/
protected theorem IsIntegrable.dualHom [Module.Finite ℂ V] (hσ : IsIntegrable σ) :
    IsIntegrable (dualHom σ) := by
  obtain ⟨R, hR, hd⟩ := hσ
  refine ⟨R.dual, fun ψ Φ => ?_, fun A γ hγ ψ Φ => ?_⟩
  · obtain ⟨v, rfl⟩ := (Module.evalEquiv ℂ V).surjective Φ
    obtain ⟨f, hf, hfR⟩ := hR v ψ
    exact ⟨fun g => f g⁻¹, inverse_mem_regularFunctions hf, fun g => by
      simpa [Module.Dual.transpose_apply] using hfR g⁻¹⟩
  · obtain ⟨v, rfl⟩ := (Module.evalEquiv ℂ V).surjective Φ
    have h1 : HasDerivAt (fun t : ℝ => ψ (R (γ t) v)) (ψ (σ A v)) (-0) := by
      simpa using hd A γ hγ v ψ
    have h2 := h1.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simp only [neg_smul, one_smul] at h2
    refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · simp [Module.Dual.transpose_apply, (oneParameter_inv (A : Matrix n n ℂ) γ hγ t).1]
    · simp

end LinearAlgebraicGroup

end
