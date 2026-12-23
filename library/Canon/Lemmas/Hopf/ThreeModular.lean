/-
Lyubashenko's Theorem 3.7.3: 3-modular Hopf algebras through the monodromy subspace and a left
integral.
-/
import Canon.Hopf.ThreeModular
import Canon.Lemmas.Hopf.ModuleCoend
import Canon.Lemmas.Hopf.CoendProduct
import Canon.Lemmas.Hopf.DualBraidedIntegral
import Canon.Lemmas.Hopf.LMinus.Mul
import Canon.Lemmas.Hopf.RMatrix
import Canon.Lemmas.Hopf.RibbonIntegral
import Canon.Lemmas.Hopf.TwistElement
import Canon.Lemmas.Hopf.TwistForm

/-!
# The algebraic form of 3-modularity

Let `A` be a finite-dimensional Hopf algebra over a field `k` with a two-tensor `R`. The monodromy
subspace `u` is the span of the first leg of `R₁₂ R₂₁`.

## Main results

* `Hopf.monodromyAnnihilator k R`: the annihilator `Ann ω` as a space of linear forms on `A`, and
  `Hopf.monodromyAnnihilator_eq_dualAnnihilator`: it is the annihilator of `u`.
* `Hopf.isThreeModular_iff_twoSidedIntegral`: the axioms on the coend, read on the dual space.
* `Hopf.IsUniversalRMatrix.monodromySubspace_mul_mem`: `u` is closed under the product.
* `Hopf.IsThreeModular.leftIntegralOn_comp_dualBraidedAntipode`: a left integral `σ` of a
  3-modular Hopf algebra has `γ_F σ = σ` (Proposition 2.2.1).
* `Hopf.isThreeModular_iff`: `(A, R, κ)` is 3-modular exactly when it is a ribbon Hopf algebra,
  `ν ∈ u`, and some left integral `σ` on `A` satisfies `σ (x y) = σ (y S² x)` and
  `(σ ⊗ id) (R₁₂ R₂₁) ≠ 0`.
-/

open CategoryTheory MonoidalCategory TensorProduct HopfAlgebra

namespace Hopf

variable (k : Type*) {A : Type*} [Field k] [Ring A] [HopfAlgebra k A]

/-- The subspace `u` of §3.5 of Lyubashenko's paper (p. 16): the span of the first leg of the
monodromy `R₁₂ R₂₁`, that is, all elements `(id ⊗ f) (R₁₂ R₂₁)` for linear forms `f` on `A`. In
finite dimension it is the smallest subspace `U` with `R₁₂ R₂₁ ∈ U ⊗ A`. -/
noncomputable def monodromySubspace (R : A ⊗[k] A) : Submodule k A :=
  LinearMap.range (contractSnd k (monodromy k R))

variable {k}

/-- The monodromy subspace consists of the contractions of the monodromy in the second leg. -/
theorem mem_monodromySubspace {R : A ⊗[k] A} {x : A} :
    x ∈ monodromySubspace k R ↔
      ∃ f : Module.Dual k A, TensorProduct.rid k A (f.lTensor A (monodromy k R)) = x :=
  Iff.rfl

/-- The contraction of the first leg of `R₂₁ R₁₂` is that of the second leg of `R₁₂ R₂₁`. -/
theorem lid_rTensor_comm_mul_eq_rid_lTensor_monodromy (f : Module.Dual k A) (R : A ⊗[k] A) :
    TensorProduct.lid k A (f.rTensor A (TensorProduct.comm k A A R * R)) =
      TensorProduct.rid k A (f.lTensor A (monodromy k R)) := by
  have h : ∀ Z : A ⊗[k] A,
      TensorProduct.lid k A (f.rTensor A (TensorProduct.comm k A A Z)) =
        TensorProduct.rid k A (f.lTensor A Z) := by
    intro Z
    induction Z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [← h, monodromy, comm_mul_comm]

/-! ### The annihilator -/

variable (k) in
/-- The annihilator `Ann ω` of the monodromy form `ω` on the coend, in the dual space of `A`:
the linear forms `f` with `(f ⊗ id) (R₁₂ R₂₁) = 0`. -/
def monodromyAnnihilator (R : A ⊗[k] A) : Submodule k (Module.Dual k A) where
  carrier := {f | TensorProduct.lid k A (f.rTensor A (monodromy k R)) = 0}
  add_mem' := by
    intro f g hf hg
    simp only [Set.mem_ofPred_eq] at hf hg ⊢
    rw [LinearMap.rTensor_add, LinearMap.add_apply, map_add, hf, hg, add_zero]
  zero_mem' := by
    simp only [Set.mem_ofPred_eq]
    rw [LinearMap.rTensor_zero, LinearMap.zero_apply, map_zero]
  smul_mem' := by
    intro c f hf
    simp only [Set.mem_ofPred_eq] at hf ⊢
    rw [LinearMap.rTensor_smul, LinearMap.smul_apply, map_smul, hf, smul_zero]

/-- A functional is in the annihilator when it kills the first leg of the monodromy. -/
theorem mem_monodromyAnnihilator {R : A ⊗[k] A} {f : Module.Dual k A} :
    f ∈ monodromyAnnihilator k R ↔
      TensorProduct.lid k A (f.rTensor A (monodromy k R)) = 0 :=
  Iff.rfl

/-- The annihilator `Ann ω` consists of the linear forms that vanish on the monodromy
subspace. -/
theorem monodromyAnnihilator_eq_dualAnnihilator (R : A ⊗[k] A) :
    monodromyAnnihilator k R = (monodromySubspace k R).dualAnnihilator := by
  ext f
  rw [mem_monodromyAnnihilator, Submodule.mem_dualAnnihilator,
    ← Module.forall_dual_apply_eq_zero_iff k]
  constructor
  · intro h x hx
    obtain ⟨g, rfl⟩ := mem_monodromySubspace.mp hx
    rw [← apply_lid_rTensor_eq_apply_rid_lTensor]
    exact h g
  · intro h g
    rw [apply_lid_rTensor_eq_apply_rid_lTensor]
    exact h _ (mem_monodromySubspace.mpr ⟨g, rfl⟩)

/-- The monodromy subspace contains `1`. -/
theorem IsUniversalRMatrix.one_mem_monodromySubspace {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) : (1 : A) ∈ monodromySubspace k R := by
  refine mem_monodromySubspace.mpr ⟨Coalgebra.counit, ?_⟩
  rw [← counitRight_apply, monodromy, map_mul, hR.counitRight_eq_one, one_mul, ← counitLeft_comm,
    TensorProduct.comm_comm, hR.counitLeft_eq_one]

/-- The monodromy subspace of a universal R-matrix is closed under the product. -/
theorem IsUniversalRMatrix.monodromySubspace_mul_mem {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) {x y : A} (hx : x ∈ monodromySubspace k R)
    (hy : y ∈ monodromySubspace k R) : x * y ∈ monodromySubspace k R := by
  obtain ⟨f, rfl⟩ := mem_monodromySubspace.mp hx
  obtain ⟨g, rfl⟩ := mem_monodromySubspace.mp hy
  refine mem_monodromySubspace.mpr ⟨braidedConv k R R f g, ?_⟩
  simp only [← lid_rTensor_comm_mul_eq_rid_lTensor_monodromy]
  exact (hR.lid_rTensor_mul_lid_rTensor f g).symm

/-- The endomorphism `f ↦ f (z ·)` of the linear forms preserves `Ann ω` exactly when `z` lies in
the monodromy subspace. -/
theorem IsUniversalRMatrix.forall_comp_mulLeft_mem_monodromyAnnihilator_iff [Module.Finite k A]
    {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) (z : A) :
    (∀ f ∈ monodromyAnnihilator k R, f ∘ₗ LinearMap.mulLeft k z ∈ monodromyAnnihilator k R) ↔
      z ∈ monodromySubspace k R := by
  rw [monodromyAnnihilator_eq_dualAnnihilator]
  constructor
  · intro h
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := monodromySubspace k R),
      Submodule.mem_dualCoannihilator]
    intro f hf
    have h1 := (Submodule.mem_dualAnnihilator _).mp (h f hf) 1 hR.one_mem_monodromySubspace
    simpa using h1
  · intro hz f hf
    rw [Submodule.mem_dualAnnihilator] at hf ⊢
    intro y hy
    simpa using hf _ (hR.monodromySubspace_mul_mem hz hy)

/-- The twist element of a ribbon Hopf algebra `(A, R, κ)` is central. -/
theorem twistElement_central {R : A ⊗[k] A} {κ : A} (hR : IsUniversalRMatrix k R)
    (hκ : IsPivotalElem k κ) (x : A) : twistElement k R κ * x = x * twistElement k R κ := by
  rw [twistElement, hR.mul'_comm_mul_tmul_one hκ]
  exact ringInverse_central (hR.isUnit_drinfeldElement_mul_antipode hκ)
    (hR.drinfeldElement_mul_antipode_pivotal_central hκ) x

variable [Module.Finite k A]

attribute [local instance] FDRep.rigidCategory

/-- The axioms (M2) and (M3) read on the dual space of `A`: `(A, R, κ)` is 3-modular exactly
when it is a ribbon Hopf algebra, `f ↦ f (ν ·)` preserves `Ann ω`, and an ad-invariant two-sided
integral for `Hopf.coendMul` is not in `Ann ω`. -/
theorem isThreeModular_iff_twoSidedIntegral {R : A ⊗[k] A} {κ : A} :
    IsThreeModular k R κ ↔
      IsUniversalRMatrix k R ∧ IsPivotalElem k κ ∧
        κ * κ * antipode k (drinfeldElement k R) = drinfeldElement k R ∧
        (∀ f ∈ monodromyAnnihilator k R,
          f ∘ₗ LinearMap.mulLeft k (twistElement k R κ) ∈ monodromyAnnihilator k R) ∧
        ∃ σ : Module.Dual k A, IsAdInvariant k σ ∧
          (∀ f : Module.Dual k A, coendMul R f σ = f 1 • σ ∧ coendMul R σ f = f 1 • σ) ∧
          σ ∉ monodromyAnnihilator k R := by
  constructor
  · intro h
    have hR := h.toIsUniversalRMatrix
    have hκ := h.toIsPivotalElem
    let _ := FDRep.braidedCategory hR
    obtain ⟨F, K, i, hF, ω, incl, hω, hK, ⟨N, T, hN, hT⟩, m, c, σ, hm, hc, hσ, hne⟩ :=
      h.exists_coend
    obtain ⟨e, he⟩ := FDRep.exists_dualEquiv hF
    refine ⟨hR, hκ, h.sq_mul_antipode, fun f hf => ?_, e (σ.1 (1 : k)),
      (FDRep.exists_unitHom_iff he _).mp ⟨σ, rfl⟩, (FDRep.isTwoSidedIntegral_iff he hm hc σ).mp hσ,
      fun hmem => hne ?_⟩
    · obtain ⟨a, rfl⟩ := e.surjective f
      rw [mem_monodromyAnnihilator, monodromy, ← FDRep.forall_pairing_eq_zero_iff he hω] at hf
      rw [← FDRep.twist_apply_eq (N := N.1) (twistElement_central hR hκ) he hN,
        mem_monodromyAnnihilator, monodromy, ← FDRep.forall_pairing_eq_zero_iff he hω]
      intro b
      obtain ⟨y, rfl⟩ := FDRep.exists_incl_eq hK hf
      have e1 : N.1 (incl.1 y) = incl.1 (T.1 y) :=
        LinearMap.congr_fun (congrArg Subtype.val hT) y
      rw [e1]
      exact (FDRep.exists_comp_incl_eq_iff hK incl).mp ⟨𝟙 K, Category.id_comp _⟩ (T.1 y) b
    · refine (FDRep.exists_comp_incl_eq_iff hK σ).mpr fun y b => ?_
      have hy : σ.1 y = y • σ.1 (1 : k) := by rw [← map_smul, smul_eq_mul, mul_one]
      rw [hy, ← TensorProduct.smul_tmul', map_smul,
        (FDRep.forall_pairing_eq_zero_iff he hω (σ.1 (1 : k))).mpr hmem b, smul_zero]
  · rintro ⟨hR, hκ, hsq, hν, f, hinv, hint, hne⟩
    let _ := FDRep.braidedCategory hR
    have hF := FDRep.isDualCoend_modulesCoendLeg (k := k) (A := A)
    obtain ⟨e, he⟩ := FDRep.exists_dualEquiv hF
    obtain ⟨ω, hω⟩ := FDRep.exists_pairing (hR := hR) he hF
    obtain ⟨m, c, hm, hc⟩ := FDRep.exists_mul_counit (hR := hR) he hF
    obtain ⟨K, incl, hK, -, hlift⟩ := FDRep.exists_isPairingAnnihilator ω
    obtain ⟨σ, hσ⟩ := (FDRep.exists_unitHom_iff he f).mpr hinv
    obtain ⟨N, hN⟩ := FDRep.exists_twist (twistElement_central hR hκ) he
    obtain ⟨T, hT⟩ := hlift K (incl ≫ N) fun y => by
      rw [FDRep.forall_pairing_eq_zero_iff he hω]
      refine (FDRep.twist_apply_eq (N := N.1) (twistElement_central hR hκ) he hN (incl.1 y)).symm ▸ hν _ ?_
      exact (FDRep.forall_pairing_eq_zero_iff he hω _).mp
        ((FDRep.exists_comp_incl_eq_iff hK incl).mp ⟨𝟙 K, Category.id_comp _⟩ y)
    refine { hR, hκ with
      sq_mul_antipode := hsq
      exists_coend := ⟨_, K, _, hF, ω, incl, hω, hK, ⟨N, T, hN, hT.symm⟩, m, c, σ, hm, hc,
        (FDRep.isTwoSidedIntegral_iff he hm hc σ).mpr (hσ.symm ▸ hint), fun hl => hne ?_⟩ }
    rw [← hσ, mem_monodromyAnnihilator, monodromy, ← FDRep.forall_pairing_eq_zero_iff he hω]
    exact (FDRep.exists_comp_incl_eq_iff hK σ).mp hl (1 : k)

/-! ### Theorem 3.7.3 -/

/-- In a 3-modular Hopf algebra the element `ν` lies in the monodromy subspace. -/
theorem IsThreeModular.twistElement_mem {R : A ⊗[k] A} {κ : A} (h : IsThreeModular k R κ) :
    twistElement k R κ ∈ monodromySubspace k R :=
  (h.toIsUniversalRMatrix.forall_comp_mulLeft_mem_monodromyAnnihilator_iff _).mp
    (isThreeModular_iff_twoSidedIntegral.mp h).2.2.2.1

/-- A 3-modular Hopf algebra has a left integral `σ` with `σ (x y) = σ (y S² x)` that does not
vanish on the monodromy. -/
theorem IsThreeModular.exists_leftIntegral {R : A ⊗[k] A} {κ : A} (h : IsThreeModular k R κ) :
    ∃ σ : A →ₗ[k] k,
      (∀ x : A, TensorProduct.rid k A (σ.lTensor A (Coalgebra.comul x)) = σ x • (1 : A)) ∧
      (∀ x y : A, σ (x * y) = σ (y * antipode k (antipode k x))) ∧
      TensorProduct.lid k A (σ.rTensor A (monodromy k R)) ≠ 0 := by
  obtain ⟨σ, hinv, htwo, hne⟩ := (isThreeModular_iff_twoSidedIntegral.mp h).2.2.2.2
  exact ⟨σ, (h.toIsUniversalRMatrix.forall_dualBraidedComul_eq_iff hinv).mp
    ((forall_coendMul_eq_iff R σ).mp htwo),
    (isAdInvariant_iff_apply_mul_comm σ).mp hinv, hne⟩

/-- A ribbon Hopf algebra with `ν ∈ u` and a left integral `σ` with `σ (x y) = σ (y S² x)` that
does not vanish on the monodromy is 3-modular. -/
theorem IsThreeModular.of_leftIntegral {R : A ⊗[k] A} {κ : A} (hR : IsUniversalRMatrix k R)
    (hκ : IsPivotalElem k κ)
    (hsq : κ * κ * antipode k (drinfeldElement k R) = drinfeldElement k R)
    (hν : twistElement k R κ ∈ monodromySubspace k R)
    (hσ : ∃ σ : A →ₗ[k] k,
      (∀ x : A, TensorProduct.rid k A (σ.lTensor A (Coalgebra.comul x)) = σ x • (1 : A)) ∧
      (∀ x y : A, σ (x * y) = σ (y * antipode k (antipode k x))) ∧
      TensorProduct.lid k A (σ.rTensor A (monodromy k R)) ≠ 0) : IsThreeModular k R κ := by
  obtain ⟨σ, hint, htr, hne⟩ := hσ
  have hinv := (isAdInvariant_iff_apply_mul_comm σ).mpr htr
  exact isThreeModular_iff_twoSidedIntegral.mpr
    ⟨hR, hκ, hsq, (hR.forall_comp_mulLeft_mem_monodromyAnnihilator_iff _).mpr hν,
      σ, hinv, (forall_coendMul_eq_iff R σ).mpr
        ((hR.forall_dualBraidedComul_eq_iff hinv).mpr hint), hne⟩

/-- Theorem 3.7.3 of Lyubashenko's paper: `(A, R, κ)` is 3-modular exactly when it is a ribbon
Hopf algebra, `ν ∈ u`, and some left integral `σ` on `A` satisfies `σ (x y) = σ (y S² x)` and
`(σ ⊗ id) (R₁₂ R₂₁) ≠ 0`. -/
theorem isThreeModular_iff {R : A ⊗[k] A} {κ : A} :
    IsThreeModular k R κ ↔
      IsUniversalRMatrix k R ∧ IsPivotalElem k κ ∧
        κ * κ * antipode k (drinfeldElement k R) = drinfeldElement k R ∧
        twistElement k R κ ∈ monodromySubspace k R ∧
        ∃ σ : A →ₗ[k] k,
          (∀ x : A, TensorProduct.rid k A (σ.lTensor A (Coalgebra.comul x)) = σ x • (1 : A)) ∧
          (∀ x y : A, σ (x * y) = σ (y * antipode k (antipode k x))) ∧
          TensorProduct.lid k A (σ.rTensor A (monodromy k R)) ≠ 0 :=
  ⟨fun h => ⟨h.toIsUniversalRMatrix, h.toIsPivotalElem, h.sq_mul_antipode, h.twistElement_mem,
    h.exists_leftIntegral⟩,
    fun ⟨hR, hκ, hsq, hν, hσ⟩ => IsThreeModular.of_leftIntegral hR hκ hsq hν hσ⟩

/-! ### The antipode of the coend on an integral -/

omit [Module.Finite k A] in
/-- On an invariant form `α` the antipode of the coend is `α ↦ α ((S κ)² S ·)`. -/
theorem IsUniversalRMatrix.apply_dualBraidedAntipode {R : A ⊗[k] A} {κ : A}
    (hR : IsUniversalRMatrix k R) (hκ : IsPivotalElem k κ)
    (hsq : κ * κ * antipode k (drinfeldElement k R) = drinfeldElement k R) {α : A →ₗ[k] k}
    (hα : ∀ x y : A, α (x * y) = α (y * antipode k (antipode k x))) (x : A) :
    α (dualBraidedAntipode R x) = α (antipode k κ * antipode k κ * antipode k x) := by
  set u := drinfeldElement k R with hu
  set w := Ring.inverse u with hw
  have huw : u * w = 1 := Ring.mul_inverse_cancel u hR.isUnit_drinfeldElement
  have hwu : w * u = 1 := Ring.inverse_mul_cancel u hR.isUnit_drinfeldElement
  have key : ∀ Z : A ⊗[k] A,
      α (w * LinearMap.mul' k A ((antipode k).rTensor A
        ((x ⊗ₜ[k] (1 : A)) * TensorProduct.comm k A A Z))) =
      α (w * mulAntipode k Z * antipode k x) := by
    intro Z
    induction Z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have ha : antipode k (antipode k (w * a * u)) = a := by
        have h := hR.antipode_antipode_mul_drinfeldElement (w * a * u)
        rw [← hu, ← mul_assoc u, ← mul_assoc u, huw, one_mul] at h
        calc antipode k (antipode k (w * a * u))
            = antipode k (antipode k (w * a * u)) * u * w := by rw [mul_assoc _ u, huw, mul_one]
          _ = a := by rw [h, mul_assoc a, huw, mul_one]
      have h2 := hα (w * a * u) (w * (antipode k b * antipode k x))
      rw [ha, show w * a * u * (w * (antipode k b * antipode k x)) =
          w * a * (u * w) * (antipode k b * antipode k x) by simp only [mul_assoc],
        huw, mul_one] at h2
      simpa [mul_assoc, antipode_mul_antidistrib] using h2.symm
    | add Y Z hY hZ => simp only [map_add, mul_add, add_mul, hY, hZ]
  have hκu : w * antipode k u = antipode k κ * antipode k κ := by
    have h : antipode k u = antipode k κ * antipode k κ * u := by
      conv_rhs => rw [← hsq]
      rw [show antipode k κ * antipode k κ * (κ * κ * antipode k u) =
          antipode k κ * (antipode k κ * κ) * κ * antipode k u by simp only [mul_assoc],
        hκ.antipode_mul_cancel, mul_one, hκ.antipode_mul_cancel, one_mul]
    have hc : w * (antipode k κ * antipode k κ) = antipode k κ * antipode k κ * w := by
      have h1 : u * antipode k κ = antipode k κ * u := hR.drinfeldElement_mul_antipode_pivotal hκ
      have h2 : u * (antipode k κ * antipode k κ) = antipode k κ * antipode k κ * u := by
        rw [← mul_assoc, h1, mul_assoc, h1, mul_assoc]
      calc w * (antipode k κ * antipode k κ)
          = w * (antipode k κ * antipode k κ * u) * w := by
            rw [mul_assoc, mul_assoc _ u w, huw, mul_one]
        _ = antipode k κ * antipode k κ * w := by rw [← h2, ← mul_assoc w u, hwu, one_mul]
    rw [h, ← mul_assoc, hc, mul_assoc, hwu, mul_one]
  refine (key R).trans ?_
  rw [← hR.antipode_drinfeldElement, ← hu, hκu]

/-- In a 3-modular Hopf algebra a left integral `σ` is fixed by the antipode of the coend,
`γ_F σ = σ` (Proposition 2.2.1 of the cited paper). -/
theorem IsThreeModular.leftIntegralOn_comp_dualBraidedAntipode {R : A ⊗[k] A} {κ : A}
    (h : IsThreeModular k R κ) {σ : A →ₗ[k] k} (hσ : IsLeftIntegralOn k σ) :
    σ ∘ₗ dualBraidedAntipode R = σ := by
  have hR := h.toIsUniversalRMatrix
  have hκ := h.toIsPivotalElem
  obtain ⟨τ, hτ, hc, hne⟩ := h.exists_leftIntegral
  have hτ0 : τ ≠ 0 := by
    rintro rfl
    exact hne (by simp)
  have hU : IsUnimodular k A := (isUnimodular_iff_isLeftIntegralOn_mul_comm hτ hτ0).mpr hc
  have hinv := hσ.mul_comm hU
  have hS2 : ∀ y, σ (antipode k (antipode k y)) = σ y := fun y => by
    simpa using (hinv y 1).symm
  have hκS : antipode k (antipode k (antipode k κ)) = antipode k κ := by
    rw [hκ.antipode_antipode_self]
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, hR.apply_dualBraidedAntipode hκ h.sq_mul_antipode hinv]
  have h3 := (hR.isRibbonElement_of_isPivotalElem hκ h.sq_mul_antipode).rightIntegralOn_antipode
    hU (hσ.comp_antipode (antipode_injective k A)) x
  rw [hR.balancingElement_drinfeldElement_mul_antipode hκ, LinearMap.comp_apply, hS2,
    LinearMap.comp_apply, antipode_mul_antidistrib, antipode_mul_antidistrib] at h3
  refine Eq.trans ?_ h3.symm
  rw [mul_assoc, hinv, hκS, mul_assoc (antipode k κ), hinv, hκS]
  simp only [mul_assoc]

end Hopf
