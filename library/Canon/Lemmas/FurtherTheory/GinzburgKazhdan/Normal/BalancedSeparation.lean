import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Normal.AdjointProducts
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Normal.KernelSections
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Normal.RegularElement

/-!
# Balanced functions separate the centraliser of a general point

Let `S` be an affine subspace of the dual of the Lie algebra of a semisimple group such that all
centralisers of the members of `S` have the same dimension and some member is regular.  At a general
point of `S` the derivatives of balanced functions along the centraliser are arbitrary.

## Main results

* `FurtherTheory.GinzburgKazhdan.exists_forall_exists_legDerivative_ne_zero`: the separation.
-/

noncomputable section

open HopfAlgebra LieAlgebra Module TensorProduct WithConv

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} {S : Set (Module.Dual ℂ G.LieAlg)} {r : ℕ}

/-- The general members of `S` are regular, if one of them is. -/
theorem exists_forall_isRegular [IsSemisimple ℂ G.LieAlg] {p : G.LieAlg} (hp : IsRegular ℂ p)
    (hpS : killingForm ℂ G.LieAlg p ∈ S) :
    ∃ q : SliceRing S, q ≠ 0 ∧ ∀ s, sliceEval s q ≠ 0 →
      ∃ p, IsRegular ℂ p ∧ killingForm ℂ G.LieAlg p = s.1 := by
  let b := finBasis ℂ G.LieAlg
  let e := LinearMap.BilinForm.toDual _ (IsKilling.killingForm_nondegenerate ℂ G.LieAlg)
  let ξ := fun i ↦ (evalEquiv ℂ G.LieAlg).symm (b.coord i ∘ₗ e.symm.toLinearMap)
  have hξ : ∀ (s : Module.Dual ℂ G.LieAlg) i, s (ξ i) = b.repr (e.symm s) i := fun s i ↦ by
    have h := (evalEquiv ℂ G.LieAlg).apply_symm_apply (b.coord i ∘ₗ e.symm.toLinearMap)
    exact LinearMap.congr_fun h s
  let q : SliceRing S := MvPolynomial.aeval (fun i ↦ sliceLinear (ξ i))
    ((LinearMap.polyCharpoly (ad ℂ G.LieAlg).toLinearMap b).coeff (rank ℂ G.LieAlg))
  have hq : ∀ s : S, sliceEval s q ≠ 0 ↔ IsRegular ℂ (e.symm s.1) := fun s ↦ by
    rw [isRegular_iff_coeff_polyCharpoly_rank_ne_zero ℂ b]
    have h : sliceEval s q = MvPolynomial.eval (b.repr (e.symm s.1))
        ((LinearMap.polyCharpoly (ad ℂ G.LieAlg).toLinearMap b).coeff (rank ℂ G.LieAlg)) := by
      rw [← MvPolynomial.coe_aeval_eq_eval, ← funext (hξ s.1)]
      exact DFunLike.congr_fun (MvPolynomial.comp_aeval (fun i ↦ sliceLinear (ξ i))
        (sliceEval s)) _
    rw [h]
  refine ⟨q, fun h0 ↦ (hq ⟨_, hpS⟩).2 ?_ (by rw [h0, map_zero]), fun s hs ↦
    ⟨e.symm s.1, (hq s).1 hs, e.apply_symm_apply s.1⟩⟩
  convert hp
  exact e.symm_apply_apply p

variable {α : Type} {T : Type} [AddCommGroup T] [Module ℂ T]

/-- A regular function on `S` with values in a space of regular functions on `G^α` as a regular
function. -/
theorem exists_mem_regularFunctions_forall (φ : T →ₗ[ℂ] regularFunctions S α)
    (w : SliceRing S ⊗[ℂ] T) :
    ∃ F ∈ regularFunctions S α, ∀ g s, F g s = (φ (valueAt s w)).1 g s := by
  let Ψ : SliceRing S ⊗[ℂ] T →ₗ[ℂ] regularFunctions S α :=
    LinearMap.mul' ℂ _ ∘ₗ TensorProduct.map (sliceInclusion α).toLinearMap φ
  refine ⟨(Ψ w).1, (Ψ w).2, fun g s ↦ ?_⟩
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add w w' h h' => simp only [map_add, Subalgebra.coe_add, Pi.add_apply, h, h']
  | tmul q t => simp [Ψ]

variable [DecidableEq α] [Fintype α] [Algebra.Smooth ℂ G.functions]
  [ConnectedSpace (PrimeSpectrum G.functions)] [IsSemisimple ℂ G.LieAlg]

/-- **Separation**: at some point of `S` balanced functions have non-zero derivatives along every
element of the centraliser. -/
theorem exists_forall_exists_legDerivative_ne_zero (C : SliceCoordinates S r) {d : ℕ}
    (hd : ∀ s ∈ S, finrank ℂ (centraliser s) = d) {p : G.LieAlg} (hp : IsRegular ℂ p)
    (hpS : killingForm ℂ G.LieAlg p ∈ S) :
    ∃ s : S, ∀ x ∈ centraliser s.1, x ≠ 0 → ∃ F ∈ balancedFunctions S α,
      ∀ a, legDerivative x a F 1 s ≠ 0 := by
  have := isDomain_sliceRing C
  obtain ⟨q, hq, hqS⟩ := exists_forall_isRegular hp hpS
  let ρ : G.LieAlg →ₗ[ℂ] (⨂[ℂ] _ : α, G.LieAlg) →ₗ[ℂ] α × α → ⨂[ℂ] _ : α, G.LieAlg :=
    LinearMap.mk₂ ℂ (fun x t c ↦ legOperator c.1 x t - legOperator c.2 x t)
      (fun x x' t ↦ by ext c; simp; abel) (fun c x t ↦ by ext; simp [smul_sub])
      (fun x t t' ↦ by ext c; simp; abel) (fun c x t ↦ by ext; simp [smul_sub])
  have hρ : ∀ x t, ρ x t = 0 ↔ ∀ a b, legOperator a x t = legOperator b x t := fun x t ↦ by
    simp [ρ, funext_iff, sub_eq_zero]
  obtain ⟨q', hq', hext⟩ := exists_forall_exists_valueAt_eq C hd ρ
  obtain ⟨s, hs⟩ : ∃ s, sliceEval s (q * q') ≠ 0 := by
    by_contra! h
    exact mul_ne_zero hq hq' (ext_sliceEval fun t ↦ (h t).trans (map_zero _).symm)
  rw [map_mul] at hs
  obtain ⟨p', hp', hps⟩ := hqS s (left_ne_zero_of_mul hs)
  have hcent : ∀ z ∈ centraliser s.1, ⁅p', z⁆ = 0 := fun z hz ↦ by
    refine (IsKilling.killingForm_nondegenerate ℂ G.LieAlg).1 _ fun y ↦ ?_
    rw [LieModule.traceForm_apply_lie_apply]
    exact hps ▸ hz y
  refine ⟨s, fun x hx hx0 ↦ ?_⟩
  obtain ⟨v, ν, hv0, hv, hνx⟩ := exists_forall_lie_eq_smul_of_isRegular hp' (hcent x hx) hx0
  obtain ⟨l, hl⟩ : ∃ l : Module.Dual ℂ G.LieAlg, l v ≠ 0 := by
    by_contra! h
    exact hv0 ((forall_dual_apply_eq_zero_iff ℂ v).1 h)
  have hop : ∀ a, ∀ z ∈ centraliser s.1, legOperator a z (PiTensorProduct.tprod ℂ fun _ : α ↦ v) =
      ν z • PiTensorProduct.tprod ℂ fun _ : α ↦ v := fun a z hz ↦ by
    rw [legOperator_tprod, hv z (hcent z hz), MultilinearMap.map_update_smul,
      Function.update_eq_self]
  obtain ⟨w, hw, hwS⟩ := hext s (right_ne_zero_of_mul hs) (PiTensorProduct.tprod ℂ fun _ ↦ v)
    fun z hz ↦ (hρ _ _).2 fun a b ↦ (hop a z hz).trans (hop b z hz).symm
  obtain ⟨φ, hφ, hD⟩ := exists_tensorFunction (α := α) S l
  obtain ⟨F, hF, hFw⟩ := exists_mem_regularFunctions_forall φ w
  have hder : ∀ x a g s, legDerivative x a F g s = (φ (legOperator a x (valueAt s w))).1 g s :=
    fun x a g s ↦ (congrArg (unitDerivative x) (funext fun h ↦ hFw _ s)).trans
      (congrFun₂ (congrArg Subtype.val (hD a x _)) g s)
  refine ⟨F, ⟨hF, fun s x hx g a b ↦ ?_⟩, fun a ↦ ?_⟩
  · rw [hder, hder, (hρ _ _).1 (hwS s x hx) a b]
  · rw [hder, hw, hop a x hx, map_smul]
    have h := hφ (fun _ ↦ v) 1 s
    simp only [Pi.one_apply, map_one, Module.End.one_apply, Finset.prod_const] at h
    change ν x • (φ (PiTensorProduct.tprod ℂ fun _ ↦ v)).1 1 s ≠ 0
    rw [h]
    exact mul_ne_zero hνx (pow_ne_zero _ hl)

end FurtherTheory.GinzburgKazhdan
