import Canon.Lemmas.Lie.ClassicalRMatrix.TensorOperator
import Canon.Lemmas.Lie.TrigonometricRMatrix.TripleBackStep

/-!
# The operator of a compatible Cartan part

The operator of a compatible Cartan part preserves the Cartan subalgebra, adds up to the identity
with its transpose and sends `t - t'` to `-t'` when `t` is the element of a combination of labels
of the first set and `t'` that of the combination of their images.

## Main results

* `LieAlgebra.BelavinDrinfeld.cartanOperator_add_transpose`: the symmetric part.
* `LieAlgebra.BelavinDrinfeld.cartanOperator_pair`: the value on corresponding elements.
-/

noncomputable section

open Module LieModule TensorProduct
open LieAlgebra.IsKilling

namespace LieAlgebra.BelavinDrinfeld

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {H : LieSubalgebra ℂ g}
  {B : LinearMap.BilinForm ℂ g}

/-- The operator of a tensor of the Cartan subalgebra, the second factor contracted. -/
def cartanOperator (B : LinearMap.BilinForm ℂ g) (r₀ : H ⊗[ℂ] H) : Module.End ℂ g :=
  B.tensorOperator (TensorProduct.comm ℂ g g
    (TensorProduct.map (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g) r₀))

theorem cartanOperator_mem (r₀ : H ⊗[ℂ] H) (x : g) : cartanOperator B r₀ x ∈ H := by
  induction r₀ using TensorProduct.induction_on with
  | zero => simp [cartanOperator]
  | tmul p q => simp [cartanOperator, H.smul_mem]
  | add u v hu hv =>
    simp only [cartanOperator, map_add, LinearMap.add_apply] at hu hv ⊢
    exact add_mem hu hv

theorem cartanOperator_eq_restrict (r₀ : H ⊗[ℂ] H) (x : H) :
    cartanOperator B r₀ (x : g) = (LinearMap.BilinForm.tensorOperator
      (B.compl₁₂ (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g))
      (TensorProduct.comm ℂ H H r₀) x : g) := by
  induction r₀ using TensorProduct.induction_on with
  | zero => simp [cartanOperator]
  | tmul p q => simp [cartanOperator]
  | add u v hu hv =>
    simp only [cartanOperator, map_add, LinearMap.add_apply, AddMemClass.coe_add] at hu hv ⊢
    rw [hu, hv]

theorem apply_lid_rTensor (hB_symm : B.IsSymm) (r₀ : H ⊗[ℂ] H) {χ : Dual ℂ H} {t : H}
    (ht : ∀ h : H, B (t : g) (h : g) = χ h) (h : H) :
    B (TensorProduct.lid ℂ H (χ.rTensor H r₀) : g) (h : g) =
      B (t : g) (cartanOperator B r₀ h) := by
  induction r₀ using TensorProduct.induction_on with
  | zero => simp [cartanOperator]
  | tmul p q =>
    simp [cartanOperator, ← ht, hB_symm.eq (q : g) (h : g), mul_comm]
  | add u v hu hv =>
    simp only [cartanOperator, map_add, LinearMap.add_apply, AddMemClass.coe_add] at hu hv ⊢
    rw [hu, hv]

theorem apply_rid_lTensor (hB_symm : B.IsSymm) (r₀ : H ⊗[ℂ] H) {χ : Dual ℂ H} {t : H}
    (ht : ∀ h : H, B (t : g) (h : g) = χ h) :
    (TensorProduct.rid ℂ H (χ.lTensor H r₀) : g) = cartanOperator B r₀ t := by
  induction r₀ using TensorProduct.induction_on with
  | zero => simp [cartanOperator]
  | tmul p q => simp [cartanOperator, ← ht, hB_symm.eq (q : g) (t : g)]
  | add u v hu hv =>
    simp only [cartanOperator, map_add, LinearMap.add_apply, AddMemClass.coe_add] at hu hv ⊢
    rw [hu, hv]

section Compatible

variable [FiniteDimensional ℂ g]

variable {ι : Type*} {α : ι → Dual ℂ H} {T : BelavinDrinfeldTriple (H.dualForm B) α}
  {r₀ : H ⊗[ℂ] H}
  (hbij : Function.Bijective (B.compl₁₂ (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g)))
  (hB_symm : B.IsSymm) (hr₀ : IsCompatibleCartanPart T r₀)
include hbij hB_symm hr₀

/-- The operator and its transpose add up to the identity. -/
theorem cartanOperator_add_transpose {x y : g} (hx : x ∈ H) (hy : y ∈ H) :
    B (cartanOperator B r₀ x) y + B x (cartanOperator B r₀ y) = B x y := by
  have hsymm : LinearMap.BilinForm.IsSymm
      (B.compl₁₂ (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g)) :=
    ⟨fun u v ↦ hB_symm.eq _ _⟩
  have h' : TensorProduct.comm ℂ H H r₀ +
      TensorProduct.comm ℂ H H (TensorProduct.comm ℂ H H r₀) =
      casimirTensor (B.compl₁₂ (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g)) := by
    have h1 : TensorProduct.comm ℂ H H (TensorProduct.comm ℂ H H r₀) = r₀ := by
      rw [← TensorProduct.comm_symm]
      exact LinearEquiv.apply_symm_apply _ _
    rw [h1, add_comm]
    exact hr₀.1
  have h := ((LinearMap.BilinForm.add_comm_eq_casimirTensor_iff hbij hsymm _).mp h')
    (⟨x, hx⟩ : H) ⟨y, hy⟩
  simp only [LinearMap.compl₁₂_apply] at h
  rw [show x = ((⟨x, hx⟩ : H) : g) from rfl, show y = ((⟨y, hy⟩ : H) : g) from rfl,
    cartanOperator_eq_restrict, cartanOperator_eq_restrict]
  exact h

/-- The value on the elements of a label of the first set and of its image. -/
theorem cartanOperator_pair_label (γ : T.source) {t t' : H}
    (ht : ∀ h : H, B (t : g) (h : g) = α γ h) (ht' : ∀ h : H, B (t' : g) (h : g) = α (T.map γ) h) :
    cartanOperator B r₀ ((t : g) - t') = -(t' : g) := by
  have hcompat : ∀ h : H, B (t' : g) (cartanOperator B r₀ h) +
      B (cartanOperator B r₀ t) (h : g) = 0 := by
    intro h
    have h0 := congrArg (fun v : H ↦ B (v : g) (h : g)) (hr₀.2 γ)
    simp only [ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply, AddMemClass.coe_add,
      map_add, LinearMap.add_apply] at h0
    rw [apply_lid_rTensor hB_symm r₀ ht' h, apply_rid_lTensor hB_symm r₀ ht] at h0
    exact h0
  have hmem : cartanOperator B r₀ ((t : g) - t') + (t' : g) ∈ H :=
    add_mem (cartanOperator_mem r₀ _) t'.2
  suffices (⟨_, hmem⟩ : H) = 0 from eq_neg_of_add_eq_zero_left (congrArg Subtype.val this)
  refine hbij.1 (LinearMap.ext fun h ↦ ?_)
  rw [map_zero, LinearMap.zero_apply]
  change B (cartanOperator B r₀ ((t : g) - t') + (t' : g)) (h : g) = 0
  have h2 := cartanOperator_add_transpose hbij hB_symm hr₀ t'.2 h.2
  have h1 := hcompat h
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  linear_combination h1 - h2

end Compatible

section Extended

variable [FiniteDimensional ℂ g] [IsSimple ℂ g] [H.IsCartanSubalgebra] {b : (rootSystem H).Base}
  {θ : H.root}
  {hθ : ∀ β : H.root, b.height β ≤ b.height θ}
  {T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ)} {r₀ : H ⊗[ℂ] H}
  (hB : B.Nondegenerate) (hB_symm : B.IsSymm) (hB_inv : B.lieInvariant g)
  (hr₀ : IsCompatibleCartanPart T r₀)
include hB hB_symm hB_inv hr₀

/-- The value on the elements of a combination and of the moved combination. -/
theorem cartanOperator_pair {c : Option b.support → ℤ} (hc : ∀ o ∉ T.source, c o = 0) {t t' : H}
    (ht : ∀ h : H, B (t : g) (h : g) = labelSum b θ c h)
    (ht' : ∀ h : H, B (t' : g) (h : g) = labelSum b θ (T.pushCoeff c) h) :
    cartanOperator B r₀ ((t : g) - t') = -(t' : g) := by
  classical
  choose u hu using fun o : Option b.support ↦
    exists_formDual hB hB_inv (extendedSimpleRoot b θ hθ o)
  have hinj : ∀ v w : H, (∀ h : H, B (v : g) (h : g) = B (w : g) (h : g)) → v = w := fun v w h ↦
    (bijective_restrict_cartan (H := H) hB hB_inv).1 (LinearMap.ext h)
  obtain rfl : t = ∑ γ : T.source, (c γ : ℂ) • u γ := hinj _ _ fun h ↦ by
    rw [ht, labelSum_def (hθ := hθ), T.sum_source hc]
    simp [hu, LinearMap.sum_apply]
  obtain rfl : t' = ∑ γ : T.source, (c γ : ℂ) • u (T.map γ) := hinj _ _ fun h ↦ by
    rw [ht', labelSum_pushCoeff]
    simp [hu, LinearMap.sum_apply]
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, ← Finset.sum_sub_distrib,
    ← smul_sub, map_sum, map_smul, ← Finset.sum_neg_distrib, ← smul_neg]
  exact Finset.sum_congr rfl fun γ _ ↦ by
    rw [cartanOperator_pair_label (bijective_restrict_cartan hB hB_inv) hB_symm hr₀ γ (hu γ)
      (hu (T.map γ))]

end Extended

end LieAlgebra.BelavinDrinfeld

end
