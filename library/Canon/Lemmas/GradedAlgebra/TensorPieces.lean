import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Tensor products of the pieces of two decompositions

For decompositions `L = ⨁ L_i` and `L' = ⨁ L'_i` of two modules over a commutative ring `K`, the
maps `L_i ⊗ L'_i → L ⊗ L'` are injective and their images are independent. For algebras whose
pieces multiply as the indices do, the images multiply in the same way. The pieces `K α` of a
monoid algebra `K[π]` are a decomposition of this kind.
-/

namespace Submodule

open TensorProduct

section Module

variable {ι K L L' : Type*} [CommRing K] [AddCommGroup L] [Module K L] [AddCommGroup L']
  [Module K L']

/-- A piece of a decomposition of a module has a retraction that vanishes on the other pieces. -/
theorem exists_retraction_of_iSupIndep {𝒜 : ι → Submodule K L} (hind : iSupIndep 𝒜)
    (htop : ⨆ i, 𝒜 i = ⊤) (i : ι) :
    ∃ r : L →ₗ[K] 𝒜 i, r ∘ₗ (𝒜 i).subtype = LinearMap.id ∧
      ∀ j, j ≠ i → r ∘ₗ (𝒜 j).subtype = 0 := by
  classical
  have hi : DirectSum.IsInternal 𝒜 :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop
  refine ⟨DirectSum.component K ι (fun i => 𝒜 i) i ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap 𝒜) hi).symm.toLinearMap, ?_, ?_⟩
  · exact LinearMap.ext fun x => hi.ofBijective_coeLinearMap_same x
  · intro j hj
    exact LinearMap.ext fun x => hi.ofBijective_coeLinearMap_of_ne hj x

/-- The tensor product of two submodules with retractions embeds into the tensor product of the
modules. -/
theorem map_subtype_injective_of_retraction {P : Submodule K L} {Q : Submodule K L'}
    (hP : ∃ r : L →ₗ[K] P, r ∘ₗ P.subtype = LinearMap.id)
    (hQ : ∃ r : L' →ₗ[K] Q, r ∘ₗ Q.subtype = LinearMap.id) :
    Function.Injective (TensorProduct.map P.subtype Q.subtype) := by
  obtain ⟨r, hr⟩ := hP
  obtain ⟨r', hr'⟩ := hQ
  refine Function.LeftInverse.injective (g := TensorProduct.map r r') fun x => ?_
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, hr, hr', TensorProduct.map_id,
    LinearMap.id_apply]

/-- The images in `L ⊗ L'` of the tensor products `L_i ⊗ Q_i`, for a decomposition `L = ⨁ L_i`
and any submodules `Q_i` of `L'`, are independent. -/
theorem iSupIndep_range_map_subtype {𝒜 : ι → Submodule K L} (hind : iSupIndep 𝒜)
    (htop : ⨆ i, 𝒜 i = ⊤) (ℬ : ι → Submodule K L') :
    iSupIndep fun i => LinearMap.range (TensorProduct.map (𝒜 i).subtype (ℬ i).subtype) := by
  rw [iSupIndep_def]
  intro i
  obtain ⟨r, hr, hr0⟩ := exists_retraction_of_iSupIndep hind htop i
  let q : L ⊗[K] L' →ₗ[K] L ⊗[K] L' := TensorProduct.map ((𝒜 i).subtype ∘ₗ r) LinearMap.id
  have hfix : ∀ y ∈ LinearMap.range (TensorProduct.map (𝒜 i).subtype (ℬ i).subtype),
      q y = y := by
    rintro _ ⟨u, rfl⟩
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_assoc, hr,
      LinearMap.comp_id, LinearMap.id_comp]
  have hkill : (⨆ (j) (_ : j ≠ i),
      LinearMap.range (TensorProduct.map (𝒜 j).subtype (ℬ j).subtype)) ≤ LinearMap.ker q :=
    iSup₂_le fun j hj => by
      rintro _ ⟨u, rfl⟩
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
        LinearMap.comp_assoc, hr0 j hj, LinearMap.comp_zero, TensorProduct.map_zero_left,
        LinearMap.zero_apply]
  exact Submodule.disjoint_def.2 fun x hx hy => (hfix x hx).symm.trans (hkill hy)

/-- The images in `L ⊗ L'` of the tensor products `P_i ⊗ L'_i`, for any submodules `P_i` of `L`
and a decomposition `L' = ⨁ L'_i`, are independent. -/
theorem iSupIndep_range_map_subtype_right (𝒜 : ι → Submodule K L) {ℬ : ι → Submodule K L'}
    (hind : iSupIndep ℬ) (htop : ⨆ i, ℬ i = ⊤) :
    iSupIndep fun i => LinearMap.range (TensorProduct.map (𝒜 i).subtype (ℬ i).subtype) := by
  rw [iSupIndep_def]
  intro i
  obtain ⟨r, hr, hr0⟩ := exists_retraction_of_iSupIndep hind htop i
  let q : L ⊗[K] L' →ₗ[K] L ⊗[K] L' := TensorProduct.map LinearMap.id ((ℬ i).subtype ∘ₗ r)
  have hfix : ∀ y ∈ LinearMap.range (TensorProduct.map (𝒜 i).subtype (ℬ i).subtype),
      q y = y := by
    rintro _ ⟨u, rfl⟩
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_assoc, hr,
      LinearMap.comp_id, LinearMap.id_comp]
  have hkill : (⨆ (j) (_ : j ≠ i),
      LinearMap.range (TensorProduct.map (𝒜 j).subtype (ℬ j).subtype)) ≤ LinearMap.ker q :=
    iSup₂_le fun j hj => by
      rintro _ ⟨u, rfl⟩
      rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
        LinearMap.comp_assoc, hr0 j hj, LinearMap.comp_zero, TensorProduct.map_zero_right,
        LinearMap.zero_apply]
  exact Submodule.disjoint_def.2 fun x hx hy => (hfix x hx).symm.trans (hkill hy)

/-- Independent submodules stay independent when pulled back along an injective linear map. -/
theorem iSupIndep_comap_of_injective {N : Type*} [AddCommGroup N] [Module K N] {f : N →ₗ[K] L}
    (hf : Function.Injective f) {𝒯 : ι → Submodule K L} (h : iSupIndep 𝒯) :
    iSupIndep fun i => (𝒯 i).comap f := by
  rw [iSupIndep_def]
  intro i
  refine Submodule.disjoint_def.2 fun x hx hy => ?_
  have hy' : f x ∈ ⨆ (j) (_ : j ≠ i), 𝒯 j := by
    refine (iSup₂_le fun j hj => ?_ : (⨆ (j) (_ : j ≠ i), (𝒯 j).comap f) ≤
      (⨆ (j) (_ : j ≠ i), 𝒯 j).comap f) hy
    exact Submodule.comap_mono (le_iSup₂_of_le j hj le_rfl)
  exact hf ((Submodule.disjoint_def.1 ((iSupIndep_def.1 h) i) _ hx hy').trans (map_zero f).symm)

/-- The pullbacks of a family of submodules along an injective linear map whose range is the
supremum of the family span the source of the map. -/
theorem iSup_comap_eq_top_of_range_eq {N : Type*} [AddCommGroup N] [Module K N]
    {f : N →ₗ[K] L} (hf : Function.Injective f) {𝒯 : ι → Submodule K L}
    (hrange : LinearMap.range f = ⨆ i, 𝒯 i) : ⨆ i, (𝒯 i).comap f = ⊤ := by
  apply Submodule.map_injective_of_injective hf
  rw [Submodule.map_iSup, Submodule.map_top, hrange]
  refine iSup_congr fun i => ?_
  rw [Submodule.map_comap_eq, hrange]
  exact inf_of_le_right (le_iSup 𝒯 i)

/-- The pullback of the image of `P ⊗ Q` in `L ⊗ L'` along an injective linear map whose range
contains it is the tensor product `P ⊗ Q`, for submodules `P` and `Q` with retractions. -/
noncomputable def comapRangeMapSubtypeEquiv {N : Type*} [AddCommGroup N] [Module K N]
    {f : N →ₗ[K] L ⊗[K] L'} (hf : Function.Injective f) {P : Submodule K L}
    {Q : Submodule K L'} (hP : ∃ r : L →ₗ[K] P, r ∘ₗ P.subtype = LinearMap.id)
    (hQ : ∃ r : L' →ₗ[K] Q, r ∘ₗ Q.subtype = LinearMap.id)
    (hle : LinearMap.range (TensorProduct.map P.subtype Q.subtype) ≤ LinearMap.range f) :
    (LinearMap.range (TensorProduct.map P.subtype Q.subtype)).comap f ≃ₗ[K] P ⊗[K] Q :=
  (Submodule.comap_equiv_self_of_inj_of_le hf hle).trans
    (LinearEquiv.ofInjective _ (map_subtype_injective_of_retraction hP hQ)).symm

/-- The equivalence `comapRangeMapSubtypeEquiv` sends the element over `a ⊗ a'` to `a ⊗ a'`. -/
theorem map_comapRangeMapSubtypeEquiv_symm_tmul {N : Type*} [AddCommGroup N] [Module K N]
    {f : N →ₗ[K] L ⊗[K] L'} (hf : Function.Injective f) {P : Submodule K L}
    {Q : Submodule K L'} (hP : ∃ r : L →ₗ[K] P, r ∘ₗ P.subtype = LinearMap.id)
    (hQ : ∃ r : L' →ₗ[K] Q, r ∘ₗ Q.subtype = LinearMap.id)
    (hle : LinearMap.range (TensorProduct.map P.subtype Q.subtype) ≤ LinearMap.range f)
    (a : P) (a' : Q) :
    f ((comapRangeMapSubtypeEquiv hf hP hQ hle).symm (a ⊗ₜ a')).1 = (a : L) ⊗ₜ[K] (a' : L') := by
  have h := (Submodule.comap_equiv_self_of_inj_of_le hf hle).apply_symm_apply
    (LinearEquiv.ofInjective _ (map_subtype_injective_of_retraction hP hQ) (a ⊗ₜ a'))
  exact congrArg Subtype.val h

end Module

section Algebra

variable {K L L' : Type*} [CommRing K] [Ring L] [Algebra K L] [Ring L'] [Algebra K L']

/-- If `P * P' ⊆ P''` in `L` and `Q * Q' ⊆ Q''` in `L'`, then the image of `P ⊗ Q` times the
image of `P' ⊗ Q'` lies in the image of `P'' ⊗ Q''` in the algebra `L ⊗ L'`. -/
theorem range_map_subtype_mul_mem {P P' P'' : Submodule K L} {Q Q' Q'' : Submodule K L'}
    (hP : ∀ a ∈ P, ∀ b ∈ P', a * b ∈ P'') (hQ : ∀ a ∈ Q, ∀ b ∈ Q', a * b ∈ Q'')
    {x y : L ⊗[K] L'} (hx : x ∈ LinearMap.range (TensorProduct.map P.subtype Q.subtype))
    (hy : y ∈ LinearMap.range (TensorProduct.map P'.subtype Q'.subtype)) :
    x * y ∈ LinearMap.range (TensorProduct.map P''.subtype Q''.subtype) := by
  rw [TensorProduct.range_map_eq_span_tmul] at *
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [add_mul]; exact add_mem h₁ h₂
  | smul c _ _ h₁ => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h₁
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
    | smul c _ _ h₁ => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h₁
    | mem y hy =>
      obtain ⟨a, a', rfl⟩ := hx
      obtain ⟨b, b', rfl⟩ := hy
      refine Submodule.subset_span
        ⟨⟨a * b, hP a a.2 b b.2⟩, ⟨a' * b', hQ a' a'.2 b' b'.2⟩, ?_⟩
      simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- The unit of `L ⊗ L'` lies in the image of `P ⊗ Q` if `P` and `Q` contain the units. -/
theorem one_mem_range_map_subtype {P : Submodule K L} {Q : Submodule K L'} (hP : (1 : L) ∈ P)
    (hQ : (1 : L') ∈ Q) :
    (1 : L ⊗[K] L') ∈ LinearMap.range (TensorProduct.map P.subtype Q.subtype) :=
  LinearMap.mem_range.2 ⟨⟨1, hP⟩ ⊗ₜ ⟨1, hQ⟩, by rw [TensorProduct.map_tmul]; rfl⟩

/-- If the submodules `𝒯 α`, indexed by a monoid, contain the unit in degree `1` and multiply
as their indices do, then their supremum is closed under multiplication. -/
theorem mul_mem_iSup_of_mul_mem {π : Type*} [Mul π] {𝒯 : π → Submodule K L}
    (hmul : ∀ α β, ∀ x ∈ 𝒯 α, ∀ y ∈ 𝒯 β, x * y ∈ 𝒯 (α * β)) {x y : L} (hx : x ∈ ⨆ α, 𝒯 α)
    (hy : y ∈ ⨆ α, 𝒯 α) : x * y ∈ ⨆ α, 𝒯 α := by
  induction hx using Submodule.iSup_induction' with
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [add_mul]; exact add_mem h₁ h₂
  | mem α x hx =>
    induction hy using Submodule.iSup_induction' with
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
    | mem β y hy => exact Submodule.mem_iSup_of_mem (α * β) (hmul α β x hx y hy)

end Algebra

end Submodule
