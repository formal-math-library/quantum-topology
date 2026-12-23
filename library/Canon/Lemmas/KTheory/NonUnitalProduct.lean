/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.KroneckerProduct.NonUnital
import Canon.Lemmas.KTheory.Banach.SplitIdeal
import Canon.Lemmas.KTheory.FHT.Product

/-!
# The product of classes of algebras without unit

The algebras `A⁺` and `B⁺` with a unit adjoined are split quotients of `A⁺ ⊗ B⁺`, and `A ⊗ B` is
their common ideal.  So the product over `A⁺ ⊗ B⁺` of two classes of rank zero comes from exactly
one class over `A ⊗ B`, and the equation of the product holds in every algebra to which the
algebras map.

## Main results

* `KTheory.injective_map_tensorInclusion`: classes over `(A ⊗ B)⁺` map injectively.
* `KTheory.exists_map_tensorInclusion_eq_cross`: the product comes from `A ⊗ B`.
* `KTheory.IsProductAlong.map_eq_cross`: the equation in any algebra.
-/

noncomputable section

open scoped TensorProduct

namespace KTheory

section Unital

variable {G R S : Type*} [Group G] [Semiring R] [Algebra ℂ R] [Semiring S] [Algebra ℂ S]

namespace CommutingMaps

variable {D : Type*} [Semiring D] [Algebra ℂ D] {α : G →* (R →ₐ[ℂ] R)} {β : G →* (S →ₐ[ℂ] S)}
  {δ : G →* (D →ₐ[ℂ] D)} (i : CommutingMaps α β δ)

/-- The map of the tensor product that two commuting maps give. -/
def ofTensor : R ⊗[ℂ] S →ₐ[ℂ] D :=
  Algebra.TensorProduct.lift i.left i.right i.commute

/-- The map of the tensor product on a tensor. -/
@[simp]
theorem ofTensor_tmul (r : R) (s : S) : i.ofTensor (r ⊗ₜ s) = i.left r * i.right s :=
  rfl

/-- The map of the tensor product is equivariant. -/
theorem ofTensor_action (g : G) (t : R ⊗[ℂ] S) :
    i.ofTensor (tensorAction α β g t) = δ g (i.ofTensor t) := by
  induction t with
  | zero => simp
  | add t t' ht ht' => rw [map_add, map_add, ht, ht', map_add, map_add]
  | tmul r s => simp [tensorAction, i.left_comm, i.right_comm]

/-- The product in any algebra comes from that in the tensor product. -/
theorem map_ofTensor_cross [TopologicalSpace G] (x : equivariantK0 α) (y : equivariantK0 β) :
    equivariantK0.map i.ofTensor i.ofTensor_action (equivariantK0.cross (tensorMaps α β) x y) =
      equivariantK0.cross i x y := by
  have hl : i.ofTensor.comp (tensorMaps α β).left = i.left :=
    Algebra.TensorProduct.lift_comp_includeLeft _ _ _
  have hr : i.ofTensor.comp (tensorMaps α β).right = i.right :=
    Algebra.TensorProduct.lift_comp_includeRight' _ _ _
  have k : IsCommutingPair α β δ (i.ofTensor.comp (tensorMaps α β).left)
      (i.ofTensor.comp (tensorMaps α β).right) := by
    rw [hl, hr]
    exact i.isCommutingPair
  rw [cross_eq_k0Product, cross_eq_k0Product, map_k0Product _ _ _ k, k0Product_congr hl hr]

end CommutingMaps

end Unital

section NonUnital

variable {A B C : Type*} [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [NonUnitalRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [NonUnitalRing C] [Module ℂ C] [IsScalarTower ℂ C C] [SMulCommClass ℂ C C]
  {A' B' : Type*} [NonUnitalRing A'] [Module ℂ A'] [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A']
  [NonUnitalRing B'] [Module ℂ B'] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B']

/-- The inclusion on a tensor. -/
@[simp]
theorem tensorInclusion_tmul (a : A) (b : B) :
    tensorInclusion A B ((a ⊗ₜ[ℂ] b : A ⊗[ℂ] B) : Unitization ℂ (A ⊗[ℂ] B)) =
      (a : Unitization ℂ A) ⊗ₜ (b : Unitization ℂ B) := by
  simp [tensorInclusion]

variable {G : Type*} [Group G] [TopologicalSpace G]

section Exists

variable {α : G →* (Unitization ℂ A →ₐ[ℂ] Unitization ℂ A)}
  {β : G →* (Unitization ℂ B →ₐ[ℂ] Unitization ℂ B)} {a : G → A →ₙₐ[ℂ] A} {b : G → B →ₙₐ[ℂ] B}

variable (β) in
/-- The map `A⁺ ⊗ B⁺ → A⁺` that forgets `B`, as a pair of commuting maps. -/
def forgetRight (hb : ∀ g y, β g (y : B) = (b g y : B)) : CommutingMaps α β α where
  left := AlgHom.id ℂ _
  right := (Algebra.ofId ℂ _).comp (Unitization.fstHom ℂ B)
  left_comm _ _ := rfl
  right_comm g y := by simp [Algebra.ofId_apply, fst_action hb]
  commute x y := by
    rw [AlgHom.comp_apply, Algebra.ofId_apply]
    exact Algebra.commute_algebraMap_right _ _

variable (α) in
/-- The map `A⁺ ⊗ B⁺ → B⁺` that forgets `A`, as a pair of commuting maps. -/
def forgetLeft (ha : ∀ g x, α g (x : A) = (a g x : A)) : CommutingMaps α β β where
  left := (Algebra.ofId ℂ _).comp (Unitization.fstHom ℂ A)
  right := AlgHom.id ℂ _
  left_comm g x := by simp [Algebra.ofId_apply, fst_action ha]
  right_comm _ _ := rfl
  commute x y := by
    rw [AlgHom.comp_apply, Algebra.ofId_apply]
    exact Algebra.commute_algebraMap_left _ _

omit [TopologicalSpace G] in
/-- The inclusion of `(A ⊗ B)⁺` in `A⁺ ⊗ B⁺` is equivariant. -/
theorem tensorInclusion_action (ha : ∀ g x, α g (x : A) = (a g x : A))
    (hb : ∀ g y, β g (y : B) = (b g y : B)) (g : G) (t : Unitization ℂ (A ⊗[ℂ] B)) :
    tensorInclusion A B (nonUnitalTensorAction ha hb g t) =
      tensorAction α β g (tensorInclusion A B t) := by
  refine DFunLike.congr_fun (f := (tensorInclusion A B).comp (nonUnitalTensorAction ha hb g))
    (g := (tensorAction α β g).comp (tensorInclusion A B)) (Unitization.algHom_ext'' fun t => ?_) t
  rw [AlgHom.comp_apply, AlgHom.comp_apply, nonUnitalTensorAction_coe]
  induction t with
  | zero => simp
  | add t t' ht ht' =>
    rw [map_add, Unitization.inr_add, map_add, ht, ht', Unitization.inr_add, map_add, map_add]
  | tmul x y => simp [tensorAction, ha, hb]

omit [TopologicalSpace G] in
/-- An element of the tensor product of the algebras with units is the sum of its part in `A ⊗ B`
and of what is left when one of the algebras is forgotten. -/
theorem tensor_decomposition (ha : ∀ g x, α g (x : A) = (a g x : A))
    (hb : ∀ g y, β g (y : B) = (b g y : B)) (t : Unitization ℂ A ⊗[ℂ] Unitization ℂ B) :
    t + algebraMap ℂ _ ((forgetRight (α := α) β hb).ofTensor t).fst =
      tensorInclusion A B (TensorProduct.map (Unitization.sndHom ℂ ℂ A)
        (Unitization.sndHom ℂ ℂ B) t : A ⊗[ℂ] B) + (forgetRight (α := α) β hb).ofTensor t ⊗ₜ 1 +
        1 ⊗ₜ (forgetLeft α (β := β) ha).ofTensor t := by
  induction t with
  | zero => simp
  | add t t' ht ht' =>
    simp only [map_add, Unitization.fst_add, Unitization.inr_add, TensorProduct.add_tmul,
      TensorProduct.tmul_add]
    rw [add_add_add_comm, ht, ht']
    abel
  | tmul x y =>
    induction x with
    | inl_add_inr x₀ x =>
    induction y with
    | inl_add_inr y₀ y =>
    simp only [CommutingMaps.ofTensor_tmul, forgetRight, forgetLeft, AlgHom.id_apply,
      AlgHom.comp_apply, Algebra.ofId_apply, Unitization.fstHom_apply, TensorProduct.map_tmul,
      Unitization.sndHom_apply, tensorInclusion_tmul]
    have hx : (Unitization.inl x₀ : Unitization ℂ A) = x₀ • 1 := by ext <;> simp
    have hy : (Unitization.inl y₀ : Unitization ℂ B) = y₀ • 1 := by ext <;> simp
    simp only [hx, hy, Algebra.algebraMap_eq_smul_one, TensorProduct.add_tmul,
      TensorProduct.tmul_add, add_mul, mul_add]
    simp only [Unitization.fst_add, Unitization.fst_inr, Unitization.fst_smul, Unitization.fst_one,
      Unitization.snd_add, Unitization.snd_inr, Unitization.snd_smul, Unitization.snd_one]
    simp [← TensorProduct.smul_tmul', Algebra.TensorProduct.one_def, smul_smul, mul_comm y₀]
    abel

omit [TopologicalSpace G] in
/-- The ideal `A ⊗ B` vanishes when one of the algebras is forgotten. -/
theorem ofTensor_tensorInclusion (ha : ∀ g x, α g (x : A) = (a g x : A))
    (hb : ∀ g y, β g (y : B) = (b g y : B)) (t : Unitization ℂ (A ⊗[ℂ] B)) :
    (forgetRight (α := α) β hb).ofTensor (tensorInclusion A B t) = algebraMap ℂ _ t.fst ∧
      (forgetLeft α (β := β) ha).ofTensor (tensorInclusion A B t) = algebraMap ℂ _ t.fst := by
  have hl : (forgetRight (α := α) β hb).ofTensor.comp (tensorInclusion A B) =
      (Algebra.ofId ℂ _).comp (Unitization.fstHom ℂ _) := Unitization.algHom_ext'' fun t => by
    simp only [AlgHom.comp_apply]
    induction t with
    | zero => simp
    | add t t' ht ht' => rw [Unitization.inr_add, map_add, map_add, ht, ht', map_add, map_add]
    | tmul x y => simp [forgetRight, Algebra.ofId_apply]
  have hr : (forgetLeft α (β := β) ha).ofTensor.comp (tensorInclusion A B) =
      (Algebra.ofId ℂ _).comp (Unitization.fstHom ℂ _) := Unitization.algHom_ext'' fun t => by
    simp only [AlgHom.comp_apply]
    induction t with
    | zero => simp
    | add t t' ht ht' => rw [Unitization.inr_add, map_add, map_add, ht, ht', map_add, map_add]
    | tmul x y => simp [forgetLeft, Algebra.ofId_apply]
  exact ⟨DFunLike.congr_fun hl t, DFunLike.congr_fun hr t⟩

/-- The part of an element of the ideal in `A ⊗ B`. -/
theorem snd_tensorInclusion (t : Unitization ℂ (A ⊗[ℂ] B)) :
    TensorProduct.map (Unitization.sndHom ℂ ℂ A) (Unitization.sndHom ℂ ℂ B)
      (tensorInclusion A B t) = t.snd := by
  have h : ∀ t : A ⊗[ℂ] B, TensorProduct.map (Unitization.sndHom ℂ ℂ A) (Unitization.sndHom ℂ ℂ B)
      (tensorInclusion A B t) = t := fun t => by
    induction t with
    | zero => simp
    | add t t' ht ht' => rw [Unitization.inr_add, map_add, map_add, ht, ht']
    | tmul x y => simp
  induction t with
  | inl_add_inr c t =>
    have hc : (Unitization.inl c : Unitization ℂ (A ⊗[ℂ] B)) = c • 1 := by ext <;> simp
    rw [map_add, map_add, h, hc, map_smul, map_one, map_smul, Algebra.TensorProduct.one_def,
      TensorProduct.map_tmul]
    simp

omit [TopologicalSpace G] in
/-- **The algebras `A` and `B` with units are split quotients of their tensor product, with `A ⊗ B`
as the common ideal.** -/
theorem isSplitPair_tensor (ha : ∀ g x, α g (x : A) = (a g x : A))
    (hb : ∀ g y, β g (y : B) = (b g y : B)) :
    IsSplitPair (tensorAction α β) α β (nonUnitalTensorAction ha hb)
      (forgetRight (α := α) β hb).ofTensor (forgetLeft α (β := β) ha).ofTensor
      (tensorMaps α β).left (tensorMaps α β).right (tensorInclusion A B) (Unitization.fstHom ℂ A)
      (Unitization.fstHom ℂ B) (Unitization.fstHom ℂ (A ⊗[ℂ] B)) where
  map_left := (forgetRight (α := α) β hb).ofTensor_action
  map_right := (forgetLeft α (β := β) ha).ofTensor_action
  map_secLeft := (tensorMaps α β).left_comm
  map_secRight := (tensorMaps α β).right_comm
  map_incl := tensorInclusion_action ha hb
  map_aug := fst_action (nonUnitalTensorAction_coe ha hb)
  left_secLeft x := by simp [tensorMaps, forgetRight]
  right_secRight y := by simp [tensorMaps, forgetLeft]
  left_secRight y := by simp [tensorMaps, forgetRight, Algebra.ofId_apply]
  aug_comm r := by
    induction r with
    | zero => simp
    | add r r' hr hr' => simp only [map_add, hr, hr']
    | tmul x y => simp [forgetRight, forgetLeft, Algebra.ofId_apply, Unitization.algebraMap_eq_inl]
  left_incl t := (ofTensor_tensorInclusion ha hb t).1
  right_incl t := (ofTensor_tensorInclusion ha hb t).2
  injective t t' h := by
    have h₁ := congrArg (fun r => ((forgetRight (α := α) β hb).ofTensor r).fst) h
    have h₂ := congrArg
      (TensorProduct.map (Unitization.sndHom ℂ ℂ A) (Unitization.sndHom ℂ ℂ B)) h
    simp only [(ofTensor_tensorInclusion ha hb _).1, Unitization.algebraMap_eq_inl,
      Unitization.fst_inl] at h₁
    rw [snd_tensorInclusion, snd_tensorInclusion] at h₂
    exact Unitization.ext h₁ h₂
  exists_incl_eq r c hp hq := by
    have h := tensor_decomposition ha hb r
    rw [hp, hq, show (algebraMap ℂ (Unitization ℂ A) c).fst = c by
      rw [Unitization.algebraMap_eq_inl, Unitization.fst_inl]] at h
    refine ⟨(TensorProduct.map (Unitization.sndHom ℂ ℂ A) (Unitization.sndHom ℂ ℂ B) r :
      A ⊗[ℂ] B) + algebraMap ℂ _ c, ?_⟩
    rw [map_add, AlgHom.commutes]
    refine add_right_cancel (b := algebraMap ℂ _ c) (Eq.trans ?_ h.symm)
    have hl : (algebraMap ℂ (Unitization ℂ A) c) ⊗ₜ[ℂ] (1 : Unitization ℂ B) =
        algebraMap ℂ (Unitization ℂ A ⊗[ℂ] Unitization ℂ B) c := rfl
    have hr : (1 : Unitization ℂ A) ⊗ₜ[ℂ] (algebraMap ℂ (Unitization ℂ B) c) =
        algebraMap ℂ (Unitization ℂ A ⊗[ℂ] Unitization ℂ B) c :=
      (Algebra.TensorProduct.algebraMap_apply' c).symm
    rw [hl, hr]

/-- A product vanishes when the algebra of a factor of rank zero is forgotten. -/
theorem map_forget_cross (ha : ∀ g x, α g (x : A) = (a g x : A))
    (hb : ∀ g y, β g (y : B) = (b g y : B)) {x : equivariantK0 α} {y : equivariantK0 β}
    (hx : x ∈ nonUnitalK0 ha) (hy : y ∈ nonUnitalK0 hb) :
    equivariantK0.cross (forgetRight (α := α) β hb) x y = 0 ∧
      equivariantK0.cross (forgetLeft α (β := β) ha) x y = 0 := by
  have h₁ : IsCommutingPair α (1 : G →* (ℂ →ₐ[ℂ] ℂ)) α (AlgHom.id ℂ _) (Algebra.ofId ℂ _) :=
    ⟨fun a c => Algebra.commute_algebraMap_right c a, fun _ _ => rfl,
      fun g c => by simp [Algebra.ofId_apply]⟩
  have h₂ : IsCommutingPair (1 : G →* (ℂ →ₐ[ℂ] ℂ)) β β (Algebra.ofId ℂ _) (AlgHom.id ℂ _) :=
    ⟨fun c a => Algebra.commute_algebraMap_left c a, fun g c => by simp [Algebra.ofId_apply],
      fun _ _ => rfl⟩
  have h₁' : IsCommutingPair α β α ((AlgHom.id ℂ _).comp (AlgHom.id ℂ _))
      ((Algebra.ofId ℂ _).comp (Unitization.fstHom ℂ B)) :=
    (forgetRight (α := α) β hb).isCommutingPair
  have h₂' : IsCommutingPair α β β ((Algebra.ofId ℂ _).comp (Unitization.fstHom ℂ A))
      ((AlgHom.id ℂ _).comp (AlgHom.id ℂ _)) := (forgetLeft α (β := β) ha).isCommutingPair
  constructor
  · rw [CommutingMaps.cross_eq_k0Product]
    refine (k0Product_map h₁ (AlgHom.id ℂ _) (fun _ _ => rfl) (Unitization.fstHom ℂ B)
      (fst_action hb) h₁' x y).symm.trans ?_
    rw [show equivariantK0.map _ (fst_action hb) y = 0 from hy, map_zero]
  · rw [CommutingMaps.cross_eq_k0Product]
    refine (k0Product_map h₂ (Unitization.fstHom ℂ A) (fst_action ha) (AlgHom.id ℂ _)
      (fun _ _ => rfl) h₂' x y).symm.trans ?_
    rw [show equivariantK0.map _ (fst_action ha) x = 0 from hx, map_zero, AddMonoidHom.zero_apply]

/-- **Classes over `(A ⊗ B)⁺` map injectively to classes over `A⁺ ⊗ B⁺`.** -/
theorem injective_map_tensorInclusion (ha : ∀ g x, α g (x : A) = (a g x : A))
    (hb : ∀ g y, β g (y : B) = (b g y : B)) :
    Function.Injective
      (equivariantK0.map (tensorInclusion A B) (tensorInclusion_action ha hb)) := by
  refine (injective_iff_map_eq_zero _).2 fun w h0 => ?_
  have hs := isSplitPair_tensor ha hb
  have hc : ∀ g t, (forgetRight (α := α) β hb).ofTensor.comp (tensorInclusion A B)
      (nonUnitalTensorAction ha hb g t) =
        α g ((forgetRight (α := α) β hb).ofTensor.comp (tensorInclusion A B) t) := fun g t => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, tensorInclusion_action, hs.map_left]
  have hf : ∀ g x, Unitization.fstHom ℂ A (α g x) =
      (1 : G →* (ℂ →ₐ[ℂ] ℂ)) g (Unitization.fstHom ℂ A x) := fst_action ha
  refine hs.eq_zero_of_map_eq_zero ((k0_map_map_eq _ hc (Unitization.fstHom ℂ A) hf _
    hs.map_aug (fun t => ?_) _).symm.trans ?_) h0
  · rw [AlgHom.comp_apply, (ofTensor_tensorInclusion ha hb t).1]
    simp [Unitization.algebraMap_eq_inl]
  · rw [← k0_map_map _ (tensorInclusion_action ha hb) _ hs.map_left, h0, map_zero, map_zero]

/-- **The product of two classes of rank zero comes from a class of rank zero over `A ⊗ B`.** -/
theorem exists_map_tensorInclusion_eq_cross (ha : ∀ g x, α g (x : A) = (a g x : A))
    (hb : ∀ g y, β g (y : B) = (b g y : B)) {x : equivariantK0 α} {y : equivariantK0 β}
    (hx : x ∈ nonUnitalK0 ha) (hy : y ∈ nonUnitalK0 hb) :
    ∃ w ∈ nonUnitalK0 (nonUnitalTensorAction_coe ha hb),
      equivariantK0.map (tensorInclusion A B) (tensorInclusion_action ha hb) w =
        equivariantK0.cross (tensorMaps α β) x y := by
  obtain ⟨h₁, h₂⟩ := map_forget_cross ha hb hx hy
  rw [← CommutingMaps.map_ofTensor_cross] at h₁ h₂
  exact (isSplitPair_tensor ha hb).exists_map_eq h₁ h₂

end Exists

/-- The class `z` is the product of `x` and `y` along a map `m : A ⊗ B → C` of algebras without
unit: the image of a class over `(A ⊗ B)⁺` that becomes the product `x × y` over `A⁺ ⊗ B⁺`. -/
def IsProductAlong (α : G →* (Unitization ℂ A →ₐ[ℂ] Unitization ℂ A))
    (β : G →* (Unitization ℂ B →ₐ[ℂ] Unitization ℂ B))
    (γ : G →* (Unitization ℂ C →ₐ[ℂ] Unitization ℂ C)) (m : A ⊗[ℂ] B →ₙₐ[ℂ] C)
    (x : equivariantK0 α) (y : equivariantK0 β) (z : equivariantK0 γ) : Prop :=
  ∃ (δ : G →* (Unitization ℂ (A ⊗[ℂ] B) →ₐ[ℂ] Unitization ℂ (A ⊗[ℂ] B)))
    (hi : ∀ g t, tensorInclusion A B (δ g t) = tensorAction α β g (tensorInclusion A B t))
    (hm : ∀ g t, unitExtension m (δ g t) = γ g (unitExtension m t)) (w : equivariantK0 δ),
    equivariantK0.map (tensorInclusion A B) hi w = equivariantK0.cross (tensorMaps α β) x y ∧
      equivariantK0.map (unitExtension m) hm w = z

/-- **The product equation holds in every algebra** to which the three algebras map compatibly. -/
theorem IsProductAlong.map_eq_cross {α : G →* (Unitization ℂ A →ₐ[ℂ] Unitization ℂ A)}
    {β : G →* (Unitization ℂ B →ₐ[ℂ] Unitization ℂ B)}
    {γ : G →* (Unitization ℂ C →ₐ[ℂ] Unitization ℂ C)} {m : A ⊗[ℂ] B →ₙₐ[ℂ] C}
    {x : equivariantK0 α} {y : equivariantK0 β} {z : equivariantK0 γ}
    (h : IsProductAlong α β γ m x y z) {D : Type*} [Semiring D] [Algebra ℂ D]
    {δ : G →* (D →ₐ[ℂ] D)} (i : CommutingMaps α β δ) (k : Unitization ℂ C →ₐ[ℂ] D)
    (hk : ∀ g c, k (γ g c) = δ g (k c))
    (hi : ∀ (a : A) (b : B), i.left a * i.right b = k (m (a ⊗ₜ b) : C)) :
    equivariantK0.map k hk z = equivariantK0.cross i x y := by
  obtain ⟨ε, hε, hm, w, hw, rfl⟩ := h
  have he : k.comp (unitExtension m) = i.ofTensor.comp (tensorInclusion A B) :=
    Unitization.algHom_ext'' fun t => by
      simp only [AlgHom.comp_apply, unitExtension_coe]
      induction t with
      | zero => simp
      | add t t' ht ht' =>
        rw [map_add, Unitization.inr_add, map_add, ht, ht', Unitization.inr_add, map_add, map_add]
      | tmul a b => rw [tensorInclusion_tmul, i.ofTensor_tmul, hi]
  have h₁ : ∀ g t, k.comp (unitExtension m) (ε g t) = δ g (k.comp (unitExtension m) t) :=
    fun g t => by rw [AlgHom.comp_apply, AlgHom.comp_apply, hm, hk]
  rw [← i.map_ofTensor_cross, ← hw, k0_map_map _ _ _ _ h₁, k0_map_map_eq _ _ _ _ _ h₁]
  exact fun t => (DFunLike.congr_fun he t).symm

end NonUnital

end KTheory
