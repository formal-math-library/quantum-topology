/-
The monoidal category of representations of the h-adic quantum group.
-/
import Canon.Lemmas.FurtherTheory.HadicRep.QuantumAlgebra

/-!
# The monoidal category of representations of the h-adic quantum group

The representations of the h-adic quantum group of a Cartan datum that are spanned by images of
weight representations of finite rank form a monoidal category: the generators act on a tensor
product through the coproduct.

## Main definitions

* `FurtherTheory.HadicRep Λ B α`: the representations, a monoidal category.
* `FurtherTheory.HadicRep.entry`: the matrix of a generator on a representation.
* `FurtherTheory.HadicRep.forget`: the forgetful functor to modules over `ℂ⟦X⟧`.
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup

noncomputable section

namespace FurtherTheory

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

variable (Λ B α) in
/-- A representation of the h-adic quantum group, not necessarily of finite rank: a module over
`ℂ⟦X⟧` with operators for the generators, which is spanned by images of weight representations of
finite rank. -/
structure HadicRep where
  /-- The underlying module over `ℂ⟦X⟧`. -/
  M : Type
  [addCommGroup : AddCommGroup M]
  [module : Module ℂ⟦X⟧ M]
  /-- The action of the generators of the quantum group. -/
  op : 𝔥 ⊕ ι ⊕ ι → Module.End ℂ⟦X⟧ M
  isHadicRep : IsHadicRep Λ B α op

namespace HadicRep

instance (M : HadicRep Λ B α) : AddCommGroup M.M :=
  M.addCommGroup

instance (M : HadicRep Λ B α) : Module ℂ⟦X⟧ M.M :=
  M.module

/-- The morphisms of representations: the linear maps that commute with the generators. -/
@[ext]
structure Hom (M N : HadicRep Λ B α) where
  /-- The underlying linear map. -/
  hom : M.M →ₗ[ℂ⟦X⟧] N.M
  comm : ∀ g, hom ∘ₗ M.op g = N.op g ∘ₗ hom

instance : Category (HadicRep Λ B α) where
  Hom := Hom
  id M := ⟨LinearMap.id, fun _ => rfl⟩
  comp f g := ⟨g.hom ∘ₗ f.hom, fun x => by
    rw [LinearMap.comp_assoc, f.comm, ← LinearMap.comp_assoc, g.comm, LinearMap.comp_assoc]⟩

/-- The composite of an equivariant map with a morphism is equivariant. -/
theorem Hom.isEquivariant_comp {M N : HadicRep Λ B α} {U : HadicWeightRep Λ B α}
    {u : U.M →ₗ[ℂ⟦X⟧] M.M} (f : M ⟶ N) (hu : IsEquivariant M.op U u) :
    IsEquivariant N.op U (f.hom ∘ₗ u) := fun g => by
  rw [LinearMap.comp_assoc, hu g, ← LinearMap.comp_assoc, f.comm, LinearMap.comp_assoc]

/-- A weight representation of finite rank. -/
def ofRep (W : HadicWeightRep Λ B α) : HadicRep Λ B α where
  M := W.M
  op := generatorOp W
  isHadicRep := isHadicRep_generatorOp W

/-- An equivariant map from a weight representation is a morphism. -/
def ofEquivariant {W : HadicWeightRep Λ B α} {M : HadicRep Λ B α}
    {f : W.M →ₗ[ℂ⟦X⟧] M.M}
    (hf : IsEquivariant M.op W f) : ofRep W ⟶ M :=
  ⟨f, hf⟩

/-- The entries of the matrix of a generator, as operators on a representation. -/
def entry (M : HadicRep Λ B α) (g : 𝔥 ⊕ ι ⊕ ι) (i j : Fin 2) : Module.End ℂ⟦X⟧ M.M :=
  M.isHadicRep.act (quantumEntry g i j)

theorem entry_apply (M : HadicRep Λ B α) (g : 𝔥 ⊕ ι ⊕ ι) (i j : Fin 2) {W : HadicWeightRep Λ B α}
    {f : W.M →ₗ[ℂ⟦X⟧] M.M} (hf : IsEquivariant M.op W f) (w : W.M) :
    M.entry g i j (f w) = f (generatorMatrix W g i j w) :=
  M.isHadicRep.act_apply _ hf w

theorem entry_zero_one (M : HadicRep Λ B α) (g : 𝔥 ⊕ ι ⊕ ι) : M.entry g 0 1 = M.op g :=
  M.isHadicRep.act_quantumEntry_zero_one g

/-- A morphism commutes with all entries of the matrices of the generators. -/
theorem Hom.comm_entry {M N : HadicRep Λ B α} (f : M ⟶ N) (g : 𝔥 ⊕ ι ⊕ ι) (i j : Fin 2) (m : M.M) :
    f.hom (M.entry g i j m) = N.entry g i j (f.hom m) := by
  obtain ⟨W, u, w, hu, rfl⟩ := M.isHadicRep.exists_apply_eq m
  have h : IsEquivariant N.op W (f.hom ∘ₗ u) := fun g => by
    rw [LinearMap.comp_assoc, hu g, ← LinearMap.comp_assoc, f.comm, LinearMap.comp_assoc]
  rw [entry_apply M g i j hu]
  exact (entry_apply N g i j h w).symm

section Tensor

variable (M N P : HadicRep Λ B α)

/-- The action of the generators on a tensor product, through the coproduct. -/
def tensorOp (g : 𝔥 ⊕ ι ⊕ ι) (i j : Fin 2) : Module.End ℂ⟦X⟧ (M.M ⊗[ℂ⟦X⟧] N.M) :=
  ∑ k, TensorProduct.map (M.entry g i k) (N.entry g k j)

variable {M N} in
theorem tensorOp_map {W W' : HadicWeightRep Λ B α} {f : W.M →ₗ[ℂ⟦X⟧] M.M} {f' : W'.M →ₗ[ℂ⟦X⟧] N.M}
    (hf : IsEquivariant M.op W f) (hf' : IsEquivariant N.op W' f') (g : 𝔥 ⊕ ι ⊕ ι) (i j : Fin 2)
    (z : (W.tensorObj W').M) :
    tensorOp M N g i j (TensorProduct.map f f' z) =
      TensorProduct.map f f' (generatorMatrix (W.tensorObj W') g i j z) :=
  LinearMap.congr_fun (M.isHadicRep.tensorEntry_map N.isHadicRep hf hf' g i j) z

variable {M N} in
theorem isEquivariant_map {W W' : HadicWeightRep Λ B α} {f : W.M →ₗ[ℂ⟦X⟧] M.M}
    {f' : W'.M →ₗ[ℂ⟦X⟧] N.M} (hf : IsEquivariant M.op W f) (hf' : IsEquivariant N.op W' f') :
    IsEquivariant (fun g => tensorOp M N g 0 1) (W.tensorObj W') (TensorProduct.map f f') :=
  M.isHadicRep.isEquivariant_map N.isHadicRep hf hf'

/-- The tensor product of two representations. -/
def tensor : HadicRep Λ B α where
  M := M.M ⊗[ℂ⟦X⟧] N.M
  op g := tensorOp M N g 0 1
  isHadicRep := M.isHadicRep.tensor N.isHadicRep

theorem entry_tensor (g : 𝔥 ⊕ ι ⊕ ι) (i j : Fin 2) :
    (tensor M N).entry g i j = tensorOp M N g i j :=
  M.isHadicRep.tensor_act_quantumEntry N.isHadicRep g i j

theorem entry_tensor_tmul (g : 𝔥 ⊕ ι ⊕ ι) (i j : Fin 2) (m : M.M) (n : N.M) :
    (tensor M N).entry g i j (m ⊗ₜ[ℂ⟦X⟧] n) =
      ∑ k, M.entry g i k m ⊗ₜ[ℂ⟦X⟧] N.entry g k j n :=
  (congrArg (fun T : Module.End ℂ⟦X⟧ (M.M ⊗[ℂ⟦X⟧] N.M) => T (m ⊗ₜ n))
    (entry_tensor M N g i j)).trans (LinearMap.sum_apply _ _ _)

end Tensor

variable (Λ B α) in
/-- The trivial representation. -/
def unit : HadicRep Λ B α where
  M := ℂ⟦X⟧
  op _ := 0
  isHadicRep := eq_top_iff.2 fun w _ => Submodule.mem_iSup_of_mem
    (HadicWeightRep.trivial Λ B α) (Submodule.mem_iSup_of_mem LinearMap.id
      (Submodule.mem_iSup_of_mem (fun g => by obtain x | i | i := g <;> rfl) ⟨w, rfl⟩))

theorem entry_unit (g : 𝔥 ⊕ ι ⊕ ι) (i j : Fin 2) :
    (unit Λ B α).entry g i j = (1 : Matrix (Fin 2) (Fin 2) (Module.End ℂ⟦X⟧ ℂ⟦X⟧)) i j :=
  LinearMap.ext fun r => (entry_apply (unit Λ B α) (W := HadicWeightRep.trivial Λ B α)
    (f := LinearMap.id) g i j (fun g => by obtain x | i | i := g <;> rfl) r).trans
      (congrArg (fun P : Matrix (Fin 2) (Fin 2) (Module.End ℂ⟦X⟧ ℂ⟦X⟧) => P i j r)
        (generatorMatrix_trivial g))

/-- A linear equivalence that commutes with the generators is an isomorphism. -/
def isoOfLinearEquiv {M N : HadicRep Λ B α} (e : M.M ≃ₗ[ℂ⟦X⟧] N.M)
    (h : ∀ g, e.toLinearMap ∘ₗ M.op g = N.op g ∘ₗ e.toLinearMap) : M ≅ N where
  hom := ⟨e.toLinearMap, h⟩
  inv := ⟨e.symm.toLinearMap, fun g => LinearMap.ext fun v => e.injective (by
      simpa using (LinearMap.congr_fun (h g) (e.symm v)).symm)⟩
  hom_inv_id := Hom.ext (LinearMap.ext fun v => e.symm_apply_apply v)
  inv_hom_id := Hom.ext (LinearMap.ext fun v => e.apply_symm_apply v)

/-- The tensor product of two morphisms. -/
def tensorMap {M M' N N' : HadicRep Λ B α} (f : M ⟶ M') (f' : N ⟶ N') :
    tensor M N ⟶ tensor M' N' where
  hom := TensorProduct.map f.hom f'.hom
  comm g := TensorProduct.ext' fun m n => by
    change TensorProduct.map f.hom f'.hom (tensorOp M N g 0 1 (m ⊗ₜ n)) =
      tensorOp M' N' g 0 1 (f.hom m ⊗ₜ f'.hom n)
    simp only [tensorOp, LinearMap.sum_apply, map_sum, TensorProduct.map_tmul, f.comm_entry,
      f'.comm_entry]

/-- Products of matrices of operators on a tensor product of three modules are associative. -/
theorem assoc_comp_sum {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (a : Fin 2 → Module.End R M) (b : Fin 2 → Fin 2 → Module.End R N) (c : Fin 2 → Module.End R P) :
    (TensorProduct.assoc R M N P).toLinearMap ∘ₗ
        ∑ l, TensorProduct.map (∑ k, TensorProduct.map (a k) (b k l)) (c l) =
      (∑ k, TensorProduct.map (a k) (∑ l, TensorProduct.map (b k l) (c l))) ∘ₗ
        (TensorProduct.assoc R M N P).toLinearMap :=
  TensorProduct.ext_threefold fun m n p => by
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, TensorProduct.map_tmul,
      LinearEquiv.coe_coe, map_sum, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
      TensorProduct.assoc_tmul]
    exact Finset.sum_comm

theorem assoc_comp (M N P : HadicRep Λ B α) (g : 𝔥 ⊕ ι ⊕ ι) :
    (TensorProduct.assoc ℂ⟦X⟧ M.M N.M P.M).toLinearMap ∘ₗ tensorOp (tensor M N) P g 0 1 =
      tensorOp M (tensor N P) g 0 1 ∘ₗ (TensorProduct.assoc ℂ⟦X⟧ M.M N.M P.M).toLinearMap := by
  have h₁ : tensorOp (tensor M N) P g 0 1 =
      ∑ l, TensorProduct.map (tensorOp M N g 0 l) (P.entry g l 1) :=
    Finset.sum_congr rfl fun l _ => congrArg
      (fun T : Module.End ℂ⟦X⟧ (M.M ⊗[ℂ⟦X⟧] N.M) => TensorProduct.map T (P.entry g l 1))
      (entry_tensor M N g 0 l)
  have h₂ : tensorOp M (tensor N P) g 0 1 =
      ∑ k, TensorProduct.map (M.entry g 0 k) (tensorOp N P g k 1) :=
    Finset.sum_congr rfl fun k _ => congrArg
      (fun T : Module.End ℂ⟦X⟧ (N.M ⊗[ℂ⟦X⟧] P.M) => TensorProduct.map (M.entry g 0 k) T)
      (entry_tensor N P g k 1)
  exact (congrArg ((TensorProduct.assoc ℂ⟦X⟧ M.M N.M P.M).toLinearMap ∘ₗ ·) h₁).trans
    ((assoc_comp_sum (M.entry g 0) (N.entry g) fun l => P.entry g l 1).trans
      (congrArg (· ∘ₗ (TensorProduct.assoc ℂ⟦X⟧ M.M N.M P.M).toLinearMap) h₂.symm))

theorem lid_comp (M : HadicRep Λ B α) (g : 𝔥 ⊕ ι ⊕ ι) :
    (TensorProduct.lid ℂ⟦X⟧ M.M).toLinearMap ∘ₗ tensorOp (unit Λ B α) M g 0 1 =
      M.op g ∘ₗ (TensorProduct.lid ℂ⟦X⟧ M.M).toLinearMap := by
  have h : tensorOp (unit Λ B α) M g 0 1 = ∑ k, TensorProduct.map
      ((1 : Matrix (Fin 2) (Fin 2) (Module.End ℂ⟦X⟧ ℂ⟦X⟧)) 0 k) (M.entry g k 1) :=
    Finset.sum_congr rfl fun k _ => congrArg
      (fun T : Module.End ℂ⟦X⟧ ℂ⟦X⟧ => TensorProduct.map T (M.entry g k 1)) (entry_unit g 0 k)
  refine (congrArg ((TensorProduct.lid ℂ⟦X⟧ M.M).toLinearMap ∘ₗ ·) h).trans ?_
  rw [← entry_zero_one, Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.one_apply_ne zero_ne_one,
    TensorProduct.map_zero_left, add_zero]
  exact TensorProduct.ext' fun (r : ℂ⟦X⟧) m => (map_smul (M.entry g 0 1) r m).symm

theorem rid_comp (M : HadicRep Λ B α) (g : 𝔥 ⊕ ι ⊕ ι) :
    (TensorProduct.rid ℂ⟦X⟧ M.M).toLinearMap ∘ₗ tensorOp M (unit Λ B α) g 0 1 =
      M.op g ∘ₗ (TensorProduct.rid ℂ⟦X⟧ M.M).toLinearMap := by
  have h : tensorOp M (unit Λ B α) g 0 1 = ∑ k, TensorProduct.map (M.entry g 0 k)
      ((1 : Matrix (Fin 2) (Fin 2) (Module.End ℂ⟦X⟧ ℂ⟦X⟧)) k 1) :=
    Finset.sum_congr rfl fun k _ => congrArg
      (fun T : Module.End ℂ⟦X⟧ ℂ⟦X⟧ => TensorProduct.map (M.entry g 0 k) T) (entry_unit g k 1)
  refine (congrArg ((TensorProduct.rid ℂ⟦X⟧ M.M).toLinearMap ∘ₗ ·) h).trans ?_
  rw [← entry_zero_one, Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.one_apply_ne zero_ne_one,
    TensorProduct.map_zero_right, zero_add]
  exact TensorProduct.ext' fun m (r : ℂ⟦X⟧) => (map_smul (M.entry g 0 1) r m).symm

instance monoidalCategoryStruct : MonoidalCategoryStruct (HadicRep Λ B α) where
  tensorObj := tensor
  whiskerLeft M _ _ f := tensorMap (𝟙 M) f
  whiskerRight f N := tensorMap f (𝟙 N)
  tensorHom f g := tensorMap f g
  tensorUnit := unit Λ B α
  associator M N P := isoOfLinearEquiv (TensorProduct.assoc ℂ⟦X⟧ M.M N.M P.M) (assoc_comp M N P)
  leftUnitor M := isoOfLinearEquiv (TensorProduct.lid ℂ⟦X⟧ M.M) (lid_comp M)
  rightUnitor M := isoOfLinearEquiv (TensorProduct.rid ℂ⟦X⟧ M.M) (rid_comp M)

/-- The forgetful functor to modules over `ℂ⟦X⟧`. -/
def forget : HadicRep Λ B α ⥤ ModuleCat ℂ⟦X⟧ where
  obj M := ModuleCat.of ℂ⟦X⟧ M.M
  map f := ModuleCat.ofHom f.hom

instance : (forget (Λ := Λ) (B := B) (α := α)).Faithful where
  map_injective h := Hom.ext (ModuleCat.hom_ext_iff.mp h)

/-- The representations form a monoidal category -/
instance monoidalCategory : MonoidalCategory (HadicRep Λ B α) :=
  Monoidal.induced forget
    { μIso := fun _ _ => Iso.refl _
      εIso := Iso.refl _
      whiskerLeft_eq := fun _ _ _ _ => by simp; rfl
      whiskerRight_eq := fun _ _ => by simp; rfl
      tensorHom_eq := fun _ _ => by simp; rfl
      associator_eq := fun _ _ _ =>
        ModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
      leftUnitor_eq := fun _ => ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
      rightUnitor_eq := fun _ => ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl) }

end HadicRep

end FurtherTheory
