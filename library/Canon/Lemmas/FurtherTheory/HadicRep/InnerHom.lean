/-
Inner homs of the representations of the h-adic quantum group.
-/
import Canon.Lemmas.FurtherTheory.HadicRep.Basic

/-!
# Inner homs of the representations of the h-adic quantum group

The functor that tensors with a representation of the h-adic quantum group on the left is a left
adjoint. The value of the right adjoint at `N` is the space of those linear maps from `M` to `N`
that occur in morphisms `M ⊗ W ⟶ N`.

## Main definitions

* `FurtherTheory.HadicRep.K`: the elements `K_μ` as operators on a representation.
* `FurtherTheory.HadicRep.ihom M N`: the inner hom.

## Main results

* `FurtherTheory.HadicRep.isLeftAdjoint_tensorLeft`
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup

noncomputable section

namespace FurtherTheory

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

namespace HadicRep

section Toral

theorem exists_toral (M : HadicRep Λ B α) (μ : Module.Dual ℂ 𝔥) :
    ∃ T : Module.End ℂ⟦X⟧ M.M, ∀ (W : HadicWeightRep Λ B α) (f : W.M →ₗ[ℂ⟦X⟧] M.M),
      IsEquivariant M.op W f → ∀ w, T (f w) = f (W.K μ w) :=
  M.isHadicRep.exists_desc (fun W f => f ∘ₗ W.K μ) fun _ _ h f _ w =>
    congrArg f (LinearMap.congr_fun (h.comm_K μ) w)

/-- The action of the element `K_μ` on a representation. -/
def K (M : HadicRep Λ B α) (μ : Module.Dual ℂ 𝔥) : Module.End ℂ⟦X⟧ M.M :=
  (M.exists_toral μ).choose

theorem K_apply (M : HadicRep Λ B α) (μ : Module.Dual ℂ 𝔥) {W : HadicWeightRep Λ B α}
    {f : W.M →ₗ[ℂ⟦X⟧] M.M} (hf : IsEquivariant M.op W f) (w : W.M) : M.K μ (f w) = f (W.K μ w) :=
  (M.exists_toral μ).choose_spec W f hf w

theorem K_neg_apply (M : HadicRep Λ B α) (μ : Module.Dual ℂ 𝔥) (m : M.M) :
    M.K μ (M.K (-μ) m) = m := by
  obtain ⟨W, f, w, hf, rfl⟩ := M.isHadicRep.exists_apply_eq m
  rw [K_apply M _ hf, K_apply M _ hf, FurtherTheory.K_neg_apply]

/-- A morphism commutes with the elements `K_μ`. -/
theorem Hom.comm_K {M N : HadicRep Λ B α} (f : M ⟶ N) (μ : Module.Dual ℂ 𝔥) (m : M.M) :
    f.hom (M.K μ m) = N.K μ (f.hom m) := by
  obtain ⟨W, u, w, hu, rfl⟩ := M.isHadicRep.exists_apply_eq m
  rw [M.K_apply μ hu]
  exact (N.K_apply μ (f.isEquivariant_comp hu) w).symm

variable (M N : HadicRep Λ B α)

theorem tensor_op_inl (x : 𝔥) (m : M.M) (n : N.M) :
    (M ⊗ N).op (.inl x) (m ⊗ₜ[ℂ⟦X⟧] n) =
      M.op (.inl x) m ⊗ₜ[ℂ⟦X⟧] n + m ⊗ₜ[ℂ⟦X⟧] N.op (.inl x) n := by
  have h₀ : M.entry (.inl x) 0 0 = 1 := M.isHadicRep.hom_ext fun W f hf w =>
    entry_apply M (.inl x) 0 0 hf w
  have h₁ : N.entry (.inl x) 1 1 = 1 := N.isHadicRep.hom_ext fun W f hf w =>
    entry_apply N (.inl x) 1 1 hf w
  change tensorOp M N (.inl x) 0 1 (m ⊗ₜ[ℂ⟦X⟧] n) = _
  rw [tensorOp, Fin.sum_univ_two, h₀, h₁, entry_zero_one, entry_zero_one, add_comm]
  rfl

theorem tensor_op_inr_inl (i : ι) (m : M.M) (n : N.M) :
    (M ⊗ N).op (.inr (.inl i)) (m ⊗ₜ[ℂ⟦X⟧] n) =
      M.op (.inr (.inl i)) m ⊗ₜ[ℂ⟦X⟧] N.K (α i) n + m ⊗ₜ[ℂ⟦X⟧] N.op (.inr (.inl i)) n := by
  have h₀ : M.entry (.inr (.inl i)) 0 0 = 1 := M.isHadicRep.hom_ext fun W f hf w =>
    entry_apply M (.inr (.inl i)) 0 0 hf w
  have h₁ : N.entry (.inr (.inl i)) 1 1 = N.K (α i) := N.isHadicRep.hom_ext fun W f hf w =>
    (entry_apply N (.inr (.inl i)) 1 1 hf w).trans (N.K_apply (α i) hf w).symm
  change tensorOp M N (.inr (.inl i)) 0 1 (m ⊗ₜ[ℂ⟦X⟧] n) = _
  rw [tensorOp, Fin.sum_univ_two, h₀, h₁, entry_zero_one, entry_zero_one, add_comm]
  rfl

theorem tensor_op_inr_inr (i : ι) (m : M.M) (n : N.M) :
    (M ⊗ N).op (.inr (.inr i)) (m ⊗ₜ[ℂ⟦X⟧] n) =
      M.op (.inr (.inr i)) m ⊗ₜ[ℂ⟦X⟧] n + M.K (-α i) m ⊗ₜ[ℂ⟦X⟧] N.op (.inr (.inr i)) n := by
  have h₀ : M.entry (.inr (.inr i)) 0 0 = M.K (-α i) := M.isHadicRep.hom_ext fun W f hf w =>
    (entry_apply M (.inr (.inr i)) 0 0 hf w).trans (M.K_apply (-α i) hf w).symm
  have h₁ : N.entry (.inr (.inr i)) 1 1 = 1 := N.isHadicRep.hom_ext fun W f hf w =>
    entry_apply N (.inr (.inr i)) 1 1 hf w
  change tensorOp M N (.inr (.inr i)) 0 1 (m ⊗ₜ[ℂ⟦X⟧] n) = _
  rw [tensorOp, Fin.sum_univ_two, h₀, h₁, entry_zero_one, entry_zero_one, add_comm]
  rfl

theorem tensor_K (μ : Module.Dual ℂ 𝔥) (m : M.M) (n : N.M) :
    (M ⊗ N).K μ (m ⊗ₜ[ℂ⟦X⟧] n) = M.K μ m ⊗ₜ[ℂ⟦X⟧] N.K μ n := by
  obtain ⟨U, u, x, hu, rfl⟩ := M.isHadicRep.exists_apply_eq m
  obtain ⟨V, v, y, hv, rfl⟩ := N.isHadicRep.exists_apply_eq n
  rw [M.K_apply μ hu, N.K_apply μ hv]
  exact (M ⊗ N).K_apply μ (isEquivariant_map hu hv) (x ⊗ₜ y)

end Toral

section Closed

variable (M N : HadicRep Λ B α)

/-- The action of the generators on the linear maps between two representations, for which the
evaluation is a morphism. -/
def homOp : 𝔥 ⊕ ι ⊕ ι → Module.End ℂ⟦X⟧ (M.M →ₗ[ℂ⟦X⟧] N.M)
  | .inl x => LinearMap.llcomp ℂ⟦X⟧ M.M N.M N.M (N.op (.inl x)) -
      (LinearMap.llcomp ℂ⟦X⟧ M.M M.M N.M).flip (M.op (.inl x))
  | .inr (.inl i) => LinearMap.llcomp ℂ⟦X⟧ M.M N.M N.M (N.op (.inr (.inl i))) -
      LinearMap.llcomp ℂ⟦X⟧ M.M N.M N.M (N.K (α i)) ∘ₗ
        (LinearMap.llcomp ℂ⟦X⟧ M.M M.M N.M).flip (M.K (-α i) ∘ₗ M.op (.inr (.inl i)))
  | .inr (.inr i) => (LinearMap.llcomp ℂ⟦X⟧ M.M M.M N.M).flip (M.K (α i)) ∘ₗ
      (LinearMap.llcomp ℂ⟦X⟧ M.M N.M N.M (N.op (.inr (.inr i))) -
        (LinearMap.llcomp ℂ⟦X⟧ M.M M.M N.M).flip (M.op (.inr (.inr i))))

variable {M N} {Z : HadicRep Λ B α}

/-- The linear map to the linear maps that a morphism on a tensor product gives. -/
def curry (φ : M ⊗ Z ⟶ N) : Z.M →ₗ[ℂ⟦X⟧] M.M →ₗ[ℂ⟦X⟧] N.M :=
  (TensorProduct.curry φ.hom).flip

theorem curry_apply (φ : M ⊗ Z ⟶ N) (z : Z.M) (m : M.M) :
    curry φ z m = φ.hom (m ⊗ₜ[ℂ⟦X⟧] z) :=
  rfl

theorem op_inl_curry (φ : M ⊗ Z ⟶ N) (x : 𝔥) (z : Z.M) (m : M.M) :
    N.op (.inl x) (curry φ z m) =
      curry φ z (M.op (.inl x) m) + curry φ (Z.op (.inl x) z) m :=
  (LinearMap.congr_fun (φ.comm (.inl x)) (m ⊗ₜ[ℂ⟦X⟧] z)).symm.trans
    ((congrArg φ.hom (tensor_op_inl M Z x m z)).trans (map_add φ.hom _ _))

theorem op_inr_inl_curry (φ : M ⊗ Z ⟶ N) (i : ι) (z : Z.M) (m : M.M) :
    N.op (.inr (.inl i)) (curry φ z m) =
      curry φ (Z.K (α i) z) (M.op (.inr (.inl i)) m) + curry φ (Z.op (.inr (.inl i)) z) m :=
  (LinearMap.congr_fun (φ.comm (.inr (.inl i))) (m ⊗ₜ[ℂ⟦X⟧] z)).symm.trans
    ((congrArg φ.hom (tensor_op_inr_inl M Z i m z)).trans (map_add φ.hom _ _))

theorem op_inr_inr_curry (φ : M ⊗ Z ⟶ N) (i : ι) (z : Z.M) (m : M.M) :
    N.op (.inr (.inr i)) (curry φ z m) =
      curry φ z (M.op (.inr (.inr i)) m) + curry φ (Z.op (.inr (.inr i)) z) (M.K (-α i) m) :=
  (LinearMap.congr_fun (φ.comm (.inr (.inr i))) (m ⊗ₜ[ℂ⟦X⟧] z)).symm.trans
    ((congrArg φ.hom (tensor_op_inr_inr M Z i m z)).trans (map_add φ.hom _ _))

theorem K_curry (φ : M ⊗ Z ⟶ N) (μ : Module.Dual ℂ 𝔥) (z : Z.M) (m : M.M) :
    N.K μ (curry φ z m) = curry φ (Z.K μ z) (M.K μ m) :=
  (φ.comm_K μ (m ⊗ₜ[ℂ⟦X⟧] z)).symm.trans (congrArg φ.hom (tensor_K M Z μ m z))

theorem curry_op (φ : M ⊗ Z ⟶ N) (g : 𝔥 ⊕ ι ⊕ ι) (z : Z.M) :
    curry φ (Z.op g z) = homOp M N g (curry φ z) := by
  refine LinearMap.ext fun m => ?_
  obtain x | i | i := g
  · change _ = N.op (.inl x) (curry φ z m) - curry φ z (M.op (.inl x) m)
    rw [op_inl_curry, add_sub_cancel_left]
  · change _ = N.op (.inr (.inl i)) (curry φ z m) -
      N.K (α i) (curry φ z (M.K (-α i) (M.op (.inr (.inl i)) m)))
    rw [op_inr_inl_curry, K_curry, K_neg_apply, add_sub_cancel_left]
  · change _ = N.op (.inr (.inr i)) (curry φ z (M.K (α i) m)) -
      curry φ z (M.op (.inr (.inr i)) (M.K (α i) m))
    have e : M.K (-α i) (M.K (α i) m) = m := by
      simpa using M.K_neg_apply (-α i) m
    rw [op_inr_inr_curry, add_sub_cancel_left, e]

variable (M N) in
/-- The linear maps from `M` to `N` that occur in a morphism on a tensor product with `M`. -/
def homSpace : Submodule ℂ⟦X⟧ (M.M →ₗ[ℂ⟦X⟧] N.M) :=
  ⨆ φ : Σ W : HadicWeightRep Λ B α, (M ⊗ ofRep W ⟶ N), LinearMap.range (curry φ.2)

theorem curry_mem (φ : M ⊗ Z ⟶ N) (z : Z.M) : curry φ z ∈ homSpace M N := by
  obtain ⟨W, f, w, hf, rfl⟩ := Z.isHadicRep.exists_apply_eq z
  exact Submodule.mem_iSup_of_mem ⟨W, M ◁ ofEquivariant hf ≫ φ⟩ ⟨w, rfl⟩

theorem homOp_mem (g : 𝔥 ⊕ ι ⊕ ι) (T : M.M →ₗ[ℂ⟦X⟧] N.M) (hT : T ∈ homSpace M N) :
    homOp M N g T ∈ homSpace M N := by
  refine (iSup_le fun φ => ?_ : homSpace M N ≤ (homSpace M N).comap (homOp M N g)) hT
  rintro _ ⟨w, rfl⟩
  exact Submodule.mem_comap.2 (curry_op φ.2 g w ▸ curry_mem φ.2 _)

/-- The linear map to the inner hom that a morphism on a tensor product gives. -/
def curryHom (φ : M ⊗ Z ⟶ N) : Z.M →ₗ[ℂ⟦X⟧] homSpace M N :=
  (curry φ).codRestrict (homSpace M N) (curry_mem φ)

theorem curryHom_op (φ : M ⊗ Z ⟶ N) (g : 𝔥 ⊕ ι ⊕ ι) :
    curryHom φ ∘ₗ Z.op g = (homOp M N g).restrict (homOp_mem g) ∘ₗ curryHom φ :=
  LinearMap.ext fun z => Subtype.ext (curry_op φ g z)

variable (M N) in
theorem iSup_range_curryHom : ⨆ φ : Σ W : HadicWeightRep Λ B α, (M ⊗ ofRep W ⟶ N),
    LinearMap.range (curryHom φ.2) = ⊤ := by
  refine Submodule.map_injective_of_injective (homSpace M N).injective_subtype ?_
  rw [Submodule.map_subtype_top, Submodule.map_iSup]
  exact iSup_congr fun φ => (LinearMap.range_comp _ _).symm

variable (M N) in
/-- The inner hom of two representations. -/
def ihom : HadicRep Λ B α where
  M := homSpace M N
  op g := (homOp M N g).restrict (homOp_mem g)
  isHadicRep := by
    rw [IsHadicRep, eq_top_iff, ← iSup_range_curryHom, iSup_le_iff]
    exact fun φ => le_iSup_of_le φ.1 (le_iSup_of_le (curryHom φ.2)
      (le_iSup_of_le (curryHom_op φ.2) le_rfl))

/-- The morphism to the inner hom that a morphism on a tensor product gives. -/
def toIhom (φ : M ⊗ Z ⟶ N) : Z ⟶ ihom M N :=
  ⟨curryHom φ, curryHom_op φ⟩

variable (M N) in
/-- The evaluation, as a linear map. -/
def evalMap : M.M ⊗[ℂ⟦X⟧] homSpace M N →ₗ[ℂ⟦X⟧] N.M :=
  TensorProduct.lift (homSpace M N).subtype.flip

variable (M N) in
/-- The evaluation of the inner hom. -/
def eval : M ⊗ ihom M N ⟶ N where
  hom := evalMap M N
  comm g := by
    refine TensorProduct.ext' fun m => LinearMap.congr_fun (f := (evalMap M N ∘ₗ
      (M ⊗ ihom M N).op g) ∘ₗ TensorProduct.mk ℂ⟦X⟧ M.M (homSpace M N) m)
      (g := (N.op g ∘ₗ evalMap M N) ∘ₗ TensorProduct.mk ℂ⟦X⟧ M.M (homSpace M N) m)
      (LinearMap.eqLocus_eq_top.1 (eq_top_iff.2 ?_))
    rw [← iSup_range_curryHom, iSup_le_iff]
    rintro φ _ ⟨w, rfl⟩
    have h : evalMap M N ∘ₗ (M ◁ toIhom φ.2).hom = φ.2.hom := TensorProduct.ext' fun _ _ => rfl
    exact (congrArg (evalMap M N) (LinearMap.congr_fun ((M ◁ toIhom φ.2).comm g)
      (m ⊗ₜ[ℂ⟦X⟧] w)).symm).trans ((LinearMap.congr_fun h _).trans
        (LinearMap.congr_fun (φ.2.comm g) (m ⊗ₜ[ℂ⟦X⟧] w)))

variable (M N Z) in
/-- The morphisms on a tensor product are those to the inner hom. -/
def ihomEquiv : (M ⊗ Z ⟶ N) ≃ (Z ⟶ ihom M N) where
  toFun := toIhom
  invFun ψ := M ◁ ψ ≫ eval M N
  left_inv _ := Hom.ext (TensorProduct.ext' fun _ _ => rfl)
  right_inv _ := Hom.ext (LinearMap.ext fun _ => Subtype.ext rfl)

instance isLeftAdjoint_tensorLeft (M : HadicRep Λ B α) : (tensorLeft M).IsLeftAdjoint :=
  ⟨_, ⟨Adjunction.adjunctionOfEquivRight (fun Z N => ihomEquiv M N Z) fun _ _ _ _ _ => rfl⟩⟩

end Closed

end HadicRep

end FurtherTheory
