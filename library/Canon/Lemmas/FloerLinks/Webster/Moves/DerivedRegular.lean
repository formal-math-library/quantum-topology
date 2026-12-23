/-
The derived tensor product with an algebra over itself.
-/
import Canon.Lemmas.FloerLinks.Webster.BimoduleTensor
import Canon.Lemmas.FloerLinks.Webster.DerivedShift
import Canon.Lemmas.FloerLinks.Webster.Moves.DerivedComposite
import Canon.Lemmas.FloerLinks.Webster.Moves.ZigzagBox

/-!
# The derived tensor product with the regular bimodule

Tensoring with the algebra of a block as a bimodule over itself is the identity of the modules, so
the identity is its derived tensor product.

## Main results

* `FloerLinks.Webster.isDerivedTensor_regularBimodule`
-/

noncomputable section

universe u v

open CategoryTheory MulOpposite BalancedTensorProduct RightGradedModuleCat
  RightGradedModuleCat.GradedBimodule

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

section Module

variable {k : Type v} [Field k] {A : Type (max u v)} [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] (φ : A →ₐ[k] Aᵐᵒᵖ)
  (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n) (hinv : ∀ a, unop (φ (unop (φ a))) = a)
  (M : GradedModuleCatB 𝒜)

/-- `m ⊗ a ↦ m a`. -/
def regularEval :
    BalancedTensorProduct A (rightModuleOf φ hφ M).carrier (regularBimodule 𝒜).carrier →+ M :=
  BalancedTensorProduct.lift
    (AddMonoidHom.mk' (fun m : M => (AddMonoidHom.mk' (fun a : A => unop (φ a) • m)
      (fun (a b : A) => by rw [map_add, MulOpposite.unop_add, add_smul]) : A →+ M))
      fun (m n : M) => AddMonoidHom.ext fun (a : A) => smul_add (unop (φ a)) m n)
    fun (m : M) r a => by
      show unop (φ (show A from a)) • unop (φ r) • m = unop (φ (r * (show A from a))) • m
      rw [map_mul, unop_mul, mul_smul]

include hinv in
/-- It respects the action from the left. -/
theorem regularEval_smul (b : A)
    (x : BalancedTensorProduct A (rightModuleOf φ hφ M).carrier (regularBimodule 𝒜).carrier) :
    regularEval φ hφ M (rightAct (φ b) x) = b • regularEval φ hφ M x := by
  induction x using tmulHom_induction with
  | zero => rw [map_zero, map_zero, smul_zero]
  | tmul m a =>
    show unop (φ ((show A from a) * (φ b).unop)) • (show M from m) =
      b • unop (φ (show A from a)) • (show M from m)
    rw [map_mul, unop_mul, mul_smul, hinv]
  | add y z hy hz => rw [map_add, map_add, map_add, smul_add, hy, hz]

/-- `m ↦ m ⊗ 1`. -/
def regularInvFun : M →+
    BalancedTensorProduct A (rightModuleOf φ hφ M).carrier (regularBimodule 𝒜).carrier :=
  (GradedBimodule.tmulHom (A := A) (M := (rightModuleOf φ hφ M).carrier)
    (P := (regularBimodule 𝒜).carrier)).flip (1 : A)

include hinv in
/-- `m ↦ m ⊗ 1` respects the action from the left. -/
theorem regularInvFun_smul (b : A) (m : M) :
    regularInvFun φ hφ M (b • m) = rightAct (φ b) (regularInvFun φ hφ M m) := by
  refine Eq.trans ?_ ((tmulHom_smul (A := A) (M := (rightModuleOf φ hφ M).carrier)
    (P := (regularBimodule 𝒜).carrier) m (φ b).unop (1 : A)).trans ?_)
  · exact congrArg (regularInvFun φ hφ M) (congrArg (· • m) (hinv b).symm)
  · refine Eq.trans ?_ (rightAct_tmul (φ b) _ _).symm
    exact congrArg _ (show (φ b).unop * 1 = (1 : A) * (φ b).unop by rw [mul_one, one_mul])

/-- Evaluating after `m ↦ m ⊗ 1`. -/
theorem regularEval_invFun (m : M) : regularEval φ hφ M (regularInvFun φ hφ M m) = m := by
  show unop (φ 1) • m = m
  rw [map_one, unop_one, one_smul]

/-- `m ↦ m ⊗ 1` after evaluating. -/
theorem regularInvFun_eval
    (x : BalancedTensorProduct A (rightModuleOf φ hφ M).carrier (regularBimodule 𝒜).carrier) :
    regularInvFun φ hφ M (regularEval φ hφ M x) = x := by
  induction x using tmulHom_induction with
  | zero => rw [map_zero, map_zero]
  | tmul m a =>
    exact (tmulHom_smul m (show A from a) (1 : A)).trans
      (congrArg (GradedBimodule.tmulHom m) (mul_one (show A from a)))
  | add y z hy hz => rw [map_add, map_add, hy, hz]

/-- Evaluating keeps degrees. -/
theorem regularEval_mem {n : ℤ}
    {x : BalancedTensorProduct A (rightModuleOf φ hφ M).carrier (regularBimodule 𝒜).carrier}
    (hx : x ∈ tensorDeg (regularBimodule 𝒜) (rightModuleOf φ hφ M) n) :
    regularEval φ hφ M x ∈ M.deg n := by
  induction hx using AddSubgroup.closure_induction with
  | mem x h =>
    obtain ⟨i, j, m, hm, a, ha, rfl, rfl⟩ := h
    show unop (φ (show A from a)) • (show M from m) ∈ M.deg (i + j)
    rw [add_comm i j]
    exact M.smul_mem (hφ j a ha) hm
  | zero => exact (map_zero (regularEval φ hφ M)).symm ▸ zero_mem _
  | add x y _ _ hx hy => exact (map_add (regularEval φ hφ M) x y).symm ▸ add_mem hx hy
  | neg x _ hx => exact (map_neg (regularEval φ hφ M) x).symm ▸ neg_mem hx

/-- The degrees of a module tensored with a bimodule. -/
theorem deg_bimoduleFunctor (G : GradedBimodule 𝒜 𝒜 ℤ) (n : ℤ) :
    ((bimoduleFunctor φ hφ φ hφ G).obj M).deg n = tensorDeg G (rightModuleOf φ hφ M) n :=
  rfl

/-- `m ↦ m ⊗ 1` keeps degrees. -/
theorem regularInvFun_mem {n : ℤ} {m : M} (hm : m ∈ M.deg n) :
    regularInvFun φ hφ M m ∈ tensorDeg (regularBimodule 𝒜) (rightModuleOf φ hφ M) n :=
  AddSubgroup.subset_closure
    ⟨n, 0, m, hm, (1 : A), (SetLike.GradedOne.one_mem : (1 : A) ∈ 𝒜 0), add_zero n, rfl⟩

include hinv in
/-- The evaluation as a linear map. -/
def regularLinear : ((bimoduleFunctor φ hφ φ hφ (regularBimodule 𝒜)).obj M).carrier →ₗ[A] M where
  toFun := regularEval φ hφ M
  map_add' := map_add (regularEval φ hφ M)
  map_smul' := regularEval_smul φ hφ hinv M

include hinv in
/-- `m ↦ m ⊗ 1` as a linear map. -/
def regularInvLinear :
    M →ₗ[A] ((bimoduleFunctor φ hφ φ hφ (regularBimodule 𝒜)).obj M).carrier where
  toFun := regularInvFun φ hφ M
  map_add' := map_add (regularInvFun φ hφ M)
  map_smul' := regularInvFun_smul φ hφ hinv M

include hinv in
/-- The linear evaluation keeps degrees. -/
theorem regularLinear_mem (n : ℤ)
    (x : ((bimoduleFunctor φ hφ φ hφ (regularBimodule 𝒜)).obj M).carrier)
    (hx : x ∈ ((bimoduleFunctor φ hφ φ hφ (regularBimodule 𝒜)).obj M).deg n) :
    regularLinear φ hφ hinv M x ∈ M.deg n := by
  rw [deg_bimoduleFunctor] at hx
  exact regularEval_mem φ hφ M hx

include hinv in
/-- Tensoring with the regular bimodule changes nothing. -/
def regularObjIso : (bimoduleFunctor φ hφ φ hφ (regularBimodule 𝒜)).obj M ≅ M where
  hom := ⟨regularLinear φ hφ hinv M, regularLinear_mem φ hφ hinv M⟩
  inv := ⟨regularInvLinear φ hφ hinv M, fun n m hm => by
    rw [deg_bimoduleFunctor]
    exact regularInvFun_mem φ hφ M hm⟩
  hom_inv_id := Subtype.ext (LinearMap.ext (regularInvFun_eval φ hφ M))
  inv_hom_id := Subtype.ext (LinearMap.ext (regularEval_invFun φ hφ M))

end Module

set_option backward.isDefEq.respectTransparency false

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}

/-- Tensoring with the algebra of a block over itself is the identity of its modules. -/
def tensorWithRegularIso
    [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν)
      (regularBimodule (grading C Q D ls ν)).carrier)] :
    tensorWith (regularBimodule (grading C Q D ls ν)) ≅ 𝟭 (Mod C Q D ls ν) :=
  NatIso.ofComponents (fun M => ObjectProperty.isoMk _
      (regularObjIso (TensorProductAlgebra.flipHom Q ls) (unop_flipHom_mem C Q D)
        (TensorProductAlgebra.flip_flip Q ls) M.obj))
    fun {M N} f => ObjectProperty.hom_ext _ (Subtype.ext (LinearMap.ext fun x => by
      induction (show BalancedTensorProduct (TensorProductAlgebra Q ls ν)
          (asRightModule M).carrier (regularBimodule (grading C Q D ls ν)).carrier from x)
          using tmulHom_induction with
      | zero => exact (map_zero _).trans (map_zero _).symm
      | tmul m a =>
        exact (map_smul f.hom.1 (unop (TensorProductAlgebra.flipHom Q ls
          (show TensorProductAlgebra Q ls ν from a))) (show M.obj from m)).symm
      | add y z hy hz =>
        exact (map_add _ _ _).trans ((congrArg₂ (· + ·) hy hz).trans (map_add _ _ _).symm)))

/-- The algebra of a block is finite-dimensional as a bimodule over itself. -/
theorem finite_regularBimodule [Module.Finite k (TensorProductAlgebra Q ls ν)] :
    Module.Finite k (RestrictScalars k (TensorProductAlgebra Q ls ν)
      (regularBimodule (grading C Q D ls ν)).carrier) :=
  Module.Finite.of_surjective
    ({ toFun := fun a => a
       map_add' := fun _ _ => rfl
       map_smul' := fun c a => Algebra.smul_def c a } :
      TensorProductAlgebra Q ls ν →ₗ[k] RestrictScalars k (TensorProductAlgebra Q ls ν)
        (regularBimodule (grading C Q D ls ν)).carrier) fun a => ⟨a, rfl⟩

/-- **The identity is the derived tensor product with the regular bimodule.** -/
theorem isDerivedTensor_regularBimodule [Module.Finite k (TensorProductAlgebra Q ls ν)]
    (h : HasUpperResolutions C Q D ls ν) :
    IsDerivedTensor (regularBimodule (grading C Q D ls ν))
      (𝟭 (ScaledDerivedCategory C Q D ls ν)) := by
  have hfin := finite_regularBimodule (C := C) (Q := Q) (D := D) (ls := ls) (ν := ν)
  refine ⟨hfin, ?_⟩
  let W := scaledQuasiIso C Q D ls ν
  let F := tensorWith (regularBimodule (grading C Q D ls ν))
  let hF := isDegreeBounded_tensorWith C Q D (regularBimodule (grading C Q D ls ν))
  let e : 𝟭 (Cplx C Q D ls ν) ≅ termwise F hF :=
    NatIso.ofComponents
      (fun K => ObjectProperty.isoMk _ (HomologicalComplex.Hom.isoOfComponents
        (fun i => (tensorWithRegularIso.app (K.obj.X i)).symm)
        fun i j _ => (tensorWithRegularIso.inv.naturality (K.obj.d i j)).symm))
      fun {K L} f => ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun i =>
        tensorWithRegularIso.inv.naturality (f.hom.f i))
  let α : W.Q ⋙ 𝟭 _ ⟶ termwise F hF ⋙ W.Q :=
    { app := fun K => W.Q.map (e.hom.app K)
      naturality := fun K L f => (W.Q.map_comp _ _).symm.trans
        ((congrArg W.Q.map (e.hom.naturality f)).trans (W.Q.map_comp _ _)) }
  exact ⟨α, isLeftDerivedFunctor_of_isIso_at_projective C Q D h
    (fun f g hfg => termwise_Q_map_eq_of_homotopy C Q D F hF f g hfg) α
    fun R _ => inferInstanceAs (IsIso (W.Q.map (e.hom.app R)))⟩

end FloerLinks.Webster

end
