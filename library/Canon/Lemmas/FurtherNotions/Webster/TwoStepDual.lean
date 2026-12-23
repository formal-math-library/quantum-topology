import Canon.Lemmas.FurtherNotions.Webster.TwoStepResolution

/-!
# The maps out of the resolution of a simple bimodule

The terms of the resolution of a simple bimodule over a two-step algebra `B` are, as right modules,
the right ideals of its idempotents. So the maps out of them to a module are its elements fixed by
these idempotents, and for a projective module the complex of maps has only one cohomology, in
degree `2`: the tensor product with the reflected bimodule.

## Main definitions

* `FurtherNotions.Webster.pairComplex`: the resolution, over `A ⊗ B`.
-/

universe u

open CategoryTheory MulOpposite
open RightGradedModuleCat RightGradedModuleCat.GradedBimodule
open scoped TensorProduct

noncomputable section

namespace FurtherNotions.Webster

open KhovanovStudies.WebsterCapValue (TwoStep)
open FloerLinks.Webster FoamCat.Webster

variable {k A B : Type u} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]

/-- The isomorphism keeps the idempotents. -/
theorem stepIdem_map (T : TwoStep k B) (θ : B ≃ₐ[k] A) :
    ∀ q, stepIdem (mapTwoStep T θ) q = θ (stepIdem T q)
  | .ofNat 0 => rfl
  | .ofNat 1 => rfl
  | .ofNat 2 => rfl
  | .ofNat (_ + 3) => (map_zero θ).symm
  | .negSucc _ => (map_zero θ).symm

/-- The isomorphism keeps the arrows. -/
theorem stepArrow_map (T : TwoStep k B) (θ : B ≃ₐ[k] A) :
    ∀ q, stepArrow (mapTwoStep T θ) q = θ (stepArrow T q)
  | .ofNat 0 => rfl
  | .ofNat 1 => rfl
  | .ofNat (_ + 2) => (map_zero θ).symm
  | .negSucc _ => (map_zero θ).symm

variable (hA : Function.Bijective (algebraMap k A))

omit [GradedAlgebra ℬ] in
/-- The element `1 ⊗ b` has the degree of `b`. -/
theorem one_tmul_mem {n : ℤ} {b : B} (h : b ∈ ℬ n) :
    scalarTensorEquiv hA b ∈ Submodule.tensorGrading 𝒜 ℬ n := by
  have h' := Submodule.tmul_mem_tensorGrading (SetLike.GradedOne.one_mem (A := 𝒜)) h
  rwa [zero_add] at h'

variable (𝒜) (T : TwoStep k B) (he : T.e ∈ ℬ 0) (hf : T.f ∈ ℬ 0) {d : ℤ} (ha : T.a ∈ ℬ d)
  (hb : T.b ∈ ℬ d)

/-- The complex of left ideals of `A ⊗ B`, for `A` the ground field. -/
abbrev pairComplex : ChainComplex (GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ)) ℤ :=
  twoStepComplex (mapTwoStep T (scalarTensorEquiv hA)) (one_tmul_mem hA he) (one_tmul_mem hA hf)
    (one_tmul_mem hA ha) (one_tmul_mem hA hb)

/-- An element of a term of the complex, as one of `A ⊗ B`. -/
abbrev pairVal (q : ℤ) : (pairComplex 𝒜 hA T he hf ha hb).X q →ₗ[A ⊗[k] B] A ⊗[k] B :=
  stepVal (mapTwoStep T (scalarTensorEquiv hA)) (one_tmul_mem hA he) (one_tmul_mem hA hf)
    (one_tmul_mem hA ha) (one_tmul_mem hA hb) q

variable (ψ : B →ₐ[k] Bᵐᵒᵖ) (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)
  (hψψ : ∀ b, unop (ψ (unop (ψ b))) = b)

/-- The terms outside the degrees `0`, `1`, `2` are zero. -/
theorem subsingleton_pairBimodule {q : ℤ} (hq : q < 0 ∨ 2 < q) :
    Subsingleton (resBimodule ψ hψ (pairComplex 𝒜 hA T he hf ha hb) q).carrier :=
  subsingleton_twoStepComplex_X (𝒜 := Submodule.tensorGrading 𝒜 ℬ)
    (mapTwoStep T (scalarTensorEquiv hA)) (one_tmul_mem hA he) (one_tmul_mem hA hf)
    (one_tmul_mem hA ha) (one_tmul_mem hA hb) hq

/-- An element of a term of the complex, reflected. -/
def rightVal (q : ℤ) (x : (pairComplex 𝒜 hA T he hf ha hb).X q) : B :=
  unop (ψ ((scalarTensorEquiv hA).symm (pairVal 𝒜 hA T he hf ha hb q x)))

/-- A term of the complex is a right ideal of `B`. -/
def rightCoord (q : ℤ) :
    (resBimodule ψ hψ (pairComplex 𝒜 hA T he hf ha hb) q).carrier →ₗ[Bᵐᵒᵖ] B where
  toFun x := rightVal 𝒜 hA T he hf ha hb ψ q x
  map_add' x y := by
    have h := map_add (pairVal 𝒜 hA T he hf ha hb q) x y
    refine (congrArg (fun z => unop (ψ ((scalarTensorEquiv hA).symm z))) h).trans ?_
    rw [map_add, map_add]
    rfl
  map_smul' c x := by
    have h := map_smul (pairVal 𝒜 hA T he hf ha hb q) ((1 : A) ⊗ₜ[k] unop (ψ (unop c)))
      (show (pairComplex 𝒜 hA T he hf ha hb).X q from x)
    refine (congrArg (fun z => unop (ψ ((scalarTensorEquiv hA).symm z))) h).trans ?_
    show unop (ψ ((scalarTensorEquiv hA).symm (scalarTensorEquiv hA (unop (ψ (unop c))) *
      pairVal 𝒜 hA T he hf ha hb q x))) = rightVal 𝒜 hA T he hf ha hb ψ q x * unop c
    rw [map_mul, AlgEquiv.symm_apply_apply, map_mul, MulOpposite.unop_mul, hψψ]
    rfl

/-- The coordinate determines the element. -/
theorem rightCoord_injective (q : ℤ) :
    Function.Injective (rightCoord 𝒜 hA T he hf ha hb ψ hψ hψψ q) := fun x y h => by
  have h' := congrArg (fun z => unop (ψ z)) h
  refine stepVal_injective (𝒜 := Submodule.tensorGrading 𝒜 ℬ) (mapTwoStep T (scalarTensorEquiv hA))
    (one_tmul_mem hA he) (one_tmul_mem hA hf) (one_tmul_mem hA ha) (one_tmul_mem hA hb) q
    ((scalarTensorEquiv hA).symm.injective ?_)
  exact (hψψ _).symm.trans (h'.trans (hψψ _))

variable (hψe : unop (ψ T.e) = T.e) (hψf : unop (ψ T.f) = T.f) (hψa : unop (ψ T.a) = T.b)
  (hψb : unop (ψ T.b) = T.a)

include hψe hψf in
omit [GradedAlgebra ℬ] in
/-- The reflection keeps the idempotents. -/
theorem unop_stepIdem : ∀ q, unop (ψ (stepIdem T q)) = stepIdem T q
  | .ofNat 0 => hψe
  | .ofNat 1 => hψf
  | .ofNat 2 => hψe
  | .ofNat (_ + 3) => congrArg unop (map_zero ψ)
  | .negSucc _ => congrArg unop (map_zero ψ)

include hψe hψf in
/-- The coordinate is fixed by the idempotent. -/
theorem mul_rightCoord (q : ℤ) (x : (resBimodule ψ hψ (pairComplex 𝒜 hA T he hf ha hb) q).carrier) :
    stepIdem T q * rightCoord 𝒜 hA T he hf ha hb ψ hψ hψψ q x =
      rightCoord 𝒜 hA T he hf ha hb ψ hψ hψψ q x := by
  have h := congrArg (fun z => unop (ψ ((scalarTensorEquiv hA).symm z)))
    (stepVal_mul (𝒜 := Submodule.tensorGrading 𝒜 ℬ) (mapTwoStep T (scalarTensorEquiv hA))
      (one_tmul_mem hA he) (one_tmul_mem hA hf) (one_tmul_mem hA ha) (one_tmul_mem hA hb) q x)
  refine Eq.trans ?_ h
  show _ = unop (ψ ((scalarTensorEquiv hA).symm (pairVal 𝒜 hA T he hf ha hb q x *
    stepIdem (mapTwoStep T (scalarTensorEquiv hA)) q)))
  rw [stepIdem_map, map_mul, AlgEquiv.symm_apply_apply, map_mul, MulOpposite.unop_mul,
    unop_stepIdem T ψ hψe hψf]
  rfl

/-- The generator of a term. -/
def pairGen (q : ℤ) : (resBimodule ψ hψ (pairComplex 𝒜 hA T he hf ha hb) q).carrier :=
  stepElem (𝒜 := Submodule.tensorGrading 𝒜 ℬ) (mapTwoStep T (scalarTensorEquiv hA))
    (one_tmul_mem hA he) (one_tmul_mem hA hf) (one_tmul_mem hA ha) (one_tmul_mem hA hb) q
    (scalarTensorEquiv hA (stepIdem T q)) (by rw [stepIdem_map, ← map_mul, stepIdem_mul_self])

/-- The degree of the generator. -/
theorem pairGen_mem (q : ℤ) : pairGen 𝒜 hA T he hf ha hb ψ hψ q ∈
    (resBimodule ψ hψ (pairComplex 𝒜 hA T he hf ha hb) q).deg (stepDeg d q) :=
  (mem_deg_leftIdeal (stepIdem_mem (mapTwoStep T (scalarTensorEquiv hA)) (one_tmul_mem hA he)
    (one_tmul_mem hA hf) q) (stepDeg d q)).2 (by
      rw [sub_self]
      exact one_tmul_mem hA (stepIdem_mem T he hf q))

include hψe hψf in
/-- Its coordinate is the idempotent. -/
theorem rightCoord_pairGen (q : ℤ) :
    rightCoord 𝒜 hA T he hf ha hb ψ hψ hψψ q (pairGen 𝒜 hA T he hf ha hb ψ hψ q) =
      stepIdem T q := by
  refine Eq.trans ?_ (unop_stepIdem T ψ hψe hψf q)
  show unop (ψ ((scalarTensorEquiv hA).symm (scalarTensorEquiv hA (stepIdem T q)))) = _
  rw [AlgEquiv.symm_apply_apply]

include hψψ hψe hψf in
/-- Every element is a multiple of the generator. -/
theorem rightCoord_smul_pairGen (q : ℤ)
    (x : (resBimodule ψ hψ (pairComplex 𝒜 hA T he hf ha hb) q).carrier) :
    op (rightCoord 𝒜 hA T he hf ha hb ψ hψ hψψ q x) • pairGen 𝒜 hA T he hf ha hb ψ hψ q = x := by
  refine rightCoord_injective 𝒜 hA T he hf ha hb ψ hψ hψψ q ?_
  rw [map_smul, rightCoord_pairGen 𝒜 hA T he hf ha hb ψ hψ hψψ hψe hψf, op_smul_eq_mul,
    mul_rightCoord 𝒜 hA T he hf ha hb ψ hψ hψψ hψe hψf]

include hψψ hψe hψf in
/-- The terms are projective on the right. -/
theorem projective_pairBimodule (q : ℤ) :
    Module.Projective Bᵐᵒᵖ (resBimodule ψ hψ (pairComplex 𝒜 hA T he hf ha hb) q).carrier :=
  Module.Projective.of_split
    { toFun := fun x => op (rightCoord 𝒜 hA T he hf ha hb ψ hψ hψψ q x)
      map_add' := fun x y => by rw [map_add, MulOpposite.op_add]
      map_smul' := fun c x => by
        rw [map_smul]
        rfl }
    (LinearMap.toSpanSingleton Bᵐᵒᵖ _ (pairGen 𝒜 hA T he hf ha hb ψ hψ q))
    (LinearMap.ext (rightCoord_smul_pairGen 𝒜 hA T he hf ha hb ψ hψ hψψ hψe hψf q))

/-- The differentials are left multiplications with the reflected arrows. -/
theorem rightCoord_d (q : ℤ)
    (x : (resBimodule ψ hψ (pairComplex 𝒜 hA T he hf ha hb) (q + 1)).carrier) :
    rightCoord 𝒜 hA T he hf ha hb ψ hψ hψψ q
        ((resMap ψ hψ (pairComplex 𝒜 hA T he hf ha hb) (q + 1) q).1 x) =
      unop (ψ (stepArrow T q)) * rightCoord 𝒜 hA T he hf ha hb ψ hψ hψψ (q + 1) x := by
  have h := congrArg (fun z => unop (ψ ((scalarTensorEquiv hA).symm z)))
    (stepVal_d (𝒜 := Submodule.tensorGrading 𝒜 ℬ) (mapTwoStep T (scalarTensorEquiv hA))
      (one_tmul_mem hA he) (one_tmul_mem hA hf) (one_tmul_mem hA ha) (one_tmul_mem hA hb) q x)
  refine h.trans ?_
  show unop (ψ ((scalarTensorEquiv hA).symm (pairVal 𝒜 hA T he hf ha hb (q + 1) x *
    stepArrow (mapTwoStep T (scalarTensorEquiv hA)) q))) = _
  rw [stepArrow_map, map_mul, AlgEquiv.symm_apply_apply, map_mul, MulOpposite.unop_mul]
  rfl

/-- The idempotents fix the arrows from the left. -/
theorem stepIdem_mul_stepArrow : ∀ q, stepIdem T (q + 1) * stepArrow T q = stepArrow T q
  | .ofNat 0 => T.f_a
  | .ofNat 1 => T.e_b
  | .ofNat (_ + 2) => mul_zero _
  | .negSucc _ => mul_zero _

section Maps

variable {Y : Type u} [AddCommGroup Y] [Module Bᵐᵒᵖ Y]

include hψψ hψe hψf in
/-- A map out of a term is determined by the value at the generator. -/
theorem map_eq_smul (q : ℤ)
    (F : (resBimodule ψ hψ (pairComplex 𝒜 hA T he hf ha hb) q).carrier →ₗ[Bᵐᵒᵖ] Y)
    (x : (resBimodule ψ hψ (pairComplex 𝒜 hA T he hf ha hb) q).carrier) :
    F x = op (rightCoord 𝒜 hA T he hf ha hb ψ hψ hψψ q x) •
      F (pairGen 𝒜 hA T he hf ha hb ψ hψ q) := by
  rw [← map_smul, rightCoord_smul_pairGen 𝒜 hA T he hf ha hb ψ hψ hψψ hψe hψf]

include hψψ hψe hψf in
/-- The value at the generator is fixed by the idempotent. -/
theorem smul_map_pairGen (q : ℤ)
    (F : (resBimodule ψ hψ (pairComplex 𝒜 hA T he hf ha hb) q).carrier →ₗ[Bᵐᵒᵖ] Y) :
    op (stepIdem T q) • F (pairGen 𝒜 hA T he hf ha hb ψ hψ q) =
      F (pairGen 𝒜 hA T he hf ha hb ψ hψ q) := by
  rw [← rightCoord_pairGen 𝒜 hA T he hf ha hb ψ hψ hψψ hψe hψf,
    ← map_eq_smul 𝒜 hA T he hf ha hb ψ hψ hψψ hψe hψf]

/-- The map out of a term with a given value at the generator. -/
def mapOfElem (q : ℤ) (y : Y) :
    (resBimodule ψ hψ (pairComplex 𝒜 hA T he hf ha hb) q).carrier →ₗ[Bᵐᵒᵖ] Y where
  toFun x := op (rightCoord 𝒜 hA T he hf ha hb ψ hψ hψψ q x) • y
  map_add' x x' := by rw [map_add, MulOpposite.op_add, add_smul]
  map_smul' c x := by
    rw [map_smul, RingHom.id_apply, ← mul_smul]
    rfl

include hψe hψf in
/-- Its value there. -/
theorem mapOfElem_pairGen (q : ℤ) {y : Y} (hy : op (stepIdem T q) • y = y) :
    mapOfElem 𝒜 hA T he hf ha hb ψ hψ hψψ q y (pairGen 𝒜 hA T he hf ha hb ψ hψ q) = y := by
  refine Eq.trans ?_ hy
  show op (rightCoord 𝒜 hA T he hf ha hb ψ hψ hψψ q _) • y = _
  rw [rightCoord_pairGen 𝒜 hA T he hf ha hb ψ hψ hψψ hψe hψf]

include hψψ hψe hψf in
/-- The differential of the complex of maps, at the generator. -/
theorem map_d_pairGen (q : ℤ)
    (F : (resBimodule ψ hψ (pairComplex 𝒜 hA T he hf ha hb) q).carrier →ₗ[Bᵐᵒᵖ] Y) :
    F ((resMap ψ hψ (pairComplex 𝒜 hA T he hf ha hb) (q + 1) q).1
        (pairGen 𝒜 hA T he hf ha hb ψ hψ (q + 1))) =
      op (unop (ψ (stepArrow T q))) • F (pairGen 𝒜 hA T he hf ha hb ψ hψ q) := by
  rw [map_eq_smul 𝒜 hA T he hf ha hb ψ hψ hψψ hψe hψf, rightCoord_d,
    rightCoord_pairGen 𝒜 hA T he hf ha hb ψ hψ hψψ hψe hψf]
  conv_rhs => rw [← stepIdem_mul_stepArrow]
  rw [map_mul, MulOpposite.unop_mul, unop_stepIdem T ψ hψe hψf]

end Maps

end FurtherNotions.Webster
