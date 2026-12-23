import Canon.Lemmas.Links3.Kauffman.TensorPower
import Canon.Lemmas.Links3.YangBaxter.OfDatum

/-!
# Kauffman braidings in coordinates

In a basis of `V` a Kauffman braiding on `V` is the same as matrices of a crossing, a cup and a cap
that satisfy `Published3.KauffmanMatrices`.
-/

open TensorProduct

namespace Published3

variable {K ι V : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι K V)

/-- The value of an operator with a given matrix at a basis vector of `V ⊗ V`. -/
theorem squareOp_tmul (A : Matrix (ι × ι) (ι × ι) K) (i j : ι) :
    squareOp b A (b i ⊗ₜ b j) = cupOf b fun c d => A (c, d) (i, j) := by
  have h := Matrix.toLinAlgEquiv_self (b.tensorProduct b) A (i, j)
  simp only [Module.Basis.tensorProduct_apply, Fintype.sum_prod_type] at h
  exact h

omit [DecidableEq ι] in
/-- The coordinates of a cup. -/
theorem repr_cupOf (u : ι → ι → K) (i j : ι) :
    (b.tensorProduct b).repr (cupOf b u) (i, j) = u i j := by
  have h : cupOf b u = (b.tensorProduct b).equivFun.symm fun x => u x.1 x.2 := by
    rw [Module.Basis.equivFun_symm_apply, Fintype.sum_prod_type]
    simp only [Module.Basis.tensorProduct_apply, cupOf]
  rw [h, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

omit [DecidableEq ι] in
/-- Every vector of `V ⊗ V` is given by its coordinates. -/
theorem cupOf_repr (x : V ⊗[K] V) :
    cupOf b (fun i j => (b.tensorProduct b).repr x (i, j)) = x := by
  refine (b.tensorProduct b).repr.injective (Finsupp.ext fun ⟨i, j⟩ => ?_)
  rw [repr_cupOf]

omit [Fintype ι] [DecidableEq ι] in
/-- Every linear form on `V ⊗ V` is given by its coordinates. -/
theorem capOf_coord (f : V ⊗[K] V →ₗ[K] K) : capOf b (fun i j => f (b i ⊗ₜ b j)) = f := by
  refine (b.tensorProduct b).ext fun ⟨i, j⟩ => ?_
  rw [Module.Basis.tensorProduct_apply, capOf_tmul]

omit [DecidableEq ι] in
/-- The cap of a vector and a cup on the first two of three factors. -/
theorem capLeft_capOf_cupOf (u w : ι → ι → K) (a : ι) :
    capLeft (capOf b w) ((TensorProduct.assoc K V V V).symm (b a ⊗ₜ cupOf b u)) =
      ∑ c, (∑ x, w a x * u x c) • b c := by
  simp only [cupOf, tmul_sum, map_sum, tmul_smul, map_smul, TensorProduct.assoc_symm_tmul,
    capLeft_tmul, capOf_tmul, smul_smul, Finset.sum_smul, mul_comm (w a _)]
  rw [Finset.sum_comm]

omit [DecidableEq ι] in
/-- The cap of a cup and a vector on the last two of three factors. -/
theorem capRight_capOf_cupOf (u w : ι → ι → K) (c : ι) :
    capRight (capOf b w) (cupOf b u ⊗ₜ b c) = ∑ a, (∑ x, u a x * w x c) • b a := by
  simp only [cupOf, sum_tmul, map_sum, ← smul_tmul', map_smul, capRight_tmul, capOf_tmul,
    smul_smul, Finset.sum_smul]

/-- The operator whose matrix is the product of a cup and a cap. -/
theorem squareOp_vecMulVec (u w : ι × ι → K) (x : V ⊗[K] V) :
    squareOp b (Matrix.vecMulVec u w) x =
      capOf b (fun i j => w (i, j)) x • cupOf b fun i j => u (i, j) := by
  have h : squareOp b (Matrix.vecMulVec u w) =
      (capOf b fun i j => w (i, j)).smulRight (cupOf b fun i j => u (i, j)) := by
    refine (b.tensorProduct b).ext fun ⟨i, j⟩ => ?_
    rw [Module.Basis.tensorProduct_apply, squareOp_tmul, LinearMap.smulRight_apply, capOf_tmul]
    simp only [cupOf, Matrix.vecMulVec_apply, Finset.smul_sum, smul_smul, mul_comm]
  rw [h, LinearMap.smulRight_apply]

/-- The image of a vector of `V ⊗ V` under an operator, in coordinates. -/
theorem squareOp_cupOf (A : Matrix (ι × ι) (ι × ι) K) (u : ι × ι → K) :
    squareOp b A (cupOf b fun i j => u (i, j)) = cupOf b fun i j => A.mulVec u (i, j) := by
  have h : squareOp b A (cupOf b fun i j => u (i, j)) =
      ∑ x : ι × ι, u x • cupOf b fun c d => A (c, d) x := by
    rw [cupOf, map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, squareOp_tmul]
  rw [h]
  simp only [cupOf, Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [mul_comm]

variable {z : K} {q r : Kˣ}

namespace KauffmanMatrices

variable (M : KauffmanMatrices z r ι)

/-- The crossing as an operator. -/
noncomputable def crossingEquiv : V ⊗[K] V ≃ₗ[K] V ⊗[K] V :=
  LinearEquiv.ofLinearMap (squareOp b M.crossing.val) (squareOp b M.crossing⁻¹.val)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, Units.mul_inv, map_one]; rfl)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, Units.inv_mul, map_one]; rfl)

/-- The Kauffman braiding with given matrices. -/
noncomputable def toBraiding (hz : z = (q : K) - (q : K)⁻¹) : KauffmanBraiding K V q r where
  crossing := M.crossingEquiv b
  cup := cupOf b fun i j => M.cup (i, j)
  cap := capOf b fun i j => M.cap (i, j)
  capLeft_cup v := by
    have h : capLeft (capOf b fun i j => M.cap (i, j)) ∘ₗ
        (TensorProduct.assoc K V V V).symm.toLinearMap ∘ₗ
          (TensorProduct.mk K V (V ⊗[K] V)).flip (cupOf b fun i j => M.cup (i, j)) =
        LinearMap.id := by
      refine b.ext fun a => ?_
      refine (capLeft_capOf_cupOf b _ _ a).trans ?_
      simp [M.zigzag]
    exact LinearMap.congr_fun h v
  capRight_cup v := by
    have h : capRight (capOf b fun i j => M.cap (i, j)) ∘ₗ
        TensorProduct.mk K (V ⊗[K] V) V (cupOf b fun i j => M.cup (i, j)) = LinearMap.id := by
      refine b.ext fun a => ?_
      refine (capRight_capOf_cupOf b _ _ a).trans ?_
      simp [M.zigzag']
    exact LinearMap.congr_fun h v
  yang_baxter := by
    have h := congrArg (cubeOp b) M.braid
    simp only [map_mul, ← rTensor_squareOp, ← lTensorAssoc_squareOp, Module.End.mul_eq_comp,
      LinearMap.comp_assoc] at h
    exact h
  cap_slide := by
    refine ((b.tensorProduct b).tensorProduct b).ext fun ⟨⟨u, v⟩, t⟩ => ?_
    rw [Module.Basis.tensorProduct_apply, Module.Basis.tensorProduct_apply]
    change capRight _ (squareOp b M.crossing.val (b u ⊗ₜ b v) ⊗ₜ b t) =
      capLeft _ ((TensorProduct.assoc K V V V).symm
        (b u ⊗ₜ squareOp b M.crossing⁻¹.val (b v ⊗ₜ b t)))
    rw [squareOp_tmul, squareOp_tmul, capRight_capOf_cupOf, capLeft_capOf_cupOf]
    simp only [M.slide]
  skein x := by
    change squareOp b M.crossing.val x - squareOp b M.crossing⁻¹.val x = _
    rw [← hz, ← squareOp_vecMulVec, ← LinearMap.sub_apply, ← map_sub, M.skein, map_smul, map_sub,
      map_one, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.one_apply]
  crossing_cup := by
    change squareOp b M.crossing.val _ = _
    rw [squareOp_cupOf, M.kink, Units.val_inv_eq_inv_val]
    simp only [cupOf, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]

omit [DecidableEq ι] in
/-- The coefficients of a basis expansion. -/
theorem eq_of_sum_smul {f g : ι → K} (h : ∑ i, f i • b i = ∑ i, g i • b i) : f = g :=
  b.equivFun.symm.injective (by rw [b.equivFun_symm_apply, b.equivFun_symm_apply, h])

/-- The matrices of a Kauffman braiding. -/
noncomputable def ofBraiding (D : KauffmanBraiding K V q r) :
    KauffmanMatrices ((q : K) - (q : K)⁻¹) r ι where
  crossing :=
    { val := (squareOp b).symm D.crossing.toLinearMap
      inv := (squareOp b).symm D.crossing.symm.toLinearMap
      val_inv := by
        rw [← map_mul, Module.End.mul_eq_comp, LinearEquiv.comp_symm]
        exact map_one _
      inv_val := by
        rw [← map_mul, Module.End.mul_eq_comp, LinearEquiv.symm_comp]
        exact map_one _ }
  cup x := (b.tensorProduct b).repr D.cup x
  cap x := D.cap (b x.1 ⊗ₜ b x.2)
  zigzag a c := by
    have h := D.capLeft_cup (b a)
    rw [← cupOf_repr b D.cup, ← capOf_coord b D.cap, capLeft_capOf_cupOf] at h
    have h1 : b a = ∑ i, (if a = i then (1 : K) else 0) • b i := by simp
    exact congrFun (eq_of_sum_smul b (h.trans h1)) c
  skein := by
    refine (squareOp b).injective (LinearMap.ext fun x => ?_)
    change squareOp b ((squareOp b).symm D.crossing.toLinearMap -
      (squareOp b).symm D.crossing.symm.toLinearMap) x = _
    rw [map_sub, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, map_smul, map_sub, map_one,
      LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.sub_apply, squareOp_vecMulVec]
    refine (D.skein x).trans ?_
    rw [capOf_coord, cupOf_repr, Module.End.one_apply]
  kink := by
    have h := D.crossing_cup
    have h1 : D.crossing D.cup = squareOp b ((squareOp b).symm D.crossing.toLinearMap) D.cup := by
      rw [AlgEquiv.apply_symm_apply]
      rfl
    rw [h1] at h
    have h2 := squareOp_cupOf b ((squareOp b).symm D.crossing.toLinearMap)
      fun x => (b.tensorProduct b).repr D.cup x
    rw [cupOf_repr, h] at h2
    ext ⟨i, j⟩
    have h3 := congrArg (fun v => (b.tensorProduct b).repr v (i, j)) h2
    simp only [repr_cupOf, map_smul] at h3
    rw [Units.val_inv_eq_inv_val]
    exact h3.symm
  slide u v t c := by
    have h := LinearMap.congr_fun D.cap_slide ((b u ⊗ₜ b v) ⊗ₜ b t)
    have h1 : ∀ (A : Module.End K (V ⊗[K] V)) (i j : ι), A (b i ⊗ₜ b j) =
        cupOf b fun c d => (squareOp b).symm A (c, d) (i, j) := fun A i j => by
      rw [← squareOp_tmul, AlgEquiv.apply_symm_apply]
    change capRight D.cap (D.crossing.toLinearMap (b u ⊗ₜ b v) ⊗ₜ b t) =
      capLeft D.cap ((TensorProduct.assoc K V V V).symm
        (b u ⊗ₜ D.crossing.symm.toLinearMap (b v ⊗ₜ b t))) at h
    rw [h1, h1, ← capOf_coord b D.cap, capRight_capOf_cupOf, capLeft_capOf_cupOf] at h
    exact (congrFun (eq_of_sum_smul b h) c).symm
  braid := by
    have h := D.yang_baxter
    rw [← (squareOp b).apply_symm_apply D.crossing.toLinearMap, rTensor_squareOp,
      lTensorAssoc_squareOp] at h
    simp only [← Module.End.mul_eq_comp, ← map_mul, ← Matrix.mul_assoc] at h
    exact (cubeOp b).injective h

end KauffmanMatrices

end Published3
