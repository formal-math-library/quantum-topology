/-
Matrices with a wrong fusion exist over the zero ring alone.
-/
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.WrongExchange

/-!
# The place of the R-matrices in the fusion of a loop

The matrices `X` of a loop have the fusion `X_(V ⊗ W) = R⁻¹ X_V R X_W`.  With the inverse of `R₂₁`
in place of the inverse of `R` the two ways to fuse three copies differ.

* `FurtherNotions.WrongRelation.HasWrongFusion.mul`: if they agree, the entries of `X` have a linear
  relation.
* `FurtherNotions.WrongRelation.HasWrongFusion.subsingleton`: for `GL₂` and `q² ≠ 1` such matrices exist
  over the zero ring alone.
-/

open CategoryTheory MonoidalCategory QuantumGroup ChainFactorization TensorProduct ShortProofs

noncomputable section

namespace FurtherNotions.WrongRelation

open FurtherNotions.ModuliAlgebra

/-- The relation that the associativity of the fusion with the inverse of `R₂₁` implies, in a
group. -/
theorem group_fusion {X : Type*} [Group X] {t₁₂ t₁₃ t₂₃ r₁₂ r₁₃ r₂₃ a₁ a₂ a₃ : X}
    (h₂ : a₂ * r₁₃ = r₁₃ * a₂)
    (h : t₁₃ * t₂₃ * (t₁₂ * a₁ * r₁₂ * a₂) * (r₁₃ * r₂₃) * a₃ =
      t₁₃ * t₁₂ * a₁ * (r₁₃ * r₁₂) * (t₂₃ * a₂ * r₂₃ * a₃)) :
    t₂₃ * t₁₂ * a₁ * (r₁₂ * r₁₃) = t₁₂ * a₁ * (r₁₃ * r₁₂ * t₂₃) := by
  refine mul_left_cancel (a := t₁₃) (mul_right_cancel (b := a₂ * r₂₃ * a₃) ?_)
  calc _ = t₁₃ * t₂₃ * t₁₂ * a₁ * r₁₂ * (r₁₃ * a₂) * r₂₃ * a₃ := by simp only [mul_assoc]
    _ = t₁₃ * t₂₃ * (t₁₂ * a₁ * r₁₂ * a₂) * (r₁₃ * r₂₃) * a₃ := by rw [← h₂]; simp only [mul_assoc]
    _ = _ := by rw [h]; simp only [mul_assoc]

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} (D : RibbonDatum G ℂ q)
  (V : FreeLusztigRep G ℂ q) {A : Type*} [Ring A] [Algebra ℂ A]

/-- The inverse of `R₂₁` on the first two of three factors. -/
def t₁₂ : Module.End ℂ ((V.obj.V ⊗[ℂ] V.obj.V) ⊗[ℂ] V.obj.V) :=
  Slot.p12 ℂ V.obj.V V.obj.V V.obj.V (rMatrixOpInv D V V)

/-- The inverse of `R₂₁` on the outer two of three factors. -/
def t₁₃ : Module.End ℂ ((V.obj.V ⊗[ℂ] V.obj.V) ⊗[ℂ] V.obj.V) :=
  Slot.p13 ℂ V.obj.V V.obj.V V.obj.V (rMatrixOpInv D V V)

/-- The inverse of `R₂₁` on the last two of three factors. -/
def t₂₃ : Module.End ℂ ((V.obj.V ⊗[ℂ] V.obj.V) ⊗[ℂ] V.obj.V) :=
  Slot.p23 ℂ V.obj.V V.obj.V V.obj.V (rMatrixOpInv D V V)

/-- The inverse of `R₂₁` for a square and a third object is the product of those on the outer and on
the last two factors. -/
theorem rMatrixOpInv_tensor_left : rMatrixOpInv D (V ⊗ V) V = t₁₃ D V * t₂₃ D V :=
  LinearMap.ext fun x =>
    ((isRMatrixFamily_rFamily D).isRMatrixFamily_crossing false).tensor_left V V V x

/-- The inverse of `R₂₁` for an object and a square is the product of those on the outer and on the
first two factors. -/
theorem rMatrixOpInv_tensor_right :
    (TensorProduct.assoc ℂ V.obj.V V.obj.V V.obj.V).symm.conjAlgEquiv ℂ
      (rMatrixOpInv D V (V ⊗ V)) = t₁₃ D V * t₁₂ D V :=
  LinearMap.ext fun x =>
    ((isRMatrixFamily_rFamily D).isRMatrixFamily_crossing false).tensor_right V V V x

/-- A matrix on `V` for which the two ways to fuse three copies with the inverse of `R₂₁` in place
of the inverse of `R` agree. -/
structure HasWrongFusion (a : (Module.End ℂ V.obj.V ⊗[ℂ] A)ˣ) : Prop where
  assoc : Slot.sc A (t₁₃ D V * t₂₃ D V) * Slot.mat A (Slot.p12 ℂ V.obj.V V.obj.V V.obj.V)
        (Slot.sc A (rMatrixOpInv D V V) * leftFactor V.obj.V a.1 * Slot.sc A (rMatrix D V V) *
          rightFactor V.obj.V a.1) *
      Slot.sc A (r₁₃ D V * r₂₃ D V) * Slot.mat A (Slot.s3 ℂ V.obj.V V.obj.V V.obj.V) a.1 =
    Slot.sc A (t₁₃ D V * t₁₂ D V) * Slot.mat A (Slot.s1 ℂ V.obj.V V.obj.V V.obj.V) a.1 *
      Slot.sc A (r₁₃ D V * r₁₂ D V) * Slot.mat A (Slot.p23 ℂ V.obj.V V.obj.V V.obj.V)
        (Slot.sc A (rMatrixOpInv D V V) * leftFactor V.obj.V a.1 * Slot.sc A (rMatrix D V V) *
          rightFactor V.obj.V a.1)

variable {D V} in
/-- This implies a linear relation on the entries of the matrix. -/
theorem HasWrongFusion.mul {a : (Module.End ℂ V.obj.V ⊗[ℂ] A)ˣ} (h : HasWrongFusion D V a) :
    Slot.sc A (t₂₃ D V * t₁₂ D V) * Slot.mat A (Slot.s1 ℂ V.obj.V V.obj.V V.obj.V) a.1 *
        Slot.sc A (r₁₂ D V * r₁₃ D V) =
      Slot.sc A (t₁₂ D V) * Slot.mat A (Slot.s1 ℂ V.obj.V V.obj.V V.obj.V) a.1 *
        Slot.sc A (r₁₃ D V * r₁₂ D V * t₂₃ D V) := by
  let m := fun s : Module.End ℂ V.obj.V →ₐ[ℂ] Module.End ℂ ((V.obj.V ⊗[ℂ] V.obj.V) ⊗[ℂ] V.obj.V) =>
    Units.map (Slot.mat A s).toMonoidHom a
  let r := fun (p : Module.End ℂ (V.obj.V ⊗[ℂ] V.obj.V) →ₐ[ℂ]
      Module.End ℂ ((V.obj.V ⊗[ℂ] V.obj.V) ⊗[ℂ] V.obj.V)) (b : Bool) =>
    Units.map ((Slot.sc A).comp p).toMonoidHom (crossing (rFamily D) b V V)
  have key := group_fusion (t₁₂ := r (Slot.p12 ℂ _ _ _) false) (t₁₃ := r (Slot.p13 ℂ _ _ _) false)
    (t₂₃ := r (Slot.p23 ℂ _ _ _) false) (r₁₂ := r (Slot.p12 ℂ _ _ _) true)
    (r₁₃ := r (Slot.p13 ℂ _ _ _) true) (r₂₃ := r (Slot.p23 ℂ _ _ _) true)
    (a₁ := m (Slot.s1 ℂ _ _ _)) (a₂ := m (Slot.s2 ℂ _ _ _)) (a₃ := m (Slot.s3 ℂ _ _ _)) ?_ ?_
  · rw [map_mul, map_mul, map_mul, map_mul]
    exact congrArg Units.val key
  · exact Units.ext (Slot.commute_sc_mat (fun e => (Slot.commute_s2_p13 e _).symm) a.1).symm
  · have h1 := h.assoc
    simp only [map_mul, Slot.mat_sc, mat_p12_factor, mat_p23_factor] at h1
    exact Units.ext h1

/-- A matrix that an isomorphism carries to another one. -/
theorem eq_mat_of_natural {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (e : E ≃ₗ[ℂ] F) {m : Module.End ℂ E ⊗[ℂ] A} {n : Module.End ℂ F ⊗[ℂ] A}
    (h : (LinearMap.llcomp ℂ E E F e.toLinearMap).rTensor A m =
      (LinearMap.lcomp ℂ F e.toLinearMap).rTensor A n) :
    m = Slot.mat A (e.symm.conjAlgEquiv ℂ).toAlgHom n := by
  have h1 := congrArg ((LinearMap.llcomp ℂ E F E e.symm.toLinearMap).rTensor A) h
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp,
    ← LinearMap.rTensor_comp] at h1
  have h2 : (LinearMap.llcomp ℂ E F E (e.symm : F →ₗ[ℂ] E) : (E →ₗ[ℂ] F) →ₗ[ℂ] E →ₗ[ℂ] E) ∘ₗ
      (LinearMap.llcomp ℂ E E F (e : E →ₗ[ℂ] F) : (E →ₗ[ℂ] E) →ₗ[ℂ] E →ₗ[ℂ] F) =
      LinearMap.id := by
    ext f x
    simp
  rw [h2, LinearMap.rTensor_id, LinearMap.id_apply] at h1
  exact h1

/-- A fused matrix on `V ⊗ (V ⊗ V)` as one on `(V ⊗ V) ⊗ V`. -/
theorem mat_assoc (x y : Module.End ℂ (V.obj.V ⊗[ℂ] (V.obj.V ⊗[ℂ] V.obj.V)))
    (m : Module.End ℂ V.obj.V ⊗[ℂ] A) (n : Module.End ℂ (V.obj.V ⊗[ℂ] V.obj.V) ⊗[ℂ] A) :
    let e := (TensorProduct.assoc ℂ V.obj.V V.obj.V V.obj.V).symm.conjAlgEquiv ℂ
    Slot.mat A e.toAlgHom (Slot.sc A x * leftFactor (V.obj.V ⊗[ℂ] V.obj.V) m * Slot.sc A y *
        rightFactor V.obj.V n) =
      Slot.sc A (e x) * Slot.mat A (Slot.s1 ℂ V.obj.V V.obj.V V.obj.V) m * Slot.sc A (e y) *
        Slot.mat A (Slot.p23 ℂ V.obj.V V.obj.V V.obj.V) n := by
  intro e
  have h1 : Slot.mat A e.toAlgHom (leftFactor (V.obj.V ⊗[ℂ] V.obj.V) m) =
      Slot.mat A (Slot.s1 ℂ V.obj.V V.obj.V V.obj.V) m := by
    refine (Slot.mat_mat _ _ m).trans (congrArg (Slot.mat A · m) ?_)
    refine AlgHom.ext fun f => TensorProduct.ext_threefold fun u v w => rfl
  have h2 : Slot.mat A e.toAlgHom (rightFactor V.obj.V n) =
      Slot.mat A (Slot.p23 ℂ V.obj.V V.obj.V V.obj.V) n := Slot.mat_mat _ _ n
  have h3 (z : Module.End ℂ (V.obj.V ⊗[ℂ] (V.obj.V ⊗[ℂ] V.obj.V))) :
      Slot.mat A e.toAlgHom (Slot.sc A z) = Slot.sc A (e z) := Slot.mat_sc _ z
  rw [map_mul, map_mul, map_mul]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (h3 x) h1) (h3 y)) h2

variable {D V} in
/-- Matrices on the two triple products that the associativity carries to each other. -/
theorem hasWrongFusion_of_natural {a : (Module.End ℂ V.obj.V ⊗[ℂ] A)ˣ}
    {c : Module.End ℂ (V.obj.V ⊗[ℂ] V.obj.V) ⊗[ℂ] A}
    {m : Module.End ℂ ((V.obj.V ⊗[ℂ] V.obj.V) ⊗[ℂ] V.obj.V) ⊗[ℂ] A}
    {n : Module.End ℂ (V.obj.V ⊗[ℂ] (V.obj.V ⊗[ℂ] V.obj.V)) ⊗[ℂ] A}
    {x y : Module.End ℂ (V.obj.V ⊗[ℂ] (V.obj.V ⊗[ℂ] V.obj.V))}
    (hc : c = Slot.sc A (rMatrixOpInv D V V) * leftFactor V.obj.V a.1 *
      Slot.sc A (rMatrix D V V) * rightFactor V.obj.V a.1)
    (hm : m = Slot.sc A (t₁₃ D V * t₂₃ D V) * leftFactor V.obj.V c *
      Slot.sc A (r₁₃ D V * r₂₃ D V) * rightFactor (V.obj.V ⊗[ℂ] V.obj.V) a.1)
    (hx : x = rMatrixOpInv D V (V ⊗ V)) (hy : y = rMatrix D V (V ⊗ V))
    (hn : n = Slot.sc A x * leftFactor (V.obj.V ⊗[ℂ] V.obj.V) a.1 * Slot.sc A y *
      rightFactor V.obj.V c)
    (h : (LinearMap.llcomp ℂ ((V.obj.V ⊗[ℂ] V.obj.V) ⊗[ℂ] V.obj.V) _ _
        (TensorProduct.assoc ℂ V.obj.V V.obj.V V.obj.V).toLinearMap).rTensor A m =
      (LinearMap.lcomp ℂ (V.obj.V ⊗[ℂ] (V.obj.V ⊗[ℂ] V.obj.V))
        (TensorProduct.assoc ℂ V.obj.V V.obj.V V.obj.V).toLinearMap).rTensor A n) :
    HasWrongFusion D V a := by
  have h1 := eq_mat_of_natural (TensorProduct.assoc ℂ V.obj.V V.obj.V V.obj.V) h
  have hx' : (TensorProduct.assoc ℂ V.obj.V V.obj.V V.obj.V).symm.conjAlgEquiv ℂ x =
    t₁₃ D V * t₁₂ D V := by rw [hx]; exact rMatrixOpInv_tensor_right D V
  have hy' : (TensorProduct.assoc ℂ V.obj.V V.obj.V V.obj.V).symm.conjAlgEquiv ℂ y =
    r₁₃ D V * r₁₂ D V := by rw [hy]; exact rMatrix_tensor_right D
  have h2 := h1.trans ((congrArg _ hn).trans (mat_assoc V x y a.1 c))
  rw [hx', hy', hm, hc] at h2
  exact ⟨h2⟩

variable {D V} in
/-- The linear relation on the entries. -/
theorem HasWrongFusion.entriesOf_eq {a : (Module.End ℂ V.obj.V ⊗[ℂ] A)ˣ}
    (h : HasWrongFusion D V a)
    (ξ : Module.Dual ℂ (Module.End ℂ ((V.obj.V ⊗[ℂ] V.obj.V) ⊗[ℂ] V.obj.V))) :
    entriesOf a.1 (ξ ∘ₗ LinearMap.mulLeftRight ℂ (t₂₃ D V * t₁₂ D V, r₁₂ D V * r₁₃ D V) ∘ₗ
        (Slot.s1 ℂ V.obj.V V.obj.V V.obj.V).toLinearMap) =
      entriesOf a.1 (ξ ∘ₗ LinearMap.mulLeftRight ℂ (t₁₂ D V, r₁₃ D V * r₁₂ D V * t₂₃ D V) ∘ₗ
        (Slot.s1 ℂ V.obj.V V.obj.V V.obj.V).toLinearMap) := by
  rw [← entriesOf_sc_mul_mat_mul_sc, ← entriesOf_sc_mul_mat_mul_sc, h.mul]

section GLTwo

variable (q : ℂˣ)

/-- The inverse of `R₂₁` on a product of two basis vectors of the vector representation of `GL₂`. -/
theorem rMatrixOpInv_glVector (a b : Fin 2) :
    rMatrixOpInv (glData 2 q) (glVector 2 q) (glVector 2 q) (basisVec q a ⊗ₜ[ℂ] basisVec q b) =
      (if a = b then (q : ℂ) else 1) • (basisVec q a ⊗ₜ[ℂ] basisVec q b) +
        (if b < a then q - (q : ℂ)⁻¹ else 0) • (basisVec q b ⊗ₜ[ℂ] basisVec q a) := by
  let R := rMatrix (glData 2 q) (glVector 2 q) (glVector 2 q)
  have hq : (q : ℂ) ≠ 0 := q.ne_zero
  have h : R ((if b = a then (q : ℂ) else 1) • (basisVec q b ⊗ₜ[ℂ] basisVec q a) +
      (if b < a then q - (q : ℂ)⁻¹ else 0) • (basisVec q a ⊗ₜ[ℂ] basisVec q b)) =
      basisVec q b ⊗ₜ[ℂ] basisVec q a := by
    rw [map_add, map_smul, map_smul, rMatrix_glVector, rMatrix_glVector]
    rcases lt_trichotomy a b with hab | rfl | hab
    · simp -proj only [hab.ne', hab.not_gt, if_false, one_smul, zero_smul, add_zero]
    · simp -proj only [lt_irrefl, if_true, if_false, zero_smul, add_zero, smul_inv_smul₀ hq]
    · simp -proj only [hab, hab.ne, hab.ne', hab.not_gt, if_true, if_false, one_smul, zero_smul,
        add_zero, add_assoc, ← add_smul]
      simp
  have h1 : rMatrixInv (glData 2 q) (glVector 2 q) (glVector 2 q)
      (basisVec q b ⊗ₜ[ℂ] basisVec q a) = _ :=
    (congrArg _ h.symm).trans
      (LinearMap.congr_fun (rMatrixInv_mul_rMatrix (glData 2 q) (glVector 2 q) (glVector 2 q)) _)
  refine (congrArg (TensorProduct.comm ℂ _ _) h1).trans ?_
  rw [Module.End.one_apply, map_add, map_smul, map_smul, TensorProduct.comm_tmul,
    TensorProduct.comm_tmul]
  simp only [eq_comm]

/-- The inverse of `R₂₁` on the first two factors of a product of three basis vectors. -/
theorem t12_triple (i j k : Fin 2) :
    t₁₂ (glData 2 q) (glVector 2 q) (triple q i j k) =
      (if i = j then (q : ℂ) else 1) • triple q i j k +
        (if j < i then q - (q : ℂ)⁻¹ else 0) • triple q j i k := by
  rw [t₁₂, triple, Slot.p12_tmul, rMatrixOpInv_glVector, TensorProduct.add_tmul,
    ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul']
  rfl

/-- The inverse of `R₂₁` on the last two factors of a product of three basis vectors. -/
theorem t23_triple (i j k : Fin 2) :
    t₂₃ (glData 2 q) (glVector 2 q) (triple q i j k) =
      (if j = k then (q : ℂ) else 1) • triple q i j k +
        (if k < j then q - (q : ℂ)⁻¹ else 0) • triple q i k j := by
  change (TensorProduct.assoc ℂ _ _ _).symm (basisVec q i ⊗ₜ
    rMatrixOpInv (glData 2 q) (glVector 2 q) (glVector 2 q) (basisVec q j ⊗ₜ basisVec q k)) = _
  rw [rMatrixOpInv_glVector, TensorProduct.tmul_add, TensorProduct.tmul_smul,
    TensorProduct.tmul_smul, map_add, map_smul, map_smul]
  rfl

/-- The two sides of the linear relation on `e_i ⊗ e₀ ⊗ e₀`. -/
theorem coeff_fusion (m : Module.End ℂ (glVector 2 q).obj.V) (i : Fin 2) :
    coeff q 0 0 1 (t₂₃ (glData 2 q) (glVector 2 q) (t₁₂ (glData 2 q) (glVector 2 q)
        (Slot.s1 ℂ _ (glVector 2 q).obj.V (glVector 2 q).obj.V m
          (r₁₂ (glData 2 q) (glVector 2 q)
            (r₁₃ (glData 2 q) (glVector 2 q) (triple q i 0 0)))))) -
      coeff q 0 0 1 (t₁₂ (glData 2 q) (glVector 2 q)
        (Slot.s1 ℂ _ (glVector 2 q).obj.V (glVector 2 q).obj.V m
          (r₁₃ (glData 2 q) (glVector 2 q) (r₁₂ (glData 2 q) (glVector 2 q)
            (t₂₃ (glData 2 q) (glVector 2 q) (triple q i 0 0)))))) =
      (if i = 0 then ((q : ℂ)⁻¹ ^ 2 * ((q : ℂ) ^ 2 - 1)) ^ 2 else
        ((q : ℂ)⁻¹ * ((q : ℂ) ^ 2 - 1)) ^ 2) * entry q 1 i m := by
  have hq0 : (q : ℂ) ≠ 0 := q.ne_zero
  simp -proj only [p12_triple, p13_triple, t12_triple, t23_triple, s1_triple, map_add, map_smul,
    coeff_triple]
  fin_cases i <;> simp -proj <;> field_simp

/-- **For `GL₂` and `q² ≠ 1` such a matrix exists over the zero ring alone.** -/
theorem HasWrongFusion.subsingleton (hq : (q : ℂ) ^ 2 ≠ 1)
    {a : (Module.End ℂ (glVector 2 q).obj.V ⊗[ℂ] A)ˣ}
    (h : HasWrongFusion (glData 2 q) (glVector 2 q) a) : Subsingleton A := by
  have hq0 : (q : ℂ) ≠ 0 := q.ne_zero
  have hrow (i : Fin 2) : entriesOf a.1 (entry q 1 i) = 0 := by
    let c : ℂ := if i = 0 then ((q : ℂ)⁻¹ ^ 2 * ((q : ℂ) ^ 2 - 1)) ^ 2 else
      ((q : ℂ)⁻¹ * ((q : ℂ) ^ 2 - 1)) ^ 2
    have hc : c ≠ 0 := by
      have := sub_ne_zero.2 hq
      by_cases hi : i = 0 <;> simp_all [c]
    have h1 : entriesOf a.1 (c • entry q 1 i) = 0 :=
      (congrArg (entriesOf a.1) (LinearMap.ext fun m => (coeff_fusion q m i).symm)).trans
        ((map_sub _ _ _).trans (sub_eq_zero.2
          (h.entriesOf_eq (coeff q 0 0 1 ∘ₗ LinearMap.applyₗ (triple q i 0 0)))))
    rw [map_smul] at h1
    exact (smul_eq_zero_iff_right hc).1 h1
  have h2 := entriesOf_mul_entry q a.1 a⁻¹.1 1 1
  rw [hrow 0, hrow 1, zero_mul, zero_mul, add_zero, Units.mul_inv, Algebra.TensorProduct.one_def,
    entriesOf_tmul] at h2
  refine subsingleton_of_zero_eq_one (Eq.trans h2.symm ?_)
  simp [entry]

end GLTwo

end FurtherNotions.WrongRelation
