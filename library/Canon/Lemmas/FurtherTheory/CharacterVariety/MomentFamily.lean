import Canon.Lemmas.ChainFactorization.CharacterVariety.MomentEquation
import Canon.Lemmas.FurtherTheory.CharacterVariety.TwistSquare
import Canon.Lemmas.ShortProofs.CharacterVariety.Finite.Loops
import Canon.Lemmas.ShortProofs.CharacterVariety.Model.Extension

/-!
# The boundary matrices are a loop family

The matrices of the boundary circle of a surface are natural, `1` on the unit object and have the
fusion of the matrices of a loop: the moment map is a homomorphism from the reflection equation
algebra.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ShortProofs.CharacterVariety.Model

noncomputable section

namespace FurtherTheory.CharacterVariety

/-- The commutators of a handle on two factors. -/
theorem handle_commutator {H : Type*} [Group H] {Q a b x y : H}
    (haa : SemiconjBy a x (Q⁻¹ * x * Q)) (ha : Commute a (x * Q))
    (hbb : SemiconjBy b y (Q⁻¹ * y * Q)) (hb : Commute b (y * Q))
    (hba : SemiconjBy b (x * Q) (Q⁻¹ * x * Q)) (hab : SemiconjBy a y (y * Q)) :
    Q⁻¹ * Q⁻¹ * (b * y * (a * x)⁻¹ * (b * y)⁻¹ * (a * x)) =
      b * a⁻¹ * b⁻¹ * a * (y * x⁻¹ * y⁻¹ * x) := by
  have h₁ : Commute (a⁻¹ * b⁻¹ * a) y :=
    (hab.inv_symm_left.mul_left hb.inv_left).mul_left hab
  have h₂ : SemiconjBy (a⁻¹ * b⁻¹ * a) x (x * Q) :=
    (SemiconjBy.mul_left ha.inv_left hba.inv_symm_left).mul_left haa
  have hQ : ∀ {c z : H}, SemiconjBy c z (Q⁻¹ * z * Q) → Commute c (z * Q) →
      Commute Q⁻¹ (c * z) := fun {c z} h h' => Commute.inv_left (calc
      Q * (c * z) = z * Q * c := by rw [h.eq]; group
      _ = c * z * Q := by rw [← h'.eq, mul_assoc])
  calc _ = Q⁻¹ * Q⁻¹ * (b * y) * (a * x)⁻¹ * (b * y)⁻¹ * (a * x) := by group
    _ = b * y * Q⁻¹ * (Q⁻¹ * (a * x)⁻¹) * (b * y)⁻¹ * (a * x) := by
        rw [((hQ hbb hb).mul_left (hQ hbb hb)).eq]; group
    _ = b * y * Q⁻¹ * x⁻¹ * (a⁻¹ * (y * Q)⁻¹) * b⁻¹ * a * x := by
        rw [(hQ haa ha).inv_right.eq]; group
    _ = b * (y * ((x * Q)⁻¹ * (y⁻¹ * (a⁻¹ * b⁻¹ * a)))) * x := by
        rw [hab.inv_symm_left.inv_right.eq]; group
    _ = b * (a⁻¹ * b⁻¹ * a * y) * (x⁻¹ * y⁻¹ * x) := by
        rw [← h₁.inv_right.eq, ← mul_assoc (x * Q)⁻¹, ← h₂.inv_right.eq, h₁.eq]; group
    _ = _ := by group

/-- **The fusion of one handle**, in a group. -/
theorem handle_fusion {H : Type*} [Group H] {r s a b a' b' t t₁ t₂ : H}
    (ht : t * (s * r * (s * r)) = t₁ * t₂) (h₁ : Commute t₁ r) (h₂ : Commute t₂ r)
    (h₂a : Commute t₂ a) (h₂b : Commute t₂ b)
    (haa : SemiconjBy a (r * a' * r⁻¹) (s⁻¹ * a' * s)) (ha : Commute a (r * a' * s))
    (hbb : SemiconjBy b (r * b' * r⁻¹) (s⁻¹ * b' * s)) (hb : Commute b (r * b' * s))
    (hba : SemiconjBy b (r * a' * s) (s⁻¹ * a' * s))
    (hab : SemiconjBy a (r * b' * r⁻¹) (r * b' * s)) :
    r * (t * (r⁻¹ * b * r * b') * (r⁻¹ * a * r * a')⁻¹ * (r⁻¹ * b * r * b')⁻¹ *
        (r⁻¹ * a * r * a')) =
      t₁ * b * a⁻¹ * b⁻¹ * a * r * (t₂ * b' * a'⁻¹ * b'⁻¹ * a') := by
  have e₁ : ∀ z, (r * s)⁻¹ * (r * z * r⁻¹) * (r * s) = s⁻¹ * z * s := fun z => by group
  have e₂ : ∀ z, r * z * r⁻¹ * (r * s) = r * z * s := fun z => by group
  have h := handle_commutator (Q := r * s) (a := a) (b := b) (x := r * a' * r⁻¹)
    (y := r * b' * r⁻¹) (by rwa [e₁]) (by rwa [e₂]) (by rwa [e₁]) (by rwa [e₂])
    (by rwa [e₁, e₂]) (by rwa [e₂])
  have ht' : t = t₁ * t₂ * (s * r * (s * r))⁻¹ := by rw [← ht, mul_inv_cancel_right]
  have h₂' : Commute t₂ (b * a⁻¹ * b⁻¹ * a) :=
    ((h₂b.mul_right h₂a.inv_right).mul_right h₂b.inv_right).mul_right h₂a
  calc _ = r * (t₁ * t₂) * r⁻¹ * ((r * s)⁻¹ * (r * s)⁻¹ * (b * (r * b' * r⁻¹) *
        (a * (r * a' * r⁻¹))⁻¹ * (b * (r * b' * r⁻¹))⁻¹ * (a * (r * a' * r⁻¹)))) * r := by
        rw [ht']; group
    _ = t₁ * (t₂ * (b * a⁻¹ * b⁻¹ * a)) * r * (b' * a'⁻¹ * b'⁻¹ * a') := by
        rw [h, ← (h₁.mul_left h₂).eq]; group
    _ = t₁ * (b * a⁻¹ * b⁻¹ * a) * (t₂ * r) * (b' * a'⁻¹ * b'⁻¹ * a') := by
        rw [h₂'.eq]; group
    _ = _ := by rw [h₂.eq]; group

/-- A product of factors with fusion has fusion, when the later first factors pass the earlier
second ones. -/
theorem prod_ofFn_fusion {M : Type*} [Group M] (r : M) {n : ℕ} (p l h : Fin n → M)
    (hp : ∀ i, r * p i = l i * r * h i)
    (hc : ∀ i j, i < j → Commute (l j) (r * h i * r⁻¹)) :
    r * (List.ofFn p).prod = (List.ofFn l).prod * r * (List.ofFn h).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    have h0 : Commute (List.ofFn fun i : Fin n => l i.succ).prod (r * h 0 * r⁻¹) :=
      Commute.list_prod_left _ _ fun x hx => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
        exact hc _ _ (Fin.succ_pos i)
    calc _ = r * p 0 * (List.ofFn fun i : Fin n => p i.succ).prod := (mul_assoc _ _ _).symm
      _ = l 0 * (r * h 0 * r⁻¹) * (r * (List.ofFn fun i : Fin n => p i.succ).prod) := by
          rw [hp]; group
      _ = l 0 * ((r * h 0 * r⁻¹) * (List.ofFn fun i : Fin n => l i.succ).prod) * r *
          (List.ofFn fun i : Fin n => h i.succ).prod := by
          rw [ih _ _ _ (fun i => hp i.succ) fun i j hij => hc _ _ (Fin.succ_lt_succ_iff.2 hij)]
          group
      _ = _ := by rw [← h0.eq]; group

open ModuliGenerators

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} (D : RibbonDatum G ℂ q) {g : ℕ}

/-- The matrix of a loop, as a unit. -/
def matrixUnit (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q) :
    (Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g)ˣ :=
  ⟨loopMatrix D g l V, loopMatrix D g l.inv V, loopMatrix_mul_loopMatrix_inv l V,
    loopMatrix_inv_mul_loopMatrix l V⟩

/-- The inverse square of the twist, as a unit. -/
def twistUnit (V : FreeLusztigRep G ℂ q) : (Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g)ˣ :=
  Units.map (Algebra.TensorProduct.includeLeft (R := ℂ) (S := ℂ)).toMonoidHom
    (isUnit_twistSqInv D V).unit

/-- The matrix of a handle, as a unit. -/
def handleUnit (i : Fin g) (V : FreeLusztigRep G ℂ q) :
    (Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g)ˣ :=
  twistUnit D V * matrixUnit D (.b i) V * (matrixUnit D (.a i) V)⁻¹ *
    (matrixUnit D (.b i) V)⁻¹ * matrixUnit D (.a i) V

theorem handleUnit_val (i : Fin g) (V : FreeLusztigRep G ℂ q) :
    (handleUnit D i V).val = handleMatrix D g i V :=
  rfl

variable (V W : FreeLusztigRep G ℂ q)

/-- The units on the first factor. -/
def leftUnit : (Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g)ˣ →*
    (Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] moduliAlgebra D g)ˣ :=
  Units.map (leftFactor W.obj.V).toMonoidHom

/-- The units on the second factor. -/
def rightUnit : (Module.End ℂ W.obj.V ⊗[ℂ] moduliAlgebra D g)ˣ →*
    (Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] moduliAlgebra D g)ˣ :=
  Units.map (rightFactor V.obj.V).toMonoidHom

/-- A unit on a product of objects, on the product of the spaces. -/
abbrev productUnit (u : (Module.End ℂ (V ⊗ W).obj.V ⊗[ℂ] moduliAlgebra D g)ˣ) :
    (Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] moduliAlgebra D g)ˣ :=
  u

theorem productUnit_matrixUnit {l : SurfaceLoop g} (hl : l ∈ positiveLoops g) :
    productUnit D V W (matrixUnit D l (V ⊗ W)) =
      (rUnit D V W)⁻¹ * leftUnit D V W (matrixUnit D l V) * rUnit D V W *
        rightUnit D V W (matrixUnit D l W) := by
  have h : Ring.inverse (rMatrix D V W) = rMatrixInv D V W := Ring.inverse_unit (rFamily D V W)
  exact Units.ext ((loopMatrix_fusion hl V W).trans (by rw [h]; rfl))

theorem productUnit_twistUnit :
    productUnit D V W (twistUnit D (V ⊗ W)) *
        (rOpUnit D V W * rUnit D V W * (rOpUnit D V W * rUnit D V W)) =
      leftUnit D V W (twistUnit (g := g) D V) * rightUnit D V W (twistUnit D W) := by
  let ι : Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) →ₐ[ℂ]
    Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] moduliAlgebra D g :=
    Algebra.TensorProduct.includeLeft
  refine Units.ext ?_
  change ι (show Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) from twistSqInv D (V ⊗ W)) *
    (ι (rMatrixOp D V W) * ι (rMatrix D V W) * (ι (rMatrixOp D V W) * ι (rMatrix D V W))) =
      ι ((twistSqInv D V).rTensor W.obj.V) * ι ((twistSqInv D W).lTensor V.obj.V)
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, twistSqInv_tensor]
  exact congrArg ι (LinearMap.rTensor_comp_lTensor _ _ _).symm

/-- Constants on one factor commute with the matrices on the other. -/
theorem commute_twistUnit (u : (Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g)ˣ)
    (w : (Module.End ℂ W.obj.V ⊗[ℂ] moduliAlgebra D g)ˣ) :
    Commute (rightUnit D V W (twistUnit D W)) (leftUnit D V W u) ∧
      Commute (leftUnit D V W (twistUnit D V)) (rightUnit D V W w) := by
  constructor
  · refine Commute.units_of_val ?_
    change Commute ((twistSqInv D W).lTensor V.obj.V ⊗ₜ[ℂ] (1 : moduliAlgebra D g))
      (leftFactor W.obj.V u.val)
    induction u.val using TensorProduct.induction_on with
    | zero => simp
    | tmul e a =>
      change _ * ((e.rTensor W.obj.V) ⊗ₜ[ℂ] a) = ((e.rTensor W.obj.V) ⊗ₜ[ℂ] a) * _
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        mul_one]
      exact congrArg (· ⊗ₜ[ℂ] a) ((LinearMap.lTensor_comp_rTensor _ _ _).trans
        (LinearMap.rTensor_comp_lTensor _ _ _).symm)
    | add x y hx hy => simpa using hx.add_right hy
  · refine Commute.units_of_val ?_
    change Commute ((twistSqInv D V).rTensor W.obj.V ⊗ₜ[ℂ] (1 : moduliAlgebra D g))
      (rightFactor V.obj.V w.val)
    induction w.val using TensorProduct.induction_on with
    | zero => simp
    | tmul e a =>
      change _ * ((e.lTensor V.obj.V) ⊗ₜ[ℂ] a) = ((e.lTensor V.obj.V) ⊗ₜ[ℂ] a) * _
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        mul_one]
      exact congrArg (· ⊗ₜ[ℂ] a) ((LinearMap.rTensor_comp_lTensor _ _ _).trans
        (LinearMap.lTensor_comp_rTensor _ _ _).symm)
    | add x y hx hy => simpa using hx.add_right hy

/-- The inverse square of the twist of a factor commutes with the R-matrix. -/
theorem commute_twistUnit_rUnit :
    Commute (leftUnit D V W (twistUnit (g := g) D V)) (rUnit D V W) ∧
      Commute (rightUnit D V W (twistUnit (g := g) D W)) (rUnit D V W) := by
  constructor
  · refine Commute.units_of_val ?_
    have h := rMatrix_natural (D := D) ((braidTwist D).inv.app V ≫ (braidTwist D).inv.app V)
      (𝟙 W)
    rw [← twistSqInv_eq] at h
    exact (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans ((congrArg (· ⊗ₜ[ℂ] _) h).trans
      (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm)
  · refine Commute.units_of_val ?_
    have h := rMatrix_natural (D := D) (𝟙 V)
      ((braidTwist D).inv.app W ≫ (braidTwist D).inv.app W)
    rw [← twistSqInv_eq] at h
    exact (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans ((congrArg (· ⊗ₜ[ℂ] _) h).trans
      (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm)

/-- **The fusion of one handle.** -/
theorem rUnit_mul_handleUnit (i : Fin g) :
    rUnit D V W * productUnit D V W (handleUnit D i (V ⊗ W)) =
      leftUnit D V W (handleUnit D i V) * rUnit D V W * rightUnit D V W (handleUnit D i W) := by
  have ha : SurfaceLoop.a i ∈ positiveLoops g := ⟨i, Or.inl rfl⟩
  have hb : SurfaceLoop.b i ∈ positiveLoops g := ⟨i, Or.inr rfl⟩
  have h := handle_fusion (productUnit_twistUnit D V W) (commute_twistUnit_rUnit D V W).1
    (commute_twistUnit_rUnit D V W).2
    (commute_twistUnit D V W (matrixUnit D (.a i) V) 1).1
    (commute_twistUnit D V W (matrixUnit D (.b i) V) 1).1
    (a' := rightUnit D V W (matrixUnit D (.a i) W)) (b' := rightUnit D V W (matrixUnit D (.b i) W))
    (SemiconjBy.units_of_val (loopMatrix_reflection_left D V W _ ha))
    (Commute.units_of_val (commute_loopMatrix_left D V W _ ha))
    (SemiconjBy.units_of_val (loopMatrix_reflection_left D V W _ hb))
    (Commute.units_of_val (commute_loopMatrix_left D V W _ hb))
    (SemiconjBy.units_of_val (handle_semiconjBy D V W i).1)
    (SemiconjBy.units_of_val (handle_semiconjBy D V W i).2)
  rw [← productUnit_matrixUnit D V W ha, ← productUnit_matrixUnit D V W hb] at h
  simp only [handleUnit, map_mul, map_inv]
  exact h

/-- The matrix of a later handle on the first factor passes that of an earlier one on the
second. -/
theorem commute_handleUnit {i j : Fin g} (hij : i < j) :
    Commute (leftUnit D V W (handleUnit D j V))
      (rUnit D V W * rightUnit D V W (handleUnit D i W) * (rUnit D V W)⁻¹) := by
  let c := MulAut.conj (rUnit (g := g) D V W)
  have hh : ∀ {H : Type _} [Group H] {t a b z : H}, Commute t z → Commute a z → Commute b z →
      Commute (t * b * a⁻¹ * b⁻¹ * a) z := fun ht ha hb =>
    (((ht.mul_left hb).mul_left ha.inv_left).mul_left hb.inv_left).mul_left ha
  have hc : c (rightUnit D V W (twistUnit D W)) = rightUnit D V W (twistUnit D W) :=
    (congrArg (· * _) (commute_twistUnit_rUnit D V W).2.eq.symm).trans (mul_inv_cancel_right _ _)
  have ht : ∀ u, Commute (leftUnit D V W u) (c (rightUnit D V W (twistUnit D W))) := fun u => by
    rw [hc]
    exact (commute_twistUnit D V W u 1).1.symm
  have hl : ∀ l ∈ positiveLoops g, l.handle = i →
      Commute (leftUnit D V W (handleUnit D j V)) (c (rightUnit D V W (matrixUnit D l W))) :=
    fun l hl hi => by
      simp only [handleUnit, map_mul, map_inv]
      exact hh (Commute.units_of_val (twistSqInv_commute D V W l).1)
        (Commute.units_of_val (handles_commute D V W hl ⟨j, Or.inl rfl⟩ (hi ▸ hij)).1)
        (Commute.units_of_val (handles_commute D V W hl ⟨j, Or.inr rfl⟩ (hi ▸ hij)).1)
  change Commute _ (c _)
  have h := hh (ht (handleUnit D j V)).symm (hl (.a i) ⟨i, Or.inl rfl⟩ rfl).symm
    (hl (.b i) ⟨i, Or.inr rfl⟩ rfl).symm
  simp only [handleUnit, map_mul, map_inv] at h ⊢
  exact h.symm

/-- The boundary matrix is the product of the handles. -/
theorem momentMatrix_eq : momentMatrix D g V = (List.ofFn fun i => handleUnit D i V).prod.val := by
  have h := map_list_prod (Units.coeHom (Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g))
    (List.ofFn fun i => handleUnit D i V)
  rw [List.map_ofFn] at h
  exact h.symm

/-- Products of intertwined matrices are intertwined. -/
theorem intertwines_prod_ofFn {U U' B : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup U']
    [Module ℂ U'] [Ring B] [Algebra ℂ B] {F : U →ₗ[ℂ] U'} {n : ℕ}
    {p : Fin n → Module.End ℂ U ⊗[ℂ] B} {p' : Fin n → Module.End ℂ U' ⊗[ℂ] B}
    (h : ∀ i, EndIntertwines F (p i) (p' i)) :
    EndIntertwines F (List.ofFn p).prod (List.ofFn p').prod := by
  induction n with
  | zero => exact intertwines_sc (a := 1) (a' := 1) rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    exact (h 0).mul (ih fun i => h i.succ)

variable (g) in
/-- **The boundary matrices are a loop family**: the moment map is a homomorphism from the
reflection equation algebra. -/
theorem isLoopFamily_momentMatrix : IsLoopFamily (rFamily D) (momentMatrix D g) where
  natural f := intertwines_prod_ofFn fun i =>
    ((((intertwines_sc (twistSqInv_natural D f)).mul (intertwines_loopMatrix (.b i) f)).mul
      (intertwines_loopMatrix (.aInv i) f)).mul (intertwines_loopMatrix (.bInv i) f)).mul
      (intertwines_loopMatrix (.a i) f)
  unit := by
    have h : ∀ l : SurfaceLoop g, loopMatrix D g l (𝟙_ _) = 1 := loopMatrix_trivialFree
    have ht : twistSqInv D (𝟙_ (FreeLusztigRep G ℂ q)) ⊗ₜ[ℂ] (1 : moduliAlgebra D g) = 1 := by
      rw [twistSqInv_unit]
      rfl
    have hi : ∀ i : Fin g, handleUnit D i (𝟙_ _) = 1 := fun i => Units.ext (by
      simp only [handleUnit_val, handleMatrix, h, ht, mul_one, Units.val_one])
    rw [momentMatrix_eq, List.prod_eq_one fun x hx => ?_, Units.val_one]
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact hi i
  fusion V W := by
    have h := prod_ofFn_fusion (rUnit D V W)
      (fun i : Fin g => productUnit D V W (handleUnit D i (V ⊗ W)))
      (fun i => leftUnit D V W (handleUnit D i V)) (fun i => rightUnit D V W (handleUnit D i W))
      (rUnit_mul_handleUnit D V W) fun i j hij => commute_handleUnit D V W hij
    have hl := map_list_prod (leftUnit D V W) (List.ofFn fun i : Fin g => handleUnit D i V)
    have hr := map_list_prod (rightUnit D V W) (List.ofFn fun i : Fin g => handleUnit D i W)
    rw [List.map_ofFn] at hl hr
    rw [momentMatrix_eq, momentMatrix_eq]
    refine Eq.trans ?_ (congrArg Units.val (h.trans (congrArg₂ (· * _ * ·) hl.symm hr.symm)))
    exact congrArg (Slot.sc (moduliAlgebra D g) (rMatrix D V W) * ·) (momentMatrix_eq D (V ⊗ W))

end FurtherTheory.CharacterVariety

end
