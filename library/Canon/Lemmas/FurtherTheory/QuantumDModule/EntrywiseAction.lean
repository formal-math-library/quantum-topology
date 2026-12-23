/-
Matrices over an algebra with an action of a Hopf algebra, entry by entry.
-/
import Canon.Lemmas.Hopf.RepCoevaluation
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.StandardActionCoeff
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# Actions on the entries of a matrix

Let `U` be a Hopf algebra, `E` an algebra and `θ : T → Hom(U, D)` a homomorphism to the convolution
algebra, such as the action `t ↦ (x ↦ x · t)` of `U` on a module algebra.

* `FurtherTheory.entrywise θ`: the homomorphism `E ⊗ T → Hom(U, E ⊗ D)` given by `θ` on the entries.
* `FurtherTheory.IsConjugated`: `U` acts on the entries of a matrix by conjugation,
  `x · t = S(x₍₁₎) t x₍₂₎`; matrices of coefficients are so (`isConjugated_coevaluation`).
* `FurtherTheory.IsConjugated.fusion`, `FurtherTheory.IsConjugated.cross`: the action respects the
  fusion and cross relations of such matrices.
-/

open TensorProduct WithConv Coalgebra QuantumGroup.QuiverFrobenius

noncomputable section

namespace FurtherTheory

section Convolution

variable {k U D X : Type*} [CommRing k] [Ring U] [Bialgebra k U] [Ring D] [Algebra k D] [Ring X]
  [Algebra k X]

/-- The map of convolution algebras given by a homomorphism of algebras. -/
def convMap (φ : D →ₐ[k] X) : WithConv (U →ₗ[k] D) →ₐ[k] WithConv (U →ₗ[k] X) :=
  AlgHom.ofLinearMap
    { toFun := fun f => toConv (φ.toLinearMap ∘ₗ f.ofConv)
      map_add' := fun f g => by ext x; simp
      map_smul' := fun c f => by ext x; simp }
    (by ext x; simp)
    (fun f g => congrArg toConv (LinearMap.algHom_comp_convMul_distrib φ f g))

@[simp]
theorem convMap_apply (φ : D →ₐ[k] X) (f : WithConv (U →ₗ[k] D)) (x : U) :
    (convMap φ f).ofConv x = φ (f.ofConv x) := rfl

/-- Convolution with a constant on the left. -/
theorem constHom_mul_apply (a : X) (f : WithConv (U →ₗ[k] X)) (x : U) :
    (constHom a * f).ofConv x = a * f.ofConv x := by
  rw [(ℛ k x).convMul_apply]
  conv_rhs => rw [← sum_counit_smul (ℛ k x)]
  simp [map_sum, Finset.mul_sum]

/-- Convolution with a constant on the right. -/
theorem mul_constHom_apply (a : X) (f : WithConv (U →ₗ[k] X)) (x : U) :
    (f * constHom a).ofConv x = f.ofConv x * a := by
  rw [(ℛ k x).convMul_apply]
  have h := congrArg (TensorProduct.lift (LinearMap.lsmul k U).flip) (sum_tmul_counit_eq (ℛ k x))
  simp only [map_sum, TensorProduct.lift.tmul, LinearMap.flip_apply, LinearMap.lsmul_apply,
    one_smul] at h
  conv_rhs => rw [← h]
  simp [map_sum, Finset.sum_mul]

/-- A constant commutes with a function if it commutes with the values. -/
theorem commute_constHom {a : X} {f : WithConv (U →ₗ[k] X)} (h : ∀ x, Commute a (f.ofConv x)) :
    Commute (constHom a) f :=
  WithConv.ext <| LinearMap.ext fun x =>
    (constHom_mul_apply a f x).trans ((h x).eq.trans (mul_constHom_apply a f x).symm)

end Convolution

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {E T D X : Type*} [Ring E]
  [Algebra k E] [Ring T] [Algebra k T] [Ring D] [Algebra k D] [Ring X] [Algebra k X]

section Unit

/-- A homomorphism `ρ : U → X` as a unit of the convolution algebra, with inverse `ρ ∘ S`. -/
def convUnit (ρ : U →ₐ[k] X) : (WithConv (U →ₗ[k] X))ˣ where
  val := toConv ρ.toLinearMap
  inv := toConv (ρ.toLinearMap ∘ₗ HopfAlgebra.antipode k)
  val_inv := by
    have h := congrArg (convMap ρ) (LinearMap.id_mul_antipode (R := k) (C := U))
    rwa [map_mul, map_one] at h
  inv_val := by
    have h := congrArg (convMap ρ) (LinearMap.antipode_mul_id (R := k) (C := U))
    rwa [map_mul, map_one] at h

/-- The values of a constant conjugated by a homomorphism `ρ`. -/
theorem conj_convUnit_apply (ρ : U →ₐ[k] X) (a : X) (x : U) :
    ((convUnit ρ)⁻¹.val * constHom a * (convUnit ρ).val).ofConv x =
      ∑ i ∈ (ℛ k x).index, ρ (HopfAlgebra.antipode k ((ℛ k x).left i)) * a *
        ρ ((ℛ k x).right i) := by
  rw [mul_assoc, (ℛ k x).convMul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc]
  exact congrArg (_ * ·) (constHom_mul_apply a _ _)

/-- A homomorphism `U → E` as a unit over `D`. -/
abbrev unitOver (D : Type*) [Ring D] [Algebra k D] (ρ : U →ₐ[k] E) :
    (WithConv (U →ₗ[k] E ⊗[k] D))ˣ :=
  convUnit ((Algebra.TensorProduct.includeLeft : E →ₐ[k] E ⊗[k] D).comp ρ)

end Unit

section Entrywise

/-- The homomorphism given by `θ` on the entries of a matrix over `T`, with values in the
functions on `U` with values in the matrices over `D`. -/
def entrywise (E : Type*) [Ring E] [Algebra k E] (θ : T →ₐ[k] WithConv (U →ₗ[k] D)) :
    E ⊗[k] T →ₐ[k] WithConv (U →ₗ[k] E ⊗[k] D) :=
  Algebra.TensorProduct.lift (constHom.comp Algebra.TensorProduct.includeLeft)
    ((convMap Algebra.TensorProduct.includeRight).comp θ) fun e t =>
      commute_constHom fun x => by simp [Commute, SemiconjBy]

/-- The value of the homomorphism on a pure tensor. -/
theorem entrywise_tmul (θ : T →ₐ[k] WithConv (U →ₗ[k] D)) (e : E) (t : T) (x : U) :
    (entrywise E θ (e ⊗ₜ[k] t)).ofConv x = e ⊗ₜ[k] (θ t).ofConv x := by
  change (constHom (e ⊗ₜ[k] (1 : D)) *
    convMap Algebra.TensorProduct.includeRight (θ t)).ofConv x = _
  simp [constHom_mul_apply, -LinearMap.convMul_apply]

/-- A matrix of scalars is sent to a constant. -/
theorem entrywise_tmul_one (θ : T →ₐ[k] WithConv (U →ₗ[k] D)) (R : E) :
    entrywise E θ (R ⊗ₜ[k] 1) = constHom (R ⊗ₜ[k] (1 : D)) := by
  refine WithConv.ext (LinearMap.ext fun x => ?_)
  rw [entrywise_tmul, map_one, constHom_apply]
  simp [Algebra.algebraMap_eq_smul_one]

/-- An entry of the image of a matrix is the image of the entry. -/
theorem lid_rTensor_entrywise (θ : T →ₐ[k] WithConv (U →ₗ[k] D)) (ω : Module.Dual k E)
    (t : E ⊗[k] T) (x : U) :
    TensorProduct.lid k D (ω.rTensor D ((entrywise E θ t).ofConv x)) =
      (θ (TensorProduct.lid k T (ω.rTensor T t))).ofConv x := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul e t => simp [entrywise_tmul]
  | add s t hs ht => simp only [map_add, ofConv_add, LinearMap.add_apply, hs, ht]

/-- A tensor over a field is determined by its entries. -/
theorem lid_rTensor_injective {X : Type*} [AddCommGroup X] [Module k X] {s t : E ⊗[k] X}
    (h : ∀ ω : Module.Dual k E,
      TensorProduct.lid k X (ω.rTensor X s) = TensorProduct.lid k X (ω.rTensor X t)) : s = t := by
  classical
  refine (equivFinsuppOfBasisLeft (Module.Free.chooseBasis k E)).injective (Finsupp.ext fun i => ?_)
  rw [equivFinsuppOfBasisLeft_apply, equivFinsuppOfBasisLeft_apply, h]

/-- The action on the entries respects the relation `s = t` of matrices if it respects it as a
relation of entries. -/
theorem entry_eq_of_entrywise {θ : T →ₐ[k] WithConv (U →ₗ[k] D)} {π : T →ₐ[k] D} {s t : E ⊗[k] T}
    (h : Algebra.TensorProduct.map (AlgHom.id k E) π s =
      Algebra.TensorProduct.map (AlgHom.id k E) π t → entrywise E θ s = entrywise E θ t)
    (hπ : ∀ ω : Module.Dual k E, π (TensorProduct.lid k T (ω.rTensor T s)) =
      π (TensorProduct.lid k T (ω.rTensor T t))) (ω : Module.Dual k E) (x : U) :
    (θ (TensorProduct.lid k T (ω.rTensor T s))).ofConv x =
      (θ (TensorProduct.lid k T (ω.rTensor T t))).ofConv x := by
  have e : ∀ (ω : Module.Dual k E) (r : E ⊗[k] T), TensorProduct.lid k D (ω.rTensor D
      (Algebra.TensorProduct.map (AlgHom.id k E) π r)) =
        π (TensorProduct.lid k T (ω.rTensor T r)) := fun ω r => by
    induction r using TensorProduct.induction_on with
    | zero => simp
    | tmul e t => simp
    | add p q hp hq => simp only [map_add, hp, hq]
  rw [← lid_rTensor_entrywise, ← lid_rTensor_entrywise,
    h (lid_rTensor_injective fun ω => by rw [e, e, hπ])]

end Entrywise

section Conjugated

/-- The action `θ` on the entries of `t` is conjugation by the homomorphism `ρ`:
`x · t = S(x₍₁₎) t x₍₂₎`, read in the matrices over `D` through `π`. -/
def IsConjugated (θ : T →ₐ[k] WithConv (U →ₗ[k] D)) (π : T →ₐ[k] D) (ρ : U →ₐ[k] E)
    (t : E ⊗[k] T) : Prop :=
  entrywise E θ t = (unitOver D ρ)⁻¹.val *
    constHom (Algebra.TensorProduct.map (AlgHom.id k E) π t) * (unitOver D ρ).val

variable {θ : T →ₐ[k] WithConv (U →ₗ[k] D)} {π : T →ₐ[k] D}

/-- A linear map may be moved from one side of the coevaluation to the other. -/
theorem lTensor_dualMap_coevaluation {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (φ : Module.End k V) :
    φ.dualMap.lTensor V (coevaluation k V 1) = φ.rTensor _ (coevaluation k V 1) := by
  refine LinearMap.tensorDualToEnd_injective ?_
  have h₁ := LinearMap.tensorDualToEnd_map LinearMap.id φ (coevaluation k V 1)
  have h₂ := LinearMap.tensorDualToEnd_map φ LinearMap.id (coevaluation k V 1)
  rw [LinearMap.tensorDualToEnd_coevaluation] at h₁ h₂
  exact h₁.trans h₂.symm

/-- The matrix of coefficients `g` of a representation `ρ` is conjugated by `ρ` if `U` acts on the
coefficients by the coadjoint action. -/
theorem isConjugated_coevaluation {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : U →ₐ[k] Module.End k V)
    (g : Module.Dual k (Module.End k V) →ₗ[k] T)
    (hg : ∀ ω x, (θ (g ω)).ofConv x = ∑ i ∈ (ℛ k x).index,
      π (g (ω ∘ₗ LinearMap.mulLeft k (ρ (HopfAlgebra.antipode k ((ℛ k x).left i))) ∘ₗ
        LinearMap.mulRight k (ρ ((ℛ k x).right i))))) :
    IsConjugated θ π ρ (g.lTensor _ (coevaluation k (Module.End k V) 1)) := by
  refine WithConv.ext (LinearMap.ext fun x => ?_)
  rw [conj_convUnit_apply]
  have h₁ : ∀ t : Module.End k V ⊗[k] Module.Dual k (Module.End k V),
      (entrywise (Module.End k V) θ (g.lTensor _ t)).ofConv x =
        ∑ i ∈ (ℛ k x).index, (π.toLinearMap ∘ₗ g).lTensor _
          ((LinearMap.mulLeft k (ρ (HopfAlgebra.antipode k ((ℛ k x).left i))) ∘ₗ
            LinearMap.mulRight k (ρ ((ℛ k x).right i))).dualMap.lTensor _ t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul e ω => simp [entrywise_tmul, hg, tmul_sum, LinearMap.dualMap_apply']
    | add s t hs ht =>
      simp only [map_add, ofConv_add, LinearMap.add_apply, hs, ht, Finset.sum_add_distrib]
  have h₂ : ∀ (a b : Module.End k V) (t : Module.End k V ⊗[k] Module.Dual k (Module.End k V)),
      (π.toLinearMap ∘ₗ g).lTensor _ ((LinearMap.mulLeft k a ∘ₗ
          LinearMap.mulRight k b).rTensor _ t) =
        (a ⊗ₜ[k] 1) * Algebra.TensorProduct.map (AlgHom.id k _) π (g.lTensor _ t) *
          (b ⊗ₜ[k] 1) := fun a b t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul e ω => simp [mul_assoc]
    | add s t hs ht => simp only [map_add, mul_add, add_mul, hs, ht]
  rw [h₁]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lTensor_dualMap_coevaluation, h₂]
  rfl

/-- The action of `x` on the entries of a conjugated matrix. -/
theorem IsConjugated.apply {ρ : U →ₐ[k] E} {t : E ⊗[k] T} (h : IsConjugated θ π ρ t) (x : U) :
    (entrywise E θ t).ofConv x = ∑ i ∈ (ℛ k x).index,
      (ρ (HopfAlgebra.antipode k ((ℛ k x).left i)) ⊗ₜ[k] 1) *
        Algebra.TensorProduct.map (AlgHom.id k E) π t * (ρ ((ℛ k x).right i) ⊗ₜ[k] 1) := by
  rw [h, conj_convUnit_apply]
  rfl

/-- The action respects the relation `t = 1` of a conjugated matrix. -/
theorem IsConjugated.one {ρ : U →ₐ[k] E} {t : E ⊗[k] T} (h : IsConjugated θ π ρ t)
    (ht : Algebra.TensorProduct.map (AlgHom.id k E) π t =
      Algebra.TensorProduct.map (AlgHom.id k E) π 1) : entrywise E θ t = entrywise E θ 1 := by
  rw [h, ht, map_one, map_one, map_one, mul_one, Units.inv_mul]

/-- Conjugated matrices stay so along a homomorphism of matrix algebras. -/
theorem IsConjugated.map {ρ : U →ₐ[k] E} {t : E ⊗[k] T} (h : IsConjugated θ π ρ t) {F : Type*}
    [Ring F] [Algebra k F] (j : E →ₐ[k] F) :
    IsConjugated θ π (j.comp ρ) (Algebra.TensorProduct.map j (AlgHom.id k T) t) := by
  have h' := congrArg (convMap (Algebra.TensorProduct.map j (AlgHom.id k D))) h
  rw [map_mul, map_mul] at h'
  have e₁ : ∀ s : E ⊗[k] T, convMap (Algebra.TensorProduct.map j (AlgHom.id k D))
      (entrywise E θ s) = entrywise F θ (Algebra.TensorProduct.map j (AlgHom.id k T) s) :=
    fun s => by
      refine WithConv.ext (LinearMap.ext fun x => ?_)
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul e t => simp [entrywise_tmul]
      | add p q hp hq => simp only [map_add, ofConv_add, LinearMap.add_apply, hp, hq]
  have e₂ : ∀ s : E ⊗[k] T, Algebra.TensorProduct.map j (AlgHom.id k D)
      (Algebra.TensorProduct.map (AlgHom.id k E) π s) =
        Algebra.TensorProduct.map (AlgHom.id k F) π
          (Algebra.TensorProduct.map j (AlgHom.id k T) s) := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul e t => simp
    | add p q hp hq => simp only [map_add, hp, hq]
  have e₃ : ∀ a : E ⊗[k] D, convMap (Algebra.TensorProduct.map j (AlgHom.id k D))
      (constHom a : WithConv (U →ₗ[k] E ⊗[k] D)) =
        constHom (Algebra.TensorProduct.map j (AlgHom.id k D) a) := fun a => by
    ext x
    simp
  have e₄ : (Algebra.TensorProduct.map j (AlgHom.id k D)).comp
      ((Algebra.TensorProduct.includeLeft : E →ₐ[k] E ⊗[k] D).comp ρ) =
        (Algebra.TensorProduct.includeLeft : F →ₐ[k] F ⊗[k] D).comp (j.comp ρ) :=
    AlgHom.ext fun x => by simp
  rw [e₁, e₃, e₂] at h'
  rw [IsConjugated, unitOver, ← e₄]
  exact h'

end Conjugated

section Relations

section Monoid

variable {C : Type*} [Monoid C] {u v : Cˣ} {a b c r r' s : C}

private theorem mul_inv_mul_inv (hr : r * (u.val * v.val) = v.val * u.val * r) (c : C) :
    r * (v⁻¹.val * (u⁻¹.val * c)) = u⁻¹.val * (v⁻¹.val * (r * c)) := by
  have h : r * (u * v)⁻¹.val = (v * u)⁻¹.val * r := by
    rw [Units.mul_inv_eq_iff_eq_mul, mul_assoc, Units.val_mul, hr, ← Units.val_mul, ← mul_assoc,
      Units.inv_mul, one_mul]
  simpa only [mul_inv_rev, Units.val_mul, mul_assoc] using congrArg (· * c) h

private theorem conj_mul_conj (ha : Commute a v.val) (hb : Commute b u.val)
    (hr : r * (u.val * v.val) = v.val * u.val * r) :
    (u⁻¹.val * a * u.val) * r * (v⁻¹.val * b * v.val) =
      u⁻¹.val * v⁻¹.val * (a * r * b) * (u.val * v.val) := by
  have h : u.val * r * v⁻¹.val = v⁻¹.val * r * u.val := by
    rw [Units.mul_inv_eq_iff_eq_mul, mul_assoc (v⁻¹.val * r), mul_assoc, hr, ← mul_assoc,
      ← mul_assoc, Units.inv_mul, one_mul]
  calc _ = u⁻¹.val * a * (u.val * r * v⁻¹.val) * b * v.val := by simp only [mul_assoc]
    _ = u⁻¹.val * (a * v⁻¹.val) * r * (u.val * b) * v.val := by rw [h]; simp only [mul_assoc]
    _ = _ := by rw [ha.units_inv_right.eq, ← hb.eq]; simp only [mul_assoc]

private theorem fusion_aux (ha : Commute a v.val) (hb : Commute b u.val)
    (hr : r * (u.val * v.val) = v.val * u.val * r) (h : a * r * b = r * c) :
    (u⁻¹.val * a * u.val) * r * (v⁻¹.val * b * v.val) =
      r * ((u * v)⁻¹.val * c * (u * v).val) := by
  rw [conj_mul_conj ha hb hr, h, mul_inv_rev, Units.val_mul, Units.val_mul]
  simp only [mul_assoc]
  rw [mul_inv_mul_inv hr]

private theorem cross_aux (ha : Commute a v.val) (hb : Commute b u.val)
    (hr : r * (u.val * v.val) = v.val * u.val * r)
    (hr' : r' * (v.val * u.val) = u.val * v.val * r')
    (hs : s * (u.val * v.val) = v.val * u.val * s) (h : r' * a * r * b = b * r' * a * s) :
    r' * (u⁻¹.val * a * u.val) * r * (v⁻¹.val * b * v.val) =
      (v⁻¹.val * b * v.val) * r' * (u⁻¹.val * a * u.val) * s := by
  rw [conj_mul_conj hb ha hr', mul_assoc _ _ s, ← hs, mul_assoc r', mul_assoc r',
    conj_mul_conj ha hb hr]
  have h' := congrArg (fun x => v⁻¹.val * (u⁻¹.val * (x * (u.val * v.val)))) h
  simp only [mul_assoc] at h' ⊢
  rw [mul_inv_mul_inv hr', h']

end Monoid

variable {θ : T →ₐ[k] WithConv (U →ₗ[k] D)} {π : T →ₐ[k] D} {σ τ : U →ₐ[k] E}
  (h : ∀ x y, Commute (σ x) (τ y)) {a b c : E ⊗[k] T}

private theorem unitOver_mul_apply (x : U) :
    ((unitOver D σ).val * (unitOver D τ).val).ofConv x =
      Algebra.TensorProduct.lift σ τ h (comul x) ⊗ₜ[k] 1 := by
  rw [LinearMap.convMul_apply]
  induction comul (R := k) x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [convUnit]
  | add s t hs ht => simp only [map_add, add_tmul, hs, ht]

private theorem unitOver_mul_apply' (x : U) :
    ((unitOver D τ).val * (unitOver D σ).val).ofConv x =
      Algebra.TensorProduct.lift σ τ h (TensorProduct.comm k U U (comul x)) ⊗ₜ[k] 1 := by
  rw [LinearMap.convMul_apply]
  induction comul (R := k) x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [convUnit, (h b a).eq]
  | add s t hs ht => simp only [map_add, add_tmul, hs, ht]

include h in
private theorem const_mul_units {R : E}
    (hR : ∀ x, R * Algebra.TensorProduct.lift σ τ h (comul x) =
      Algebra.TensorProduct.lift σ τ h (TensorProduct.comm k U U (comul x)) * R) :
    constHom (R ⊗ₜ[k] (1 : D)) * ((unitOver D σ).val * (unitOver D τ).val) =
      (unitOver D τ).val * (unitOver D σ).val * constHom (R ⊗ₜ[k] (1 : D)) := by
  refine WithConv.ext (LinearMap.ext fun x => ?_)
  refine (constHom_mul_apply _ _ x).trans (Eq.trans ?_ (mul_constHom_apply _ _ x).symm)
  rw [unitOver_mul_apply h, unitOver_mul_apply' h]
  simp [hR]

include h in
private theorem const_mul_units' {R : E}
    (hR : ∀ x, R * Algebra.TensorProduct.lift σ τ h (TensorProduct.comm k U U (comul x)) =
      Algebra.TensorProduct.lift σ τ h (comul x) * R) :
    constHom (R ⊗ₜ[k] (1 : D)) * ((unitOver D τ).val * (unitOver D σ).val) =
      (unitOver D σ).val * (unitOver D τ).val * constHom (R ⊗ₜ[k] (1 : D)) := by
  refine WithConv.ext (LinearMap.ext fun x => ?_)
  refine (constHom_mul_apply _ _ x).trans (Eq.trans ?_ (mul_constHom_apply _ _ x).symm)
  rw [unitOver_mul_apply h, unitOver_mul_apply' h]
  simp [hR]

include h in
/-- The fusion relation `a R b = R c` is stable if `U` acts on `a`, `b` and `c` through `σ`, `τ`
and their product, and `R` exchanges the two. -/
theorem IsConjugated.fusion {κ : U →ₐ[k] E} (ha : IsConjugated θ π σ a) (hb : IsConjugated θ π τ b)
    (hc : IsConjugated θ π κ c)
    (haτ : ∀ y, Commute (Algebra.TensorProduct.map (AlgHom.id k E) π a) (τ y ⊗ₜ[k] 1))
    (hbσ : ∀ y, Commute (Algebra.TensorProduct.map (AlgHom.id k E) π b) (σ y ⊗ₜ[k] 1))
    (hκ : ∀ x, κ x = Algebra.TensorProduct.lift σ τ h (comul x)) {R : E}
    (hR : ∀ x, R * Algebra.TensorProduct.lift σ τ h (comul x) =
      Algebra.TensorProduct.lift σ τ h (TensorProduct.comm k U U (comul x)) * R)
    (hrel : Algebra.TensorProduct.map (AlgHom.id k E) π (a * R ⊗ₜ[k] 1 * b) =
      Algebra.TensorProduct.map (AlgHom.id k E) π (R ⊗ₜ[k] 1 * c)) :
    entrywise E θ (a * R ⊗ₜ[k] 1 * b) = entrywise E θ (R ⊗ₜ[k] 1 * c) := by
  have hu := const_mul_units (D := D) h hR
  have hw : unitOver D κ = unitOver D σ * unitOver D τ :=
    Units.ext <| WithConv.ext <| LinearMap.ext fun x =>
      Eq.trans (by simp [convUnit, hκ]) (unitOver_mul_apply h x).symm
  have hrel' := congrArg (constHom (k := k) (H := U)) hrel
  simp only [map_mul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one] at hrel'
  rw [map_mul, map_mul, map_mul, entrywise_tmul_one, ha, hb, hc, hw]
  exact fusion_aux (commute_constHom haτ) (commute_constHom hbσ) hu hrel'

include h in
/-- The cross relation `R' a R b = b R' a S` is stable if `U` acts on `a` and `b` through `σ` and
`τ`, `R` and `S` exchange the two and `R'` exchanges them back. -/
theorem IsConjugated.cross (ha : IsConjugated θ π σ a) (hb : IsConjugated θ π τ b)
    (haτ : ∀ y, Commute (Algebra.TensorProduct.map (AlgHom.id k E) π a) (τ y ⊗ₜ[k] 1))
    (hbσ : ∀ y, Commute (Algebra.TensorProduct.map (AlgHom.id k E) π b) (σ y ⊗ₜ[k] 1))
    {R R' S : E} (hR : ∀ x, R * Algebra.TensorProduct.lift σ τ h (comul x) =
      Algebra.TensorProduct.lift σ τ h (TensorProduct.comm k U U (comul x)) * R)
    (hR' : ∀ x, R' * Algebra.TensorProduct.lift σ τ h (TensorProduct.comm k U U (comul x)) =
      Algebra.TensorProduct.lift σ τ h (comul x) * R')
    (hS : ∀ x, S * Algebra.TensorProduct.lift σ τ h (comul x) =
      Algebra.TensorProduct.lift σ τ h (TensorProduct.comm k U U (comul x)) * S)
    (hrel : Algebra.TensorProduct.map (AlgHom.id k E) π (R' ⊗ₜ[k] 1 * a * R ⊗ₜ[k] 1 * b) =
      Algebra.TensorProduct.map (AlgHom.id k E) π (b * R' ⊗ₜ[k] 1 * a * S ⊗ₜ[k] 1)) :
    entrywise E θ (R' ⊗ₜ[k] 1 * a * R ⊗ₜ[k] 1 * b) =
      entrywise E θ (b * R' ⊗ₜ[k] 1 * a * S ⊗ₜ[k] 1) := by
  have hrel' := congrArg (constHom (k := k) (H := U)) hrel
  simp only [map_mul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one] at hrel'
  simp only [map_mul, entrywise_tmul_one]
  rw [ha, hb]
  exact cross_aux (commute_constHom haτ) (commute_constHom hbσ) (const_mul_units h hR)
    (const_mul_units' h hR') (const_mul_units h hS) hrel'

end Relations

end FurtherTheory
