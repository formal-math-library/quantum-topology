/-
Torsors with connection on a curve covered by two affine lines.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.VeryStable.PolarConnection
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.TorsorTriviality

/-!
# Torsors with connection on two affine lines

A family of torsors with connection on a curve that is the union of two affine lines comes from a
torsor over the parameters: the horizontal functions regular on both lines.

## Main result

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_horizontal`
-/

noncomputable section

open TensorProduct Polynomial
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsStatement.ProjectiveLine

universe u

/-- If the coordinates of two affine lines are inverse to each other on the overlap then a function
on the first line whose inverse comes from the second divides a power of the coordinate. -/
theorem Polynomial.exists_dvd_pow_of_mul_eq_one {k A₀ A₁ A : Type*} [Field k] [CommRing A₀]
    [Algebra k A₀] [CommRing A₁] [Algebra k A₁] [CommRing A] [Algebra k A] {i₀ : A₀ →ₐ[k] A}
    (hi : Function.Injective i₀) {i₁ : A₁ →ₐ[k] A} (φ₀ : k[X] ≃ₐ[k] A₀) (φ₁ : k[X] ≃ₐ[k] A₁)
    (h : i₀ (φ₀ X) * i₁ (φ₁ X) = 1) {t : A₀} {s : A₁} (hts : i₀ t * i₁ s = 1) :
    ∃ m : ℕ, t ∣ φ₀ X ^ m := by
  obtain ⟨q, rfl⟩ := φ₁.surjective s
  let _ : Invertible (i₁ (φ₁ X)) := ⟨i₀ (φ₀ X), h, (mul_comm _ _).trans h⟩
  have h₀ (r : k[X]) : i₀ (φ₀ r) = aeval (i₀ (φ₀ X)) r := by
    rw [aeval_algHom_apply, aeval_algHom_apply]
    simp
  have h₁ : i₁ (φ₁ q) = aeval (i₁ (φ₁ X)) q := by
    rw [aeval_algHom_apply, aeval_algHom_apply]
    simp
  have e : i₀ (φ₀ q.reverse) * i₁ (φ₁ X) ^ q.natDegree = i₁ (φ₁ q) :=
    (congrArg (· * _) (h₀ _)).trans
      ((eval₂_reverse_mul_pow (algebraMap k A) (i₁ (φ₁ X)) q).trans h₁.symm)
  refine ⟨q.natDegree, φ₀ q.reverse, hi ?_⟩
  rw [map_mul, map_pow, ← mul_one (i₀ (φ₀ X) ^ _), ← hts, ← e, mul_left_comm,
    mul_left_comm (i₀ (φ₀ X) ^ _), ← mul_pow, h, one_pow, mul_one]

namespace HopfAlgebra.AffineTorsor

variable {k H R A₀ A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing A₀] [Algebra k A₀] [CommRing A] [Algebra k A]

/-- The functions on a family of torsors as an algebra over the parameters. -/
abbrev paramAlgebra (P : AffineTorsor k H (R ⊗[k] A)) : Algebra R P.A :=
  ((algebraMap (R ⊗[k] A) P.A).comp Algebra.TensorProduct.includeLeftRingHom).toAlgebra

attribute [local instance] paramAlgebra

/-- It is compatible with the ground field. -/
theorem isScalarTower_paramAlgebra (P : AffineTorsor k H (R ⊗[k] A)) : IsScalarTower k R P.A :=
  .of_algebraMap_eq fun x ↦ IsScalarTower.algebraMap_apply k (R ⊗[k] A) P.A x

attribute [local instance] isScalarTower_paramAlgebra

variable (R) in
/-- The functions on a family of affine lines are polynomials. -/
def lineEquiv (φ : k[X] ≃ₐ[k] A) : R[X] ≃ₐ[R] R ⊗[k] A :=
  (polyEquivTensor' k R).trans (Algebra.TensorProduct.congr AlgEquiv.refl φ)

/-- The value on the coordinate. -/
theorem lineEquiv_X (φ : k[X] ≃ₐ[k] A) : lineEquiv R φ X = 1 ⊗ₜ φ X := by
  simp [lineEquiv]

/-- The functions on a family of torsors on a line as an algebra over the polynomials. -/
abbrev lineAlgebra (φ : k[X] ≃ₐ[k] A) (P : AffineTorsor k H (R ⊗[k] A)) : Algebra R[X] P.A :=
  ((algebraMap (R ⊗[k] A) P.A).comp (lineEquiv R φ).toRingEquiv.toRingHom).toAlgebra

/-- It is compatible with the parameters. -/
theorem isScalarTower_lineAlgebra (φ : k[X] ≃ₐ[k] A) (P : AffineTorsor k H (R ⊗[k] A)) :
    letI := lineAlgebra φ P
    IsScalarTower R R[X] P.A :=
  letI := lineAlgebra φ P
  .of_algebraMap_eq fun r ↦
    (congrArg (algebraMap (R ⊗[k] A) P.A) ((lineEquiv R φ).commutes r)).symm

/-- It is compatible with the ground field. -/
theorem isScalarTower_lineAlgebra' (φ : k[X] ≃ₐ[k] A) (P : AffineTorsor k H (R ⊗[k] A)) :
    letI := lineAlgebra φ P
    IsScalarTower k R[X] P.A :=
  letI := lineAlgebra φ P
  have := isScalarTower_lineAlgebra φ P
  .of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply k R R[X], ← IsScalarTower.algebraMap_apply R R[X] P.A,
      ← IsScalarTower.algebraMap_apply k R P.A]

/-- A map of families of torsors as a map of algebras over the parameters. -/
def Hom.paramHom {ψ : R ⊗[k] A₀ →ₐ[R] R ⊗[k] A} {P : AffineTorsor k H (R ⊗[k] A₀)}
    {Q : AffineTorsor k H (R ⊗[k] A)} (c : Hom (ψ.restrictScalars k) P Q) : P.A →ₐ[R] Q.A :=
  { c.toAlgHom with
    commutes' := fun r ↦ (c.map_algebraMap _).trans (congrArg (algebraMap _ Q.A) (ψ.commutes r)) }

/-- A family of torsors on an affine line is a chart inside its restriction to an open subset where
a function `t` is inverted that divides a power of the coordinate. -/
theorem Hom.isChart (φ : k[X] ≃ₐ[k] A₀) {ψ : R ⊗[k] A₀ →ₐ[R] R ⊗[k] A}
    (hψ : Function.Injective ψ) {t : A₀} {m : ℕ} (ht : t ∣ φ X ^ m)
    (hpow : ∀ y, ∃ n : ℕ, ψ (1 ⊗ₜ t) ^ n * y ∈ ψ.range) {P : AffineTorsor k H (R ⊗[k] A₀)}
    {Q : AffineTorsor k H (R ⊗[k] A)} (c : Hom (ψ.restrictScalars k) P Q) {u : (Q.A)ˣ}
    (hu : algebraMap _ Q.A (ψ (1 ⊗ₜ φ X)) = u) :
    letI := lineAlgebra φ P
    haveI := isScalarTower_lineAlgebra' φ P
    IsChart Q.isAlgebraCoaction P.isAlgebraCoaction u c.paramHom := by
  let _ := lineAlgebra φ P
  have := isScalarTower_lineAlgebra' φ P
  have hc : c.toAlgHom (algebraMap (R ⊗[k] A₀) P.A (1 ⊗ₜ φ X)) = u := (c.map_algebraMap _).trans hu
  refine ⟨P.isTorsor.of_base_equiv (lineEquiv R φ).toRingEquiv fun _ ↦ rfl, c.injective hψ,
    c.isEquivariant, (congrArg (fun b ↦ c.toAlgHom (algebraMap _ P.A b)) (lineEquiv_X φ)).trans hc,
    fun x ↦ ?_⟩
  obtain ⟨r, hr⟩ := ht
  have e : ψ (1 ⊗ₜ φ X) ^ m = ψ (1 ⊗ₜ r) * ψ (1 ⊗ₜ t) := by
    rw [← map_pow, ← map_mul, Algebra.TensorProduct.tmul_pow, hr,
      Algebra.TensorProduct.tmul_mul_tmul, one_pow, one_mul, mul_comm]
  obtain ⟨n, y, hy⟩ := c.exists_pow_mul_eq (z := 1 ⊗ₜ φ X) (fun y ↦ by
    obtain ⟨n, w, hw⟩ := hpow y
    have hw' : ψ w = ψ (1 ⊗ₜ t) ^ n * y := hw
    exact ⟨m * n, (1 ⊗ₜ r) ^ n * w, by
      rw [AlgHom.restrictScalars_apply, AlgHom.restrictScalars_apply, map_mul, map_pow, hw',
        pow_mul, e, mul_pow, mul_assoc]⟩) x
  exact ⟨n, y, hy.trans (by rw [hc])⟩

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands.BunG.TwoChartTorsor

open HopfAlgebra.AffineTorsor

attribute [local instance] paramAlgebra isScalarTower_paramAlgebra

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {C : TwoChartCurve k} {F : C.CoordinateFields} {T : TwoChartTorsor H C R}

/-- **A torsor with connection on two affine lines comes from the base.** -/
theorem exists_horizontal [Algebra ℚ R] {φ₀ : k[X] ≃ₐ[k] C.A₀} {φ₁ : k[X] ≃ₐ[k] C.A₁}
    (h : C.i₀ (φ₀ X) * C.i₁ (φ₁ X) = 1) (e₀ : F.D₀ (φ₀ X) = 1) (e₁ : F.D₁ (φ₁ X) = 1)
    (D : T.Connection F) :
    ∃ (V : AffineTorsor k H R)
      (i₀ : AffineTorsor.Hom (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] C.A₀) V T.P₀)
      (i₁ : AffineTorsor.Hom (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] C.A₁) V T.P₁),
      (∀ v, T.ι₀.toAlgHom (i₀.toAlgHom v) = T.ι₁.toAlgHom (i₁.toAlgHom v)) ∧
        (∀ v, D.conn₀ (i₀.toAlgHom v) = 0) ∧ ∀ v, D.conn₁ (i₁.toAlgHom v) = 0 := by
  let α (a : C.A) : T.P.A := algebraMap (R ⊗[k] C.A) T.P.A (1 ⊗ₜ a)
  have hα (a b : C.A) : α (a * b) = α a * α b := by
    simp only [α, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have hα1 : α 1 = 1 := map_one _
  let u : (T.P.A)ˣ := ⟨α (C.i₀ (φ₀ X)), α (C.i₁ (φ₁ X)), by rw [← hα, h, hα1],
    by rw [← hα, mul_comm, h, hα1]⟩
  -- the derivative in the coordinate of the first line
  let δ : Derivation R T.P.A T.P.A := Derivation.mk'
    { toFun := fun x ↦ α ↑F.g⁻¹ * D.conn x
      map_add' := fun x y ↦ by rw [map_add, mul_add]
      map_smul' := fun r x ↦ by
        have h1 : D.conn (algebraMap (R ⊗[k] C.A) T.P.A (r ⊗ₜ 1)) = 0 := by
          rw [D.isConnection.apply_algebraMap, baseDerivation_tmul, Derivation.map_one_eq_zero,
            tmul_zero, map_zero]
        have h2 : D.conn (algebraMap R T.P.A r) = 0 := h1
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, Derivation.leibniz, h2, smul_zero,
          add_zero, smul_eq_mul, mul_left_comm] }
    fun x y ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, smul_eq_mul, mul_add]
      ring
  have hδ (x : T.P.A) : δ x = α ↑F.g⁻¹ * D.conn x := rfl
  have hδ₀ (a : T.P₀.A) : δ (T.ι₀.toAlgHom a) = T.ι₀.toAlgHom (D.conn₀ a) := by
    have h1 : D.conn (T.ι₀.toAlgHom a) = α ↑F.g * T.ι₀.toAlgHom (D.conn₀ a) := D.isRestriction₀ a
    rw [hδ, h1, ← mul_assoc, ← hα, Units.inv_mul, hα1, one_mul]
  have hδ₁ (a : T.P₁.A) :
      (u : T.P.A) * (u * δ (T.ι₁.toAlgHom a)) = -T.ι₁.toAlgHom (D.conn₁ a) := by
    have h1 : D.conn (T.ι₁.toAlgHom a) = T.ι₁.toAlgHom (D.conn₁ a) := by
      simpa using D.isRestriction₁ a
    have hg : (F.g : C.A) = -C.i₀ (φ₀ X) ^ 2 := by
      have h1 := congrArg F.D h
      rw [Derivation.leibniz, F.map₀, F.map₁, e₀, e₁, map_one, map_one, mul_one, smul_eq_mul,
        smul_eq_mul, mul_one, Derivation.map_one_eq_zero] at h1
      have h2 := congrArg (C.i₀ (φ₀ X) * ·) h1
      simp only [mul_add, mul_zero, ← mul_assoc, h, one_mul] at h2
      linear_combination h2
    have h2 : (u : T.P.A) * u * α ↑F.g⁻¹ = -1 := by
      have h3 := F.g.mul_inv
      rw [hg] at h3
      rw [← hα, ← hα, ← neg_eq_iff_eq_neg, ← hα1, ← h3]
      simp only [α, ← map_neg, ← tmul_neg]
      ring_nf
    rw [hδ, h1, ← mul_assoc, ← mul_assoc, h2, neg_one_mul]
  let _ := lineAlgebra φ₀ T.P₀
  let _ := lineAlgebra φ₁ T.P₁
  have := isScalarTower_lineAlgebra φ₀ T.P₀
  have := isScalarTower_lineAlgebra φ₁ T.P₁
  have := isScalarTower_lineAlgebra' φ₀ T.P₀
  have := isScalarTower_lineAlgebra' φ₁ T.P₁
  obtain ⟨m₀, h₀⟩ := exists_dvd_pow_of_mul_eq_one C.injective₀ φ₀ φ₁ h C.mul_eq_one
  obtain ⟨m₁, h₁⟩ := exists_dvd_pow_of_mul_eq_one C.injective₁ φ₁ φ₀ ((mul_comm _ _).trans h)
    ((mul_comm _ _).trans C.mul_eq_one)
  let j₀ : T.P₀.A →ₐ[R] T.P.A := AffineTorsor.Hom.paramHom (ψ := C.res₀ R) T.ι₀
  let j₁ : T.P₁.A →ₐ[R] T.P.A := AffineTorsor.Hom.paramHom (ψ := C.res₁ R) T.ι₁
  have hT : TorsorConnection T.P.isAlgebraCoaction T.P₀.isAlgebraCoaction
      T.P₁.isAlgebraCoaction u j₀ j₁ δ :=
    { zero := AffineTorsor.Hom.isChart φ₀ (C.res₀_injective R) h₀
        (by simpa only [C.res₀_tmul_t] using C.exists_pow_res₀ R) T.ι₀ rfl
      infinity := AffineTorsor.Hom.isChart φ₁ (C.res₁_injective R) h₁
        (by simpa only [C.res₁_tmul_s] using C.exists_pow_res₁ R) T.ι₁ rfl
      isInvariantOver := fun r ↦ T.P.isTorsor.isInvariantOver _
      deriv_coord := by
        have h1 : T.ι₀.toAlgHom (algebraMap (R ⊗[k] C.A₀) T.P₀.A (1 ⊗ₜ φ₀ X)) = u :=
          T.ι₀.map_algebraMap _
        rw [← h1, hδ₀, D.isConnection₀.apply_algebraMap, baseDerivation_tmul, e₀]
        exact (congrArg T.ι₀.toAlgHom (map_one _)).trans (map_one _)
      equivariant := (T.P.isAlgebraCoaction.isEquivariant_mulLeft
        (T.P.isTorsor.isInvariantOver _)).comp D.isConnection.isEquivariant
      deriv_mem := fun _ ⟨a, ha⟩ ↦ ha ▸ ⟨D.conn₀ a, (hδ₀ a).symm⟩
      sq_mul_deriv_mem := fun _ ⟨a, ha⟩ ↦ ha ▸
        ⟨-D.conn₁ a, (map_neg _ _).trans (hδ₁ a).symm⟩ }
  -- the horizontal functions regular on both lines
  set S := j₀.range ⊓ j₁.range
  let _ : Algebra R ↥(S.restrictScalars k) := S.algebra
  have : IsScalarTower k R ↥(S.restrictScalars k) := IsScalarTower.of_algebraMap_eq fun a ↦
    Subtype.ext (IsScalarTower.algebraMap_apply k R T.P.A a)
  let V : AffineTorsor k H R :=
    { A := ↥(S.restrictScalars k)
      coaction := T.P.isAlgebraCoaction.restrict (S.restrictScalars k) hT.isStable_horizontal
      isAlgebraCoaction := T.P.isAlgebraCoaction.isAlgebraCoaction_restrict (S.restrictScalars k)
        hT.isStable_horizontal
      isTorsor := hT.isTorsor_horizontal }
  let i : AffineTorsor.Hom (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] C.A) V T.P :=
    { toAlgHom := (S.restrictScalars k).val
      isEquivariant := T.P.isAlgebraCoaction.isEquivariant_val _ hT.isStable_horizontal
      map_algebraMap := fun _ ↦ rfl }
  let ε₀ := AlgEquiv.ofInjective j₀ hT.zero.injective
  let ε₁ := AlgEquiv.ofInjective j₁ hT.infinity.injective
  let f₀ : ↥(S.restrictScalars k) →ₐ[k] T.P₀.A :=
    (ε₀.symm.toAlgHom.comp (Subalgebra.inclusion (inf_le_left : S ≤ _))).restrictScalars k
  let f₁ : ↥(S.restrictScalars k) →ₐ[k] T.P₁.A :=
    (ε₁.symm.toAlgHom.comp (Subalgebra.inclusion (inf_le_right : S ≤ _))).restrictScalars k
  have hf₀ v : T.ι₀.toAlgHom (f₀ v) = i.toAlgHom v := congrArg Subtype.val (ε₀.apply_symm_apply _)
  have hf₁ v : T.ι₁.toAlgHom (f₁ v) = i.toAlgHom v := congrArg Subtype.val (ε₁.apply_symm_apply _)
  have h₀ v : D.conn₀ (f₀ v) = 0 := hT.zero.injective ((hδ₀ _).symm.trans
    ((congrArg δ (hf₀ v)).trans ((hT.derivation_eq_zero v.2).trans (map_zero _).symm)))
  have h₁ v : D.conn₁ (f₁ v) = 0 := by
    have h1 := hδ₁ (f₁ v)
    rw [(congrArg δ (hf₁ v)).trans (hT.derivation_eq_zero v.2), mul_zero, mul_zero] at h1
    exact hT.infinity.injective ((neg_eq_zero.1 h1.symm).trans (map_zero _).symm)
  exact ⟨V, .ofComp T.ι₀ hT.zero.injective (fun r ↦ ((C.res₀ R).commutes r).symm) i f₀ hf₀,
    .ofComp T.ι₁ hT.infinity.injective (fun r ↦ ((C.res₁ R).commutes r).symm) i f₁ hf₁,
    fun v ↦ (hf₀ v).trans (hf₁ v).symm, h₀, h₁⟩

end ClassicalLanglands.BunG.TwoChartTorsor
