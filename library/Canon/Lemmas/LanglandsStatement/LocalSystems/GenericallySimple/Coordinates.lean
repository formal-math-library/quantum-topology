import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.Connection
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenericallySimple.RegularForm
import Canon.Lemmas.FurtherProofs.SemistableCriterion.ExtendedCurve
import Canon.Lemmas.RingTheory.Derivation.Euler
import Canon.Lemmas.StatementNotions.EtaleCohomology.Dedekind

/-!
# Differentials of coordinates

On a chart with an étale coordinate the differentials are the multiples of that of the coordinate,
also after an extension of the ground field; there the functions still form a Dedekind domain.

## Main results

* `isDedekindDomain_tensor_of_etale`.
* `ClassicalLanglands.Picard.TwoChartCurve.CoordinateFields.IsDual.formOrder_eq`: the differential
  dual to the coordinate fields has the divisor of their ratio.
* `ClassicalLanglands.Picard.TwoChartCurve.CoordinateFields.IsDual.exists_form`: it exists.
-/

noncomputable section

open CurveField TensorProduct AlgebraicSet Polynomial
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsStatement.ProjectiveLine (baseDerivation baseDerivation_tmul)

universe u

/-- An algebra with an étale coordinate stays a Dedekind domain over an extension of the ground
field if it stays a domain. -/
theorem isDedekindDomain_tensor_of_etale {k A K : Type u} [Field k] [CommRing A] [Algebra k A]
    [Field K] [Algebra k K] {φ : k[X] →ₐ[k] A} (hφ : φ.toRingHom.Etale) [IsDomain (K ⊗[k] A)] :
    IsDedekindDomain (K ⊗[k] A) := by
  have : Algebra.FiniteType k A := by
    let _ : Algebra k[X] A := φ.toRingHom.toAlgebra
    have : IsScalarTower k k[X] A := .of_algebraMap_eq' φ.comp_algebraMap.symm
    have : Algebra.Etale k[X] A := hφ
    exact .trans (S := k[X]) inferInstance inferInstance
  let _ : Algebra K[X] (K ⊗[k] A) := (aeval ((1 : K) ⊗ₜ[k] φ X)).toRingHom.toAlgebra
  have : IsScalarTower K K[X] (K ⊗[k] A) :=
    .of_algebraMap_eq' (aeval ((1 : K) ⊗ₜ[k] φ X)).comp_algebraMap.symm
  have : Algebra.FiniteType K[X] (K ⊗[k] A) := .of_restrictScalars_finiteType K K[X] (K ⊗[k] A)
  have : Algebra.FormallyUnramified K[X] (K ⊗[k] A) := by
    let i : A →ₐ[k] K ⊗[k] A := Algebra.TensorProduct.includeRight
    let M := Ω[K ⊗[k] A⁄K[X]]
    let d := (KaehlerDifferential.D K[X] (K ⊗[k] A)).restrictScalars K
    let _ : Module A M := .compHom _ i.toRingHom
    have : IsScalarTower k A M := ⟨fun r a x ↦ by
      change i (r • a) • x = r • i a • x
      rw [map_smul, smul_assoc]⟩
    have h (a) : d (i a) = 0 := DFunLike.congr_fun (Derivation.eq_zero_of_etale hφ
      (δ := Derivation.mk' ((d : K ⊗[k] A →ₗ[K] M).restrictScalars k ∘ₗ i.toLinearMap) fun a b ↦ by
        exact (congrArg d (map_mul i a b)).trans (d.leibniz _ _))
      ((congrArg d (aeval_X (R := K) (i (φ X))).symm).trans
        ((KaehlerDifferential.D K[X] (K ⊗[k] A)).map_algebraMap X))) a
    refine ⟨subsingleton_of_forall_eq 0 fun x ↦ ?_⟩
    have hx := (KaehlerDifferential.span_range_derivation K[X] (K ⊗[k] A)).ge
      (Submodule.mem_top (x := x))
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      change d b = 0
      induction b using TensorProduct.induction_on with
      | zero => exact map_zero d
      | add x y hx hy => rw [map_add, hx, hy, add_zero]
      | tmul r a =>
        rw [show r ⊗ₜ[k] a = r • i a by simp [i, smul_tmul'], Derivation.map_smul, h, smul_zero]
    | zero => rfl
    | add x y _ _ hx hy => rw [hx, hy, add_zero]
    | smul r x _ hx => rw [hx, smul_zero]
  exact StatementNotions.EtaleCohomology.isDedekindDomain_of_formallyUnramified K[X] (K ⊗[k] A)

namespace ClassicalLanglands.Picard.TwoChartCurve.CoordinateFields

variable {k K F : Type u} [Field k] [Field K] [Algebra k K] [Field F] [Algebra k F] [Algebra K F]
  [IsScalarTower k K F] {C : TwoChartCurve k} {ψ : K ⊗[k] C.A →ₐ[K] F} {Y : C.CoordinateFields}

/-- The differentials of functions on the overlap. -/
theorem IsDual.exists_forall_D_eq (hY : Y.IsDual) : ∃ a : C.A₁, Y.D₁ a = 1 ∧ ∀ b : K ⊗[k] C.A,
    KaehlerDifferential.D K F (ψ b) =
      ψ (baseDerivation K Y.D b) • KaehlerDifferential.D K F (ψ (1 ⊗ₜ C.i₁ a)) := by
  obtain ⟨φ, hφ, h1⟩ := hY.exists₁
  refine ⟨φ X, h1, fun b ↦ ?_⟩
  set ω := KaehlerDifferential.D K F (ψ (1 ⊗ₜ C.i₁ (φ X)))
  let i : C.A →ₐ[k] F := (ψ.restrictScalars k).comp Algebra.TensorProduct.includeRight
  let δ : C.A →ₗ[k] Ω[F⁄K] :=
    { toFun := fun a ↦ KaehlerDifferential.D K F (i a) - i (Y.D a) • ω
      map_add' := fun a b ↦ by simp only [map_add, add_smul]; abel
      map_smul' := fun r a ↦ by
        rw [RingHom.id_apply, map_smul, Derivation.map_smul_of_tower, Derivation.map_smul, map_smul,
          smul_assoc, smul_sub] }
  have hδ (a b) : δ (a * b) = i a • δ b + i b • δ a := by
    simp only [δ, LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul,
      map_add, add_smul, mul_smul, smul_sub]
    abel
  let _ : Module C.A₁ Ω[F⁄K] := .compHom _ (i.comp C.i₁).toRingHom
  have : IsScalarTower k C.A₁ Ω[F⁄K] := ⟨fun r a x ↦ by
    change i (C.i₁ (r • a)) • x = r • i (C.i₁ a) • x
    rw [map_smul, map_smul, smul_assoc]⟩
  have h2 (a) : δ (C.i₁ a) = 0 := DFunLike.congr_fun (Derivation.eq_zero_of_etale hφ
    (δ := Derivation.mk' (δ ∘ₗ C.i₁.toLinearMap) fun a b ↦ by
      exact (congrArg δ (map_mul C.i₁ a b)).trans (hδ _ _)) (by
        simp [δ, Y.map₁, h1, ω, i, ← Algebra.TensorProduct.one_def])) a
  have h3 (a) : δ a = 0 := by
    obtain ⟨n, b, hb⟩ := C.exists_pow₁ a
    have h4 : δ (C.i₁ C.s ^ n * a) = 0 := hb ▸ h2 b
    rw [hδ, ← map_pow, h2, smul_zero, add_zero, map_pow, map_pow] at h4
    exact (smul_eq_zero.1 h4).resolve_left (pow_ne_zero n
      ((IsUnit.of_mul_eq_one_right _ C.mul_eq_one).map i).ne_zero)
  induction b using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_smul, hx, hy]
  | tmul r a =>
    have h4 : r ⊗ₜ[k] a = r • (1 : K) ⊗ₜ[k] a := by rw [smul_tmul', smul_eq_mul, mul_one]
    have h5 : r ⊗ₜ[k] Y.D a = r • (1 : K) ⊗ₜ[k] Y.D a := by
      rw [smul_tmul', smul_eq_mul, mul_one]
    rw [baseDerivation_tmul, h5, h4, map_smul, Derivation.map_smul, map_smul, smul_assoc]
    exact congrArg (r • ·) (sub_eq_zero.1 (h3 a))

variable [IsAlgClosed k] [IsAlgClosed K] [CharZero K] [IsDedekindDomain (K ⊗[k] C.A₀)]
  [IsDedekindDomain (K ⊗[k] C.A₁)] [IsCurveField K F]

omit [Algebra k F] [IsScalarTower k K F] in
/-- A differential that gives the derivatives along the fields has no zeros or poles on the second
chart, and those of the inverse of the ratio of the fields on the first one. -/
theorem IsDual.formOrder_eq (hY : Y.IsDual) (hψ : IsFunctionField ψ) {ω : Ω[F⁄K]}
    (hD : ∀ b : K ⊗[k] C.A, KaehlerDifferential.D K F (ψ b) = ψ (baseDerivation K Y.D b) • ω) :
    ω ≠ 0 ∧ (∀ x : Place K F, ψ (C.coord K) ∈ x.ring →
      formOrder x ω = -ord x (ψ (1 ⊗ₜ (Y.g : C.A)))) ∧
    ∀ x : Place K F, (ψ (C.coord K))⁻¹ ∈ x.ring → formOrder x ω = 0 := by
  obtain ⟨φ₀, -, h₀⟩ := hY.exists₀
  obtain ⟨φ₁, -, h₁⟩ := hY.exists₁
  have hg : ψ (1 ⊗ₜ (Y.g : C.A)) ≠ 0 := ((BunG.overlapUnit C K Y.g).isUnit.map ψ).ne_zero
  have h1 {x : Place K F} (hx : (ψ (C.coord K))⁻¹ ∈ x.ring) : ω ≠ 0 ∧ formOrder x ω = 0 := by
    have h3 (b : K ⊗[k] C.A₁) : KaehlerDifferential.D K F (ψ (C.res₁ K b)) =
        ψ (C.res₁ K (baseDerivation K Y.D₁ b)) • ω :=
      (hD _).trans (congrArg (ψ · • ω) ((Y.baseDerivation_res₁ K b).trans (one_mul _)))
    refine formOrder_eq_zero (fun h ↦ hψ.transcendental (inv_inv (ψ (C.coord K)) ▸ h.inv)) ?_
      (fun f hf ↦ ?_) hx
    · refine ⟨_, (hψ.mem_range_iff₁ _).1 ⟨1 ⊗ₜ φ₁ X, rfl⟩, (h3 _).trans ?_⟩
      rw [baseDerivation_tmul, h₁, ← Algebra.TensorProduct.one_def, map_one, map_one, one_smul]
    · obtain ⟨b, rfl⟩ := (hψ.mem_range_iff₁ _).2 hf
      exact ⟨_, (hψ.mem_range_iff₁ _).1 ⟨baseDerivation K Y.D₁ b, rfl⟩, h3 _⟩
  have h2 {x : Place K F} (hx : ψ (C.coord K) ∈ x.ring) : ψ (1 ⊗ₜ (Y.g : C.A)) • ω ≠ 0 ∧
      formOrder x (ψ (1 ⊗ₜ (Y.g : C.A)) • ω) = 0 := by
    have h3 (b : K ⊗[k] C.A₀) : KaehlerDifferential.D K F (ψ (C.res₀ K b)) =
        ψ (C.res₀ K (baseDerivation K Y.D₀ b)) • ψ (1 ⊗ₜ (Y.g : C.A)) • ω := by
      rw [hD, smul_smul, ← map_mul, mul_comm]
      exact congrArg (ψ · • ω) (Y.baseDerivation_res₀ K b)
    refine formOrder_eq_zero hψ.transcendental ?_ (fun f hf ↦ ?_) hx
    · refine ⟨_, (hψ.mem_range_iff₀ _).1 ⟨1 ⊗ₜ φ₀ X, rfl⟩, (h3 _).trans ?_⟩
      rw [baseDerivation_tmul, h₀, ← Algebra.TensorProduct.one_def, map_one, map_one, one_smul]
    · obtain ⟨b, rfl⟩ := (hψ.mem_range_iff₀ _).2 hf
      exact ⟨_, (hψ.mem_range_iff₀ _).1 ⟨baseDerivation K Y.D₀ b, rfl⟩, h3 _⟩
  obtain ⟨x₀, -⟩ := exists_notMem_ring hψ.transcendental
  have hω : ω ≠ 0 := (x₀.ring.mem_or_inv_mem (ψ (C.coord K))).elim
    (fun hx h ↦ (h2 hx).1 (by rw [h, smul_zero])) fun hx ↦ (h1 hx).1
  refine ⟨hω, fun x hx ↦ ?_, fun x hx ↦ (h1 hx).2⟩
  have h4 := (h2 hx).2
  rw [formOrder_smul hg hω] at h4
  omega

/-- The coordinate of the second chart has a differential with no zeros or poles on this chart, and
with those of the inverse of the ratio of the fields on the first one. -/
theorem IsDual.exists_form (hY : Y.IsDual) (hψ : IsFunctionField ψ) : ∃ ω : Ω[F⁄K], ω ≠ 0 ∧
    (∀ x : Place K F, ψ (C.coord K) ∈ x.ring →
      formOrder x ω = -ord x (ψ (1 ⊗ₜ (Y.g : C.A)))) ∧
    ∀ x : Place K F, (ψ (C.coord K))⁻¹ ∈ x.ring → formOrder x ω = 0 := by
  obtain ⟨a, -, hD⟩ := hY.exists_forall_D_eq (ψ := ψ)
  exact ⟨_, hY.formOrder_eq hψ hD⟩

end ClassicalLanglands.Picard.TwoChartCurve.CoordinateFields
