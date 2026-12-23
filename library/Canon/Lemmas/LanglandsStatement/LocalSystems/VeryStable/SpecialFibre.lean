import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.CechModel.Connections
import Canon.Lemmas.FurtherProofs.SemistableCriterion.ExtendedCurve
import Canon.Lemmas.RingTheory.Derivation.FractionRing
import Canon.Lemmas.RingTheory.Valuation.GaussRing

/-!
# The special fibre of a constant family of curves

A curve on two charts is a constant family over a valuation ring. The functions that are defined at
the generic point of the special fibre are a valuation ring of the field of functions of the generic
fibre, and the fields dual to coordinates act on it.

## Main definition and result

* `ClassicalLanglands.Picard.TwoChartCurve.IsSpecialFibre`
* `ClassicalLanglands.Picard.TwoChartCurve.IsFunctionField.exists_isSpecialFibre`
-/

noncomputable section

open IsLocalRing TensorProduct
open ClassicalLanglands.BunG.TwoChartTorsor (AdjustedConnections.baseDerivation_map)
open LanglandsStatement.ProjectiveLine (baseDerivation baseDerivation_tmul)

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k V K F : Type u} [Field k] {C : TwoChartCurve k} (E : C.CoordinateFields) [CommRing V]
  [IsDomain V] [ValuationRing V] [Algebra k V] [Field K] [Algebra V K] [IsFractionRing V K]
  [Algebra k K] [IsScalarTower k V K] [Field F] [Algebra K F]

variable (C K) in
omit [Algebra V K] [IsFractionRing V K] [IsScalarTower k V K] in
/-- The functions on the overlap have a field of fractions. -/
theorem exists_isFunctionField [IsAlgClosed k] : ∃ (F : Type u) (_ : Field F) (_ : Algebra k F)
    (_ : Algebra K F) (_ : IsScalarTower k K F) (ψ : K ⊗[k] C.A →ₐ[K] F), IsFunctionField ψ := by
  have := C.isDomain (K := K)
  exact ⟨FractionRing (K ⊗[k] C.A), inferInstance, inferInstance, inferInstance, inferInstance,
    IsScalarTower.toAlgHom _ _ _, IsFractionRing.injective _ _, fun z ↦ by
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := K ⊗[k] C.A) z
      exact ⟨a, b, rfl⟩⟩

/-- `𝒪` is the ring of the functions in `F` that are defined at the generic point of the special
fibre, and `F'` is the field of functions of this fibre. The derivations are those of the field on
the overlap. -/
structure IsSpecialFibre {𝒪 F' : Type u} [CommRing 𝒪] [Algebra k 𝒪] [Algebra 𝒪 F] [Field F']
    [Algebra k F'] [Algebra (ResidueField V) F'] (ψ : K ⊗[k] C.A →ₐ[K] F)
    (θ : V ⊗[k] C.A →ₐ[k] 𝒪) (δ : Derivation k 𝒪 𝒪)
    (ψ' : ResidueField V ⊗[k] C.A →ₐ[ResidueField V] F') (ρ : 𝒪 →ₐ[k] F')
    (δ' : Derivation k F' F') : Prop where
  algebraMap_apply : ∀ y, algebraMap 𝒪 F (θ y) =
    ψ (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k V K) (AlgHom.id k C.A) y)
  exists_eq : ∀ x z, ψ x = algebraMap 𝒪 F z → ∃ y,
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k V K) (AlgHom.id k C.A) y = x ∧ θ y = z
  exists_eq_mul : ∀ z : F, z ≠ 0 → ∃ (r : K) (u : 𝒪ˣ), z = algebraMap K F r * algebraMap 𝒪 F u
  derivation_apply : ∀ y, δ (θ y) = θ (baseDerivation V E.D y)
  exists_associated : ∀ x, ∃ z, δ z = 0 ∧ Associated x z
  isFunctionField : IsFunctionField ψ'
  surjective : Function.Surjective ρ
  apply_apply : ∀ y, ρ (θ y) =
    ψ' (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k V (ResidueField V)) (AlgHom.id k C.A) y)
  derivation_apply' : ∀ y, δ' (ψ' y) = ψ' (baseDerivation (ResidueField V) E.D y)
  apply_derivation : ∀ z, ρ (δ z) = δ' (ρ z)

variable {E} in
omit [IsFractionRing V K] in
/-- The constants that are defined at the generic point of the special fibre. -/
theorem IsSpecialFibre.exists_algebraMap_eq {𝒪 F' : Type u} [CommRing 𝒪] [Algebra k 𝒪]
    [Algebra 𝒪 F] [Field F'] [Algebra k F'] [Algebra (ResidueField V) F'] {ψ : K ⊗[k] C.A →ₐ[K] F}
    {θ : V ⊗[k] C.A →ₐ[k] 𝒪} {δ : Derivation k 𝒪 𝒪}
    {ψ' : ResidueField V ⊗[k] C.A →ₐ[ResidueField V] F'} {ρ : 𝒪 →ₐ[k] F'}
    {δ' : Derivation k F' F'} (h : IsSpecialFibre E ψ θ δ ψ' ρ δ') {r : K} {z : 𝒪}
    (hr : algebraMap K F r = algebraMap 𝒪 F z) : ∃ s, algebraMap V K s = r := by
  obtain ⟨y, hy, -⟩ := h.exists_eq (algebraMap K _ r) z ((ψ.commutes r).trans hr)
  obtain ⟨p, hp⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero (α := C.A))
  refine ⟨TensorProduct.rid k V (p.lTensor V y), ?_⟩
  have h1 (y : V ⊗[k] C.A) : algebraMap V K (TensorProduct.rid k V (p.lTensor V y)) =
      TensorProduct.rid k K (p.lTensor K
        (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k V K) (AlgHom.id k C.A) y)) := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul v a => simp [Algebra.smul_def, ← IsScalarTower.algebraMap_apply k V K]
  rw [h1, hy, Algebra.TensorProduct.algebraMap_apply, LinearMap.lTensor_tmul, hp,
    TensorProduct.rid_tmul, one_smul]
  rfl

variable {E} in
/-- The field on the overlap as a derivation of the field of functions. -/
theorem IsSpecialFibre.fractionRing_apply {𝒪 F' : Type u} [CommRing 𝒪] [IsDomain 𝒪] [Algebra k 𝒪]
    [Algebra 𝒪 F] [IsFractionRing 𝒪 F] [Algebra k F] [IsScalarTower k 𝒪 F] [Field F']
    [Algebra k F'] [Algebra (ResidueField V) F'] {ψ : K ⊗[k] C.A →ₐ[K] F} {θ : V ⊗[k] C.A →ₐ[k] 𝒪}
    {δ : Derivation k 𝒪 𝒪} {ψ' : ResidueField V ⊗[k] C.A →ₐ[ResidueField V] F'} {ρ : 𝒪 →ₐ[k] F'}
    {δ' : Derivation k F' F'} (h : IsSpecialFibre E ψ θ δ ψ' ρ δ') (y : K ⊗[k] C.A) :
    δ.fractionRing F (ψ y) = ψ (baseDerivation K E.D y) := by
  have h1 (x : V ⊗[k] C.A) : δ.fractionRing F
      (ψ (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k V K) (AlgHom.id k C.A) x)) =
        ψ (baseDerivation K E.D
          (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k V K) (AlgHom.id k C.A) x)) := by
    rw [← h.algebraMap_apply, Derivation.fractionRing_algebraMap, h.derivation_apply,
      h.algebraMap_apply, AdjustedConnections.baseDerivation_map, one_mul]
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r a =>
    obtain ⟨v, w, hw, rfl⟩ := IsFractionRing.div_surjective (A := V) r
    have hw0 : algebraMap V K w ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hw
    have h2 := h1 (v ⊗ₜ a)
    have h3 := h1 (w ⊗ₜ 1)
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, IsScalarTower.coe_toAlgHom',
      baseDerivation_tmul, Derivation.map_one_eq_zero, tmul_zero, map_zero] at h2 h3
    have h4 (a : C.A) : ψ (algebraMap V K v ⊗ₜ a) = ψ (algebraMap V K w ⊗ₜ 1) *
        ψ ((algebraMap V K v / algebraMap V K w) ⊗ₜ a) := by
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_div_cancel₀ _ hw0]
    have h5 : ψ (algebraMap V K w ⊗ₜ 1) ≠ 0 :=
      ((IsUnit.mk0 _ hw0).map (ψ.toRingHom.comp (algebraMap K (K ⊗[k] C.A)))).ne_zero
    rw [h4, h4, Derivation.leibniz, h3, smul_zero, add_zero, smul_eq_mul] at h2
    exact mul_left_cancel₀ h5 h2

/-- **The generic point of the special fibre.** -/
theorem IsFunctionField.exists_isSpecialFibre [IsAlgClosed k] [Algebra k F] [IsScalarTower k K F]
    {ψ : K ⊗[k] C.A →ₐ[K] F} (hψ : IsFunctionField ψ) :
    ∃ (𝒪 : Type u) (_ : CommRing 𝒪) (_ : IsDomain 𝒪) (_ : ValuationRing 𝒪) (_ : Algebra k 𝒪)
      (_ : Algebra 𝒪 F) (_ : IsFractionRing 𝒪 F) (_ : IsScalarTower k 𝒪 F) (F' : Type u)
      (_ : Field F') (_ : Algebra k F') (_ : Algebra (ResidueField V) F')
      (_ : IsScalarTower k (ResidueField V) F') (θ : V ⊗[k] C.A →ₐ[k] 𝒪) (δ : Derivation k 𝒪 𝒪)
      (ψ' : ResidueField V ⊗[k] C.A →ₐ[ResidueField V] F') (ρ : 𝒪 →ₐ[k] F')
      (δ' : Derivation k F' F'), IsSpecialFibre E ψ θ δ ψ' ρ δ' := by
  obtain ⟨𝒱, h𝒱, hval, F', _, _, ρ₀, ψ', hρ, hψ', hdiv, hρψ⟩ :=
    exists_gaussValuationSubring (V := V) hψ.injective hψ.exists_eq_div
  let ι : V ⊗[k] C.A →ₐ[k] K ⊗[k] C.A :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k V K) (AlgHom.id k C.A)
  have hψk (r : k) : ψ (ι (algebraMap k _ r)) = algebraMap k F r :=
    (congrArg ψ (ι.commutes r)).trans ((ψ.restrictScalars k).commutes r)
  have hι (y) : ψ (ι y) ∈ 𝒱 := (h𝒱 _).2 ⟨y, rfl⟩
  let _ : Algebra k 𝒱 :=
    ((algebraMap k F).codRestrict 𝒱.toSubring fun r ↦ hψk r ▸ hι (algebraMap k _ r)).toAlgebra
  have : IsScalarTower k 𝒱 F := .of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra k F' := ((algebraMap (ResidueField V) F').comp (algebraMap k _)).toAlgebra
  have : IsScalarTower k (ResidueField V) F' := .of_algebraMap_eq fun _ ↦ rfl
  let θ : V ⊗[k] C.A →ₐ[k] 𝒱 :=
    { (ψ.toRingHom.comp ι.toRingHom).codRestrict 𝒱.toSubring hι with
      commutes' := fun r ↦ Subtype.ext (hψk r) }
  have hθ (y) : (θ y : F) = ψ (ι y) := rfl
  have hρθ (y) : ρ₀ (θ y) = ψ' (Algebra.TensorProduct.map
      (IsScalarTower.toAlgHom k V (ResidueField V)) (AlgHom.id k C.A) y) := hρψ y _ rfl
  let ρ : 𝒱 →ₐ[k] F' :=
    { ρ₀ with
      commutes' := fun r ↦ by
        refine (congrArg ρ₀ (θ.commutes r).symm).trans ((hρθ _).trans ?_)
        rw [AlgHom.commutes]
        exact (ψ'.restrictScalars k).commutes r }
  have hfrac (z : 𝒱) : ∃ a b, IsUnit (θ b) ∧ θ b * z = θ a := by
    obtain ⟨x, y, hxy⟩ := hψ.exists_eq_div (z : F)
    by_cases hy : ψ y = 0
    · refine ⟨0, 1, by simp, ?_⟩
      rw [hy, div_zero] at hxy
      rw [map_one, map_zero, one_mul]
      exact Subtype.ext hxy
    obtain ⟨r, hr⟩ := hval _ hy
    have h1 : algebraMap K F r * ψ y = ψ (r • y) := by rw [map_smul, Algebra.smul_def]
    obtain ⟨b, hb⟩ := (h𝒱 (r • y)).1 (h1 ▸ (𝒱.valuation_le_one_iff _).1 hr.le)
    have h2 : ψ (r • x) = ψ (r • y) * z := by
      rw [hxy, ← h1, map_smul, Algebra.smul_def]
      field_simp
    obtain ⟨a, ha⟩ := (h𝒱 (r • x)).1 (h2 ▸ mul_mem ((h𝒱 _).2 ⟨b, hb⟩) z.2)
    refine ⟨a, b, (𝒱.valuation_eq_one_iff _).2 ?_, Subtype.ext ?_⟩
    · exact (congrArg 𝒱.valuation ((congrArg ψ hb).trans h1.symm)).trans hr
    · exact (congrArg (· * (z : F)) (congrArg ψ hb)).trans (h2.symm.trans (congrArg ψ ha.symm))
  let _ : Algebra (K ⊗[k] C.A) F := ψ.toRingHom.toAlgebra
  have : IsFractionRing (K ⊗[k] C.A) F := hψ.isFractionRing
  have : IsScalarTower k (K ⊗[k] C.A) F := .of_algebraMap_eq fun r ↦
    ((ψ.restrictScalars k).commutes r).symm
  have := C.isDomain (K := K)
  let D := (baseDerivation K E.D).fractionRing F
  have hDψ (x) : D (ψ x) = ψ (baseDerivation K E.D x) := Derivation.fractionRing_algebraMap F _ x
  have hDθ (y) : D (θ y) = θ (baseDerivation V E.D y) :=
    (hDψ _).trans (congrArg ψ ((AdjustedConnections.baseDerivation_map _ _ y).trans (one_mul _)))
  have hD (z : 𝒱) : D z ∈ 𝒱 := by
    obtain ⟨a, b, hb, hz⟩ := hfrac z
    obtain ⟨u, hu⟩ := hb.exists_left_inv
    have h1 : (θ b : F) * D z = D (θ a) - z * D (θ b) := eq_sub_of_add_eq
      ((D.leibniz (θ b : F) z).symm.trans (congrArg D (congrArg Subtype.val hz)))
    have h2 : D z = u * (D (θ a) - z * D (θ b)) := by
      rw [← h1, ← mul_assoc, show (u : F) * θ b = 1 from congrArg Subtype.val hu, one_mul]
    rw [h2, hDθ, hDθ]
    exact mul_mem u.2 (sub_mem (θ _).2 (mul_mem z.2 (θ _).2))
  let δ : Derivation k 𝒱 𝒱 := .mk'
    { toFun := fun z ↦ ⟨D z, hD z⟩
      map_add' := fun x y ↦ Subtype.ext (map_add D _ _)
      map_smul' := fun r x ↦ Subtype.ext (by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
        show D (algebraMap k F r * x) = algebraMap k F r * D x
        rw [← Algebra.smul_def, ← Algebra.smul_def, D.map_smul]) }
    fun x y ↦ Subtype.ext (D.leibniz _ _)
  have hψ'' : IsFunctionField ψ' := ⟨hψ', hdiv⟩
  let _ : Algebra (ResidueField V ⊗[k] C.A) F' := ψ'.toRingHom.toAlgebra
  have : IsFractionRing (ResidueField V ⊗[k] C.A) F' := hψ''.isFractionRing
  have : IsScalarTower k (ResidueField V ⊗[k] C.A) F' := .of_algebraMap_eq fun r ↦
    ((ψ'.restrictScalars k).commutes r).symm
  have := C.isDomain (K := ResidueField V)
  let δ' := (baseDerivation (ResidueField V) E.D).fractionRing F'
  have hδ' (x) : δ' (ψ' x) = ψ' (baseDerivation _ E.D x) :=
    Derivation.fractionRing_algebraMap F' _ x
  have hunit (z : F) (hz : z ≠ 0) : ∃ (r : K) (u : 𝒱ˣ), z = algebraMap K F r * (u : 𝒱) := by
    obtain ⟨r, hr⟩ := hval z hz
    have hr0 : algebraMap K F r ≠ 0 := fun h ↦ by simp [h] at hr
    refine ⟨r⁻¹, ((𝒱.valuation_eq_one_iff ⟨_, (𝒱.valuation_le_one_iff _).1 hr.le⟩).2 hr).unit, ?_⟩
    rw [IsUnit.unit_spec, map_inv₀, inv_mul_cancel_left₀ hr0]
  refine ⟨𝒱, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, F', inferInstance, inferInstance, inferInstance, inferInstance,
    θ, δ, ψ', ρ, δ', hθ, fun x z hx ↦ ?_, hunit, fun y ↦ Subtype.ext (hDθ y), fun x ↦ ?_,
    hψ'', hρ, hρθ, hδ', fun z ↦ ?_⟩
  · obtain ⟨y, hy⟩ := (h𝒱 x).1 (hx ▸ z.2)
    exact ⟨y, hy, Subtype.ext ((congrArg ψ hy).trans hx)⟩
  · by_cases hx : x = 0
    · exact ⟨0, map_zero δ, by rw [hx]⟩
    obtain ⟨r, u, hru⟩ := hunit x fun h ↦ hx (Subtype.ext h)
    refine ⟨x * ↑u⁻¹, Subtype.ext ?_, u⁻¹, rfl⟩
    have h1 : ((x * ↑u⁻¹ : 𝒱) : F) = ψ (algebraMap K _ r) := by
      rw [ψ.commutes]
      show (x : F) * ((u⁻¹ : 𝒱ˣ) : 𝒱) = _
      rw [hru, mul_assoc, ← MulMemClass.coe_mul, Units.mul_inv, OneMemClass.coe_one, mul_one]
    refine (congrArg D h1).trans ((hDψ _).trans ?_)
    rw [Algebra.TensorProduct.algebraMap_apply, baseDerivation_tmul, E.D.map_one_eq_zero, tmul_zero,
      map_zero]
    rfl
  · obtain ⟨a, b, hb, hz⟩ := hfrac z
    have hc (y) : ρ (δ (θ y)) = δ' (ρ (θ y)) := by
      have h1 : δ (θ y) = θ (baseDerivation V E.D y) := Subtype.ext (hDθ y)
      rw [h1]
      refine (hρθ _).trans (((congrArg δ' (hρθ y)).trans ((hδ' _).trans (congrArg ψ' ?_))).symm)
      exact (AdjustedConnections.baseDerivation_map _ _ y).trans (one_mul _)
    have h1 := congrArg (fun x ↦ ρ (δ x)) hz
    have h2 := congrArg (fun x ↦ δ' (ρ x)) hz
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hc] at h1 h2
    exact mul_left_cancel₀ (hb.map ρ).ne_zero (add_right_cancel (h1.trans h2.symm))

end ClassicalLanglands.Picard.TwoChartCurve
