/-
The coefficients of the double braidings generate the small quantum group.
-/
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.ExtremalObjects
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.LoopTranslation
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.TorusCharacters

/-!
# The coefficients of the double braidings generate the small quantum group

For a factorisable braiding the double braidings with an object `V`, as elements of `End V ⊗ u_q`,
have coefficients which act as the generators of the small quantum group `u_q`: for a vector of
highest degree, as the elements `K_μ`, and for its image under `F_i` or the linear form after
`E_i`, as `F_i` and `E_i` up to these.

* `FurtherTheorems.PuncturedSurface.eq_top_of_legCoefficient_mem`: a subalgebra that contains them.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization

noncomputable section

namespace FurtherTheorems.PuncturedSurface

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} (V : FreeLusztigRep G ℂ q)

/-- The coefficient of an element of `End V ⊗ u_q` at a linear form on `End V`. -/
def legCoefficient (η : Module.Dual ℂ (Module.End ℂ V.obj.V)) :
    Module.End ℂ V.obj.V ⊗[ℂ] G.smallSubalgebra q →ₗ[ℂ] G.smallSubalgebra q :=
  (TensorProduct.lid ℂ (G.smallSubalgebra q)).toLinearMap ∘ₗ η.rTensor _

/-- The matrix coefficient of the endomorphisms at a vector and a linear form. -/
def endCoefficient (v : V.obj.V) (φ : Module.Dual ℂ V.obj.V) :
    Module.Dual ℂ (Module.End ℂ V.obj.V) :=
  φ ∘ₗ LinearMap.applyₗ v

/-- The action of a coefficient of `Ω` on an object. -/
theorem rho_legCoefficient (v : V.obj.V) (φ : Module.Dual ℂ V.obj.V)
    (Ω : Module.End ℂ V.obj.V ⊗[ℂ] G.smallSubalgebra q) (Z : FreeLusztigRep G ℂ q) (z : Z.obj.V) :
    Z.obj.ρ (legCoefficient V (endCoefficient V v φ) Ω) z =
      formFst Z φ (smallLeg V Z.obj.ρ Ω (v ⊗ₜ[ℂ] z)) := by
  induction Ω using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht =>
    rw [map_add, map_add, LinearMap.add_apply, map_add, ← hs, ← ht, Subalgebra.coe_add, map_add,
      LinearMap.add_apply]
  | tmul e u =>
    rw [smallLeg_tmul, formFst_tmul]
    change Z.obj.ρ ((φ (e v) • u : G.smallSubalgebra q) : RestrictedUq G.latticeDatum ℂ q) z = _
    rw [Subalgebra.coe_smul, map_smul, LinearMap.smul_apply]

variable {V} {D : RibbonDatum G ℂ q} {hq : G.IsFrobeniusOrder q} {hD : D.qRoot ^ orderOf q = 1}

/-- The double braiding with the vectors of highest degree. -/
theorem formFst_double_top {x y : Λ} (hx : IsTop V x) {v : V.obj.V} (hv : v ∈ V.obj.weight x)
    {φ : Module.Dual ℂ V.obj.V} (hφ : ∀ w ≠ x, ∀ u ∈ V.obj.weight w, φ u = 0)
    (Z : FreeLusztigRep G ℂ q) {z : Z.obj.V} (hz : z ∈ Z.obj.weight y) :
    formFst Z φ (rMatrix D V Z (rMatrixOp D V Z (v ⊗ₜ[ℂ] z))) =
      (((D.bicharacter x y ^ 2)⁻¹ : ℂˣ) : ℂ) • φ v • z := by
  rw [rMatrixOp_top D hx hv hz, map_smul, map_smul, formFst_rMatrix_top D hx hφ v hz, smul_smul,
    ← Units.val_mul, ← mul_inv, ← sq]

/-- The double braiding with the images of the vectors of highest degree under `F_i`. -/
theorem formFst_double_F_top (i : I) {x y : Λ} (hx : IsTop V x) {v : V.obj.V}
    (hv : v ∈ V.obj.weight x) {φ : Module.Dual ℂ V.obj.V}
    (hφ : ∀ w ≠ x, ∀ u ∈ V.obj.weight w, φ u = 0) (Z : FreeLusztigRep G ℂ q) {z : Z.obj.V}
    (hz : z ∈ Z.obj.weight y) :
    formFst Z φ (rMatrix D V Z (rMatrixOp D V Z (opF V i v ⊗ₜ[ℂ] z))) =
      (((D.bicharacter x y ^ 2)⁻¹ * kValue G q i y : ℂˣ) * (1 - kValue G q i x ^ 2) : ℂ) •
        φ v • opF Z i z := by
  have hF : opF Z i z ∈ Z.obj.weight (y - G.root i) := by
    have h := Z.obj.F_mem i 1 y z hz
    rwa [one_smul] at h
  have hF' : opF V i v ∈ V.obj.weight (x - G.root i) := by
    have h := V.obj.F_mem i 1 x v hv
    rwa [one_smul] at h
  have h0 : φ (opF V i v) = 0 :=
    hφ _ (fun h => root_ne_zero i (sub_eq_self.1 h)) _ hF'
  have hk : (kValue G q i x : ℂ) ≠ 0 := Units.ne_zero _
  rw [rMatrixOp_F_top D i hx hv hz, map_smul, map_smul, map_add, map_smul, map_add, map_smul,
    formFst_rMatrix_top D hx hφ _ hz, formFst_rMatrix_top D hx hφ _ hF, h0, zero_smul, smul_zero,
    zero_add, bicharacter_sub_root, smul_smul, smul_smul]
  congr 1
  simp only [mul_inv, inv_inv, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
  field_simp

/-- The double braiding with the vectors of highest degree, with the linear form after `E_i`. -/
theorem formFst_E_double_top (i : I) {x y : Λ} (hx : IsTop V x) {v : V.obj.V}
    (hv : v ∈ V.obj.weight x) {φ : Module.Dual ℂ V.obj.V}
    (hφ : ∀ w ≠ x, ∀ u ∈ V.obj.weight w, φ u = 0) (Z : FreeLusztigRep G ℂ q) {z : Z.obj.V}
    (hz : z ∈ Z.obj.weight y) :
    formFst Z (φ ∘ₗ opE V i) (rMatrix D V Z (rMatrixOp D V Z (v ⊗ₜ[ℂ] z))) =
      (((D.bicharacter x y ^ 2)⁻¹ : ℂˣ) * ((kValue G q i x : ℂ)⁻¹ - kValue G q i x) : ℂ) •
        φ v • opE Z i z := by
  have hE : opE V i v ∈ V.obj.weight (x + G.root i) := by
    have h := V.obj.E_mem i 1 x v hv
    rwa [one_smul] at h
  have h0 : φ (opE V i v) = 0 :=
    hφ _ (fun h => root_ne_zero i (add_eq_left.1 h)) _ hE
  rw [rMatrixOp_top D hx hv hz, map_smul, map_smul, formFst_E_rMatrix_top D i hx hφ v hz, h0,
    mul_zero, zero_smul, zero_add]
  simp only [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
  module

/-- A subalgebra of `u_q` that contains the coefficients of the double braidings, and with an
element all those of the same action on the objects, is all of `u_q`. -/
theorem eq_top_of_legCoefficient_mem
    (hf : ∀ x : Λ, (∀ y, D.bicharacter x y ^ 2 = 1) → ∃ z, x = orderOf q • z)
    {S : Subalgebra ℂ (G.smallSubalgebra q)}
    (hS : ∀ u u' : G.smallSubalgebra q,
      (∀ Z : FreeLusztigRep G ℂ q, Z.obj.ρ u = Z.obj.ρ u') → u ∈ S → u' ∈ S)
    (h : ∀ (V : FreeLusztigRep G ℂ q) (η : Module.Dual ℂ (Module.End ℂ V.obj.V)),
      legCoefficient V η (doubleLeg V D hq hD) ∈ S) : S = ⊤ := by
  have hmem : ∀ (u u' : G.smallSubalgebra q), u ∈ S →
      (∀ (Z : FreeLusztigRep G ℂ q) (y : Λ), ∀ z ∈ Z.obj.weight y, Z.obj.ρ u z = Z.obj.ρ u' z) →
      u' ∈ S := fun u u' hu hZ =>
    hS u u' (fun Z => Z.obj.linearMap_ext fun y z hz => hZ Z y z hz) hu
  have hval : ∀ {x : Λ} {i : I}, (∀ y, D.bicharacter x y ^ 2 = q ^ G.rootPairing i y) →
      (1 - kValue G q i x ^ 2 : ℂ) ≠ 0 := fun {x i} hb h0 => by
    refine kValue_root_ne_one hq i (Units.ext ?_)
    rw [kValue, ← hb, bicharacter_root, Units.val_pow_eq_pow_val, Units.val_one]
    exact (sub_eq_zero.1 h0).symm
  -- the elements `K_μ`
  have hK : ∀ (μ : Λ →+ ℤ) (hμ : RestrictedUq.K G.latticeDatum ℂ q μ ∈ G.smallSubalgebra q),
      (⟨_, hμ⟩ : G.smallSubalgebra q) ∈ S := by
    intro μ hμ
    obtain ⟨x, hx, hb⟩ := exists_dominant_bicharacter_sq_eq hq hD hf (-μ)
    obtain ⟨V, v, hV, hv, h0⟩ := exists_isTop G q hx
    obtain ⟨φ, hφ, h1⟩ := exists_form_eq_one hv h0
    refine hmem _ _ (h V (endCoefficient V v φ)) fun Z y z hz => ?_
    rw [rho_legCoefficient, smallLeg_doubleLeg, Module.End.mul_apply,
      formFst_double_top hV hv hφ Z hz, h1, one_smul, Z.obj.K_apply _ y z hz]
    congr 1
    rw [hb, ← zpow_neg, AddMonoidHom.neg_apply, neg_neg]
  -- the elements `F_i`
  have hF : ∀ (i : I) (hi : RestrictedUq.F G.latticeDatum ℂ q i 1 ∈ G.smallSubalgebra q),
      (⟨_, hi⟩ : G.smallSubalgebra q) ∈ S := by
    intro i hi
    obtain ⟨x, hx, hb⟩ := exists_dominant_bicharacter_sq_eq hq hD hf (G.rootPairing i)
    obtain ⟨V, v, hV, hv, h0⟩ := exists_isTop G q hx
    obtain ⟨φ, hφ, h1⟩ := exists_form_eq_one hv h0
    have hc : (1 - kValue G q i x ^ 2 : ℂ) ≠ 0 := hval hb
    refine hmem _ _ (S.smul_mem (h V (endCoefficient V (opF V i v) φ))
      (1 - kValue G q i x ^ 2 : ℂ)⁻¹) fun Z y z hz => ?_
    rw [Subalgebra.coe_smul, map_smul, LinearMap.smul_apply, rho_legCoefficient, smallLeg_doubleLeg,
      Module.End.mul_apply, formFst_double_F_top i hV hv hφ Z hz, h1, one_smul, hb]
    change _ • (((q ^ G.rootPairing i y)⁻¹ * q ^ G.rootPairing i y : ℂˣ) * _ : ℂ) • _ = _
    rw [inv_mul_cancel, Units.val_one, one_mul, smul_smul, inv_mul_cancel₀ hc, one_smul]
  -- the elements `E_i`
  have hE : ∀ (i : I) (hi : RestrictedUq.E G.latticeDatum ℂ q i 1 ∈ G.smallSubalgebra q),
      (⟨_, hi⟩ : G.smallSubalgebra q) ∈ S := by
    intro i hi
    obtain ⟨x, hx, hb⟩ := exists_dominant_bicharacter_sq_eq hq hD hf (G.rootPairing i)
    obtain ⟨V, v, hV, hv, h0⟩ := exists_isTop G q hx
    obtain ⟨φ, hφ, h1⟩ := exists_form_eq_one hv h0
    let k : G.smallSubalgebra q := ⟨_, Algebra.subset_adjoin (Or.inr ⟨G.latticeDatum.root i, rfl⟩)⟩
    let c : ℂ := kValue G q i (G.root i) * ((kValue G q i x : ℂ)⁻¹ - kValue G q i x)
    have hc : c ≠ 0 := by
      refine mul_ne_zero (Units.ne_zero _) fun h0 => hval hb ?_
      have hk : (kValue G q i x : ℂ) ≠ 0 := Units.ne_zero _
      have h2 := congrArg ((kValue G q i x : ℂ) * ·) h0
      simp only [mul_sub, mul_inv_cancel₀ hk, mul_zero] at h2
      rw [sq, h2]
    refine hmem _ _ (S.smul_mem (S.mul_mem (hK _ k.2) (h V (endCoefficient V v (φ ∘ₗ opE V i))))
      c⁻¹) fun Z y z hz => ?_
    have hz' : opE Z i z ∈ Z.obj.weight (y + G.root i) := by
      have h := Z.obj.E_mem i 1 y z hz
      rwa [one_smul] at h
    rw [Subalgebra.coe_smul, map_smul, LinearMap.smul_apply, Subalgebra.coe_mul, map_mul,
      Module.End.mul_apply, rho_legCoefficient, smallLeg_doubleLeg,
      Module.End.mul_apply, formFst_E_double_top i hV hv hφ Z hz, h1, one_smul, hb, map_smul,
      K_root_apply i hz', smul_smul, smul_smul]
    refine (congrArg (· • opE Z i z) ?_).trans (one_smul ℂ _)
    rw [← inv_mul_cancel₀ hc]
    have hk : kValue G q i (y + G.root i) = q ^ G.rootPairing i y * kValue G q i (G.root i) := by
      rw [kValue, map_add, zpow_add, kValue]
    rw [hk, Units.val_mul, mul_assoc]
    congr 1
    have h3 : (((q ^ G.rootPairing i y)⁻¹ : ℂˣ) : ℂ) * (q ^ G.rootPairing i y : ℂˣ) = 1 :=
      Units.inv_mul _
    linear_combination c * h3
  have hle : G.smallSubalgebra q ≤ S.map (G.smallSubalgebra q).val := by
    refine Algebra.adjoin_le ?_
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩)
    · exact ⟨_, hE i (Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩))), rfl⟩
    · exact ⟨_, hF i (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))), rfl⟩
    · exact ⟨_, hK μ (Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)), rfl⟩
  refine eq_top_iff.2 fun u _ => ?_
  obtain ⟨u', hu', h'⟩ := hle u.2
  rwa [← Subtype.ext h']

end FurtherTheorems.PuncturedSurface

end
