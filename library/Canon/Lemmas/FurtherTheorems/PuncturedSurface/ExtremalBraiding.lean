/-
The braiding with an extremal vector.
-/
import Canon.Lemmas.ChainFactorization.CharacterVariety.RMatrixFamily
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.MapExists
import Canon.Lemmas.QuantumGroup.RestrictedBraidingField

/-!
# The braiding with an extremal vector

The R-matrix multiplies a tensor of degrees `x`, `y` by `q^(-B (x, y))`, up to tensors with the
first factor of lower and the second of higher degree.  So it is known on the vectors and the
linear forms of an extremal degree, and from these on the next degrees, as the exchange after the
R-matrix is a morphism.

* `FurtherTheorems.PuncturedSurface.map_rMatrix_tmul`: maps that do not see the other degrees.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization

noncomputable section

namespace FurtherTheorems.PuncturedSurface

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {V Z : FreeLusztigRep G ℂ q}

/-- A map that does not see the lower degrees of the first factor with the higher ones of the
second does not see the quasi-R-matrix. -/
theorem map_quasiOperator_tmul {M : Type*} [AddCommGroup M] [Module ℂ M]
    (L : V.obj.V ⊗[ℂ] Z.obj.V →ₗ[ℂ] M) {x y : Λ} {v : V.obj.V} {z : Z.obj.V}
    (hv : v ∈ V.obj.weight x) (hz : z ∈ Z.obj.weight y)
    (hL : ∀ ν : I →₀ ℤ, 0 ≤ ν → ν ≠ 0 →
      ∀ a ∈ V.obj.weight (x - Finsupp.linearCombination ℤ G.root ν),
      ∀ b ∈ Z.obj.weight (y + Finsupp.linearCombination ℤ G.root ν), L (a ⊗ₜ[ℂ] b) = 0) :
    L (quasiOperator V Z (v ⊗ₜ[ℂ] z)) = L (v ⊗ₜ[ℂ] z) := by
  classical
  have hΘ := isQuasiRMatrix_quasiFamily (G := G) (k := ℂ) (q := q)
  have hfin := finite_setOf_legAction_ne_zero V Z
  let S := insert 0 hfin.toFinset
  have hS : quasiOperator V Z = ∑ ν ∈ S, legAction V.obj Z.obj (quasiFamily G q ν) :=
    finsum_eq_sum_of_support_subset _ fun ν hν =>
      Finset.mem_coe.2 (Finset.mem_insert_of_mem (hfin.mem_toFinset.2 hν))
  rw [hS, LinearMap.sum_apply, map_sum, Finset.sum_eq_single (0 : I →₀ ℤ)]
  · rw [hΘ.zero, map_one, Module.End.one_apply]
  · intro ν _ hν
    by_cases hpos : 0 ≤ ν
    · obtain ⟨n, a, b, ha, hb, h⟩ := exists_legAction_tmul V.obj Z.obj ν hv hz
      rw [h, map_sum]
      exact Finset.sum_eq_zero fun s _ => hL ν hpos hν _ (ha s) _ (hb s)
    · rw [hΘ.eq_zero hpos, map_zero, LinearMap.zero_apply, map_zero]
  · exact fun h => absurd (Finset.mem_insert_self _ _) h

variable (D : RibbonDatum G ℂ q)

/-- A map that does not see the lower degrees of the first factor with the higher ones of the
second sees the R-matrix as `q^(-B)`. -/
theorem map_rMatrix_tmul {M : Type*} [AddCommGroup M] [Module ℂ M]
    (L : V.obj.V ⊗[ℂ] Z.obj.V →ₗ[ℂ] M) {x y : Λ} {v : V.obj.V} {z : Z.obj.V}
    (hv : v ∈ V.obj.weight x) (hz : z ∈ Z.obj.weight y)
    (hL : ∀ ν : I →₀ ℤ, 0 ≤ ν → ν ≠ 0 →
      ∀ a ∈ V.obj.weight (x - Finsupp.linearCombination ℤ G.root ν),
      ∀ b ∈ Z.obj.weight (y + Finsupp.linearCombination ℤ G.root ν), L (a ⊗ₜ[ℂ] b) = 0) :
    L (rMatrix D V Z (v ⊗ₜ[ℂ] z)) = (((D.bicharacter x y)⁻¹ : ℂˣ) : ℂ) • L (v ⊗ₜ[ℂ] z) := by
  rw [rMatrix, Module.End.mul_apply, diagonalOperator_tmul _ V Z hv hz, map_smul, map_smul,
    map_quasiOperator_tmul L hv hz hL]

variable (V) in
/-- The action of `E_i`. -/
abbrev opE (i : I) : Module.End ℂ V.obj.V :=
  V.obj.ρ (RestrictedUq.E G.latticeDatum ℂ q i 1)

variable (V) in
/-- The action of `F_i`. -/
abbrev opF (i : I) : Module.End ℂ V.obj.V :=
  V.obj.ρ (RestrictedUq.F G.latticeDatum ℂ q i 1)

variable (G q) in
/-- The eigenvalue of `K_i` on the vectors of degree `x`. -/
def kValue (i : I) (x : Λ) : ℂˣ :=
  q ^ G.rootPairing i x

/-- `K_i` acts on the weight `y` by `q_i ^ ⟨y, α_i^∨⟩`. -/
theorem K_root_apply (i : I) {y : Λ} {z : Z.obj.V} (hz : z ∈ Z.obj.weight y) :
    Z.obj.ρ (RestrictedUq.K G.latticeDatum ℂ q (G.latticeDatum.root i)) z =
      (kValue G q i y : ℂ) • z := by
  rw [Z.obj.K_apply _ y z hz, G.latticeDatum_root]
  rfl

/-- The inverse of `K_i` acts on the weight `y` by `q_i ^ (-⟨y, α_i^∨⟩)`. -/
theorem K_neg_root_apply (i : I) {y : Λ} {z : Z.obj.V} (hz : z ∈ Z.obj.weight y) :
    Z.obj.ρ (RestrictedUq.K G.latticeDatum ℂ q (-G.latticeDatum.root i)) z =
      (((kValue G q i y)⁻¹ : ℂˣ) : ℂ) • z := by
  rw [Z.obj.K_apply _ y z hz, G.latticeDatum_root, AddMonoidHom.neg_apply, zpow_neg]
  rfl

/-- The exchange after the R-matrix commutes with the quantum group. -/
theorem tensorRep_comm_rMatrix (a : RestrictedUq G.latticeDatum ℂ q) (t : V.obj.V ⊗[ℂ] Z.obj.V) :
    Hopf.tensorRep Z.obj.ρ V.obj.ρ a (TensorProduct.comm ℂ V.obj.V Z.obj.V (rMatrix D V Z t)) =
      TensorProduct.comm ℂ V.obj.V Z.obj.V
        (rMatrix D V Z (Hopf.tensorRep V.obj.ρ Z.obj.ρ a t)) := by
  obtain ⟨c, hc⟩ := exists_braiding D V Z
  have h := LinearMap.congr_fun (c.hom.2.1 a) t
  rw [hc] at h
  rw [← restrictedTensorRep_eq, ← restrictedTensorRep_eq]
  exact h.symm

/-- The exchange after the R-matrix commutes with `E_i`. -/
theorem E_comm_rMatrix (i : I) {y : Λ} (v : V.obj.V) {z : Z.obj.V} (hz : z ∈ Z.obj.weight y) :
    Hopf.tensorRep Z.obj.ρ V.obj.ρ (RestrictedUq.E G.latticeDatum ℂ q i 1)
        (TensorProduct.comm ℂ V.obj.V Z.obj.V (rMatrix D V Z (v ⊗ₜ[ℂ] z))) =
      TensorProduct.comm ℂ V.obj.V Z.obj.V
        ((kValue G q i y : ℂ) • rMatrix D V Z (opE V i v ⊗ₜ[ℂ] z) +
          rMatrix D V Z (v ⊗ₜ[ℂ] opE Z i z)) := by
  rw [tensorRep_comm_rMatrix, RestrictedUq.tensorRep_E_one_tmul, K_root_apply i hz,
    TensorProduct.tmul_smul, map_add (rMatrix D V Z), map_smul]

/-- The exchange after the R-matrix commutes with `F_i`. -/
theorem F_comm_rMatrix (i : I) {x : Λ} {v : V.obj.V} (hv : v ∈ V.obj.weight x) (z : Z.obj.V) :
    Hopf.tensorRep Z.obj.ρ V.obj.ρ (RestrictedUq.F G.latticeDatum ℂ q i 1)
        (TensorProduct.comm ℂ V.obj.V Z.obj.V (rMatrix D V Z (v ⊗ₜ[ℂ] z))) =
      TensorProduct.comm ℂ V.obj.V Z.obj.V (rMatrix D V Z (opF V i v ⊗ₜ[ℂ] z) +
        (((kValue G q i x)⁻¹ : ℂˣ) : ℂ) • rMatrix D V Z (v ⊗ₜ[ℂ] opF Z i z)) := by
  rw [tensorRep_comm_rMatrix, RestrictedUq.tensorRep_F_one_tmul, K_neg_root_apply i hv,
    ← TensorProduct.smul_tmul', map_add (rMatrix D V Z), map_smul]

/-- `q^B` at a simple root. -/
theorem bicharacter_root (x : Λ) (i : I) : D.bicharacter x (G.root i) = kValue G q i x := by
  have h := (bicharacter_linearCombination D x (Finsupp.single i 1)).1
  rw [Finsupp.linearCombination_single, one_smul] at h
  rw [h, kValue]
  congr 1
  rw [Uq.rootSum, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, one_smul]
  rfl

/-- The bicharacter of the braiding is symmetric. -/
theorem bicharacter_symm (x y : Λ) : D.bicharacter x y = D.bicharacter y x := by
  rw [RibbonDatum.bicharacter, RibbonDatum.bicharacter, D.form_symm]

/-- The bicharacter at a weight raised by a root. -/
theorem bicharacter_add_root (x y : Λ) (i : I) :
    D.bicharacter x (y + G.root i) = D.bicharacter x y * kValue G q i x := by
  rw [(bicharacter_add D x y (G.root i)).2, bicharacter_root]

/-- The bicharacter at a weight lowered by a root. -/
theorem bicharacter_sub_root (x y : Λ) (i : I) :
    D.bicharacter x (y - G.root i) = D.bicharacter x y * (kValue G q i x)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, ← bicharacter_add_root, sub_add_cancel]

variable (V) in
/-- The object `V` has no degrees above `x`. -/
def IsTop (x : Λ) : Prop :=
  ∀ ν : I →₀ ℤ, 0 ≤ ν → ν ≠ 0 → V.obj.weight (x + Finsupp.linearCombination ℤ G.root ν) = ⊥

variable (V) in
/-- The object `V` has no degrees below `x`. -/
def IsBottom (x : Λ) : Prop :=
  ∀ ν : I →₀ ℤ, 0 ≤ ν → ν ≠ 0 → V.obj.weight (x - Finsupp.linearCombination ℤ G.root ν) = ⊥

/-- `R₂₁` on a vector of highest degree. -/
theorem rMatrixOp_top {x y : Λ} (hx : IsTop V x) {v : V.obj.V} (hv : v ∈ V.obj.weight x)
    {z : Z.obj.V} (hz : z ∈ Z.obj.weight y) :
    rMatrixOp D V Z (v ⊗ₜ[ℂ] z) = (((D.bicharacter x y)⁻¹ : ℂˣ) : ℂ) • (v ⊗ₜ[ℂ] z) := by
  have h := map_rMatrix_tmul D LinearMap.id hz hv fun ν h0 hν a _ b hb => by
    rw [hx ν h0 hν, Submodule.mem_bot] at hb
    rw [hb, TensorProduct.tmul_zero, map_zero]
  rw [LinearMap.id_apply, LinearMap.id_apply, bicharacter_symm] at h
  change TensorProduct.comm ℂ Z.obj.V V.obj.V (rMatrix D Z V (z ⊗ₜ[ℂ] v)) = _
  rw [h, map_smul, TensorProduct.comm_tmul]

/-- `R₂₁` on the image of a vector of highest degree under `F_i`. -/
theorem rMatrixOp_F_top (i : I) {x y : Λ} (hx : IsTop V x) {v : V.obj.V}
    (hv : v ∈ V.obj.weight x) {z : Z.obj.V} (hz : z ∈ Z.obj.weight y) :
    rMatrixOp D V Z (opF V i v ⊗ₜ[ℂ] z) =
      ((D.bicharacter x y)⁻¹ * kValue G q i y : ℂ) • (opF V i v ⊗ₜ[ℂ] z +
        ((kValue G q i x)⁻¹ - kValue G q i x : ℂ) • (v ⊗ₜ[ℂ] opF Z i z)) := by
  have h := F_comm_rMatrix D i hz v
  have hF : opF Z i z ∈ Z.obj.weight (y - G.root i) := by
    have h := Z.obj.F_mem i 1 y z hz
    rwa [one_smul] at h
  have h1 : TensorProduct.comm ℂ Z.obj.V V.obj.V (rMatrix D Z V (z ⊗ₜ[ℂ] v)) =
      (((D.bicharacter x y)⁻¹ : ℂˣ) : ℂ) • (v ⊗ₜ[ℂ] z) := rMatrixOp_top D hx hv hz
  have h2 : TensorProduct.comm ℂ Z.obj.V V.obj.V (rMatrix D Z V (opF Z i z ⊗ₜ[ℂ] v)) =
      (((D.bicharacter x (y - G.root i))⁻¹ : ℂˣ) : ℂ) • (v ⊗ₜ[ℂ] opF Z i z) :=
    rMatrixOp_top D hx hv hF
  rw [h1, map_add, map_smul, map_smul, h2, RestrictedUq.tensorRep_F_one_tmul, K_neg_root_apply i hv,
    bicharacter_sub_root] at h
  change _ = _ + _ • rMatrixOp D V Z (opF V i v ⊗ₜ[ℂ] z) at h
  have hk : (kValue G q i y : ℂ) * (((kValue G q i y)⁻¹ : ℂˣ) : ℂ) = 1 := Units.mul_inv _
  rw [← one_smul ℂ (rMatrixOp D V Z (opF V i v ⊗ₜ[ℂ] z)), ← hk, mul_smul, ← sub_eq_iff_eq_add'.2 h]
  simp only [mul_inv, inv_inv, Units.val_mul, Units.val_inv_eq_inv_val, ← TensorProduct.smul_tmul']
  module

/-- The R-matrix on a vector of lowest degree. -/
theorem rMatrix_bottom {x y : Λ} (hx : IsBottom V x) {v : V.obj.V} (hv : v ∈ V.obj.weight x)
    {z : Z.obj.V} (hz : z ∈ Z.obj.weight y) :
    rMatrix D V Z (v ⊗ₜ[ℂ] z) = (((D.bicharacter x y)⁻¹ : ℂˣ) : ℂ) • (v ⊗ₜ[ℂ] z) :=
  map_rMatrix_tmul D LinearMap.id hv hz fun ν h0 hν a ha b _ => by
    rw [hx ν h0 hν, Submodule.mem_bot] at ha
    rw [ha, TensorProduct.zero_tmul, map_zero]

/-- The R-matrix on the image of a vector of lowest degree under `E_i`. -/
theorem rMatrix_E_bottom (i : I) {x y : Λ} (hx : IsBottom V x) {v : V.obj.V}
    (hv : v ∈ V.obj.weight x) {z : Z.obj.V} (hz : z ∈ Z.obj.weight y) :
    (kValue G q i y : ℂ) • rMatrix D V Z (opE V i v ⊗ₜ[ℂ] z) =
      (((D.bicharacter x y)⁻¹ : ℂˣ) : ℂ) • (opE V i v ⊗ₜ[ℂ] z +
        ((kValue G q i x : ℂ) - ((kValue G q i x)⁻¹ : ℂˣ)) • (v ⊗ₜ[ℂ] opE Z i z)) := by
  have hE : opE Z i z ∈ Z.obj.weight (y + G.root i) := by
    have h := Z.obj.E_mem i 1 y z hz
    rwa [one_smul] at h
  have h := congrArg (TensorProduct.comm ℂ V.obj.V Z.obj.V).symm (E_comm_rMatrix D i v hz)
  rw [LinearEquiv.symm_apply_apply, rMatrix_bottom D hx hv hz, rMatrix_bottom D hx hv hE, map_smul,
    map_smul, map_smul, TensorProduct.comm_tmul, RestrictedUq.tensorRep_E_one_tmul, map_add,
    K_root_apply i hv, TensorProduct.comm_symm_tmul, TensorProduct.comm_symm_tmul,
    bicharacter_add_root] at h
  rw [← sub_eq_iff_eq_add.2 h]
  simp only [mul_inv, Units.val_mul, ← TensorProduct.smul_tmul']
  module

/-- The contraction of the first factor with a linear form. -/
def formFst (Z : FreeLusztigRep G ℂ q) (φ : Module.Dual ℂ V.obj.V) :
    V.obj.V ⊗[ℂ] Z.obj.V →ₗ[ℂ] Z.obj.V :=
  (TensorProduct.lid ℂ Z.obj.V).toLinearMap ∘ₗ φ.rTensor Z.obj.V

/-- The value on a pure tensor. -/
@[simp]
theorem formFst_tmul (φ : Module.Dual ℂ V.obj.V) (v : V.obj.V) (z : Z.obj.V) :
    formFst Z φ (v ⊗ₜ[ℂ] z) = φ v • z :=
  rfl

/-- A linear form of highest degree after the R-matrix. -/
theorem formFst_rMatrix_top {x y : Λ} (hx : IsTop V x) {φ : Module.Dual ℂ V.obj.V}
    (hφ : ∀ w ≠ x, ∀ v ∈ V.obj.weight w, φ v = 0) (v : V.obj.V) {z : Z.obj.V}
    (hz : z ∈ Z.obj.weight y) :
    formFst Z φ (rMatrix D V Z (v ⊗ₜ[ℂ] z)) =
      (((D.bicharacter x y)⁻¹ : ℂˣ) : ℂ) • φ v • z := by
  refine LinearMap.congr_fun (V.obj.linearMap_ext
    (f := formFst Z φ ∘ₗ rMatrix D V Z ∘ₗ (TensorProduct.mk ℂ _ _).flip z)
    (g := (((D.bicharacter x y)⁻¹ : ℂˣ) : ℂ) • LinearMap.smulRight φ z) fun w v hv => ?_) v
  change formFst Z φ (rMatrix D V Z (v ⊗ₜ[ℂ] z)) = (((D.bicharacter x y)⁻¹ : ℂˣ) : ℂ) • φ v • z
  by_cases hw : ∃ ν : I →₀ ℤ, 0 ≤ ν ∧ ν ≠ 0 ∧ w = x + Finsupp.linearCombination ℤ G.root ν
  · obtain ⟨ν, h0, hν, rfl⟩ := hw
    rw [hx ν h0 hν, Submodule.mem_bot] at hv
    rw [hv, TensorProduct.zero_tmul, map_zero, map_zero, map_zero, zero_smul, smul_zero]
  · rw [map_rMatrix_tmul D (formFst Z φ) hv hz fun ν h0 hν a ha b _ => ?_, formFst_tmul]
    · by_cases h : w = x
      · rw [h]
      · rw [hφ w h v hv, zero_smul, smul_zero, smul_zero]
    · rw [formFst_tmul, hφ _ (fun e => hw ⟨ν, h0, hν, sub_eq_iff_eq_add.1 e⟩) a ha, zero_smul]

/-- A linear form of lowest degree after `R₂₁`. -/
theorem formFst_rMatrixOp_bottom {x y : Λ} (hx : IsBottom V x) {φ : Module.Dual ℂ V.obj.V}
    (hφ : ∀ w ≠ x, ∀ v ∈ V.obj.weight w, φ v = 0) (v : V.obj.V) {z : Z.obj.V}
    (hz : z ∈ Z.obj.weight y) :
    formFst Z φ (rMatrixOp D V Z (v ⊗ₜ[ℂ] z)) =
      (((D.bicharacter x y)⁻¹ : ℂˣ) : ℂ) • φ v • z := by
  let L : Z.obj.V ⊗[ℂ] V.obj.V →ₗ[ℂ] Z.obj.V :=
    formFst Z φ ∘ₗ (TensorProduct.comm ℂ Z.obj.V V.obj.V).toLinearMap
  refine LinearMap.congr_fun (V.obj.linearMap_ext
    (f := L ∘ₗ rMatrix D Z V ∘ₗ TensorProduct.mk ℂ _ _ z)
    (g := (((D.bicharacter x y)⁻¹ : ℂˣ) : ℂ) • LinearMap.smulRight φ z) fun w v hv => ?_) v
  change L (rMatrix D Z V (z ⊗ₜ[ℂ] v)) = (((D.bicharacter x y)⁻¹ : ℂˣ) : ℂ) • φ v • z
  by_cases hw : ∃ ν : I →₀ ℤ, 0 ≤ ν ∧ ν ≠ 0 ∧ w = x - Finsupp.linearCombination ℤ G.root ν
  · obtain ⟨ν, h0, hν, rfl⟩ := hw
    rw [hx ν h0 hν, Submodule.mem_bot] at hv
    rw [hv, TensorProduct.tmul_zero, map_zero, map_zero, map_zero, zero_smul, smul_zero]
  · rw [map_rMatrix_tmul D L hz hv fun ν h0 hν a _ b hb => ?_]
    · change _ • φ v • z = _
      by_cases h : w = x
      · rw [h, bicharacter_symm]
      · rw [hφ w h v hv, zero_smul, smul_zero, smul_zero]
    · change φ b • a = 0
      rw [hφ _ (fun e => hw ⟨ν, h0, hν, eq_sub_iff_add_eq.2 e⟩) b hb, zero_smul]

/-- The contraction of the second factor with a linear form of degree `x` after `E_i`. -/
theorem formFst_E (i : I) {x : Λ} {φ : Module.Dual ℂ V.obj.V}
    (hφ : ∀ w ≠ x, ∀ v ∈ V.obj.weight w, φ v = 0) (t : V.obj.V ⊗[ℂ] Z.obj.V) :
    formFst Z (φ ∘ₗ opE V i) t =
      formFst Z φ ((TensorProduct.comm ℂ V.obj.V Z.obj.V).symm (Hopf.tensorRep Z.obj.ρ V.obj.ρ
        (RestrictedUq.E G.latticeDatum ℂ q i 1) (TensorProduct.comm ℂ V.obj.V Z.obj.V t))) -
        (kValue G q i x : ℂ) • opE Z i (formFst Z φ t) := by
  have hK : φ ∘ₗ V.obj.ρ (RestrictedUq.K G.latticeDatum ℂ q (G.latticeDatum.root i)) =
      (kValue G q i x : ℂ) • φ := V.obj.linearMap_ext fun w v hv => by
    rw [LinearMap.comp_apply, K_root_apply i hv, map_smul, LinearMap.smul_apply]
    by_cases h : w = x
    · rw [h]
    · rw [hφ w h v hv, smul_zero, smul_zero]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht =>
    simp only [map_add, hs, ht, smul_add]
    abel
  | tmul v z =>
    have h := LinearMap.congr_fun hK v
    rw [LinearMap.comp_apply, LinearMap.smul_apply] at h
    rw [TensorProduct.comm_tmul, RestrictedUq.tensorRep_E_one_tmul, map_add, map_add,
      TensorProduct.comm_symm_tmul, TensorProduct.comm_symm_tmul, formFst_tmul, formFst_tmul,
      formFst_tmul, formFst_tmul, h, map_smul, smul_smul, smul_eq_mul, add_sub_cancel_left]
    rfl

/-- The contraction of the first factor with a linear form of degree `x` after `F_i`. -/
theorem formFst_F (i : I) {x : Λ} {φ : Module.Dual ℂ V.obj.V}
    (hφ : ∀ w ≠ x, ∀ v ∈ V.obj.weight w, φ v = 0) (t : V.obj.V ⊗[ℂ] Z.obj.V) :
    formFst Z (φ ∘ₗ opF V i) t =
      formFst Z φ (Hopf.tensorRep V.obj.ρ Z.obj.ρ (RestrictedUq.F G.latticeDatum ℂ q i 1) t) -
        (((kValue G q i x)⁻¹ : ℂˣ) : ℂ) • opF Z i (formFst Z φ t) := by
  have hK : φ ∘ₗ V.obj.ρ (RestrictedUq.K G.latticeDatum ℂ q (-G.latticeDatum.root i)) =
      (((kValue G q i x)⁻¹ : ℂˣ) : ℂ) • φ := V.obj.linearMap_ext fun w v hv => by
    rw [LinearMap.comp_apply, K_neg_root_apply i hv, map_smul, LinearMap.smul_apply]
    by_cases h : w = x
    · rw [h]
    · rw [hφ w h v hv, smul_zero, smul_zero]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht =>
    simp only [map_add, hs, ht, smul_add]
    abel
  | tmul v z =>
    have h := LinearMap.congr_fun hK v
    rw [LinearMap.comp_apply, LinearMap.smul_apply] at h
    rw [RestrictedUq.tensorRep_F_one_tmul, map_add, formFst_tmul, formFst_tmul, formFst_tmul,
      formFst_tmul, h, map_smul, smul_smul, smul_eq_mul, add_sub_cancel_right]
    rfl

/-- A linear form of highest degree after `E_i` and the R-matrix. -/
theorem formFst_E_rMatrix_top (i : I) {x y : Λ} (hx : IsTop V x) {φ : Module.Dual ℂ V.obj.V}
    (hφ : ∀ w ≠ x, ∀ v ∈ V.obj.weight w, φ v = 0) (v : V.obj.V) {z : Z.obj.V}
    (hz : z ∈ Z.obj.weight y) :
    formFst Z (φ ∘ₗ opE V i) (rMatrix D V Z (v ⊗ₜ[ℂ] z)) =
      (((D.bicharacter x y)⁻¹ : ℂˣ) : ℂ) • (((kValue G q i y : ℂ) * φ (opE V i v)) • z +
        (((kValue G q i x)⁻¹ : ℂˣ) - (kValue G q i x : ℂ)) • φ v • opE Z i z) := by
  have hE : opE Z i z ∈ Z.obj.weight (y + G.root i) := by
    have h := Z.obj.E_mem i 1 y z hz
    rwa [one_smul] at h
  rw [formFst_E i hφ, E_comm_rMatrix D i v hz, LinearEquiv.symm_apply_apply, map_add, map_smul,
    formFst_rMatrix_top D hx hφ _ hz, formFst_rMatrix_top D hx hφ _ hz,
    formFst_rMatrix_top D hx hφ _ hE, map_smul, map_smul, bicharacter_add_root]
  simp only [mul_inv, Units.val_mul]
  module

/-- A linear form of lowest degree after `F_i` and `R₂₁`. -/
theorem formFst_F_rMatrixOp_bottom (i : I) {x y : Λ} (hx : IsBottom V x)
    {φ : Module.Dual ℂ V.obj.V} (hφ : ∀ w ≠ x, ∀ v ∈ V.obj.weight w, φ v = 0) (v : V.obj.V)
    {z : Z.obj.V} (hz : z ∈ Z.obj.weight y) :
    formFst Z (φ ∘ₗ opF V i) (rMatrixOp D V Z (v ⊗ₜ[ℂ] z)) =
      (((D.bicharacter x y)⁻¹ : ℂˣ) : ℂ) •
        (((((kValue G q i y)⁻¹ : ℂˣ) : ℂ) * φ (opF V i v)) • z +
          ((kValue G q i x : ℂ) - ((kValue G q i x)⁻¹ : ℂˣ)) • φ v • opF Z i z) := by
  have hF : opF Z i z ∈ Z.obj.weight (y - G.root i) := by
    have h := Z.obj.F_mem i 1 y z hz
    rwa [one_smul] at h
  have h1 : Hopf.tensorRep V.obj.ρ Z.obj.ρ (RestrictedUq.F G.latticeDatum ℂ q i 1)
      (rMatrixOp D V Z (v ⊗ₜ[ℂ] z)) = rMatrixOp D V Z (v ⊗ₜ[ℂ] opF Z i z) +
        (((kValue G q i y)⁻¹ : ℂˣ) : ℂ) • rMatrixOp D V Z (opF V i v ⊗ₜ[ℂ] z) := by
    refine (F_comm_rMatrix D i hz v).trans ?_
    rw [map_add, map_smul]
    rfl
  rw [formFst_F i hφ, h1, map_add, map_smul, formFst_rMatrixOp_bottom D hx hφ _ hz,
    formFst_rMatrixOp_bottom D hx hφ _ hz, formFst_rMatrixOp_bottom D hx hφ _ hF, map_smul,
    map_smul, bicharacter_sub_root]
  simp only [mul_inv, inv_inv, Units.val_mul]
  module

end FurtherTheorems.PuncturedSurface

end
