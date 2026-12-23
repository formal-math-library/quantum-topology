/-
The coefficient of the matrix of the boundary at the vectors of lowest degree.
-/
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.BraidedAction
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.ExtremalObjects
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.TorusCharacters

/-!
# The lowest coefficient of the matrix of the boundary

Let `M` be the matrix of the boundary on an object `V` with a vector `v` of lowest degree, and `φ`
the linear form of this degree with `φ v = 1`.  The coefficient `φ (M v)` commutes with the moduli
algebra up to the torus of the small quantum group `u_q`.  An ideal modulo which it is invertible
for all `V` is stable under `u_q`.

-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open FurtherTheory.CharacterVariety (weightSpan iSup_weightSpan_moduliAlgebra)

noncomputable section

namespace FurtherTheorems.PuncturedSurface

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}

/-- Linear maps on the moduli algebra are equal when they are on the images of the objects. -/
theorem moduliAlgebra_ext {M : Type*} [AddCommGroup M] [Module ℂ M]
    {L L' : moduliAlgebra D g →ₗ[ℂ] M}
    (h : ∀ (Z : FreeLusztigRep G ℂ q) (f : Z.obj.V →ₗ[ℂ] moduliAlgebra D g),
      (∀ a z, f (Z.obj.ρ a z) = (moduliAlgebra.action D g).act a (f z)) →
        ∀ (y : Λ), ∀ z ∈ Z.obj.weight y, L (f z) = L' (f z)) : L = L' := by
  refine LinearMap.ext fun a => ?_
  have ha : a ∈ ⨆ x, weightSpan (moduliAlgebra.action D g) x :=
    (iSup_weightSpan_moduliAlgebra D g).ge Submodule.mem_top
  suffices e : ⨆ x, weightSpan (moduliAlgebra.action D g) x ≤ LinearMap.eqLocus L L' from e ha
  refine iSup_le fun x => Submodule.span_le.2 ?_
  rintro _ ⟨-, Z, f, hf, z, hz, rfl⟩
  exact h Z f hf x z hz

variable {V Z : FreeLusztigRep G ℂ q}

/-- The inverse of the R-matrix on a vector of lowest degree. -/
theorem rMatrixInv_bottom {x y : Λ} (hx : IsBottom V x) {v : V.obj.V} (hv : v ∈ V.obj.weight x)
    {z : Z.obj.V} (hz : z ∈ Z.obj.weight y) :
    rMatrixInv D V Z (v ⊗ₜ[ℂ] z) = (D.bicharacter x y : ℂ) • (v ⊗ₜ[ℂ] z) := by
  have h := congrArg (rMatrixInv D V Z) (rMatrix_bottom D hx hv hz)
  rw [← Module.End.mul_apply, rMatrixInv_mul_rMatrix, Module.End.one_apply, map_smul] at h
  have h1 := congrArg ((D.bicharacter x y : ℂ) • ·) h
  simp only [smul_smul, Units.mul_inv, one_smul] at h1
  exact h1.symm

/-- The inverse of the R-matrix on the image of a vector of lowest degree under `E_i`. -/
theorem rMatrixInv_E_bottom (i : I) {x y : Λ} (hx : IsBottom V x) {v : V.obj.V}
    (hv : v ∈ V.obj.weight x) {z : Z.obj.V} (hz : z ∈ Z.obj.weight y) :
    rMatrixInv D V Z (opE V i v ⊗ₜ[ℂ] z) =
      (D.bicharacter x y * kValue G q i y : ℂ) • (opE V i v ⊗ₜ[ℂ] z) -
        ((kValue G q i x ^ 2 - 1) * D.bicharacter x y : ℂ) • (v ⊗ₜ[ℂ] opE Z i z) := by
  have hE : opE Z i z ∈ Z.obj.weight (y + G.root i) := by
    have h := Z.obj.E_mem i 1 y z hz
    rwa [one_smul] at h
  have h := congrArg (rMatrixInv D V Z) (rMatrix_E_bottom D i hx hv hz)
  rw [map_smul, ← Module.End.mul_apply, rMatrixInv_mul_rMatrix, Module.End.one_apply, map_smul,
    map_add, map_smul, rMatrixInv_bottom hx hv hE, bicharacter_add_root] at h
  have hb : (D.bicharacter x y : ℂ) ≠ 0 := Units.ne_zero _
  have hk : (kValue G q i x : ℂ) ≠ 0 := Units.ne_zero _
  have h1 := congrArg ((D.bicharacter x y : ℂ) • ·) h
  simp only [smul_smul, Units.mul_inv, one_smul] at h1
  rw [h1]
  simp only [Units.val_mul, Units.val_inv_eq_inv_val]
  rw [add_sub_assoc, left_eq_add, sub_eq_zero]
  congr 1
  field_simp

section Action

variable (D g) in
/-- The action of the quantum group on the moduli algebra. -/
abbrev surfaceAct : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] Module.End ℂ (moduliAlgebra D g) :=
  (moduliAlgebra.action D g).act

variable (hq : G.IsFrobeniusOrder q) (hD : D.qRoot ^ orderOf q = 1)

/-- The braiding of the images of the vectors of an object. -/
theorem applyMatrix_braidHom_map (b : Bool) {f : Z.obj.V →ₗ[ℂ] moduliAlgebra D g}
    (hf : ∀ a z, f (Z.obj.ρ a z) = surfaceAct D g a (f z)) (v : V.obj.V) (z : Z.obj.V) :
    applyMatrix (braidHom V D hq hD b g (f z)) v =
      f.lTensor V.obj.V ((crossing (rFamily D) b V Z)⁻¹.1 (v ⊗ₜ[ℂ] z)) := by
  rw [applyMatrix_braidHom, crossing_inv_eq_smallLeg V D hq hD b,
    lTensor_smallLeg V (fun a _ n => hf a n), LinearMap.lTensor_tmul]

/-- The coefficients of the braiding of the images of the vectors of an object. -/
theorem coef_braidHom_map {f : Z.obj.V →ₗ[ℂ] moduliAlgebra D g}
    (hf : ∀ a z, f (Z.obj.ρ a z) = surfaceAct D g a (f z)) (v : V.obj.V) (z : Z.obj.V)
    (φ : Module.Dual ℂ V.obj.V) :
    coef (braidHom V D hq hD false g (f z)) v φ =
      f (formFst Z φ (rMatrixOp D V Z (v ⊗ₜ[ℂ] z))) := by
  have h1 : ∀ T : Module.End ℂ V.obj.V ⊗[ℂ] moduliAlgebra D g,
      coef T v φ = TensorProduct.lid ℂ _ (φ.rTensor _ (applyMatrix T v)) := fun T => by
    induction T using TensorProduct.induction_on with
    | zero => simp [coef]
    | tmul e a => simp [entriesOf_tmul]
    | add s t hs ht =>
      simp only [coef] at hs ht ⊢
      simp only [map_add, LinearMap.add_apply, hs, ht]
  rw [h1, applyMatrix_braidHom_map hq hD false hf]
  change TensorProduct.lid ℂ _ (φ.rTensor _ (f.lTensor V.obj.V (rMatrixOp D V Z (v ⊗ₜ[ℂ] z)))) = _
  generalize rMatrixOp D V Z (v ⊗ₜ[ℂ] z) = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul w z => simp
  | add s t hs ht => simp only [map_add, hs, ht]

/-- The torus acts on the image of a vector of weight `y` by the character of `y`. -/
theorem surfaceAct_K_map {f : Z.obj.V →ₗ[ℂ] moduliAlgebra D g}
    (hf : ∀ a z, f (Z.obj.ρ a z) = surfaceAct D g a (f z)) (m : Λ →+ ℤ) {y : Λ} {z : Z.obj.V}
    (hz : z ∈ Z.obj.weight y) :
    surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q m) (f z) = ((q ^ m y : ℂˣ) : ℂ) • f z := by
  rw [← hf, Z.obj.K_apply _ y z hz, map_smul]

variable {m : Λ →+ ℤ} {x : Λ} (hm : ∀ y, D.bicharacter x y = q ^ m y) (hx : IsBottom V x)
include hm hx

/-- The braiding at a vector of lowest degree. -/
theorem applyMatrix_braidHom_bottom {v : V.obj.V} (hv : v ∈ V.obj.weight x)
    (a : moduliAlgebra D g) : applyMatrix (braidHom V D hq hD true g a) v =
      v ⊗ₜ[ℂ] surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q m) a := by
  refine LinearMap.congr_fun (moduliAlgebra_ext
    (L := LinearMap.applyₗ v ∘ₗ applyMatrix ∘ₗ (braidHom V D hq hD true g).toLinearMap)
    (L' := TensorProduct.mk ℂ _ _ v ∘ₗ surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q m))
    fun Z f hf y z hz => ?_) a
  refine (applyMatrix_braidHom_map hq hD true hf v z).trans ?_
  refine (congrArg (f.lTensor _) (rMatrixInv_bottom hx hv hz)).trans ?_
  change _ = v ⊗ₜ[ℂ] surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q m) (f z)
  rw [surfaceAct_K_map hf m hz, map_smul, LinearMap.lTensor_tmul, hm, TensorProduct.tmul_smul]

/-- The braiding at the image of a vector of lowest degree under `E_i`. -/
theorem applyMatrix_braidHom_E_bottom (i : I) {v : V.obj.V} (hv : v ∈ V.obj.weight x)
    (a : moduliAlgebra D g) : applyMatrix (braidHom V D hq hD true g a) (opE V i v) =
      opE V i v ⊗ₜ[ℂ]
          surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q (m + G.rootPairing i)) a -
        (kValue G q i x ^ 2 - 1 : ℂ) • v ⊗ₜ[ℂ]
          surfaceAct D g (RestrictedUq.E G.latticeDatum ℂ q i 1)
            (surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q m) a) := by
  refine LinearMap.congr_fun (moduliAlgebra_ext
    (L := LinearMap.applyₗ (opE V i v) ∘ₗ applyMatrix ∘ₗ (braidHom V D hq hD true g).toLinearMap)
    (L' := TensorProduct.mk ℂ _ _ (opE V i v) ∘ₗ
        surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q (m + G.rootPairing i)) -
      (kValue G q i x ^ 2 - 1 : ℂ) • TensorProduct.mk ℂ _ _ v ∘ₗ
        surfaceAct D g (RestrictedUq.E G.latticeDatum ℂ q i 1) ∘ₗ
          surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q m))
    fun Z f hf y z hz => ?_) a
  refine (applyMatrix_braidHom_map hq hD true hf _ z).trans ?_
  refine (congrArg (f.lTensor _) (rMatrixInv_E_bottom i hx hv hz)).trans ?_
  change _ = opE V i v ⊗ₜ[ℂ]
      surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q (m + G.rootPairing i)) (f z) -
    (kValue G q i x ^ 2 - 1 : ℂ) • v ⊗ₜ[ℂ] surfaceAct D g (RestrictedUq.E G.latticeDatum ℂ q i 1)
      (surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q m) (f z))
  rw [surfaceAct_K_map hf m hz, surfaceAct_K_map hf _ hz, map_smul, ← hf, map_sub, map_smul,
    map_smul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, hm, TensorProduct.tmul_smul,
    TensorProduct.tmul_smul, smul_smul, AddMonoidHom.add_apply, zpow_add, Units.val_mul]
  rfl

variable {φ : Module.Dual ℂ V.obj.V} (hφ : ∀ w ≠ x, ∀ v ∈ V.obj.weight w, φ v = 0)
include hφ

/-- The braiding before the linear form of lowest degree. -/
theorem coef_braidHom_bottom (v : V.obj.V) (a : moduliAlgebra D g) :
    coef (braidHom V D hq hD false g a) v φ =
      φ v • surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q (-m)) a := by
  refine LinearMap.congr_fun (moduliAlgebra_ext
    (L := (entriesOf.flip (φ ∘ₗ LinearMap.applyₗ (R := ℂ) v)) ∘ₗ
      (braidHom V D hq hD false g).toLinearMap)
    (L' := φ v • surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q (-m)))
    fun Z f hf y z hz => ?_) a
  refine (coef_braidHom_map hq hD hf v z φ).trans ?_
  change _ = φ v • surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q (-m)) (f z)
  rw [formFst_rMatrixOp_bottom D hx hφ v hz, surfaceAct_K_map hf _ hz, map_smul, map_smul, hm,
    smul_comm, AddMonoidHom.neg_apply, zpow_neg]

/-- The braiding before the linear form of lowest degree after `F_i`. -/
theorem coef_braidHom_F_bottom (i : I) (v : V.obj.V) (a : moduliAlgebra D g) :
    coef (braidHom V D hq hD false g a) v (φ ∘ₗ opF V i) =
      φ (opF V i v) •
          surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q (-(m + G.rootPairing i))) a +
        ((kValue G q i x : ℂ) - ((kValue G q i x)⁻¹ : ℂˣ)) • φ v •
          surfaceAct D g (RestrictedUq.F G.latticeDatum ℂ q i 1)
            (surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q (-m)) a) := by
  refine LinearMap.congr_fun (moduliAlgebra_ext
    (L := (entriesOf.flip ((φ ∘ₗ opF V i) ∘ₗ LinearMap.applyₗ (R := ℂ) v)) ∘ₗ
      (braidHom V D hq hD false g).toLinearMap)
    (L' := φ (opF V i v) •
        surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q (-(m + G.rootPairing i))) +
      ((kValue G q i x : ℂ) - ((kValue G q i x)⁻¹ : ℂˣ)) • φ v •
        (surfaceAct D g (RestrictedUq.F G.latticeDatum ℂ q i 1) ∘ₗ
          surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q (-m))))
    fun Z f hf y z hz => ?_) a
  refine (coef_braidHom_map hq hD hf v z _).trans ?_
  change _ = φ (opF V i v) •
      surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q (-(m + G.rootPairing i))) (f z) +
    ((kValue G q i x : ℂ) - ((kValue G q i x)⁻¹ : ℂˣ)) • φ v •
      surfaceAct D g (RestrictedUq.F G.latticeDatum ℂ q i 1)
        (surfaceAct D g (RestrictedUq.K G.latticeDatum ℂ q (-m)) (f z))
  rw [formFst_F_rMatrixOp_bottom D i hx hφ v hz, surfaceAct_K_map hf _ hz,
    surfaceAct_K_map hf _ hz, map_smul, map_smul, ← hf, map_add, map_smul, map_smul, map_smul, hm,
    AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, AddMonoidHom.add_apply, neg_add, zpow_add,
    zpow_neg, zpow_neg, Units.val_mul]
  change _ = φ (opF V i v) • (_ * (((kValue G q i y)⁻¹ : ℂˣ) : ℂ)) • f z + _
  module

end Action

end FurtherTheorems.PuncturedSurface

end
