/-
The braiding of the R-matrix at a value of the parameter in the two parts of the library.
-/
import Canon.Bridge.Proofs.QuantumGroup.RMatrixTransfer
import Canon.Other.Proofs.Lemmas.QuantumGroup.LinkageOrbit

/-!
# The commutor of the R-matrix is the official braiding

Let `C` be a Cartan datum of finite type, `D` the determinant of its Cartan matrix and `L` the
denominator of its invariant form on weights, a divisor of `D`. The official braiding
`QuantumGroup.RestrictedUq.braiding` of two modules of the quantum group at `q = s ^ D` takes a root
`s` of order `D` of `q`, the commutor of the R-matrix of the proofs a root of order `L`. On
finite-dimensional modules of type one over a field of characteristic zero the commutor at
`s ^ (D / L)` is the braiding at `s`, for every `s` and every reduced word of the longest element.

## Main statements

* `Published2.Links.QuantumGroup.rMatrixCommutor_eq`
* `Published2.Links.QuantumGroup.isRMatrixCommutor_iff`
* `Published2.Links.QuantumGroup.rMatrixModuleIso_hom`
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct
open scoped TensorProduct

namespace Published2.Links.QuantumGroup

open _root_.QuantumGroup _root_.QuantumGroup.RestrictedUq
open Canon (LusztigSpecialisation FinDimModule)
open Canon.LusztigSpecialisation (rMatrixCommutor IsRMatrixCommutor weylVector)

universe u

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The denominator of the invariant form on weights divides the determinant of the Cartan
matrix. -/
theorem weightDenominator_mul_index_div (hC : C.IsFiniteType) :
    (C.toOther.weightDenominator : ℤ) * (C.index / C.toOther.weightDenominator) = C.index := by
  refine Int.mul_ediv_cancel' ?_
  rw [← C.natCast_connectionIndex_toOther hC, Int.natCast_dvd_natCast]
  exact (C.isFiniteType_toOther hC).weightDenominator_dvd_connectionIndex

/-- The invariant forms on weights agree. -/
theorem index_div_mul_weightExponent (hC : C.IsFiniteType) (x y : I → ℤ) :
    (C.index / C.toOther.weightDenominator) *
        ((C.toOther.symmetriserGcd : ℤ) * C.toOther.weightExponent x y) =
      C.scaledWeightForm x y := by
  let φ : (I → ℤ) →ₗ[ℤ] ℤ :=
    (AddMonoidHom.mk' (C.scaledWeightForm x) (C.scaledWeightForm_add_right x)).toIntLinearMap
  have hroot : φ ∘ₗ C.toOther.weightLattice.rootHom = C.index • C.toOther.weightPairing x :=
    Finsupp.lhom_ext' fun i => LinearMap.ext_ring <| by
      simp [φ, C.rootHom_weightLattice_toOther, Finsupp.single_eq_pi_single, C.toWeight_single,
        C.scaledWeightForm_simpleRoot_right]
  obtain ⟨β, hβ⟩ := Canon.CartanDatum.connectionIndex_nsmul_mem (D := C.toOther) y
  rw [← natCast_zsmul, C.natCast_connectionIndex_toOther hC] at hβ
  have h := LinearMap.congr_fun hroot β
  have h' := (C.isFiniteType_toOther hC).gcd_mul_weightExponent_rootHom x β
  rw [LinearMap.comp_apply, hβ, map_smul] at h
  rw [hβ, Canon.CartanDatum.weightExponent_zsmul_right] at h'
  refine mul_left_cancel₀ (C.index_pos hC).ne' (Eq.trans ?_ h.symm)
  rw [mul_left_comm, mul_left_comm C.index, h', ← mul_assoc, mul_comm _
    (C.toOther.weightDenominator : ℤ), weightDenominator_mul_index_div hC]
  rfl

variable {k : Type u} [Field k] [CharZero k] {s : kˣ} {w : List I}

omit [CharZero k] in
/-- The parameter of the commutor is a root of the parameter of the quantum group. -/
theorem zpow_index_div_pow (hC : C.IsFiniteType) :
    (s ^ (C.index / C.toOther.weightDenominator)) ^ C.toOther.weightDenominator =
      s ^ C.index := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, weightDenominator_mul_index_div hC]

/-- The value of the braiding on a highest weight vector of a Weyl module. -/
private theorem braiding_weylVector_tmul (hw : C.IsLongestWord w) (n : I → ℕ)
    [FiniteDimensional k (LusztigSpecialisation.WeylModule C.toOther (s ^ C.index) n)]
    (Z : FinDimModule k (LusztigSpecialisation C.toOther (s ^ C.index)))
    (hZ : LusztigSpecialisation.IsTypeOne C.toOther (s ^ C.index) Z) {ν : I → ℤ} {z : Z}
    (hz : z ∈ LusztigSpecialisation.weightSpace C.toOther (s ^ C.index) Z ν) :
    braiding C s (otherRep C (s ^ C.index)
        (LusztigSpecialisation.WeylModule C.toOther (s ^ C.index) n))
      (otherRep C (s ^ C.index) Z) w (weylVector C.toOther (s ^ C.index) n ⊗ₜ[k] z) =
      (((s ^ (C.index / C.toOther.weightDenominator)) ^
          ((C.toOther.symmetriserGcd : ℤ) *
            C.toOther.weightExponent (fun i => (n i : ℤ)) ν) : kˣ) : k) •
        (z ⊗ₜ[k] weylVector C.toOther (s ^ C.index) n) := by
  have hC := hw.isFiniteType
  have hm : weylVector C.toOther (s ^ C.index) n ∈ weightSpace (otherRep C (s ^ C.index)
      (LusztigSpecialisation.WeylModule C.toOther (s ^ C.index) n)) fun i => (n i : ℤ) := by
    rw [weightSpace_otherRep]
    exact LusztigSpecialisation.weylVector_mem_weightSpace
  have hu : z ∈ weightSpace (otherRep C (s ^ C.index) Z) ν := by rwa [weightSpace_otherRep]
  have h := endTensorEnd_rMatrixAlong_apply_tmul_sub_mem_higherPart hC
    ((isTypeOne_otherRep C _ _).2 (LusztigSpecialisation.isTypeOne_weylModule C.toOther _ n))
    ((isTypeOne_otherRep C _ _).2 hZ) hw.1
    (fun r t _ _ hu' => braidConjugate_E_apply_mem_weightSpace w r t hu') hm hu
  rw [Tilting.higherPart_eq_bot_of_maximal hC Z (eq_of_sub_mem_closure_weylModule hC n),
    Submodule.mem_bot, sub_eq_zero] at h
  rw [RestrictedUq.braiding, LinearMap.comp_apply, rMatrix_eq_rMatrixAlong s _ _ hw, h, map_smul,
    ← index_div_mul_weightExponent hC, zpow_mul]
  rfl

/-- **The commutor of the R-matrix.** On finite-dimensional modules of type one the exchange of the
factors after the R-matrix of the proofs is the official braiding. -/
theorem rMatrixCommutor_eq (hw : C.IsLongestWord w)
    {X Y : FinDimModule k (LusztigSpecialisation C.toOther (s ^ C.index))}
    (hX : LusztigSpecialisation.IsTypeOne C.toOther (s ^ C.index) X)
    (hY : LusztigSpecialisation.IsTypeOne C.toOther (s ^ C.index) Y) :
    rMatrixCommutor w (s ^ (C.index / C.toOther.weightDenominator)) hX hY =
      braiding C s (otherRep C (s ^ C.index) X) (otherRep C (s ^ C.index) Y) w := by
  have hC := hw.isFiniteType
  have h1 : ∀ {Z : FinDimModule k (LusztigSpecialisation C.toOther (s ^ C.index))},
      LusztigSpecialisation.IsTypeOne C.toOther (s ^ C.index) Z →
        IsTypeOne (otherRep C (s ^ C.index) Z) := fun h => (isTypeOne_otherRep C _ _).2 h
  refine (LusztigSpecialisation.eq_rMatrixCommutor_of_natural (C.isFiniteType_toOther hC)
    (C.isLongestWord_toOther hw) (zpow_index_div_pow hC)
    (fun X Z _ _ => braiding C s (otherRep C (s ^ C.index) X) (otherRep C (s ^ C.index) Z) w)
    (fun X Z hX hZ a t => ?_) (fun X X' Z hX hX' hZ f t => ?_) (fun X Y Z hX hY hZ t => ?_)
    (fun n _ Z hZ ν z hz => braiding_weylVector_tmul hw n Z hZ hz) X Y hX hY).symm
  · obtain ⟨u, rfl⟩ := (otherEquiv C k (s ^ C.index)).surjective a
    have h := LinearMap.congr_fun (isRepHom_braiding C s (h1 hX) (h1 hZ) hw u) t
    rw [← otherRep_tensor, ← otherRep_tensor] at h
    exact h
  · exact LinearMap.congr_fun (braiding_naturality C s (h1 hX) (h1 hZ) (h1 hX') (h1 hZ) w
      (isRepHom_otherRep f) (Hopf.IsRepHom.id (otherRep C (s ^ C.index) Z))) t
  · have h := LinearMap.congr_fun (braiding_tensorRep_left C s (h1 hX) (h1 hY) (h1 hZ) hw) t
    rw [← otherRep_tensor] at h
    exact (congrArg (TensorProduct.assoc k Z X Y).symm h).trans (by simp)

/-- **The commutor as a predicate.** A linear map is the commutor of the R-matrix of two
finite-dimensional modules in the sense of the proofs exactly when the modules are of type one and
it is the official braiding. -/
theorem isRMatrixCommutor_iff (hw : C.IsLongestWord w)
    {X Y : FinDimModule k (LusztigSpecialisation C.toOther (s ^ C.index))}
    {c : X ⊗[k] Y →ₗ[k] Y ⊗[k] X} :
    IsRMatrixCommutor C.toOther (s ^ C.index) (s ^ (C.index / C.toOther.weightDenominator)) w
        X Y c ↔
      IsTypeOne (otherRep C (s ^ C.index) X) ∧ IsTypeOne (otherRep C (s ^ C.index) Y) ∧
        c = braiding C s (otherRep C (s ^ C.index) X) (otherRep C (s ^ C.index) Y) w := by
  have hC := hw.isFiniteType
  rw [isTypeOne_otherRep, isTypeOne_otherRep]
  have hR := fun hX hY => LusztigSpecialisation.isRMatrixCommutor_rMatrixCommutor (X := X) (Y := Y)
    hX hY (C.isFiniteType_toOther hC) (C.isLongestWord_toOther hw) (zpow_index_div_pow (s := s) hC)
  refine ⟨fun ⟨R, hR', hc⟩ => ⟨hR'.2.2.1, hR'.2.2.2.1, ?_⟩, fun ⟨hX, hY, h⟩ => ?_⟩
  · obtain ⟨R₀, hR₀, hc₀⟩ := hR hR'.2.2.1 hR'.2.2.2.1
    rw [← rMatrixCommutor_eq hw hR'.2.2.1 hR'.2.2.2.1, hc, hc₀,
      LusztigSpecialisation.IsRMatrixAction.unique hR' hR₀]
  · rw [h, ← rMatrixCommutor_eq hw hX hY]
    exact hR hX hY

/-- **The isomorphism of modules.** The isomorphism `X ⊗ Y ≅ Y ⊗ X` that the proofs make from the
R-matrix is the official braiding. -/
theorem rMatrixModuleIso_hom (hw : C.IsLongestWord w)
    {X Y : FinDimModule k (LusztigSpecialisation C.toOther (s ^ C.index))}
    (hX : LusztigSpecialisation.IsTypeOne C.toOther (s ^ C.index) X)
    (hY : LusztigSpecialisation.IsTypeOne C.toOther (s ^ C.index) Y) :
    (LusztigSpecialisation.rMatrixModuleIso (C.isFiniteType_toOther hw.isFiniteType)
        (C.isLongestWord_toOther hw) hX hY (zpow_index_div_pow hw.isFiniteType)).hom.hom.hom.hom =
      braiding C s (otherRep C (s ^ C.index) X) (otherRep C (s ^ C.index) Y) w :=
  rMatrixCommutor_eq hw hX hY

omit [CharZero k] in
/-- Over an algebraically closed field every parameter `t` of the commutor is `s ^ (D / L)` for a
parameter `s` of the braiding. -/
theorem exists_zpow_index_div_eq [IsAlgClosed k] (hC : C.IsFiniteType) (t : kˣ) :
    ∃ s : kˣ, s ^ (C.index / C.toOther.weightDenominator) = t := by
  have hpos : 0 < C.index / C.toOther.weightDenominator := pos_of_mul_pos_right
    ((weightDenominator_mul_index_div hC).symm ▸ C.index_pos hC) (Int.natCast_nonneg _)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hpos.le
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (t : k) (n := n) (by omega)
  have hn0 : n ≠ 0 := by omega
  refine ⟨Units.mk0 z fun h => t.ne_zero (by rw [← hz, h, zero_pow hn0]), Units.ext ?_⟩
  rw [hn]
  simpa using hz

end Published2.Links.QuantumGroup
