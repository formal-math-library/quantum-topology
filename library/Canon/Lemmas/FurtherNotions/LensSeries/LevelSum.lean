/-
The root lattice colour of a level on the framed unknots as a Gauss sum.
-/
import Canon.Lemmas.FurtherNotions.FusionRing.NormTwo
import Canon.Lemmas.FurtherNotions.LensSeries.AlcoveSum
import Canon.Lemmas.FurtherNotions.LensSeries.Series
import Canon.Lemmas.FurtherNotions.LensSeries.UnknotValue
import Canon.Lemmas.RootSystem.AlcoveFinite
import Canon.Lemmas.RootSystem.AlcoveOrigin
import Canon.Lemmas.RootSystem.Highest
import Canon.Lemmas.RootSystem.RootLengthRatio

/-!
# The root lattice colour on the framed unknots

Let `C` be the Cartan datum of a simply laced simple Lie algebra and `p` an odd prime, the level
plus the dual Coxeter number.  The Kirby colour of the root lattice gives the unknot with framing
`f`, up to a factor that does not depend on `f`, a product over the positive roots times an
exponential sum of the form.

## Main results

* `FurtherNotions.LensSeries.linkValue_unknot_mul_qWeylProduct_sq`
* `FurtherNotions.LensSeries.formula_unknot`
-/

noncomputable section

open scoped Manifold
open Finset OhtsukiGauss QuantumGroup QuantumGroup.CartanDatum QuantumInvariant WRT.Lie

namespace FurtherNotions.LensSeries

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The parameter of a simply laced simple Lie algebra: its power `2 D` is `exp (2 π i / r)`. -/
theorem param_zpow_two_mul_index (hC : C.IsSimple) (hd : ∀ i, C.d i = 1) {k p : ℕ}
    (hk : k + C.dualCoxeterNumber = p) :
    IsLevelValue.param C k ^ (2 * C.index) = Complex.exp (2 * Real.pi * Complex.I / p) := by
  have hD : (C.index : ℂ) ≠ 0 := Int.cast_ne_zero.2 (C.index_pos hC.1).ne'
  have hratio : C.rootLengthRatio = 1 := hC.2.1.rootLengthRatio_of_isSymm
    (Matrix.IsSymm.ext fun i j => by simpa [hd] using C.symm j i)
  rw [IsLevelValue.param, ← Complex.exp_int_mul, hratio, ← hk]
  congr 1
  push_cast
  rw [mul_one, mul_div_assoc', mul_div_mul_left _ _ (mul_ne_zero two_ne_zero hD)]

omit [DecidableEq I] in
/-- The weights of a level of a simply laced simple Lie algebra are those of the alcove at the level
plus the dual Coxeter number, and `0` is one of them. -/
theorem levelWeights_eq_alcove (hC : C.IsSimple) (hd : ∀ i, C.d i = 1) {k p : ℕ}
    (hk : k + C.dualCoxeterNumber = p) :
    C.levelWeights k = C.alcove p ∧ (0 : I → ℤ) ∈ C.alcove p := by
  have hlac : C.lacingNumber = 1 := hC.2.1.lacingNumber_of_isSymm
    (Matrix.IsSymm.ext fun i j => by simpa [hd] using C.symm j i)
  constructor
  · rw [levelWeights_eq_alcoveLong, hk, alcoveLong, alcove, hlac, if_pos (one_dvd _), Nat.div_one]
  · refine hC.zero_mem_alcove (fun h => absurd (hlac ▸ one_dvd p) h) fun _ => ?_
    rw [hlac, Nat.div_one, ← hk]
    exact Nat.le_add_left _ _

variable {k p : ℕ} [hp : Fact p.Prime]
  (hζ : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / p)) p) (hC : C.IsSimple)
  (hd : ∀ i, C.d i = 1) (hk : k + C.dualCoxeterNumber = p) (hp2 : p ≠ 2)

include hd hp2 in
/-- The exponential sum of the form scaled by `f`, for a prime that does not divide the determinant
of the Cartan matrix. -/
theorem sum_character_residueForm (hdet : (C.index : ZMod p) ≠ 0) {f : ZMod p} (hf : f ≠ 0) :
    ∑ b : I → ZMod p, character hζ (f / 2 * residueForm C p b b) =
        legendre p f ^ Fintype.card I *
          ∑ b : I → ZMod p, character hζ (1 / 2 * residueForm C p b b) ∧
      ∑ b : I → ZMod p, character hζ (1 / 2 * residueForm C p b b) ≠ 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (ringChar_ne_two hp2)
  let _ : Invertible (2 : ZMod p) := invertibleOfNonzero h2
  set B : LinearMap.BilinMap (ZMod p) (I → ZMod p) (ZMod p) := (1 / 2 : ZMod p) • residueForm C p
    with hB
  have hsep : (residueForm C p).SeparatingLeft :=
    LinearMap.separatingLeft_toLinearMap₂'_of_det_ne_zero' (by
      rwa [← Int.cast_det])
  have hQ : (QuadraticMap.associated (R := ZMod p) B.toQuadraticMap).SeparatingLeft := by
    rw [QuadraticMap.associated_left_inverse _ fun x y => congrArg _ (residueForm_comm hd x y)]
    exact fun x hx => hsep x fun y => (mul_eq_zero.1 (hx y)).resolve_left (one_div_ne_zero h2)
  have key := sum_character_mul_quadraticForm hζ hp2 B.toQuadraticMap hQ hf
  refine ⟨(sum_congr rfl fun b _ => ?_).trans key.1, key.2⟩
  congr 1
  show _ = f * (1 / 2 * residueForm C p b b)
  ring

variable {L : AddSubgroup (I → ℤ)} (hL : ∀ μ, μ ∈ L ↔ ∃ β, C.toWeight β = μ) {N : ℕ}
  {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
    Matrix (Fin N) (Fin N) (RatFunc ℂ)}
  {col : Fin N → I → ℤ} {w₀ : List I} (h : IsLevelValue.IsModule C k ρ col w₀)
include hd hk hp2 hL h

/-- **The root lattice colour on the framed unknots.** At a prime `p`, the level plus the dual
Coxeter number, the value of the unknot with framing `f`, times a factor without `f`. -/
theorem linkValue_unknot_mul_qWeylProduct_sq {n : ℕ} {w : List (Fin (n - 1) × Bool)} {f : ℤ}
    {e : Fin 1 → ReshetikhinTuraev.Component w}
    (hw : Braid.IsFramedClosure w
      (⟨Knot.unknot.toSphere, fun _ => f⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) e)
    (hf : (f : ZMod p) ≠ 0) :
    IsLevelValue.linkValue C k L ρ col (braiding C ratParam ρ ρ w₀) w *
        C.qWeylProduct (charUnit hζ 2⁻¹) C.rho ^ 2 =
      character hζ (-(f * (C.form C.twoRho C.rho : ℤ) / 4)) *
        (∏ β ∈ hC.1.finite_positiveRoots.toFinset,
          (character hζ (-((C.form β C.rho : ℤ) / f)) - 1)) *
        ∑ b : I → ZMod p, character hζ (f / 2 * residueForm C p b b) := by
  have hfin := hC.1
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (ringChar_ne_two hp2)
  obtain ⟨halc, h0⟩ := levelWeights_eq_alcove hC hd hk
  set A : Finset (I → ℤ) := ((C.finite_alcove p).preimage
    hfin.toWeight_injective.injOn).toFinset with hA
  have hA' : ∀ β, β ∈ A ↔ C.toWeight β ∈ C.alcove p := fun β => by
    rw [hA, Set.Finite.mem_toFinset, Set.mem_preimage]
  have hS : ∀ μ, μ ∈ A.image C.toWeight ↔ μ ∈ C.levelWeights k ∧ μ ∈ L := fun μ => by
    rw [mem_image, halc, hL]
    exact ⟨fun ⟨β, hβ, h⟩ => ⟨h ▸ (hA' β).1 hβ, β, h⟩, fun ⟨h1, β, h⟩ => ⟨β, (hA' β).2 (h ▸ h1), h⟩⟩
  rw [linkValue_unknot h hw hS, sum_image fun β _ γ _ h => hfin.toWeight_injective h, sum_mul,
    ← sum_alcove_character_mul_qWeylProduct_sq hζ hC hd hp2 h0 hA' hf]
  refine sum_congr rfl fun β hβ => ?_
  let ξ : ℂˣ := Units.mk0 (IsLevelValue.param C k) (Complex.exp_ne_zero _)
  have hξ : (ξ ^ C.index) ^ 2 = charUnit hζ 2⁻¹ ^ 2 := Units.ext <| by
    rw [val_charUnit_two_inv_sq hζ hp2, ← param_zpow_two_mul_index hC hd hk, ← zpow_natCast,
      ← zpow_mul, Units.val_zpow_eq_zpow_val, mul_comm]
    rfl
  have hdim := eval_quantumDim_mul_qWeylProduct hfin h.1
    (h.2.2 (halc ▸ (hA' β).1 hβ : C.toWeight β ∈ C.levelWeights k)) ξ
  rw [mul_assoc, ← qWeylProduct_sq_eq_of_sq_eq hfin hξ, ← qWeylProduct_sq_eq_of_sq_eq hfin hξ,
    ← mul_pow]
  refine congrArg₂ (· * ·) ?_ (congrArg (· ^ 2) hdim)
  obtain ⟨y, hy⟩ : (2 : ℤ) ∣ C.form β (C.toWeight β + C.toWeight C.twoRho) := by
    rw [form_add_right, hfin.toWeight_twoRho, ← ofNat_zsmul, form_smul_right]
    exact dvd_add (FusionRing.two_dvd_rootNorm C β) (dvd_mul_right _ _)
  have hcas : IsKnotValue.scaledCasimir C (C.toWeight β) = C.index * (2 * y) := by
    rw [← hy, IsKnotValue.scaledCasimir, scaledWeightForm_toWeight_left, hfin.toWeight_twoRho]
  rw [hcas, hy, show f * (C.index * (2 * y)) = 2 * C.index * (f * y) by ring, zpow_mul,
    param_zpow_two_mul_index hC hd hk, ← character_zpow hζ]
  congr 1
  push_cast
  field_simp

/-- **The surgery formula on the unknot** with framing `f > 0`, for the root lattice colour. -/
theorem formula_unknot (hdet : (C.index : ZMod p) ≠ 0) {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {f : ℤ} {e : Fin 1 → ReshetikhinTuraev.Component w}
    (hw : Braid.IsFramedClosure w
      (⟨Knot.unknot.toSphere, fun _ => f⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) e)
    (hf : 0 < f) (hfp : (f : ZMod p) ≠ 0) :
    IsLevelValue.formula C k L ρ col (braiding C ratParam ρ ρ w₀) w =
      legendre p f ^ Fintype.card I *
        (character hζ ((1 - f) * (C.form C.twoRho C.rho : ℤ) / 4) *
          ∏ β ∈ hC.1.finite_positiveRoots.toFinset,
            (character hζ (-((C.form β C.rho : ℤ) / f)) - 1) /
              (character hζ (-(C.form β C.rho : ℤ)) - 1)) := by
  have hlink : ReshetikhinTuraev.linkingMatrix w (e 0) (e 0) = f := by
    obtain ⟨g, L₀, -, -, -, hfr⟩ := hw
    exact (hfr 0).symm
  have : Subsingleton (ReshetikhinTuraev.Component w) :=
    ⟨fun a b => (hw.component_eq_of_one a).trans (hw.component_eq_of_one b).symm⟩
  have hq : C.qWeylProduct (charUnit hζ 2⁻¹) C.rho ^ 2 ≠ 0 := pow_ne_zero 2 <| by
    have := C.qWeylProduct_add_rho_ne_zero_of_mem_alcove (charUnit hζ 2⁻¹) hC
      ((orderOf_charUnit_two_inv_sq hζ hp2).symm ▸ (levelWeights_eq_alcove hC hd hk).2)
    rwa [zero_add] at this
  have hF := linkValue_unknot_mul_qWeylProduct_sq hζ hC hd hk hp2 hL h hw hfp
  have h1 := linkValue_unknot_mul_qWeylProduct_sq hζ hC hd hk hp2 hL h
    Braid.isFramedClosure_pos_kink (by rw [Int.cast_one]; exact one_ne_zero)
  obtain ⟨hS, hS0⟩ := sum_character_residueForm hζ hd hp2 hdet hfp
  rw [hS] at hF
  rw [Int.cast_one] at h1
  rw [IsLevelValue.formula, Matrix.posInertia_of_subsingleton _ (e 0),
    Matrix.negInertia_of_subsingleton _ (e 0), Matrix.map_apply, hlink,
    if_pos (Int.cast_pos.2 hf), if_neg (not_lt.2 (Int.cast_nonneg hf.le)), pow_one, pow_zero,
    mul_one, ← mul_div_mul_right _ _ hq, hF, h1, prod_div_distrib]
  have he : character hζ (-(f * (C.form C.twoRho C.rho : ℤ) / 4)) =
      character hζ ((1 - f) * (C.form C.twoRho C.rho : ℤ) / 4) *
        character hζ (-(1 * (C.form C.twoRho C.rho : ℤ) / 4)) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  have hc : character hζ (-(1 * (C.form C.twoRho C.rho : ℤ) / 4)) ≠ 0 :=
    (AddChar.val_isUnit _ _).ne_zero
  simp only [div_one]
  rw [he]
  generalize ∏ β ∈ hC.1.finite_positiveRoots.toFinset,
    (character hζ (-((C.form β C.rho : ℤ) / f)) - 1) = P
  generalize ∏ β ∈ hC.1.finite_positiveRoots.toFinset,
    (character hζ (-(C.form β C.rho : ℤ)) - 1) = Q
  rw [mul_div_assoc', mul_div_assoc']
  refine Eq.trans ?_ (mul_div_mul_right _ _ (mul_ne_zero hc hS0))
  congr 1 <;> ring

end FurtherNotions.LensSeries

end
