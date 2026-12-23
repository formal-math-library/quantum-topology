import Canon.Lemmas.QuantumAffine.TensorCoproduct
import Canon.Lemmas.GarsideBaxter.Borel.Action
import Canon.Lemmas.GarsideBaxter.Borel.LoweringPart
import Canon.QuantumGroup.QuantumAffineBorel

/-!
# Weights in the quantum loop algebra

Elements of the quantum loop algebra graded by the root lattice, the monomials in the `k_i`, and
the commutation of a monomial with a Chevalley generator.

## Main statements

* `GarsideBaxter.QChar.iSupIndep_loopWeight`.
* `GarsideBaxter.QChar.loopF_commutator_step`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine
open QuantumAffine (adWeight adRaise mem_adWeight adCartan inv_mul_smul mul_mem_adWeight)

namespace GarsideBaxter.QChar

variable {I : Type} {C : CartanDatum I} {q : ℂˣ}

variable [Fintype I] [DecidableEq I]

variable (C q) in
/-- The elements of weight `μ` in the loop algebra for the conjugation by the `k_i`. -/
noncomputable def loopWeight (μ : I → ℤ) : Submodule ℂ (QuantumLoop C q) :=
  adWeight C (qPow C q) (kImage (toLoop C q)) μ

variable (C q) in
/-- The monomial `∏ k_i ^ μ_i` in the loop algebra. -/
noncomputable def loopKMon (μ : I → ℤ) : (QuantumLoop C q)ˣ :=
  Units.map (toLoop C q : QuantumAffine C q →* QuantumLoop C q) (kWeight C q μ)

omit [DecidableEq I] in
/-- The monomial as an image. -/
theorem loopKMon_val (μ : I → ℤ) :
    (loopKMon C q μ : QuantumLoop C q) = toLoop C q (kWeight C q μ : QuantumAffine C q) := rfl

omit [DecidableEq I] in
/-- Adding exponents multiplies the monomials. -/
theorem loopKMon_add (μ ν : I → ℤ) : loopKMon C q (μ + ν) = loopKMon C q μ * loopKMon C q ν := by
  rw [loopKMon, loopKMon, loopKMon, kWeight_add, map_mul]

omit [DecidableEq I] in
/-- The empty monomial. -/
theorem loopKMon_zero : loopKMon C q (0 : I → ℤ) = 1 := by
  rw [loopKMon, kWeight_zero, map_one]

/-- The monomial of a simple root is `k_i`. -/
theorem loopKMon_single (i : I) :
    (loopKMon C q (Pi.single i 1) : QuantumLoop C q) = toLoop C q (k C q 1 i) := by
  rw [loopKMon_val, kWeight_single, zpow_one]; rfl

/-- The monomial of minus a simple root is `k_i⁻¹`. -/
theorem loopKMon_neg_single (i : I) :
    (loopKMon C q (-Pi.single i 1) : QuantumLoop C q) = toLoop C q (k C q (-1) i) := by
  rw [loopKMon_val, ← Pi.single_neg, kWeight_single, zpow_neg_one]; rfl

/-- The monomials lie in the Borel subalgebra. -/
theorem loopKMon_mem_borel (μ : I → ℤ) : (loopKMon C q μ : QuantumLoop C q) ∈ borel C q :=
  toLoop_kMonomial_mem_borel C q _

/-- `e_0` lies in the Borel subalgebra. -/
theorem toLoop_eZero_mem_borel {l : List I} {j : I} (h : IsHighestRootPath C l j) :
    toLoop C q (QuantumAffine.eZero C q l j) ∈ borel C q :=
  Algebra.subset_adjoin (Or.inr (Or.inr ⟨l, j, h, rfl⟩))

/-- The monomials have weight zero. -/
theorem loopKMon_mem_loopWeight (μ : I → ℤ) :
    (loopKMon C q μ : QuantumLoop C q) ∈ loopWeight C q 0 := by
  refine mem_adWeight.2 fun i => ?_
  rw [C.toWeight_zero, Pi.zero_apply, zpow_zero, Units.val_one, one_smul, kImage_val, loopKMon_val,
    ← map_mul, ← map_mul, (commute_k_kWeight 1 i μ).eq]

/-- The weight of a current. -/
theorem x_mem_loopWeight (s : ℤˣ) (i : I) (r : ℤ) :
    toLoop C q (x C q s i r) ∈ loopWeight C q ((s : ℤ) • Pi.single i 1) :=
  map_x_mem_adWeight _ s i r

omit [DecidableEq I] in
/-- An element commuting with the `k_i` has weight zero. -/
theorem mem_loopWeight_zero {u : QuantumAffine C q} (hu : ∀ i, k C q 1 i * u = u * k C q 1 i) :
    toLoop C q u ∈ loopWeight C q 0 := by
  refine mem_adWeight.2 fun i => ?_
  rw [C.toWeight_zero, Pi.zero_apply, zpow_zero, Units.val_one, one_smul, kImage_val, ← map_mul,
    ← map_mul, hu]

omit [DecidableEq I] in
/-- The weights of products add. -/
theorem mul_mem_loopWeight {μ ν : I → ℤ} {y z : QuantumLoop C q} (hy : y ∈ loopWeight C q μ)
    (hz : z ∈ loopWeight C q ν) : y * z ∈ loopWeight C q (μ + ν) :=
  mul_mem_adWeight hy hz

omit [DecidableEq I] in
/-- The pairing of the root lattice in coroot coordinates. -/
theorem rootLattice_pairing_eq (j : I) (μ : I → ℤ) :
    (RootDatum.rootLattice C).pairing j (Finsupp.equivFunOnFinite.symm μ) =
      (C.d j : ℤ) * C.toWeight μ j := by
  simp only [RootDatum.rootLattice, LatticeDatum.pairing_mk, Finsupp.liftAddHom_apply]
  rw [Finsupp.sum_fintype _ _ (fun i => zero_mul _), C.toWeight_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.coe_equivFunOnFinite_symm, zmultiplesHom_apply, smul_eq_mul, C.symm i j]
  ring

omit [DecidableEq I] in
/-- A monomial moves past `x⁺_{i,0}` with the pairing as exponent. -/
theorem e_mul_loopKMon (μ : I → ℤ) (i : I) :
    toLoop C q (x C q 1 i 0) * loopKMon C q μ =
      ((qPow C q i ^ (-C.toWeight μ i) : ℂˣ) : ℂ) •
        ((loopKMon C q μ : QuantumLoop C q) * toLoop C q (x C q 1 i 0)) := by
  have h := congrArg (toLoop C q)
    (kMonomial_mul_x (C := C) (q := q) (Finsupp.equivFunOnFinite.symm μ) 1 i 0)
  rw [map_smul, map_mul, map_mul, rootLattice_pairing_eq, Units.val_one, one_mul] at h
  have hc : q ^ ((C.d i : ℤ) * C.toWeight μ i) = qPow C q i ^ C.toWeight μ i := by
    rw [zpow_mul, zpow_natCast, qPow]
  rw [hc] at h
  rw [show toLoop C q (kMonomial C q (Finsupp.equivFunOnFinite.symm μ) : QuantumAffine C q) =
    (loopKMon C q μ : QuantumLoop C q) from rfl] at h
  rw [h, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
    one_smul]

variable (C q) in
/-- `ε_a (A f_a - f_a A)`, the second factor of the coproduct next to `e_a`. -/
noncomputable def loopF (a : I) : End ℂ (QuantumLoop C q) :=
  ((qPow C q a : ℂ) - ((qPow C q a)⁻¹ : ℂˣ)) •
    (LinearMap.mulRight ℂ (toLoop C q (x C q (-1) a 0)) -
      LinearMap.mulLeft ℂ (toLoop C q (x C q (-1) a 0)))

omit [Fintype I] [DecidableEq I] in
/-- The value of `loopF`. -/
theorem loopF_apply (a : I) (A : QuantumLoop C q) :
    loopF C q a A = ((qPow C q a : ℂ) - ((qPow C q a)⁻¹ : ℂˣ)) •
      (A * toLoop C q (x C q (-1) a 0) - toLoop C q (x C q (-1) a 0) * A) := rfl

/-- Raising by `e_i` commutes with `loopF` up to `k A - c A k`. -/
theorem loopF_commutator_step (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) (i a : I) {μ : I → ℤ}
    {A : QuantumLoop C q} (hA : A ∈ loopWeight C q μ) :
    let c : ℂ := ((qPow C q i ^ (-C.toWeight μ i) : ℂˣ) : ℂ)
    let e := toLoop C q (x C q 1 i 0)
    loopF C q a (e * A - c • (A * e)) = e * loopF C q a A - c • (loopF C q a A * e) +
      if a = i then toLoop C q (k C q 1 i) * A - c • (A * toLoop C q (k C q 1 i)) else 0 := by
  intro c e
  have hef := (chevalleyTriples (toLoop C q)).comm i a
  set f := toLoop C q (x C q (-1) a 0)
  rw [loopF_apply, loopF_apply]
  set ε : ℂ := (qPow C q a : ℂ) - ((qPow C q a)⁻¹ : ℂˣ) with hεdef
  simp only [mul_sub, sub_mul, mul_assoc, smul_mul_assoc, mul_smul_comm]
  rcases eq_or_ne a i with rfl | hne
  · rw [if_pos rfl]
    rw [if_pos rfl] at hef
    have hε : ε ≠ 0 := by
      rw [hεdef, Units.val_inv_eq_inv_val]
      exact QuantumAffine.sub_inv_ne_zero_of_not_isOfFinOrder (hq a)
    have hk : ((kImage (toLoop C q) a)⁻¹ : (QuantumLoop C q)ˣ) * A =
        c • (A * ((kImage (toLoop C q) a)⁻¹ : (QuantumLoop C q)ˣ)) := by
      rw [inv_mul_smul (mem_adWeight.1 hA a)]
      simp only [c, zpow_neg]
    rw [kImage_val] at hef
    have h1 : ε • (e * f - f * e) = toLoop C q (k C q 1 a) -
        (((kImage (toLoop C q) a)⁻¹ : (QuantumLoop C q)ˣ) : QuantumLoop C q) := by
      rw [hef, smul_smul, mul_inv_cancel₀ hε, one_smul]
    have hl := congrArg (· * A) h1
    have hr := congrArg (A * ·) h1
    simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, mul_assoc] at hl hr
    linear_combination (norm := module) hl - c • hr - hk
  · rw [if_neg hne, add_zero]
    rw [if_neg (Ne.symm hne), sub_eq_zero] at hef
    have hl := congrArg (· * A) hef
    have hr := congrArg (A * ·) hef
    simp only [mul_assoc] at hl hr
    linear_combination (norm := module) ε • (hl - c • hr)

omit [DecidableEq I] in
/-- The weights of the loop algebra are independent. -/
theorem iSupIndep_loopWeight (hC : C.IsFiniteType) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) :
    iSupIndep (loopWeight C q) := by
  set k := kImage (toLoop C q)
  have hk : ∀ i j, Commute (k i) (k j) := kImage_comm (C := C) (q := q) (toLoop C q)
  have hcomm : Pairwise fun i j => Commute (adCartan (k i)) (adCartan (k j)) := fun i j _ => by
    refine LinearMap.ext fun y => ?_
    simp only [adCartan, End.mul_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
      LinearMap.mulLeft_apply, ← mul_assoc, ← Units.val_mul, (hk i j).eq]
    simp only [mul_assoc, ← Units.val_mul, ((hk i j).inv_left.inv_right).eq]
  have hind := End.independent_iInf_maxGenEigenspace_of_forall_mapsTo
    (fun i => adCartan (k i)) fun i j φ => by
      rcases eq_or_ne j i with rfl | h
      · exact End.mapsTo_maxGenEigenspace_of_comm (Commute.refl _) φ
      · exact End.mapsTo_maxGenEigenspace_of_comm (hcomm h) φ
  refine (hind.comp (f := fun μ i => ((qPow C q i ^ C.toWeight μ i : ℂˣ) : ℂ)) ?_).mono fun μ => ?_
  · intro μ ν h
    refine hC.toWeight_injective (funext fun i => ?_)
    exact injective_zpow_iff_not_isOfFinOrder.2 (hq i) (Units.ext (congrFun h i))
  · exact iInf_mono fun i => End.eigenspace_le_maxGenEigenspace

end GarsideBaxter.QChar
