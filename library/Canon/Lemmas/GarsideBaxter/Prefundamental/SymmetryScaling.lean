import Canon.Lemmas.GarsideBaxter.Borel.InvertParameter
import Canon.Lemmas.QuantumLoop.Relations

/-!
# The grading automorphisms

For `a ≠ 0` the automorphism `τ_a` of the quantum affine algebra multiplies `x^±_{i,r}`, `h_{i,r}`
and `φ^±_{i,r}` by `a ^ r` and fixes the `k_i^{±1}` and `c^{±1/2}`.  It descends to the loop
algebra, where it stabilises the Borel algebra: it multiplies Beck's element of the node `0` by
`a`.

## Main definitions

* `GarsideBaxter.Borel.scaleAffine`, `scaleLoop`, `scaleBorel`: the automorphisms.
-/

namespace GarsideBaxter

open QuantumGroup QuantumGroup.QuantumAffine

namespace Borel

/-- Multiplying the `m`th term by `b ^ m` multiplies the `n`th exponential coefficient by
`b ^ n`. -/
theorem expCoeff_scale {A : Type*} [Ring A] [Algebra ℂ A] (b : ℂ) (a : ℕ → A) (n : ℕ) :
    expCoeff (fun m => b ^ m • a m) n = b ^ n • expCoeff a n := by
  simp only [expCoeff, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_comm (b ^ n), ← _root_.QuantumLoop.coeff_scale, map_pow (_root_.QuantumLoop.scale b)]
  congr 3
  ext m
  rw [_root_.QuantumLoop.coeff_scale, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  split_ifs <;> simp

variable {I : Type} (C : CartanDatum I) (q : ℂˣ) (a : ℂˣ)

/-- The values of `τ_a` on the generators. -/
noncomputable def scaleGen : Gen I → QuantumAffine C q
  | .inl ⟨s, i, r⟩ => ((a ^ r : ℂˣ) : ℂ) • x C q s i r
  | .inr (.inl ⟨i, r⟩) => ((a ^ (r : ℤ) : ℂˣ) : ℂ) • h C q i r
  | .inr (.inr g) => mk C q (FreeAlgebra.ι ℂ (.inr (.inr g)))

/-- Scaling the spectral parameter: the image of `x^±_(i,r)`. -/
@[simp]
theorem lift_scaleGen_freeX (s : ℤˣ) (i : I) (r : ℤ) :
    FreeAlgebra.lift ℂ (scaleGen C q a) (freeX s i r) =
      ((a ^ r : ℂˣ) : ℂ) • mk C q (freeX s i r) :=
  FreeAlgebra.lift_ι_apply _ _

/-- Scaling the spectral parameter: the image of `h_(i,r)`. -/
@[simp]
theorem lift_scaleGen_freeH (i : I) (r : {r : ℤ // r ≠ 0}) :
    FreeAlgebra.lift ℂ (scaleGen C q a) (freeH i r) =
      ((a ^ (r : ℤ) : ℂˣ) : ℂ) • mk C q (freeH i r) :=
  FreeAlgebra.lift_ι_apply _ _

/-- Scaling the spectral parameter: the image of `k_i^±`. -/
@[simp]
theorem lift_scaleGen_freeK (s : ℤˣ) (i : I) :
    FreeAlgebra.lift ℂ (scaleGen C q a) (freeK s i) = mk C q (freeK s i) :=
  FreeAlgebra.lift_ι_apply _ _

/-- Scaling the spectral parameter: the image of `C^±`. -/
@[simp]
theorem lift_scaleGen_freeC (s : ℤˣ) :
    FreeAlgebra.lift ℂ (scaleGen C q a) (freeC s) = mk C q (freeC s) :=
  FreeAlgebra.lift_ι_apply _ _

/-- Scaling the spectral parameter: the image of a power of `C`. -/
@[simp]
theorem lift_scaleGen_freeCPow (n : ℤ) :
    FreeAlgebra.lift ℂ (scaleGen C q a) (freeCPow n) = mk C q (freeCPow n) := by
  unfold freeCPow
  split <;> rw [map_pow, map_pow, lift_scaleGen_freeC]

/-- `τ_a` multiplies `φ^s_{i,n}` by `a ^ n`. -/
theorem lift_scaleGen_freePhi (s : ℤˣ) (i : I) (n : ℤ) :
    FreeAlgebra.lift ℂ (scaleGen C q a) (freePhi C q s i n) =
      ((a ^ n : ℂˣ) : ℂ) • mk C q (freePhi C q s i n) := by
  unfold freePhi
  split_ifs with hn
  · have ha : ((a ^ n : ℂˣ) : ℂ) = ((a ^ (s : ℤ) : ℂˣ) : ℂ) ^ ((s : ℤ) * n).toNat := by
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, Int.toNat_of_nonneg hn,
        ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
    rw [map_mul, map_mul, lift_scaleGen_freeK, map_expCoeff, map_expCoeff, ha, ← mul_smul_comm,
      ← expCoeff_scale]
    congr 2
    funext m
    split_ifs with hm
    · simp
    · rw [map_smul, map_smul, lift_scaleGen_freeH, zpow_mul, zpow_natCast,
        Units.val_pow_eq_pow_val, smul_comm]
  · simp

/-- Factoring scalars out of a word with one inserted letter. -/
theorem smul_list_prod {A : Type*} [Ring A] [Algebra ℂ A] (L : List (ℂ × A)) :
    (L.map fun p => p.1 • p.2).prod = (L.map Prod.fst).prod • (L.map Prod.snd).prod := by
  induction L with
  | nil => simp
  | cons p L ih => simp [ih, smul_smul, mul_comm]

/-- `τ_a` multiplies the Drinfeld–Serre expression by a scalar. -/
theorem lift_scaleGen_freeSerre (s : ℤˣ) (i j : I) {m : ℕ} (r : Fin m → ℤ) (l : ℤ) :
    FreeAlgebra.lift ℂ (scaleGen C q a) (freeSerre C q s i j r l) =
      ((a ^ ((∑ p, r p) + l) : ℂˣ) : ℂ) • mk C q (freeSerre C q s i j r l) := by
  simp only [freeSerre, map_sum, map_smul, Finset.smul_sum, map_freeX_prod, lift_scaleGen_freeX]
  refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun t _ => ?_
  rw [smul_comm ((a ^ ((∑ p, r p) + l) : ℂˣ) : ℂ)]
  congr 1
  rw [show (List.ofFn fun p => ((a ^ r (π p) : ℂˣ) : ℂ) • mk C q (freeX s i (r (π p)))) =
      (List.ofFn fun p => (((a ^ r (π p) : ℂˣ) : ℂ), mk C q (freeX s i (r (π p))))).map
        (fun p => p.1 • p.2) by rw [List.map_ofFn]; rfl,
    ← List.map_take, ← List.map_drop, smul_list_prod, smul_list_prod, List.map_take, List.map_take,
    List.map_drop, List.map_drop, List.map_ofFn, List.map_ofFn]
  simp only [Function.comp_def, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  rw [mul_left_comm, mul_comm (List.drop t _).prod, List.prod_take_mul_prod_drop, List.prod_ofFn,
    zpow_add, Units.val_mul, mul_comm]
  congr 1
  rw [Equiv.prod_comp π fun p => ((a ^ r p : ℂˣ) : ℂ), ← Units.coe_prod]
  congr 1
  induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
  | empty => simp
  | cons p F hp ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add, ih]

/-- `τ_a` respects the relations. -/
theorem lift_scaleGen_rel {u v : FreeAlgebra ℂ (Gen I)} (hrel : Rel C q u v) :
    FreeAlgebra.lift ℂ (scaleGen C q a) u = FreeAlgebra.lift ℂ (scaleGen C q a) v := by
  have huv := mk_eq_of_rel hrel
  rcases hrel with ⟨s, rfl, rfl⟩ | ⟨g, rfl, rfl⟩ | ⟨s, i, rfl, rfl⟩ | ⟨i, j, rfl, rfl⟩ |
    ⟨i, j, r, rfl, rfl⟩ | ⟨s, i, j, r, rfl, rfl⟩ | ⟨i, j, r, t, rfl, rfl⟩ |
    ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨s, i, j, r, l, rfl, rfl⟩ | ⟨i, r, l, rfl, rfl⟩ |
    ⟨i, j, r, l, hij, rfl, rfl⟩ | ⟨s, i, j, r, l, hij, rfl, rfl⟩
  · simpa using huv
  · rcases g with ⟨s, i, r⟩ | ⟨i, r⟩ | g <;>
      simp only [map_mul, FreeAlgebra.lift_ι_apply, scaleGen, lift_scaleGen_freeC,
        mul_smul_comm, smul_mul_assoc] at huv ⊢
    · exact congrArg _ huv
    · exact congrArg _ huv
    · exact huv
  · simpa using huv
  · simpa using huv
  · simpa using congrArg (((a ^ (r : ℤ) : ℂˣ) : ℂ) • ·) huv
  · simp only [map_smul, map_mul, lift_scaleGen_freeK, lift_scaleGen_freeX, mul_smul_comm,
      smul_mul_assoc] at huv ⊢
    rw [huv, smul_comm]
  · simp only [map_sub, map_mul, lift_scaleGen_freeH, mul_smul_comm, smul_mul_assoc] at huv ⊢
    rw [smul_comm ((a ^ (t : ℤ) : ℂˣ) : ℂ), ← smul_sub, ← smul_sub, huv]
    split_ifs with hrt
    · rw [smul_smul, ← Units.val_mul, ← zpow_add, hrt, zpow_zero, Units.val_one,
        one_smul, map_smul, map_smul, map_sub, map_sub, lift_scaleGen_freeCPow,
        lift_scaleGen_freeCPow]
    · simp
  · simp only [map_sub, map_smul, map_mul, lift_scaleGen_freeH, lift_scaleGen_freeX,
      lift_scaleGen_freeCPow, mul_smul_comm, smul_mul_assoc] at huv ⊢
    rw [smul_comm ((a ^ (r : ℤ) : ℂˣ) : ℂ), ← smul_sub, ← smul_sub, huv, zpow_add, Units.val_mul]
    module
  · simp only [map_sub, map_smul, map_mul, lift_scaleGen_freeX, mul_smul_comm,
      smul_mul_assoc] at huv ⊢
    simp only [zpow_add, Units.val_mul, zpow_one]
    linear_combination (norm := module)
      (((a ^ r : ℂˣ) : ℂ) * (a : ℂ) * ((a ^ l : ℂˣ) : ℂ)) • huv
  · simp only [map_sub, map_smul, map_mul, lift_scaleGen_freeX, lift_scaleGen_freeCPow,
      lift_scaleGen_freePhi, mul_smul_comm, smul_mul_assoc] at huv ⊢
    simp only [zpow_add, Units.val_mul]
    linear_combination (norm := module) (((a ^ r : ℂˣ) : ℂ) * ((a ^ l : ℂˣ) : ℂ)) • huv
  · simp only [map_sub, map_mul, map_zero, lift_scaleGen_freeX, mul_smul_comm,
      smul_mul_assoc] at huv ⊢
    linear_combination (norm := module) (((a ^ r : ℂˣ) : ℂ) * ((a ^ l : ℂˣ) : ℂ)) • huv
  · rw [lift_scaleGen_freeSerre, huv, map_zero, smul_zero, map_zero]

/-- The grading automorphism `τ_a` of the quantum affine algebra, as an endomorphism. -/
noncomputable def scaleAffine : QuantumAffine C q →ₐ[ℂ] QuantumAffine C q :=
  QuantumAffine.lift (scaleGen C q a) fun _ _ => lift_scaleGen_rel C q a

/-- The grading automorphism `τ_a` of the loop algebra, as an endomorphism. -/
noncomputable def scaleLoop : QuantumLoop C q →ₐ[ℂ] QuantumLoop C q :=
  RingQuot.liftAlgHom ℂ ⟨(toLoop C q).comp (scaleAffine C q a), by
    rintro _ _ ⟨rfl, rfl⟩
    rw [AlgHom.comp_apply, AlgHom.comp_apply, map_one, map_one, scaleAffine, cHalf, lift_mk,
      lift_scaleGen_freeC]
    exact Borel.toLoop_cHalf (C := C) (q := q)⟩

variable {C q}

/-- The loop automorphism is induced by the affine one. -/
theorem scaleLoop_toLoop (u : QuantumAffine C q) :
    scaleLoop C q a (toLoop C q u) = toLoop C q (scaleAffine C q a u) :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

/-- `τ_a x^±_{i,r} = a^r x^±_{i,r}`. -/
@[simp]
theorem scaleAffine_x (s : ℤˣ) (i : I) (r : ℤ) :
    scaleAffine C q a (x C q s i r) = ((a ^ r : ℂˣ) : ℂ) • x C q s i r := by
  rw [scaleAffine, x, lift_mk, lift_scaleGen_freeX]

/-- `τ_a` fixes the `k_i^{±1}`. -/
@[simp]
theorem scaleAffine_k (s : ℤˣ) (i : I) :
    scaleAffine C q a (QuantumAffine.k C q s i) = QuantumAffine.k C q s i := by
  rw [scaleAffine, QuantumAffine.k, lift_mk, lift_scaleGen_freeK]

/-- `τ_a φ^±_{i,n} = a^n φ^±_{i,n}`. -/
@[simp]
theorem scaleAffine_phi (s : ℤˣ) (i : I) (n : ℤ) :
    scaleAffine C q a (phi C q s i n) = ((a ^ n : ℂˣ) : ℂ) • phi C q s i n := by
  rw [scaleAffine, phi, lift_mk, lift_scaleGen_freePhi]

/-- `τ_a` fixes the monomials in the `k_i`. -/
theorem scaleAffine_kMonomial (μ : I →₀ ℤ) :
    scaleAffine C q a (kMonomial C q μ : (QuantumAffine C q)ˣ) =
      (kMonomial C q μ : (QuantumAffine C q)ˣ) := by
  have h : ∀ i, Units.map (scaleAffine C q a : QuantumAffine C q →* QuantumAffine C q)
      (kUnit C q i) = kUnit C q i := fun i => Units.ext (scaleAffine_k a 1 i)
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add μ ν hμ hν => rw [kMonomial_add, Units.val_mul, map_mul, hμ, hν]
  | single i n =>
    rw [kMonomial_single]
    conv_rhs => rw [← h i, ← map_zpow]
    rfl

/-- `τ_a φ^±_{i,n} = a^n φ^±_{i,n}` in the loop algebra. -/
@[simp]
theorem scaleLoop_phi (s : ℤˣ) (i : I) (n : ℤ) :
    scaleLoop C q a (toLoop C q (phi C q s i n)) =
      ((a ^ n : ℂˣ) : ℂ) • toLoop C q (phi C q s i n) := by
  rw [scaleLoop_toLoop, scaleAffine_phi, map_smul]

/-- `τ_a` fixes the `k_i^{±1}` in the loop algebra. -/
@[simp]
theorem scaleLoop_k (s : ℤˣ) (i : I) :
    scaleLoop C q a (toLoop C q (QuantumAffine.k C q s i)) =
      toLoop C q (QuantumAffine.k C q s i) := by
  rw [scaleLoop_toLoop, scaleAffine_k]

/-- `τ_a x^±_{i,r} = a^r x^±_{i,r}` in the loop algebra. -/
@[simp]
theorem scaleLoop_x (s : ℤˣ) (i : I) (r : ℤ) :
    scaleLoop C q a (toLoop C q (x C q s i r)) =
      ((a ^ r : ℂˣ) : ℂ) • toLoop C q (x C q s i r) := by
  rw [scaleLoop_toLoop, scaleAffine_x, map_smul]

variable [Fintype I] [DecidableEq I]

/-- `τ_a` multiplies Beck's element of the node `0` by `a`. -/
theorem scaleAffine_eZero (l : List I) (j : I) :
    scaleAffine C q a (eZero C q l j) = (a : ℂ) • eZero C q l j := by
  have h : ∀ l : List I, scaleAffine C q a (l.foldr (wOperator C q (-1)) (x C q (-1) j 1)) =
      (a : ℂ) • l.foldr (wOperator C q (-1)) (x C q (-1) j 1) := fun l => by
    induction l with
    | nil => simp
    | cons m l ih =>
      rw [List.foldr_cons]
      generalize l.foldr (wOperator C q (-1)) (x C q (-1) j 1) = b at ih
      simp [wOperator, ih, smul_sub]
  rw [eZero, map_mul, h, kTheta, scaleAffine_kMonomial, smul_mul_assoc]

/-- `τ_a` maps the Borel algebra into itself. -/
theorem scaleLoop_mem_borel {u : QuantumLoop C q} (hu : u ∈ borel C q) :
    scaleLoop C q a u ∈ borel C q := by
  refine (Algebra.adjoin_le ?_ : borel C q ≤ (borel C q).comap (scaleLoop C q a)) hu
  rintro _ (⟨s, i, rfl⟩ | ⟨i, rfl⟩ | ⟨l, j, h, rfl⟩) <;> rw [SetLike.mem_coe, Subalgebra.mem_comap,
    scaleLoop_toLoop]
  · rw [scaleAffine_k]
    exact Algebra.subset_adjoin (Or.inl ⟨s, i, rfl⟩)
  · rw [scaleAffine_x, zpow_zero, Units.val_one, one_smul]
    exact Algebra.subset_adjoin (Or.inr (Or.inl ⟨i, rfl⟩))
  · rw [scaleAffine_eZero, map_smul]
    exact Subalgebra.smul_mem _
      (Algebra.subset_adjoin (R := ℂ) (s := borelGenerators C q) (Or.inr (Or.inr ⟨l, j, h, rfl⟩))) _

omit [Fintype I] [DecidableEq I] in
/-- `τ_b τ_a` is the identity when `b a = 1`. -/
theorem scaleLoop_scaleLoop {b : ℂˣ} (hba : b * a = 1) (u : QuantumLoop C q) :
    scaleLoop C q b (scaleLoop C q a u) = u := by
  refine DFunLike.congr_fun (?_ : (scaleLoop C q b).comp (scaleLoop C q a) = AlgHom.id ℂ _) u
  refine RingQuot.ringQuot_ext' _ _ _ (algHom_ext fun g => ?_)
  change scaleLoop C q b (scaleLoop C q a (toLoop C q _)) = toLoop C q _
  rw [scaleLoop_toLoop, scaleLoop_toLoop]
  congr 1
  rcases g with ⟨s, i, r⟩ | ⟨i, r⟩ | g <;>
    simp only [scaleAffine, lift_mk, FreeAlgebra.lift_ι_apply, scaleGen, map_smul, x, h, freeX,
      freeH, smul_smul, ← Units.val_mul, ← mul_zpow, mul_comm a b, hba, one_zpow, Units.val_one,
      one_smul]

/-- The grading automorphism `τ_a` of the Borel algebra. -/
noncomputable def scaleBorel : borel C q ≃ₐ[ℂ] borel C q :=
  AlgEquiv.ofAlgHom
    (((scaleLoop C q a).comp (borel C q).val).codRestrict _ fun u => scaleLoop_mem_borel a u.2)
    (((scaleLoop C q a⁻¹).comp (borel C q).val).codRestrict _ fun u => scaleLoop_mem_borel a⁻¹ u.2)
    (AlgHom.ext fun _ => Subtype.ext (scaleLoop_scaleLoop a⁻¹ (mul_inv_cancel a) _))
    (AlgHom.ext fun _ => Subtype.ext (scaleLoop_scaleLoop a (inv_mul_cancel a) _))

/-- The underlying map of `scaleBorel`. -/
@[simp]
theorem coe_scaleBorel (u : borel C q) :
    ((scaleBorel a u : borel C q) : QuantumLoop C q) = scaleLoop C q a u :=
  rfl

end Borel

end GarsideBaxter
