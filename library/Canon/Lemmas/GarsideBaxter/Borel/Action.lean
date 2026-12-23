/-
Elements of the loop algebra as operators on modules over the Borel algebra.
-/
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExpCoeff
import Canon.QuantumGroup.QuantumAffineBorel

/-!
# Operators on modules over the Borel algebra

An element of the quantum loop algebra acts on a module over `U_q(𝔟)` as soon as it lies in
`U_q(𝔟)`.  Extending by zero gives operators `xPlus`, `xMinus` and `phiPlus` for all modes, whose
algebraic laws hold for the modes that lie in the Borel algebra.

## Main declarations

* `GarsideBaxter.Borel.act`, `xPlus`, `xMinus`, `phiPlus`.
* `GarsideBaxter.Borel.isHighestLWeight_iff`.
* `GarsideBaxter.Borel.isHighestLWeight_of_generator`, `GarsideBaxter.Borel.exists_generator`.
* `GarsideBaxter.Borel.act_apply_mem_weightSpace`: an element of weight `χ` moves weights by `χ`.
-/

open Module QuantumGroup QuantumGroup.QuantumAffine

namespace GarsideBaxter

namespace Borel

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)
/-- The element `e_0` along a path, in the Borel algebra. -/
noncomputable def eNought (p : {p : List I × I // IsHighestRootPath C p.1 p.2}) : borel C q :=
  ⟨toLoop C q (eZero C q p.1.1 p.1.2),
    Algebra.subset_adjoin (Or.inr (Or.inr ⟨p.1.1, p.1.2, p.2, rfl⟩))⟩

variable (V : Type*) [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V]

open scoped Classical in
/-- The action of an element of the loop algebra on a module over the Borel algebra, zero outside
the Borel algebra. -/
noncomputable def act (u : QuantumLoop C q) : End ℂ V :=
  if h : u ∈ borel C q then Algebra.lsmul ℂ ℂ V (⟨u, h⟩ : borel C q) else 0

/-- The operator of `x^+_{i,r}`. -/
noncomputable def xPlus (i : I) (r : ℤ) : End ℂ V :=
  act C q V (toLoop C q (x C q 1 i r))

/-- The operator of `x^-_{i,r}`. -/
noncomputable def xMinus (i : I) (r : ℤ) : End ℂ V :=
  act C q V (toLoop C q (x C q (-1) i r))

/-- The operator of `φ^+_{i,n}`. -/
noncomputable def phiPlus (i : I) (n : ℕ) : End ℂ V :=
  act C q V (toLoop C q (phi C q 1 i n))

variable {C q V}

/-- The value inside the Borel algebra. -/
theorem act_apply {u : QuantumLoop C q} (h : u ∈ borel C q) (v : V) :
    act C q V u v = (⟨u, h⟩ : borel C q) • v := by
  simp [act, h]

/-- The value on an element of the Borel algebra. -/
@[simp]
theorem act_coe (b : borel C q) : act C q V (b : QuantumLoop C q) = Algebra.lsmul ℂ ℂ V b := by
  ext v
  rw [act_apply b.2]
  rfl

/-- The unit acts as the identity. -/
@[simp]
theorem act_one : act C q V 1 = 1 := by
  ext v
  rw [act_apply (one_mem _)]
  exact one_smul _ v

/-- Zero acts as zero. -/
@[simp]
theorem act_zero : act C q V 0 = 0 := by
  ext v
  rw [act_apply (zero_mem _)]
  exact zero_smul _ v

/-- Products. -/
theorem act_mul {u w : QuantumLoop C q} (hu : u ∈ borel C q) (hw : w ∈ borel C q) :
    act C q V (u * w) = act C q V u * act C q V w := by
  ext v
  rw [End.mul_apply, act_apply (mul_mem hu hw), act_apply hu, act_apply hw, ← mul_smul]
  rfl

/-- Sums. -/
theorem act_add {u w : QuantumLoop C q} (hu : u ∈ borel C q) (hw : w ∈ borel C q) :
    act C q V (u + w) = act C q V u + act C q V w := by
  ext v
  rw [LinearMap.add_apply, act_apply (add_mem hu hw), act_apply hu, act_apply hw, ← add_smul]
  rfl

/-- Differences. -/
theorem act_sub {u w : QuantumLoop C q} (hu : u ∈ borel C q) (hw : w ∈ borel C q) :
    act C q V (u - w) = act C q V u - act C q V w := by
  rw [eq_sub_iff_add_eq, ← act_add (sub_mem hu hw) hw, sub_add_cancel]

/-- Scalar multiples. -/
theorem act_smul (c : ℂ) {u : QuantumLoop C q} (hu : u ∈ borel C q) :
    act C q V (c • u) = c • act C q V u := by
  ext v
  rw [LinearMap.smul_apply, act_apply (Subalgebra.smul_mem _ hu c), act_apply hu, ← smul_assoc]
  rfl

/-- The image of `k_i^{±1}` lies in the Borel algebra. -/
theorem toLoop_k_mem_borel (s : ℤˣ) (i : I) :
    toLoop C q (QuantumAffine.k C q s i) ∈ borel C q :=
  (QuantumAffine.Borel.k C q s i).2

/-- The image of `e_i` lies in the Borel algebra. -/
theorem toLoop_x_zero_mem_borel (i : I) : toLoop C q (x C q 1 i 0) ∈ borel C q :=
  (QuantumAffine.Borel.e C q i).2

/-- The zero mode `φ^+_{i,0}` is `k_i`. -/
theorem phiPlus_zero_apply (i : I) (v : V) :
    phiPlus C q V i 0 v = QuantumAffine.Borel.k C q 1 i • v := by
  rw [phiPlus, Nat.cast_zero, phi_zero, act_apply (toLoop_k_mem_borel 1 i)]
  rfl

/-- The zero mode `x^+_{i,0}` is `e_i`. -/
theorem xPlus_zero_apply (i : I) (v : V) :
    xPlus C q V i 0 v = QuantumAffine.Borel.e C q i • v := by
  rw [xPlus, act_apply (toLoop_x_zero_mem_borel i)]
  rfl

/-- A nonzero generator killed by the `e_i`, on which the `φ^+_{i,m}` act by the coefficients of
`Ψ`, makes a module one of highest ℓ-weight `Ψ`. -/
theorem isHighestLWeight_of_generator {Ψ : I → PowerSeries ℂ} {v : V} (hv : v ≠ 0)
    (hspan : Submodule.span (borel C q) {v} = ⊤)
    (he : ∀ i, QuantumAffine.Borel.e C q i • v = 0)
    (hφ : ∀ (i : I) (m : ℕ), ∃ h : toLoop C q (phi C q 1 i m) ∈ borel C q,
      (⟨_, h⟩ : borel C q) • v = PowerSeries.coeff m (Ψ i) • v) :
    QuantumAffine.Borel.IsHighestLWeight C q V Ψ := by
  refine ⟨fun i hi => hv ?_, v, hspan, he, hφ⟩
  obtain ⟨h, hv₀⟩ := hφ i 0
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hi, zero_smul] at hv₀
  have hb : (⟨_, h⟩ : borel C q) = QuantumAffine.Borel.k C q 1 i :=
    Subtype.ext (by simp [QuantumAffine.Borel.k, phi_zero])
  have hinv : QuantumAffine.Borel.k C q (-1) i * QuantumAffine.Borel.k C q 1 i = 1 :=
    Subtype.ext (by simp [QuantumAffine.Borel.k, ← map_mul,
      show QuantumAffine.k C q (-1) i * QuantumAffine.k C q 1 i = 1 by
        simpa using k_mul_k_neg (C := C) (q := q) (-1) i])
  rw [hb] at hv₀
  simpa [smul_smul, hinv] using congrArg (QuantumAffine.Borel.k C q (-1) i • ·) hv₀

/-- A nonzero module of highest ℓ-weight `Ψ` has a nonzero generator killed by the `e_i` on which
the `φ^+_{i,m}` act by the coefficients of `Ψ`. -/
theorem exists_generator [Nontrivial V] {Ψ : I → PowerSeries ℂ}
    (hV : QuantumAffine.Borel.IsHighestLWeight C q V Ψ) :
    ∃ v : V, v ≠ 0 ∧ Submodule.span (borel C q) {v} = ⊤ ∧
      (∀ i, QuantumAffine.Borel.e C q i • v = 0) ∧
      ∀ (i : I) (m : ℕ), ∃ h : toLoop C q (phi C q 1 i m) ∈ borel C q,
        (⟨_, h⟩ : borel C q) • v = PowerSeries.coeff m (Ψ i) • v := by
  obtain ⟨-, v, hspan, hv⟩ := hV
  refine ⟨v, ?_, hspan, hv⟩
  rintro rfl
  simp at hspan

/-- A simple module of highest ℓ-weight is nonzero. -/
theorem nontrivial_of_isSimpleOfLWeight {Ψ : I → PowerSeries ℂ}
    (hV : QuantumAffine.Borel.IsSimpleOfLWeight C q V Ψ) : Nontrivial V :=
  have := hV.1
  IsSimpleModule.nontrivial (borel C q) V

/-- The highest ℓ-weight condition on a nonzero module in terms of the operators. -/
theorem isHighestLWeight_iff [Nontrivial V]
    (hphi : ∀ (i : I) (n : ℕ), toLoop C q (phi C q 1 i n) ∈ borel C q)
    {Ψ : I → PowerSeries ℂ} :
    QuantumAffine.Borel.IsHighestLWeight C q V Ψ ↔
      ∃ v : V, v ≠ 0 ∧ Submodule.span (borel C q) {v} = ⊤ ∧
        (∀ i, xPlus C q V i 0 v = 0) ∧
        ∀ i n, phiPlus C q V i n v = PowerSeries.coeff n (Ψ i) • v := by
  simp only [xPlus_zero_apply]
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨v, hv, hspan, he, hφ⟩ := exists_generator h
    refine ⟨v, hv, hspan, he, fun i n => ?_⟩
    obtain ⟨hn, hvn⟩ := hφ i n
    rwa [phiPlus, act_apply hn]
  · rintro ⟨v, hv, hspan, he, hφ⟩
    refine isHighestLWeight_of_generator hv hspan he fun i n => ⟨hphi i n, ?_⟩
    have h := hφ i n
    rwa [phiPlus, act_apply (hphi i n)] at h

/-- An element of weight `χ` of the loop algebra moves the weight spaces by `χ`. -/
theorem act_apply_mem_weightSpace {u : QuantumLoop C q} (hu : u ∈ borel C q) {χ : I → ℂˣ}
    (hχ : ∀ i, toLoop C q (QuantumAffine.k C q 1 i) * u =
      (χ i : ℂ) • (u * toLoop C q (QuantumAffine.k C q 1 i)))
    {ω : I → ℂˣ} {v : V} (hv : v ∈ QuantumAffine.Borel.weightSpace C q V ω) :
    act C q V u v ∈ QuantumAffine.Borel.weightSpace C q V (ω * χ) := by
  simp only [QuantumAffine.Borel.weightSpace, Submodule.mem_iInf, End.mem_eigenspace_iff,
    Algebra.lsmul_apply] at hv ⊢
  intro i
  have hk : ∀ w : V, QuantumAffine.Borel.k C q 1 i • w =
      act C q V (toLoop C q (QuantumAffine.k C q 1 i)) w :=
    fun w => (act_apply (toLoop_k_mem_borel 1 i) w).symm
  rw [hk, ← End.mul_apply, ← act_mul (toLoop_k_mem_borel 1 i) hu, hχ i,
    act_smul _ (mul_mem hu (toLoop_k_mem_borel 1 i)), act_mul hu (toLoop_k_mem_borel 1 i),
    LinearMap.smul_apply, End.mul_apply, ← hk, hv i, map_smul, smul_smul, Pi.mul_apply,
    Units.val_mul, mul_comm (ω i : ℂ)]

end Borel

end GarsideBaxter
