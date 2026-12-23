/-
The transfer matrices of finite-dimensional modules as finite sums over weights.
-/
import Canon.Lemmas.GarsideBaxter.Baxter.Restrict
import Canon.Lemmas.GarsideBaxter.Borel.DrinfeldModes
import Canon.Lemmas.GarsideBaxter.Transfer.Basic
import Canon.Lemmas.QuantumAffine.WeightSpaceIndep
import Canon.Lemmas.RootSystem.LevelWeights

/-!
# Evaluation of transfer matrices

The imaginary degrees have root zero, so the coefficients of a transfer matrix preserve the weight
spaces of the second factor, on each of which the Cartan factor is a scalar.  For a
finite-dimensional module of type 1 only finitely many weights contribute, so at a point `u` of the
torus a transfer matrix is a finite sum and preserves the weight spaces.

## Main declarations

* `GarsideBaxter.Transfer.cartanFactor_apply_of_mem`.
* `GarsideBaxter.Transfer.transferCoefficient_mem_weightSpace`.
* `GarsideBaxter.Transfer.transferMatrix_restrict_eq_sum`.
* `GarsideBaxter.Transfer.transferMatrix_restrict_mem_weightSpace`.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open GarsideBaxter.Borel (loopK)
open scoped ModuleCat

namespace GarsideBaxter.Transfer

section projection

variable {ι V : Type*} [AddCommGroup V] [Module ℂ V] {p : ι → Submodule ℂ V}

/-- A member of a spanning independent family is complementary to the sum of the others. -/
theorem isCompl_iSup_ne (hind : iSupIndep p) (htop : ⨆ i, p i = ⊤) (i : ι) :
    IsCompl (p i) (⨆ j ≠ i, p j) := by
  refine ⟨hind i, codisjoint_iff.2 (top_le_iff.1 ?_)⟩
  rw [← htop]
  refine iSup_le fun j => ?_
  rcases eq_or_ne j i with rfl | h
  · exact le_sup_left
  · exact le_trans (le_iSup₂ (f := fun j (_ : j ≠ i) => p j) j h) le_sup_right

/-- The projection to a member fixes it. -/
theorem componentProjection_apply_of_mem (hind : iSupIndep p) (htop : ⨆ i, p i = ⊤) {i : ι}
    {v : V} (hv : v ∈ p i) : (componentProjection p i v : V) = v := by
  rw [componentProjection, dif_pos (isCompl_iSup_ne hind htop i)]
  exact congrArg Subtype.val (Submodule.projectionOnto_apply_left _ ⟨v, hv⟩)

/-- The projection to a member kills the others. -/
theorem componentProjection_apply_of_ne (hind : iSupIndep p) (htop : ⨆ i, p i = ⊤) {i j : ι}
    (h : j ≠ i) {v : V} (hv : v ∈ p j) : componentProjection p i v = 0 := by
  rw [componentProjection, dif_pos (isCompl_iSup_ne hind htop i)]
  exact (Submodule.projectionOnto_apply_eq_zero_iff _).2
    (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem h hv))

end projection

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

variable (C) in
/-- The imaginary degrees have root zero. -/
theorem degreeRoot_imaginaryDegree (m : ℕ) : degreeRoot C (imaginaryDegree C m) = 0 := by
  funext i
  have h := C.highestRoot_nonneg i
  simp only [degreeRoot, Loop.affineRoot, Fintype.sum_option, imaginaryDegree, Finset.sum_apply,
    Pi.smul_apply, Pi.neg_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Pi.zero_apply, Nat.cast_mul,
    Int.toNat_of_nonneg h]
  ring

/-- The operator `q^{-(λ, ·)}` is a scalar on each weight space. -/
theorem cartanFactor_apply_of_mem (hq : ¬ IsOfFinOrder q) (h : ℂ) (y : I → ℤ)
    (W : TypeOneModule C q) {z : I → ℤ} {w : W} (hw : w ∈ QuantumAffine.weightSpace C q W z) :
    cartanFactor C q h y W w = Complex.exp (-h * (weightPairing C y z : ℂ)) • w := by
  classical
  have hind :=
    QuantumAffine.iSupIndep_weightSpace (C := C) (V := W) (Borel.not_isOfFinOrder_qPow hq)
  have htop := W.typeOne.2
  set g : (I → ℤ) → End ℂ W := fun x => Complex.exp (-h * (weightPairing C y x : ℂ)) •
    ((QuantumAffine.weightSpace C q W x).subtype ∘ₗ
      componentProjection (QuantumAffine.weightSpace C q W) x) with hg
  have hfin : (Function.support g).Finite := by
    refine (WellFoundedGT.finite_ne_bot_of_iSupIndep hind).subset fun x hx => ?_
    intro hbot
    refine hx (LinearMap.ext fun u => ?_)
    have := (Submodule.eq_bot_iff _).1 hbot _
      (componentProjection (QuantumAffine.weightSpace C q W) x u).2
    simp [hg, this]
  change (∑ᶠ x, g x) w = _
  rw [← LinearMap.applyₗ_apply_apply w, map_finsum _ hfin, finsum_eq_single _ z fun x hx => ?_]
  · simp [hg, componentProjection_apply_of_mem hind htop hw]
  · simp [hg, componentProjection_apply_of_ne hind htop (Ne.symm hx) hw]

section coefficient

variable {e₀ : borel C q} {f₀ : QuantumLoop C q}
  {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q}

/-- The coefficients of a transfer matrix preserve the weight spaces. -/
theorem transferCoefficient_mem_weightSpace (hq : ¬ IsOfFinOrder q)
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) (h : ℂ) (V : ModuleCat.{0} (borel C q))
    (W : TypeOneModule C q) (m : ℕ) (y : I → ℤ) {z : I → ℤ} {w : W}
    (hw : w ∈ QuantumAffine.weightSpace C q W z) :
    twistedTrace C q Θ h V W m y w ∈ QuantumAffine.weightSpace C q W z := by
  rw [transferCoefficient_def, End.mul_apply, cartanFactor_apply_of_mem hq h y W hw, map_smul]
  refine Submodule.smul_mem _ _ ?_
  set L := TensorProduct.lift
    ((LinearMap.lsmul ℂ (End ℂ W)).compl₁₂ (weightTrace C q V y) W.loopEnd.toLinearMap)
  refine (Submodule.span_le (p := (QuantumAffine.weightSpace C q W z).comap
    ((LinearMap.applyₗ w).comp L))).2 ?_ (rMatrix_mem_span hΘ (imaginaryDegree C m))
  rintro _ ⟨l, l', -, hl', rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply]
  simp only [L, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.lsmul_apply,
    LinearMap.smul_apply, AlgHom.toLinearMap_apply]
  refine Submodule.smul_mem _ _ ?_
  have hW : (l'.map (nodeF C q f₀)).prod ∈
      adWeight C (qPow C q) (loopK C q) (-degreeRoot C (imaginaryDegree C m)) :=
    mem_adWeight_of_mem_loweringSpan (rMatrix_nodePair hΘ) (Submodule.subset_span ⟨l', hl', rfl⟩)
  rw [degreeRoot_imaginaryDegree, neg_zero] at hW
  simpa [C.toWeight_zero] using loopEnd_mem_weightSpace hW hw

/-- A weight that does not occur in `V` has no coefficient. -/
theorem transferCoefficient_eq_zero (h : ℂ) (V : ModuleCat.{0} (borel C q))
    (W : TypeOneModule C q) (m : ℕ) {y : I → ℤ}
    (hy : Borel.weightSpace C q V (Borel.weightCharacter C q y) = ⊥) :
    twistedTrace C q Θ h V W m y = 0 := by
  have ht : weightTrace C q V y = 0 := by
    refine LinearMap.ext fun x => ?_
    have := Submodule.subsingleton_iff_eq_bot.2 hy
    simp [weightTrace, Subsingleton.elim (componentProjection _ _ ∘ₗ Algebra.lsmul ℂ ℂ V x ∘ₗ
      (Borel.weightSpace C q V (Borel.weightCharacter C q y)).subtype) 0]
  rw [transferCoefficient_def, ht]
  have : (LinearMap.lsmul ℂ (End ℂ W)).compl₁₂ (0 : borel C q →ₗ[ℂ] ℂ) W.loopEnd.toLinearMap = 0 :=
    LinearMap.ext fun a => LinearMap.ext fun b => by simp
  rw [this]
  refine mul_eq_zero_of_left (LinearMap.ext fun w => ?_) _
  induction Θ (imaginaryDegree C m) using TensorProduct.induction_on <;> simp_all

end coefficient

section restrict

variable {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q} (V : TypeOneModule C q)

variable {V} in
/-- The transfer matrix of a module of type 1 is a sum over any finite set of weights that
contains those of the module. -/
theorem transferMatrix_restrict_eq_sum (h : ℂ) (W : TypeOneModule C q) (u : I → ℂˣ) (m : ℕ)
    {S : Finset (I → ℤ)} (hS : ∀ y, QuantumAffine.weightSpace C q V y ≠ ⊥ → y ∈ S) :
    (torusSum (twistedTrace C q Θ h (Borel.restrict C q V) W m) u) =
      ∑ y ∈ S, ((∏ i, u i ^ y i : ℂˣ) : ℂ) •
        twistedTrace C q Θ h (Borel.restrict C q V) W m y := by
  rw [transferMatrix_def]
  refine finsum_eq_sum_of_support_subset _ fun y hy => Finset.mem_coe.2 (hS y fun hbot => hy ?_)
  dsimp only
  rw [transferCoefficient_eq_zero h _ W m
    (by rw [Baxter.weightSpace_restrict, hbot, Submodule.map_bot]), smul_zero]

omit [Fintype I] [DecidableEq I] in
/-- A module of type 1 has finitely many weights. -/
theorem finite_setOf_weightSpace_ne_bot (hq : ¬ IsOfFinOrder q) :
    {y : I → ℤ | QuantumAffine.weightSpace C q V y ≠ ⊥}.Finite :=
  WellFoundedGT.finite_ne_bot_of_iSupIndep
    (QuantumAffine.iSupIndep_weightSpace (Borel.not_isOfFinOrder_qPow hq))

/-- **Transfer matrices preserve the weight spaces.** -/
theorem transferMatrix_restrict_mem_weightSpace (hq : ¬ IsOfFinOrder q) {e₀ : borel C q}
    {f₀ : QuantumLoop C q} (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) (h : ℂ) (W : TypeOneModule C q)
    (u : I → ℂˣ) (m : ℕ) {z : I → ℤ} {w : W} (hw : w ∈ QuantumAffine.weightSpace C q W z) :
    (torusSum (twistedTrace C q Θ h (Borel.restrict C q V) W m) u) w ∈
      QuantumAffine.weightSpace C q W z := by
  rw [transferMatrix_restrict_eq_sum h W u m (S := (finite_setOf_weightSpace_ne_bot V hq).toFinset)
    fun y hy => (Set.Finite.mem_toFinset _).2 hy, LinearMap.sum_apply]
  exact sum_mem fun y _ => Submodule.smul_mem _ _
    (transferCoefficient_mem_weightSpace hq hΘ h _ W m y hw)

end restrict

end GarsideBaxter.Transfer
