/-
Transfer matrices of tensor products over the Borel algebra.
-/
import Canon.Lemmas.GarsideBaxter.QChar.TensorWeight
import Canon.Lemmas.GarsideBaxter.Transfer.CartanPairing
import Canon.Lemmas.GarsideBaxter.Transfer.Hexagon
import Canon.Lemmas.GarsideBaxter.Transfer.Trace

/-!
# Transfer matrices are multiplicative

On a tensor product of two modules of category `O` the first hexagon identity splits the trace of
`Θ_{nδ}`: only the components of imaginary degree have traces, so the coefficients of the transfer
matrix of the product are the convolutions of those of the factors, in `z` and in `u`.

## Main statements

* `GarsideBaxter.Transfer.exists_isCoproduct`.
* `GarsideBaxter.Transfer.transferCoefficient_tensor`.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open GarsideBaxter.Borel (loopK)
open scoped ModuleCat

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {e₀ : borel C q} {f₀ : QuantumLoop C q}

/-- A property of weights that holds for zero, sums and the `± α_i` holds for all weights. -/
theorem torus_induction {P : (I → ℤ) → Prop} (h0 : P 0)
    (hadd : ∀ μ ν, P μ → P ν → P (μ + ν))
    (hsingle : ∀ (i : I) (s : ℤˣ), P ((s : ℤ) • Pi.single i 1))
    (μ : I → ℤ) : P μ := by
  rw [← Finset.univ_sum_single μ]
  refine Finset.sum_induction _ P hadd h0 fun i _ => ?_
  induction μ i using Int.induction_on with
  | zero => simpa using h0
  | succ n ih =>
    rw [Pi.single_add]
    exact hadd _ _ ih (by simpa using hsingle i 1)
  | pred n ih =>
    rw [sub_eq_add_neg, Pi.single_add]
    exact hadd _ _ ih (by simpa [Pi.single_neg] using hsingle i (-1))

/-- **The coproduct of a tensor product.** The maps of `T = M ⊗ N` are identified with those of
the tensor product of the spaces so that the generators act by `Δ`. -/
theorem exists_isCoproduct (hp : IsNodeZeroPair C q e₀ f₀) {M N T : ModuleCat.{0} (borel C q)}
    (hT : Borel.IsTensorProduct C q ![M, N] T) :
    ∃ ψ : M ⊗[ℂ] N ≃ₗ[ℂ] T,
      IsCoproduct C q e₀ ((ψ.conjAlgEquiv ℂ).toAlgHom.comp
        (Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ) (M := M) (N := N))) := by
  obtain ⟨φ, ρ, hρ, hk, he, h0⟩ := QChar.exists_tensorAction hT
  set ψ : M ⊗[ℂ] N ≃ₗ[ℂ] T := (TensorProduct.comm ℂ M N).trans φ
  set Φ := (ψ.conjAlgEquiv ℂ).toAlgHom.comp
    (Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ) (M := M) (N := N))
  refine ⟨ψ, ?_, ?_⟩
  all_goals
    have hΦ : ∀ (f : End ℂ M) (g : End ℂ N) (m : M) (n : N),
        Φ (f ⊗ₜ g) (ψ (m ⊗ₜ n)) = φ (g n ⊗ₜ f m) := fun f g m n => by
      simp [Φ, ψ, LinearEquiv.conjAlgEquiv, Module.endTensorEndAlgHom_apply]
    have hext : ∀ f g : End ℂ T, (∀ m n, f (ψ (m ⊗ₜ n)) = g (ψ (m ⊗ₜ n))) → f = g :=
      fun f g h => LinearMap.ext fun x => by
        obtain ⟨z, rfl⟩ := ψ.surjective x
        exact LinearMap.congr_fun (f := f ∘ₗ ψ.toLinearMap) (g := g ∘ₗ ψ.toLinearMap)
          (TensorProduct.ext' h) z
    have hact : ∀ b m n, Algebra.lsmul ℂ ℂ T b (ψ (m ⊗ₜ n)) = φ (ρ b (n ⊗ₜ m)) := fun b m n =>
      (hρ b _).symm
  · refine torus_induction ?_ (fun μ ν hμ hν => ?_) fun i s => ?_
    · simp only [torus_zero, map_one]
      exact Φ.toRingHom.map_one.symm
    · simp only [← torus_mul_torus, map_mul, hμ, hν]
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul]
    · have hs : torus C q ((s : ℤ) • Pi.single i 1) = QuantumAffine.Borel.k C q s i :=
        (nodeK_eq_torus (C := C) (q := q) s (some i)).symm
      refine hext _ _ fun m n => ?_
      rw [hs, hact, hk, hΦ]
      rfl
  · intro o
    refine hext _ _ fun m n => ?_
    rw [LinearMap.add_apply, hΦ, hΦ, hact]
    cases o with
    | some i =>
      rw [show nodeE C q e₀ (some i) = QuantumAffine.Borel.e C q i from rfl, he,
        LinearMap.add_apply, map_add, add_comm]
      rfl
    | none =>
      obtain ⟨l, j, hlj, ⟨c, hc⟩, -, -⟩ := isNodeZeroPair_iff.1 hp
      have hc' : nodeE C q e₀ none = (c : ℂ) • GarsideBaxter.Borel.eNought C q ⟨(l, j), hlj⟩ :=
        Subtype.ext hc
      rw [hc', map_smul, h0 l j hlj, LinearMap.smul_apply, map_smul, LinearMap.add_apply, map_add,
        smul_add, add_comm, ← map_smul φ, ← map_smul φ]
      simp [map_smul, tmul_smul, smul_tmul', nodeK]

/-- A submultiple of `nδ` of root zero is imaginary. -/
theorem eq_imaginaryDegree_of_degreeRoot_eq_zero {β : Option I → ℕ} (h : degreeRoot C β = 0) :
    β = imaginaryDegree C (β none) :=
  degreeRoot_injOn C (β none) rfl rfl (h.trans (degreeRoot_imaginaryDegree C _).symm)

variable {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q}

/-- **The transfer matrix of a tensor product** is the product of those of the factors. -/
theorem transferCoefficient_tensor (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hdet : DetectsLowering C q e₀ f₀) (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) (h : ℂ)
    {M N T : ModuleCat.{0} (borel C q)} (hM : Borel.IsCategoryO C q M)
    (hN : Borel.IsCategoryO C q N) (hTO : Borel.IsCategoryO C q T)
    (hT : Borel.IsTensorProduct C q ![M, N] T)
    (hlat : ∀ ω, Borel.weightSpace C q M ω ≠ ⊥ → ∃ y, ω = Borel.weightCharacter C q y)
    (W : TypeOneModule C q) (n : ℕ) (y : I → ℤ) {S : Finset ((I → ℤ) × (I → ℤ))}
    (hS : ∀ p ∈ S, p.1 + p.2 = y)
    (hS' : ∀ y₁ y₂, y₁ + y₂ = y → Borel.weightSpace C q M (Borel.weightCharacter C q y₁) ≠ ⊥ →
      Borel.weightSpace C q N (Borel.weightCharacter C q y₂) ≠ ⊥ → (y₁, y₂) ∈ S) :
    twistedTrace C q Θ h T W n y = ∑ m ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ p ∈ S,
      twistedTrace C q Θ h M W m.1 p.1 * twistedTrace C q Θ h N W m.2 p.2 := by
  classical
  obtain ⟨ψ, hΦ⟩ := exists_isCoproduct (rMatrix_nodePair hΘ) hT
  set Φ := (ψ.conjAlgEquiv ℂ).toAlgHom.comp
    (Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ) (M := M) (N := N))
  let part := fun (V : ModuleCat.{0} (borel C q)) (z : I → ℤ) => TensorProduct.lift
    ((LinearMap.lsmul ℂ (End ℂ W)).compl₁₂ (weightTrace C q V z) W.loopEnd.toLinearMap)
  let Λ : End ℂ T ⊗[ℂ] QuantumLoop C q →ₗ[ℂ] End ℂ W := TensorProduct.lift
    ((LinearMap.lsmul ℂ (End ℂ W)).compl₁₂
      (blockTrace (Borel.weightSpace C q T) (Borel.weightCharacter C q y)) W.loopEnd.toLinearMap)
  have hΛ : ∀ x, part T y x =
      Λ (Algebra.TensorProduct.map (Algebra.lsmul ℂ ℂ T) (AlgHom.id ℂ _) x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a l => rfl
    | add a b ha hb => simp only [map_add, ha, hb]
  have hinj := weightCharacter_injective (C := C) hq
  have hchar : ∀ y₁ y₂, Borel.weightCharacter C q (y₁ + y₂) =
      Borel.weightCharacter C q y₁ * Borel.weightCharacter C q y₂ := fun y₁ y₂ => funext fun i => by
    simp [Borel.weightCharacter, zpow_add]
  have htr : ∀ (f : End ℂ M) (g : End ℂ N),
      blockTrace (Borel.weightSpace C q T) (Borel.weightCharacter C q y) (Φ (f ⊗ₜ g)) =
        ∑ p ∈ S, blockTrace (Borel.weightSpace C q M) (Borel.weightCharacter C q p.1) f *
          blockTrace (Borel.weightSpace C q N) (Borel.weightCharacter C q p.2) g := by
    intro f g
    have := hTO.2.1 (Borel.weightCharacter C q y)
    have hemb : Function.Injective fun p : (I → ℤ) × (I → ℤ) =>
        (Borel.weightCharacter C q p.1, Borel.weightCharacter C q p.2) := fun p p' hp =>
      Prod.ext (hinj (congrArg Prod.fst hp)) (hinj (congrArg Prod.snd hp))
    have key := blockTrace_tensor (Borel.iSupIndep_weightSpace C q M) hM.1
      (Borel.iSupIndep_weightSpace C q N) hN.1 (Borel.iSupIndep_weightSpace C q T) hTO.1 ψ (· * ·)
      (fun a b m hm k hk => QChar.mem_weightSpace.2 fun i => ?_) (Borel.weightCharacter C q y)
      (S.map ⟨_, hemb⟩) (fun p hp => ?_) (fun a b hab ha hb => ?_)
      (fun p _ => ⟨hM.2.1 _, hN.2.1 _⟩) f g
    · rw [Finset.sum_map] at key
      exact key
    · have hki : QuantumAffine.Borel.k C q 1 i = torus C q (Pi.single i 1) := by
        simpa [nodeK, Loop.affineRoot] using nodeK_eq_torus (C := C) (q := q) 1 (some i)
      have := LinearMap.congr_fun (hΦ.map_torus (Pi.single i 1)) (ψ (m ⊗ₜ k))
      rw [← hki] at this
      simp only [Algebra.lsmul_coe] at this
      rw [this]
      simp [Φ, LinearEquiv.conjAlgEquiv, Module.endTensorEndAlgHom_apply,
        QChar.mem_weightSpace.1 hm i, QChar.mem_weightSpace.1 hk i, ← smul_tmul', tmul_smul,
        smul_smul, mul_comm]
    · obtain ⟨p, hp', rfl⟩ := Finset.mem_map.1 hp
      rw [← hS p hp', hchar]
      rfl
    · obtain ⟨y₁, rfl⟩ := hlat a ha
      have hb' : b = Borel.weightCharacter C q (y - y₁) := by
        rw [← mul_right_inj (Borel.weightCharacter C q y₁), hab, ← hchar, add_sub_cancel]
      subst hb'
      exact Finset.mem_map.2 ⟨_, hS' y₁ (y - y₁) (add_sub_cancel _ _) ha hb, rfl⟩
  have hprod : ∀ x x', Λ (leftLeg C q Φ x * rightLeg C q Φ x') =
      ∑ p ∈ S, part M p.1 x * part N p.2 x' := by
    intro x x'
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, add_mul, ha, hb, Finset.sum_add_distrib]
    | tmul a l =>
      induction x' using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, mul_add, ha, hb, Finset.sum_add_distrib]
      | tmul b l' =>
        simp only [leftLeg_tmul, rightLeg_tmul, Algebra.TensorProduct.tmul_mul_tmul, ← map_mul Φ,
          one_mul, mul_one, Λ, part, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
          LinearMap.lsmul_apply, AlgHom.toLinearMap_apply, map_mul W.loopEnd, htr,
          Finset.sum_smul, smul_mul_smul_comm]
        rfl
  have hzero : ∀ β, degreeRoot C β ≠ 0 → ∀ z, part N z (Θ β) = 0 := by
    intro β hβ z
    have hx := mem_span_tmul hΘ β
    generalize Θ β = x at hx
    induction hx using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨a, ha, l, -, rfl⟩ := ht
      simp [part, weightTrace_eq,
        spaceTrace_eq_zero_of_adWeight hC hq hN.1 hβ
          (mem_adWeight_of_mem_raisingSpan (rMatrix_nodePair hΘ) ha)]
    | zero => simp
    | add a b _ _ ha hb => simp [map_add, ha, hb]
    | smul c a _ ha => simp [map_smul, ha]
  have hsum : part T y (Θ (imaginaryDegree C n)) =
      ∑ m ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ p ∈ S, part M p.1 (Θ (imaginaryDegree C m.1)) *
        part N p.2 (Θ (imaginaryDegree C m.2)) := by
    rw [hΛ, hΦ.hexagon hΘ hdet, hexagonSum, map_sum]
    have hadd : ∀ j k, imaginaryDegree C (j + k) = imaginaryDegree C j + imaginaryDegree C k := by
      intro j k
      funext o
      cases o <;> simp [imaginaryDegree, add_mul]
    symm
    refine Finset.sum_of_injOn (fun m => imaginaryDegree C m.2) (fun m hm m' hm' e => ?_)
      (fun m hm => ?_) (fun β hβ hout => ?_) fun m hm => ?_
    · have e₂ : m.2 = m'.2 := congrFun e none
      have h₁ := Finset.HasAntidiagonal.mem_antidiagonal.1 hm
      have h₂ := Finset.HasAntidiagonal.mem_antidiagonal.1 hm'
      exact Prod.ext (by omega) e₂
    · refine Finset.mem_coe.2 (Finset.mem_Iic.2 ?_)
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hm, hadd]
      exact le_add_self
    · rw [mul_assoc, (commute_leftLeg_rightLeg_one _ _).1.eq, ← mul_assoc]
      by_cases hr : degreeRoot C β = 0
      · have hle : β none ≤ n := Finset.mem_Iic.1 hβ none
        refine absurd ⟨(n - β none, β none),
          Finset.mem_coe.2 (Finset.HasAntidiagonal.mem_antidiagonal.2 (Nat.sub_add_cancel hle)),
          (eq_imaginaryDegree_of_degreeRoot_eq_zero hr).symm⟩ hout
      · have e : leftLeg C q Φ (Θ (imaginaryDegree C n - β)) * rightLeg C q Φ (Θ β) *
            leftLeg C q Φ (torus C q (degreeRoot C β) ⊗ₜ[ℂ] 1) =
            leftLeg C q Φ (Θ (imaginaryDegree C n - β) * (torus C q (degreeRoot C β) ⊗ₜ[ℂ] 1)) *
              rightLeg C q Φ (Θ β) := by
          rw [map_mul, mul_assoc, ← (commute_leftLeg_rightLeg_one _ _).1.eq, ← mul_assoc]
        rw [e, hprod]
        exact Finset.sum_eq_zero fun p _ => by rw [hzero β hr, mul_zero]
    · have e : imaginaryDegree C n - imaginaryDegree C m.2 = imaginaryDegree C m.1 := by
        rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hm, hadd, add_tsub_cancel_right]
      simp only [e, degreeRoot_imaginaryDegree, torus_zero]
      rw [(leg_one_tmul _).1, ← Algebra.TensorProduct.one_def, mul_one, hprod]
  rw [transferCoefficient_def]
  change part T y (Θ (imaginaryDegree C n)) * cartanFactor C q h y W = _
  rw [hsum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ext_of_iSup_eq_top W.typeOne.2 fun z w hw => ?_
  have hN' := transferCoefficient_mem_weightSpace hq hΘ h N W m.2 p.2 hw
  conv_rhs => rw [End.mul_apply, transferCoefficient_def, End.mul_apply,
    cartanFactor_apply_of_mem hq h p.1 W hN', map_smul, transferCoefficient_def, End.mul_apply,
    cartanFactor_apply_of_mem hq h p.2 W hw, map_smul, map_smul, smul_smul, ← Complex.exp_add,
    ← mul_add, ← Rat.cast_add, ← weightPairing_add_left, hS p hp]
  rw [End.mul_apply, cartanFactor_apply_of_mem hq h y W hw, map_smul]
  rfl

end GarsideBaxter.Transfer
