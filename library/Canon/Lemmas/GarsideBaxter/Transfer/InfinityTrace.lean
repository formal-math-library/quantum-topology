/-
The trace of the R-matrix at infinity over a weight space.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.CartanFactor
import Canon.Lemmas.GarsideBaxter.Transfer.PartialTrace
import Canon.Lemmas.GarsideBaxter.Transfer.Reversed

/-!
# The trace at infinity

The inverse of the zeroth exchanged mode is `1` plus operators that lower the weight of the first
factor, so between two inverse Cartan factors its partial trace over `V_y` is, on `W_ν`, the
scalar `dim V_y · q^{2 (y, ν)}`.

## Main declarations

* `GarsideBaxter.Transfer.partialTrace_apply`.
* `GarsideBaxter.Transfer.partialTrace_infinity`.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open GarsideBaxter.Borel (loopK)
open scoped ModuleCat

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  {V W : TypeOneModule C q}

/-- The partial trace in a basis of the weight space. -/
theorem partialTrace_apply (y : I → ℤ) {ι : Type*} [Fintype ι]
    (c : Basis ι ℂ (Borel.weightSpace C q (Borel.restrict C q V) (Borel.weightCharacter C q y)))
    (A : End ℂ (Borel.restrict C q V ⊗[ℂ] W)) (w : W) :
    partialTrace V W y A w = ∑ i, TensorProduct.lid ℂ W (TensorProduct.map
      (c.coord i ∘ₗ componentProjection (Borel.weightSpace C q (Borel.restrict C q V))
        (Borel.weightCharacter C q y)) LinearMap.id
      (A ((c i : Borel.restrict C q V) ⊗ₜ w))) := by
  classical
  obtain ⟨t, rfl⟩ :=
    (homTensorHomEquiv ℂ (Borel.restrict C q V) W (Borel.restrict C q V) W).surjective A
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht, Finset.sum_add_distrib]
  | tmul f g =>
    rw [homTensorHomEquiv_apply, TensorProduct.homTensorHomMap_apply, partialTrace_map]
    simp only [LinearMap.smul_apply, TensorProduct.map_tmul, LinearMap.id_coe, id_eq,
      TensorProduct.lid_tmul, ← Finset.sum_smul]
    congr 1
    change LinearMap.trace ℂ _ (componentProjection _ _ ∘ₗ f ∘ₗ Submodule.subtype _) = _
    rw [LinearMap.trace_eq_matrix_trace ℂ c]
    exact Finset.sum_congr rfl fun i _ => LinearMap.toMatrix_apply _ _ _ i i

variable (V W) in
/-- The span of the operators that lower the weight of the first factor by a nonzero element of
`Q⁺`. -/
noncomputable def lowerMaps : Submodule ℂ (End ℂ (Borel.restrict C q V ⊗[ℂ] W)) :=
  Submodule.span ℂ {A | ∃ (γ : I → ℤ) (a : QuantumLoop C q) (g : End ℂ W), 0 ≤ γ ∧ γ ≠ 0 ∧
    a ∈ adWeight C (qPow C q) (loopK C q) (-γ) ∧
    A = TensorProduct.map ((Baxter.toRestrict V).conj (V.loopEnd a)) g}

/-- The lowering operators are closed under products. -/
theorem mul_mem_lowerMaps {A B : End ℂ (Borel.restrict C q V ⊗[ℂ] W)} (hA : A ∈ lowerMaps V W)
    (hB : B ∈ lowerMaps V W) : A * B ∈ lowerMaps V W := by
  refine (Submodule.span_mul_span ℂ _ _).le.trans (Submodule.span_mono ?_)
    (Submodule.mul_mem_mul hA hB)
  rintro _ ⟨_, ⟨γ, a, g, hγ, hγ0, ha, rfl⟩, _, ⟨δ, a', g', hδ, hδ0, ha', rfl⟩, rfl⟩
  refine ⟨γ + δ, a * a', g * g', add_nonneg hγ hδ,
    fun h => hγ0 (le_antisymm ((le_add_of_nonneg_right hδ).trans h.le) hγ), ?_, ?_⟩
  · rw [neg_add]
    exact mul_mem_adWeight ha ha'
  · refine TensorProduct.ext' fun x u => ?_
    simp [LinearEquiv.conj_apply]

variable {e₀ : borel C q} {f₀ : QuantumLoop C q}
  {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q}

/-- The zeroth exchanged mode is the identity plus lowering operators. -/
theorem reversedMode_zero_sub_one_mem (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) : reversedMode V W Θ 0 - 1 ∈ lowerMaps V W := by
  set T := thetaMode (Borel.restrict C q W) V Θ 0
  suffices h : T - 1 ∈ (lowerMaps V W).comap ((flipPair V W).conjAlgEquiv ℂ).toLinearMap by
    rw [Submodule.mem_comap, AlgEquiv.toLinearMap_apply, map_sub, map_one] at h
    exact h
  set p := (lowerMaps V W).comap ((flipPair V W).conjAlgEquiv ℂ).toLinearMap
  set s := {β : Option I → ℕ | β none = 0}
  have hfin := finite_pairEnd_ne_zero (V := Borel.restrict C q W) (W := V) hC hq hΘ 0
  have hsplit : T = 1 + ∑ᶠ β ∈ s \ {0}, pairEnd (Borel.restrict C q W) V (Θ β) := by
    have hs : s = insert 0 (s \ {0}) :=
      (Set.insert_sdiff_self_of_mem (show (0 : Option I → ℕ) ∈ s from rfl)).symm
    change ∑ᶠ β ∈ s, pairEnd (Borel.restrict C q W) V (Θ β) = _
    conv_lhs => rw [hs]
    rw [finsum_mem_insert' _ (fun h => h.2 rfl) (hfin.subset fun β hβ => ⟨hβ.1.1, hβ.2⟩),
      rMatrix_zero hΘ, map_one]
  rw [hsplit, add_sub_cancel_left]
  refine finsum_mem_induction (· ∈ p) (zero_mem _) (fun _ _ => add_mem) fun β hβ => ?_
  obtain ⟨hβ0, hβne⟩ := hβ
  have hroot : ∀ i, degreeRoot C β i = β (some i) := fun i => by
    simp [degreeRoot, Loop.affineRoot, Fintype.sum_option, show β none = 0 from hβ0,
      Finset.sum_apply, Pi.single_apply]
  have hnonneg : 0 ≤ degreeRoot C β := fun i => by simp [hroot]
  have hne : degreeRoot C β ≠ 0 := fun h => hβne (funext fun o => by
    cases o with
    | none => exact hβ0
    | some i =>
      have := congrFun h i
      rw [hroot] at this
      simpa using this)
  refine (Submodule.span_le (p := p.comap (pairEnd (Borel.restrict C q W) V).toLinearMap)).2 ?_
    (rMatrix_mem_span hΘ β)
  rintro _ ⟨l, l', -, hl', rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, Submodule.mem_comap]
  refine Submodule.subset_span ⟨degreeRoot C β, (l'.map (nodeF C q f₀)).prod,
    W.loopEnd (l.map (nodeE C q e₀)).prod, hnonneg, hne,
    mem_adWeight_of_mem_loweringSpan (rMatrix_nodePair hΘ)
      (Submodule.subset_span ⟨l', hl', rfl⟩), ?_⟩
  refine TensorProduct.ext' fun x u => ?_
  obtain ⟨v, rfl⟩ := (Baxter.toRestrict V).surjective x
  have h : (flipPair V W).symm (Baxter.toRestrict V v ⊗ₜ[ℂ] u) =
      Baxter.toRestrict W u ⊗ₜ[ℂ] v := by simp [flipPair]
  simp only [AlgEquiv.toLinearMap_apply, AlgHom.toLinearMap_apply, LinearEquiv.conjAlgEquiv_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
    LinearEquiv.conj_apply, LinearEquiv.symm_apply_apply, flipPair, LinearEquiv.trans_apply]
  rfl

/-- The inverse of the zeroth exchanged mode is the identity plus lowering operators. -/
theorem inverse_reversedMode_zero_sub_one_mem (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) :
    Ring.inverse (reversedMode V W Θ 0) - 1 ∈ lowerMaps V W := by
  set M := reversedMode V W Θ 0
  set X := -(M - 1) with hX
  have hXmem : X ∈ lowerMaps V W := neg_mem (reversedMode_zero_sub_one_mem hC hq hΘ)
  obtain ⟨k, hk⟩ : IsNilpotent X :=
    (isNilpotent_reversedMode_zero_sub_one (V := V) (W := W) hC hq hΘ).neg
  have hk' : X ^ (k + 1) = 0 := by rw [pow_succ, hk, zero_mul]
  have hM : M = 1 - X := by rw [hX]; abel
  have hu : IsUnit M := by
    rw [hM]
    exact IsNilpotent.isUnit_one_sub ⟨k + 1, hk'⟩
  have hinv : Ring.inverse M = ∑ j ∈ Finset.range (k + 1), X ^ j := by
    refine hu.mul_left_cancel ?_
    rw [Ring.mul_inverse_cancel _ hu, hM, mul_neg_geom_sum, hk', sub_zero]
  rw [hinv, Finset.sum_range_succ', pow_zero, add_sub_cancel_right]
  refine sum_mem fun j hj => ?_
  clear hj
  induction j with
  | zero => simpa using hXmem
  | succ j ih => rw [pow_succ]; exact mul_mem_lowerMaps ih hXmem

/-- **The trace at infinity** on a weight space of `W`. -/
theorem partialTrace_infinity (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) (h : ℂ) (y : I → ℤ) {ν : I → ℤ} {w : W}
    (hw : w ∈ QuantumAffine.weightSpace C q W ν) :
    (partialTrace V W y (pairCartan V W (-h) * Ring.inverse (reversedMode V W Θ 0) *
        pairCartan V W (-h)) * cartanFactor C q h y W) w =
      (Complex.exp (h * (weightPairing C y ν : ℂ)) *
        finrank ℂ (QuantumAffine.weightSpace C q V y)) • w := by
  classical
  set p := Borel.weightSpace C q (Borel.restrict C q V)
  set c := Module.Free.chooseBasis ℂ (p (Borel.weightCharacter C q y))
  set K := pairCartan V W (-h)
  set R := Ring.inverse (reversedMode V W Θ 0) - 1
  have hR : R ∈ lowerMaps V W := inverse_reversedMode_zero_sub_one_mem hC hq hΘ
  rw [End.mul_apply, cartanFactor_apply_of_mem hq h y W hw, map_smul,
    partialTrace_apply y c]
  have key : ∀ i, TensorProduct.lid ℂ W (TensorProduct.map
      (c.coord i ∘ₗ componentProjection p (Borel.weightCharacter C q y)) LinearMap.id
      ((K * Ring.inverse (reversedMode V W Θ 0) * K) ((c i : Borel.restrict C q V) ⊗ₜ w))) =
        (Complex.exp (h * (weightPairing C y ν : ℂ)) ^ 2) • w := by
    intro i
    obtain ⟨v, hv, hcv⟩ := (Baxter.weightSpace_restrict V y).le (c i).2
    set L : Submodule ℂ (Borel.restrict C q V ⊗[ℂ] W) := Submodule.span ℂ
      {t | ∃ (y' z' : I → ℤ), y' ≠ y ∧ ∃ v' ∈ QuantumAffine.weightSpace C q V y',
        ∃ w' ∈ QuantumAffine.weightSpace C q W z', t = Baxter.toRestrict V v' ⊗ₜ w'}
    set Φ := (TensorProduct.lid ℂ W).toLinearMap ∘ₗ TensorProduct.map
      (c.coord i ∘ₗ componentProjection p (Borel.weightCharacter C q y)) LinearMap.id
    have hΦ : ∀ t ∈ L, Φ t = 0 := fun t ht => LinearMap.mem_ker.1
        ((Submodule.span_le (p := LinearMap.ker Φ)).2 (by
      rintro _ ⟨y', z', hy', v', hv', w', -, rfl⟩
      have h0 : componentProjection p (Borel.weightCharacter C q y) (Baxter.toRestrict V v') = 0 :=
        componentProjection_apply_of_ne (GarsideBaxter.Borel.iSupIndep_weightSpace C q _)
          (Baxter.iSup_weightSpace_restrict V) (fun h' => hy' (weightCharacter_injective hq h'))
          ((Baxter.weightSpace_restrict V y').ge ⟨v', hv', rfl⟩)
      simp [Φ, h0]) ht)
    have hKL : ∀ t ∈ L, K t ∈ L := fun t ht => (Submodule.span_le (p := L.comap K)).2 (by
      rintro _ ⟨y', z', hy', v', hv', w', hw', rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, pairCartan_tmul hq (-h) hv' hw']
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y', z', hy', v', hv', w', hw', rfl⟩)) ht
    have hRL : R (Baxter.toRestrict V v ⊗ₜ w) ∈ L := by
      refine (Submodule.span_le (p := L.comap (LinearMap.applyₗ (Baxter.toRestrict V v ⊗ₜ[ℂ] w)))).2
        ?_ hR
      rintro _ ⟨γ, a, g, -, hγ0, ha, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.applyₗ_apply_apply,
        TensorProduct.map_tmul, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      have hva := loopEnd_mem_weightSpace ha hv
      have hne : y + C.toWeight (-γ) ≠ y := fun h' => hγ0 (neg_eq_zero.1 (hC.toWeight_injective
        (by rw [C.toWeight_zero]; simpa using h')))
      have hg : g w ∈ ⨆ z', QuantumAffine.weightSpace C q W z' :=
        W.typeOne.2.symm ▸ Submodule.mem_top
      exact (iSup_le fun z' w' hw' => Submodule.subset_span ⟨_, z', hne, _, hva, w', hw', rfl⟩ :
        (⨆ z', QuantumAffine.weightSpace C q W z') ≤
          L.comap (TensorProduct.mk ℂ _ _ (Baxter.toRestrict V (V.loopEnd a v)))) hg
    have hsplit : Ring.inverse (reversedMode V W Θ 0) = 1 + R := by
      rw [add_sub_cancel]
    have hcv' : (c i : Borel.restrict C q V) = Baxter.toRestrict V v := hcv.symm
    change Φ ((K * Ring.inverse (reversedMode V W Θ 0) * K) ((c i : Borel.restrict C q V) ⊗ₜ w)) = _
    rw [hcv', hsplit, End.mul_apply, End.mul_apply, pairCartan_tmul hq (-h) hv hw, map_smul,
      map_smul, map_smul, LinearMap.add_apply, End.one_apply, map_add, map_add,
      hΦ _ (hKL _ hRL), add_zero, pairCartan_tmul hq (-h) hv hw, map_smul, smul_smul, neg_neg,
      ← pow_two]
    congr 1
    have hproj : componentProjection p (Borel.weightCharacter C q y) (c i : Borel.restrict C q V) =
        c i := Subtype.ext (componentProjection_apply_of_mem
      (GarsideBaxter.Borel.iSupIndep_weightSpace C q _) (Baxter.iSup_weightSpace_restrict V)
      (c i).2)
    rw [← hcv']
    simp [Φ, hproj]
  rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_const, Finset.card_univ,
    ← Module.finrank_eq_card_basis c, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
  congr 1
  rw [show finrank ℂ (p (Borel.weightCharacter C q y)) =
      finrank ℂ (QuantumAffine.weightSpace C q V y) from
    (LinearEquiv.ofEq _ _ (Baxter.weightSpace_restrict V y)).finrank_eq.trans
      (((Baxter.toRestrict V).submoduleMap _).finrank_eq.symm), neg_mul, Complex.exp_neg]
  field_simp

end GarsideBaxter.Transfer
