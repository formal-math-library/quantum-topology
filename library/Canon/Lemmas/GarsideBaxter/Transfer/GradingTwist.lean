/-
Transfer matrices of twists by the grading automorphisms.
-/
import Canon.Lemmas.GarsideBaxter.Borel.HighestWeight
import Canon.Lemmas.GarsideBaxter.Prefundamental.SymmetryScaling
import Canon.Lemmas.GarsideBaxter.Transfer.NodeDegree

/-!
# Grading twists and transfer matrices

The twist by `τ_a` of a simple module of highest ℓ-weight `Ψ(z)` is the simple module of highest
ℓ-weight `Ψ(a z)`; in particular `L^+_{i,a}` is a twist of `L^+_{i,1}`.  An element of degree `β`
in the `e_o` acts on a twist by `τ_a` as `a ^ β_0` times it, so the coefficient of `z ^ m` of the
transfer matrix is multiplied by `a ^ m`.

## Main declarations

* `GarsideBaxter.Transfer.gradingTwist`, `toGradingTwist`.
* `GarsideBaxter.Transfer.isGradingTwist_of_isSimpleOfLWeight`, `isGradingTwist_prefundamental`.
* `GarsideBaxter.Transfer.transferCoefficient_of_isGradingTwist`,
  `transferSeriesMatrix_of_isGradingTwist`.
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open GarsideBaxter.Borel (scaleBorel)
open scoped ModuleCat

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

section twist

variable (a : ℂˣ) (M : ModuleCat.{0} (borel C q))

/-- The twist `M(a)` of a module by the grading automorphism `τ_a`. -/
noncomputable def gradingTwist : ModuleCat.{0} (borel C q) :=
  letI : Module (borel C q) M :=
    Module.compHom M ((scaleBorel a : borel C q ≃ₐ[ℂ] borel C q).toAlgHom.toRingHom)
  ModuleCat.of (borel C q) M

/-- The vectors of a module as vectors of its twist. -/
noncomputable def toGradingTwist : M ≃ₗ[ℂ] gradingTwist a M where
  toFun v := v
  invFun v := v
  map_add' _ _ := rfl
  map_smul' c v := by
    change algebraMap ℂ (borel C q) c • v = scaleBorel a (algebraMap ℂ (borel C q) c) • v
    rw [AlgEquiv.commutes]

variable {a M}

/-- The action on a twist. -/
theorem smul_toGradingTwist (b : borel C q) (v : M) :
    b • toGradingTwist a M v = toGradingTwist a M (scaleBorel a b • v) :=
  rfl

/-- The grading automorphism fixes the `k_i^{±1}`. -/
theorem scaleBorel_k (s : ℤˣ) (i : I) :
    scaleBorel (C := C) (q := q) a (QuantumAffine.Borel.k C q s i) =
      QuantumAffine.Borel.k C q s i :=
  Subtype.ext (by simp [QuantumAffine.Borel.k])

/-- The grading automorphism fixes the `e_i` of the finite nodes. -/
theorem scaleBorel_e (i : I) :
    scaleBorel (C := C) (q := q) a (QuantumAffine.Borel.e C q i) = QuantumAffine.Borel.e C q i :=
  Subtype.ext (by simp [QuantumAffine.Borel.e])

/-- The twist of a simple module of highest ℓ-weight `Ψ(z)` is that of `Ψ(a z)`. -/
theorem isSimpleOfLWeight_gradingTwist {Ψ : I → PowerSeries ℂ}
    (hM : QuantumAffine.Borel.IsSimpleOfLWeight C q M Ψ) :
    QuantumAffine.Borel.IsSimpleOfLWeight C q (gradingTwist a M)
      fun i => PowerSeries.rescale (a : ℂ) (Ψ i) := by
  have := Borel.nontrivial_of_isSimpleOfLWeight hM
  obtain ⟨hs, hh⟩ := hM
  obtain ⟨v, hv0, hspan, he, hφ⟩ := Borel.exists_generator hh
  let σ : borel C q →+* borel C q := (scaleBorel a : borel C q ≃ₐ[ℂ] borel C q).toAlgHom.toRingHom
  have : RingHomSurjective σ := ⟨(scaleBorel a : borel C q ≃ₐ[ℂ] borel C q).surjective⟩
  let l : gradingTwist a M →ₛₗ[σ] M :=
    { toFun := (toGradingTwist a M).symm, map_add' := map_add _, map_smul' := fun _ _ => rfl }
  refine ⟨(LinearMap.isSimpleModule_iff_of_bijective l (toGradingTwist a M).symm.bijective).2 hs,
    Borel.isHighestLWeight_of_generator (v := toGradingTwist a M v) (by simpa using hv0) ?_
      (fun i => ?_) fun i m => ?_⟩
  · refine Submodule.eq_top_iff'.2 fun w => ?_
    obtain ⟨u, rfl⟩ := (toGradingTwist a M).surjective w
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1
      (hspan.symm ▸ Submodule.mem_top : u ∈ Submodule.span (borel C q) {v})
    refine Submodule.mem_span_singleton.2 ⟨(scaleBorel a).symm b, ?_⟩
    rw [smul_toGradingTwist, AlgEquiv.apply_symm_apply, hb]
  · rw [smul_toGradingTwist, scaleBorel_e, he i, map_zero]
  · obtain ⟨h, hm⟩ := hφ i m
    refine ⟨h, ?_⟩
    have hs : scaleBorel (C := C) (q := q) a ⟨_, h⟩ = ((a : ℂ) ^ m) • ⟨_, h⟩ :=
      Subtype.ext (by simp)
    rw [smul_toGradingTwist, hs, smul_assoc, hm, smul_smul, ← PowerSeries.coeff_rescale, map_smul]

/-- **The simple module of ℓ-weight `Ψ(a z)` is the twist by `τ_a` of that of `Ψ(z)`.** -/
theorem isGradingTwist_of_isSimpleOfLWeight (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {N : ModuleCat.{0} (borel C q)} {Ψ : I → PowerSeries ℂ}
    (hM : QuantumAffine.Borel.IsSimpleOfLWeight C q M Ψ)
    (hN : QuantumAffine.Borel.IsSimpleOfLWeight C q N
      fun i => PowerSeries.rescale (a : ℂ) (Ψ i)) :
    QuantumAffine.Borel.IsGradingTwist C q a M N := by
  obtain ⟨f⟩ := Borel.IsSimpleOfLWeight.nonempty_equiv hC hind hq
    (isSimpleOfLWeight_gradingTwist hM) hN
  refine ⟨(toGradingTwist a M).trans (f.restrictScalars ℂ),
    fun v => ⟨fun s i => ?_, fun i => ?_, fun l j h => ?_⟩⟩
  · simp only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply, ← map_smul f,
      smul_toGradingTwist, scaleBorel_k]
  · simp only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply, ← map_smul f,
      smul_toGradingTwist, scaleBorel_e]
  · set E : borel C q := ⟨toLoop C q (eZero C q l j),
      Algebra.subset_adjoin (Or.inr (Or.inr ⟨l, j, h, rfl⟩))⟩
    have hE : scaleBorel a E = (a : ℂ) • E :=
      Subtype.ext (by simp [E, Borel.scaleLoop_toLoop, Borel.scaleAffine_eZero])
    simp only [LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply]
    rw [← map_smul f, smul_toGradingTwist, hE, smul_assoc, map_smul (toGradingTwist a M)]
    exact (LinearMap.map_smul_of_tower f.toLinearMap (a : ℂ) _).symm

/-- **`L^+_{i,a}` is a twist of `L^+_{i,1}`.** -/
theorem isGradingTwist_prefundamental (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) {N : ModuleCat.{0} (borel C q)} (i : I)
    (hM : QuantumAffine.Borel.IsSimpleOfLWeight C q M
      (QuantumAffine.Borel.prefundamentalLWeight i 1 1))
    (hN : QuantumAffine.Borel.IsSimpleOfLWeight C q N
      (QuantumAffine.Borel.prefundamentalLWeight i a 1)) :
    QuantumAffine.Borel.IsGradingTwist C q a M N := by
  refine isGradingTwist_of_isSimpleOfLWeight hC hind hq hM ?_
  have h : (fun j => PowerSeries.rescale (a : ℂ)
      (QuantumAffine.Borel.prefundamentalLWeight i 1 1 j)) =
        QuantumAffine.Borel.prefundamentalLWeight i a 1 := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · ext n
      rcases n with _ | _ | n <;>
        simp [QuantumAffine.Borel.prefundamentalLWeight, PowerSeries.coeff_one]
    · simp [QuantumAffine.Borel.prefundamentalLWeight, hj]
  rwa [h]

end twist

/-- The projection to a member of a family of subspaces follows an isomorphism of the families. -/
theorem componentProjection_map {ι V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V']
    [Module ℂ V'] (φ : V ≃ₗ[ℂ] V') {p : ι → Submodule ℂ V} {p' : ι → Submodule ℂ V'}
    (hp : ∀ i, p' i = (p i).map (φ : V →ₗ[ℂ] V')) (i : ι) (v : V) :
    (componentProjection p' i (φ v) : V') = φ (componentProjection p i v : V) := by
  have hsup : (⨆ j ≠ i, p' j) = (⨆ j ≠ i, p j).map (φ : V →ₗ[ℂ] V') := by
    simp only [hp, Submodule.map_iSup]
  by_cases h : IsCompl (p i) (⨆ j ≠ i, p j)
  · have h' : IsCompl (p' i) (⨆ j ≠ i, p' j) := by
      rw [hsup, hp]
      exact h.map (Submodule.orderIsoMapComap φ)
    rw [componentProjection, componentProjection, dif_pos h, dif_pos h']
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1
      (h.sup_eq_top.symm ▸ Submodule.mem_top : v ∈ p i ⊔ ⨆ j ≠ i, p j)
    have hx' : φ x ∈ p' i := by rw [hp]; exact Submodule.mem_map_of_mem hx
    have hy' : φ y ∈ ⨆ j ≠ i, p' j := by rw [hsup]; exact Submodule.mem_map_of_mem hy
    simp [map_add, (Submodule.projectionOnto_apply_eq_zero_iff h).2 hy,
      (Submodule.projectionOnto_apply_eq_zero_iff h').2 hy',
      Submodule.projectionOnto_apply_left h ⟨x, hx⟩,
      Submodule.projectionOnto_apply_left h' ⟨φ x, hx'⟩]
  · have h' : ¬ IsCompl (p' i) (⨆ j ≠ i, p' j) := by
      rw [hsup, hp]
      exact fun h' => h ((OrderIso.isCompl_iff (Submodule.orderIsoMapComap φ)).2 h')
    simp [componentProjection, h, h']

section transfer

variable {a : ℂˣ} {M N : ModuleCat.{0} (borel C q)} {e₀ : borel C q} {f₀ : QuantumLoop C q}
  {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q}

/-- **The coefficient of `z ^ m` of a twist by `τ_a` is `a ^ m` times the original one.** -/
theorem transferCoefficient_of_isGradingTwist (h : QuantumAffine.Borel.IsGradingTwist C q a M N)
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) (r : ℂ) (W : TypeOneModule C q) (m : ℕ) (y : I → ℤ) :
    twistedTrace C q Θ r N W m y =
      (a : ℂ) ^ m • twistedTrace C q Θ r M W m y := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨l₀, j₀, hpath, ⟨c, hc⟩, -⟩ := isNodeZeroPair_iff.1 (rMatrix_nodePair hΘ)
  have hnode : ∀ o v, (a : ℂ) ^ (if o = none then 1 else 0) • φ (nodeE C q e₀ o • v) =
      nodeE C q e₀ o • φ v := by
    rintro (_ | i) v
    · rw [if_pos rfl, pow_one]
      have he : e₀ = (c : ℂ) • (⟨toLoop C q (eZero C q l₀ j₀),
          Algebra.subset_adjoin (Or.inr (Or.inr ⟨l₀, j₀, hpath, rfl⟩))⟩ : borel C q) :=
        Subtype.ext hc
      rw [nodeE, he, smul_assoc, smul_assoc, map_smul, smul_comm, (hφ v).2.2 l₀ j₀ hpath]
    · simpa [nodeE] using (hφ v).2.1 i
  have hword : ∀ (l : List (Option I)) v, (a : ℂ) ^ l.count none •
      φ ((l.map (nodeE C q e₀)).prod • v) = (l.map (nodeE C q e₀)).prod • φ v := by
    intro l
    induction l with
    | nil => simp
    | cons o l ih =>
      intro v
      rw [List.map_cons, List.prod_cons, mul_smul, mul_smul, ← ih v,
        smul_comm (nodeE C q e₀ o) ((a : ℂ) ^ l.count none), ← hnode o,
        ← mul_smul ((a : ℂ) ^ l.count none), ← pow_add, List.count_cons]
      congr 2
      rcases o with _ | i <;> simp
  have hspace : ∀ ω, Borel.weightSpace C q N ω =
      (Borel.weightSpace C q M ω).map (φ : M →ₗ[ℂ] N) := fun ω => by
    ext w
    obtain ⟨v, rfl⟩ := φ.surjective w
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, Borel.mem_weightSpace_iff,
      Borel.mem_weightSpace_iff]
    exact forall_congr' fun i => by rw [← (hφ v).1 1 i, ← map_smul, φ.injective.eq_iff]
  have htrace : ∀ l : List (Option I), weightTrace C q N y (l.map (nodeE C q e₀)).prod =
      (a : ℂ) ^ l.count none * weightTrace C q M y (l.map (nodeE C q e₀)).prod := by
    intro l
    set ω := Borel.weightCharacter C q y
    set b := (l.map (nodeE C q e₀)).prod
    set e := (φ.submoduleMap (Borel.weightSpace C q M ω)).trans
      (LinearEquiv.ofEq _ _ (hspace ω).symm)
    have key : componentProjection (Borel.weightSpace C q N) ω ∘ₗ Algebra.lsmul ℂ ℂ N b ∘ₗ
        (Borel.weightSpace C q N ω).subtype =
          e.conj ((a : ℂ) ^ l.count none • (componentProjection (Borel.weightSpace C q M) ω ∘ₗ
            Algebra.lsmul ℂ ℂ M b ∘ₗ (Borel.weightSpace C q M ω).subtype)) := by
      refine LinearMap.ext fun w => Subtype.ext ?_
      obtain ⟨v, rfl⟩ := e.surjective w
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply, LinearMap.smul_apply, map_smul, Submodule.coe_smul,
        Submodule.coe_subtype, Algebra.lsmul_coe]
      change (componentProjection (Borel.weightSpace C q N) ω (b • φ (v : M)) : N) =
        (a : ℂ) ^ l.count none • φ _
      rw [← hword l, map_smul, Submodule.coe_smul, componentProjection_map φ hspace ω]
      rfl
    change LinearMap.trace ℂ _ (componentProjection (Borel.weightSpace C q N) ω ∘ₗ
      Algebra.lsmul ℂ ℂ N b ∘ₗ (Borel.weightSpace C q N ω).subtype) = _ *
        LinearMap.trace ℂ _ (componentProjection (Borel.weightSpace C q M) ω ∘ₗ
          Algebra.lsmul ℂ ℂ M b ∘ₗ (Borel.weightSpace C q M ω).subtype)
    rw [key, LinearMap.trace_conj', map_smul, smul_eq_mul]
  rw [transferCoefficient_def, transferCoefficient_def, ← smul_mul_assoc]
  congr 1
  set LN := TensorProduct.lift
    ((LinearMap.lsmul ℂ (End ℂ W)).compl₁₂ (weightTrace C q N y) W.loopEnd.toLinearMap)
  set LM := TensorProduct.lift
    ((LinearMap.lsmul ℂ (End ℂ W)).compl₁₂ (weightTrace C q M y) W.loopEnd.toLinearMap)
  change LN _ = ((a : ℂ) ^ m • LM) _
  refine LinearMap.eqOn_span ?_ (rMatrix_mem_span hΘ (imaginaryDegree C m))
  rintro _ ⟨l, l', hl, -, rfl⟩
  simp only [LN, LM, LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
    LinearMap.lsmul_apply, AlgHom.toLinearMap_apply]
  rw [htrace, hl none, mul_smul]
  rfl

/-- The series matrix of a twist by `τ_a` is `a ^ m` times the original one. -/
theorem transferSeriesMatrix_of_isGradingTwist (h : QuantumAffine.Borel.IsGradingTwist C q a M N)
    (hΘ : IsRaisingIntertwiner C q e₀ f₀ Θ) (r : ℂ) (W : TypeOneModule C q) {D : ℕ}
    (b : Module.Basis (Fin D) ℂ W) (m : ℕ) :
    (loweringSeries C b (twistedTrace C q Θ r N W m)) =
      (MvPowerSeries.C ((a : ℂ) ^ m) : MvPowerSeries I ℂ) •
        (loweringSeries C b (twistedTrace C q Θ r M W m)) := by
  refine Matrix.ext fun i j => MvPowerSeries.ext fun n => ?_
  rw [Matrix.smul_apply, smul_eq_mul, MvPowerSeries.coeff_C_mul, coeff_transferSeriesMatrix,
    coeff_transferSeriesMatrix]
  rw [transferCoefficient_of_isGradingTwist h hΘ, LinearMap.smul_apply, map_smul,
    Finsupp.smul_apply, smul_eq_mul]

end transfer

end GarsideBaxter.Transfer
