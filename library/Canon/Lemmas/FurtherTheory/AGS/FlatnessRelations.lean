import Canon.Lemmas.FurtherTheory.AGS.FlatHolonomy
import Canon.Lemmas.FurtherTheory.AGS.InheritedStar
import Canon.Lemmas.FurtherTheory.AGS.MarkedProjection

/-!
# The moduli algebra as the quotient by the flatness relations

The moduli algebra is cut out of the invariant elements of the graph algebra by the central
idempotent `χ⁰ ∏_ν χ^(K ν)`.  It is also their quotient by the relations that give the quantum
characters of the loop around the cilium and of the loops around the marked points the values of the
trivial representation and of the labels.

## Main results

* `FurtherTheory.AGS.isLeast_ker_markedProjection`: the ideal of the relations.
* `FurtherTheory.AGS.isModuliAlgebra_iff_relations`: the moduli algebra is the quotient by it.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory BraidedCategory MonObj TensorCat
open _root_.AGS

attribute [local instance 2000] IsMultitensor.toIsLocallyFinite IsMultifusion.toIsMultitensor

namespace FurtherTheory.AGS

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {κ : 𝟭 C ≅ 𝟭 C}
  {F : CoendAlgebra C} [∀ X : C, (tensorLeft X).IsLeftAdjoint] {g m : ℕ}

/-- The projection of the moduli algebra is a central idempotent, and the invariant elements that it
kills form the least two-sided ideal that contains the flatness relations. -/
theorem isLeast_ker_markedProjection (h : IsModular k (κ ≪≫ κ).symm)
    {M : Monodromy (graphAlgebra F g m).X} (hM : IsBoundaryMonodromy κ F g m M)
    (K : Fin m → TensorCat.SimpleClass C) :
    invariantMul (markedProjection k κ F g K M) (markedProjection k κ F g K M) =
        markedProjection k κ F g K M ∧
      (∀ x, invariantMul (markedProjection k κ F g K M) x =
        invariantMul x (markedProjection k κ F g K M)) ∧
    ∃ J : Submodule k (𝟙_ C ⟶ (graphAlgebra F g m).X),
      (∀ x, x ∈ J ↔ invariantMul (markedProjection k κ F g K M) x = 0) ∧
      η[(graphAlgebra F g m).X] - markedProjection k κ F g K M ∈ J ∧
      IsLeast {I : Submodule k (𝟙_ C ⟶ (graphAlgebra F g m).X) |
        (∀ x ∈ I, ∀ y, invariantMul x y ∈ I ∧ invariantMul y x ∈ I) ∧
        (∀ b : TensorCat.SimpleClass C, quantumCharacter κ M b.out -
          ribbonScalarDim k (κ ≪≫ κ).symm b.out • η[(graphAlgebra F g m).X] ∈ I) ∧
        ∀ ν (b : TensorCat.SimpleClass C),
          quantumCharacter κ (loopMonodromy κ (graphPattern g m) F (Fin.natAdd (2 * g) ν)) b.out -
            (sMatrix k (κ ≪≫ κ).symm (K ν) b / ribbonScalarDim k (κ ≪≫ κ).symm (K ν).out) •
              η[(graphAlgebra F g m).X] ∈ I} J := by
  classical
  have := h.1.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have : Finite (TensorCat.SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (TensorCat.SimpleClass C)
  obtain ⟨act, ha⟩ := exists_markedAction h F g m
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝟭 C ≅ 𝟭 C, θ = (κ ≪≫ κ).symm := ⟨_, rfl⟩
  rw [← hθ] at h ha ⊢
  have hκ : κ ≪≫ κ = θ.symm := by rw [hθ, Iso.symm_symm_eq]
  set p := markedProjection k κ F g K M with hp
  have hinj : ∀ {x y : 𝟙_ C ⟶ (graphAlgebra F g m).X},
      (∀ L, labelOperator k act L x = labelOperator k act L y) → x = y :=
    fun e => ha.bijective_labelOperator.1 (funext e)
  have hone : ∀ L, labelOperator k act L η[(graphAlgebra F g m).X] = 𝟙 _ := fun L => by
    show (λ_ _).inv ≫ η[(graphAlgebra F g m).X] ▷ _ ≫ act _ = _
    rw [ha.one_comp, Iso.inv_hom_id]
  have hpL := ha.labelOperator_markedProjection h hκ hM K
  rw [← hp] at hpL
  have hcomm : ∀ L T, T ≫ labelOperator k act L p = labelOperator k act L p ≫ T := fun L T => by
    rw [hpL]
    split_ifs
    · exact (exists_loopProjection h _).1 T
    · rw [comp_zero, zero_comp]
  have hidem : ∀ L, labelOperator k act L p ≫ labelOperator k act L p = labelOperator k act L p :=
    fun L => by
      rw [hpL]
      split_ifs
      · exact (exists_loopProjection h _).2.2.1
      · exact comp_zero
  have hb := fun (L : Fin m → TensorCat.SimpleClass C) (b : TensorCat.SimpleClass C) =>
    ha.labelOperator_boundary hκ hM L b.out
  have hq : ∀ ν (b : TensorCat.SimpleClass C), quantumCharacter κ
      (loopMonodromy κ (graphPattern g m) F (Fin.natAdd (2 * g) ν)) b.out =
        quantumTrace θ (generator (graphPattern g m) F (Fin.natAdd (2 * g) ν)) b.out := fun ν b => by
    rw [quantumCharacter_eq_quantumTrace hκ, loopMonodromy_eq_scale hM.1, Monodromy.scale_scale,
      add_neg_cancel, Monodromy.scale_zero]
  have hm : ∀ L ν (b : TensorCat.SimpleClass C), labelOperator k act L (quantumTrace θ
    (generator (graphPattern g m) F (Fin.natAdd (2 * g) ν)) b.out) = _ := fun L ν b =>
      ha.marked ν L b
  let J : Submodule k (𝟙_ C ⟶ (graphAlgebra F g m).X) :=
    LinearMap.ker (IsLinearMap.mk' _ (isLinearMap_invariantMul k p))
  have hJ : ∀ x, x ∈ J ↔ invariantMul p x = 0 := fun x => Iff.rfl
  have hJL : ∀ x, x ∈ J ↔ ∀ L, labelOperator k act L x ≫ labelOperator k act L p = 0 := fun x => by
    rw [hJ]
    refine ⟨fun e L => ?_, fun e => hinj fun L => ?_⟩
    · rw [← ha.labelOperator_mul, e, map_zero]
    · rw [ha.labelOperator_mul, e, map_zero]
  refine ⟨hinj fun L => (ha.labelOperator_mul L p p).trans (hidem L), fun x => hinj fun L => ?_, J,
    hJ, (hJL _).2 fun L => ?_, ⟨fun x hx y => ?_, fun b => (hJL _).2 fun L => ?_,
    fun ν b => (hJL _).2 fun L => ?_⟩, fun I ⟨hI, hI₀, hIν⟩ x hx => ?_⟩
  · rw [ha.labelOperator_mul, ha.labelOperator_mul, hcomm]
  · rw [map_sub, hone, Preadditive.sub_comp, Category.id_comp, hidem, sub_self]
  · rw [hJL] at hx
    constructor
    · refine (hJL _).2 fun L => ?_
      rw [ha.labelOperator_mul, Category.assoc, hx, comp_zero]
    · refine (hJL _).2 fun L => ?_
      rw [ha.labelOperator_mul, Category.assoc, hcomm, ← Category.assoc, hx, zero_comp]
  · rw [map_sub, map_smul, hone, hb, hcomm, hpL]
    split_ifs
    · rw [Preadditive.comp_sub, (exists_loopProjection h _).2.1, Linear.comp_smul, Category.comp_id,
        sub_self]
    · exact zero_comp
  · rw [hq, map_sub, map_smul, hone, hm, hpL]
    split_ifs with e
    · rw [e, sub_self, zero_comp]
    · exact comp_zero
  · have hmul : ∀ {q r : 𝟙_ C ⟶ (graphAlgebra F g m).X}, η[(graphAlgebra F g m).X] - q ∈ I →
        η[(graphAlgebra F g m).X] - r ∈ I → η[(graphAlgebra F g m).X] - invariantMul q r ∈ I := by
      intro q r hq hr
      have e : η[(graphAlgebra F g m).X] - invariantMul q r =
          invariantMul (η[(graphAlgebra F g m).X] - q) r + (η[(graphAlgebra F g m).X] - r) :=
        hinj fun L => by
          simp only [map_sub, map_add, ha.labelOperator_mul, hone, Preadditive.comp_sub,
            Category.comp_id]
          abel
      rw [e]
      exact I.add_mem (hI _ hq r).1 hr
    have hχ : ∀ ν, η[(graphAlgebra F g m).X] - DefectTQFT.characterProjection k θ
        (Monodromy.scale κ 1 (loopMonodromy κ (graphPattern g m) F (Fin.natAdd (2 * g) ν)))
          (K ν) ∈ I := fun ν => by
      have e := DefectTQFT.smul_smul_finsum_sPairing_dual h (K ν) (K ν) η[(graphAlgebra F g m).X]
      rw [if_pos rfl] at e
      nth_rw 1 [← e]
      rw [DefectTQFT.characterProjection, ← smul_sub, ← smul_sub, finsum_eq_sum_of_fintype,
        finsum_eq_sum_of_fintype, ← Finset.sum_sub_distrib]
      refine I.smul_mem _ (I.smul_mem _ (I.sum_mem fun b _ => ?_))
      rw [← smul_sub, ← quantumCharacter_eq_quantumTrace hκ, ← neg_sub]
      exact I.smul_mem _ (I.neg_mem (hIν ν b))
    have hχ₀ : η[(graphAlgebra F g m).X] - flatnessProjection k κ M ∈ I := by
      have e : (premodularDim k θ)⁻¹ • ∑ b : TensorCat.SimpleClass C, ribbonScalarDim k θ b.out •
          ribbonScalarDim k θ b.out • η[(graphAlgebra F g m).X] = η[(graphAlgebra F g m).X] := by
        have hD : ∑ b : TensorCat.SimpleClass C, ribbonScalarDim k θ b.out *
            ribbonScalarDim k θ b.out = premodularDim k θ := by
          rw [h.1.premodularDim_eq, premodularDimAux, finsum_eq_sum_of_fintype]
          simp only [pow_two]
        simp only [smul_smul, ← Finset.sum_smul, hD]
        rw [inv_mul_cancel₀ (h.isUnit_premodularDim k).ne_zero, one_smul]
      nth_rw 1 [← e]
      rw [flatnessProjection_eq_traceProjection k hκ, traceProjection, ← smul_sub,
        finsum_eq_sum_of_fintype, ← Finset.sum_sub_distrib]
      refine I.smul_mem _ (I.sum_mem fun b _ => ?_)
      rw [← smul_sub, ← quantumCharacter_eq_quantumTrace hκ, ← neg_sub]
      exact I.smul_mem _ (I.neg_mem (hI₀ b))
    have hfold : ∀ (l : List (Fin m)) (q : 𝟙_ C ⟶ (graphAlgebra F g m).X),
        η[(graphAlgebra F g m).X] - q ∈ I → η[(graphAlgebra F g m).X] - (l.map fun ν =>
          DefectTQFT.characterProjection k θ (Monodromy.scale κ 1
            (loopMonodromy κ (graphPattern g m) F (Fin.natAdd (2 * g) ν))) (K ν)).foldl
              invariantMul q ∈ I := fun l => by
      induction l with
      | nil => exact fun q hq => hq
      | cons ν l ih => exact fun q hq => ih _ (hmul hq (hχ ν))
    have hpI : η[(graphAlgebra F g m).X] - p ∈ I := by
      rw [hp, markedProjection, ← hθ]
      exact hfold _ _ hχ₀
    have e : x = invariantMul (η[(graphAlgebra F g m).X] - p) x + invariantMul p x :=
      hinj fun L => by
        simp only [map_sub, map_add, ha.labelOperator_mul, hone, Preadditive.comp_sub,
          Category.comp_id]
        abel
    rw [e, (hJ x).1 hx, add_zero]
    exact (hI _ hpI x).1

/-- **The moduli algebra is the quotient by the flatness relations**: that of the invariant elements
of the graph algebra by the two-sided ideal of the relations `c^b = d(b)` for the loop around the
cilium and `c^b = s_{K_ν b} / d(K_ν)` for the loop around the `ν`-th marked point. -/
theorem isModuliAlgebra_iff_relations {K : Fin m → TensorCat.SimpleClass C} {𝔸 : Type*}
    [Semiring 𝔸] [Algebra k 𝔸] : IsModuliAlgebra k κ F g K 𝔸 ↔ IsModular k (κ ≪≫ κ).symm ∧
      ∃ M : Monodromy (graphAlgebra F g m).X, IsBoundaryMonodromy κ F g m M ∧
        ∃ e : (𝟙_ C ⟶ (graphAlgebra F g m).X) →ₗ[k] 𝔸, Function.Surjective e ∧
          (∀ x y, e (invariantMul x y) = e x * e y) ∧ e η[(graphAlgebra F g m).X] = 1 ∧
          IsLeast {I : Submodule k (𝟙_ C ⟶ (graphAlgebra F g m).X) |
            (∀ x ∈ I, ∀ y, invariantMul x y ∈ I ∧ invariantMul y x ∈ I) ∧
            (∀ b : TensorCat.SimpleClass C, quantumCharacter κ M b.out -
              ribbonScalarDim k (κ ≪≫ κ).symm b.out • η[(graphAlgebra F g m).X] ∈ I) ∧
            ∀ ν (b : TensorCat.SimpleClass C),
              quantumCharacter κ (loopMonodromy κ (graphPattern g m) F (Fin.natAdd (2 * g) ν)) b.out -
                (sMatrix k (κ ≪≫ κ).symm (K ν) b / ribbonScalarDim k (κ ≪≫ κ).symm (K ν).out) •
                  η[(graphAlgebra F g m).X] ∈ I} (LinearMap.ker e) := by
  rw [isModuliAlgebra_iff_isCornerAlgebra]
  refine and_congr_right fun h => exists_congr fun M => and_congr_right fun hM => ?_
  obtain ⟨hi, hc, J, hJ, hp, hleast⟩ := isLeast_ker_markedProjection h hM K
  have hone : ∀ e : (𝟙_ C ⟶ (graphAlgebra F g m).X) →ₗ[k] 𝔸, LinearMap.ker e = J →
      e η[(graphAlgebra F g m).X] = e (markedProjection k κ F g K M) := fun e he => by
    rw [← he, LinearMap.mem_ker] at hp
    rw [← sub_add_cancel η[(graphAlgebra F g m).X] (markedProjection k κ F g K M), map_add, hp,
      zero_add]
  constructor
  · rintro ⟨-, -, e, he, hem, he1, hek⟩
    have hker : LinearMap.ker e = J := Submodule.ext fun x => by rw [LinearMap.mem_ker, hek, hJ]
    exact ⟨e, he, hem, (hone e hker).trans he1, hker ▸ hleast⟩
  · rintro ⟨e, he, hem, he1, hek⟩
    have hker : LinearMap.ker e = J := hek.unique hleast
    exact ⟨hi, hc, e, he, hem, (hone e hker).symm.trans he1, fun x => by
      rw [← hJ, ← hker, LinearMap.mem_ker]⟩

end FurtherTheory.AGS
