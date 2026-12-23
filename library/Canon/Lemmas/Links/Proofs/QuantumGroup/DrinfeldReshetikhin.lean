import Canon.Lemmas.Tilting.Linkage.CentralOperator
import Canon.Lemmas.YangBaxter.OpenStrand
import Canon.Published.QuantumGroup.DrinfeldReshetikhin

/-!
# The central operators of the restricted quantum group

The double braiding of two modules of the restricted quantum group, closed on the side of one of
them, is an operator on the other, the action of a central element.  The library has this operator
twice: `Published.QuantumGroup.drinfeldReshetikhin` is a linear map on the underlying space, for
modules over any commutative ring, and `Tilting.centralOperator` is a morphism in the category of
finite-dimensional representations over a field of characteristic zero.

## Main results

* `Published.Links.DrinfeldReshetikhin.centralOperator_val`: the two operators agree, for all
  finite-dimensional representations and all words.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup QuantumGroup.RestrictedUq

namespace Published.Links.DrinfeldReshetikhin

universe u

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k] (s : kˣ)

section Braiding

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V}
  {σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k W}

/-- The weight projections of a module that is not the sum of its weight spaces are zero. -/
theorem weightProj_eq_zero (hρ : ¬ IsTypeOne ρ) (x : I → ℤ) : weightProj ρ x = 0 := by
  refine dif_neg fun h => hρ (eq_top_iff.2 (h.sup_eq_top.symm.trans_le (sup_le ?_ ?_)))
  · exact le_iSup (weightSpace ρ) x
  · exact iSup_le fun y => le_iSup (weightSpace ρ) y

/-- The braiding of two modules is zero unless both are of type 1 and the word is a reduced word of
the longest element. -/
theorem braiding_eq_zero {w : List I} (h : ¬ (IsTypeOne ρ ∧ IsTypeOne σ ∧ C.IsLongestWord w)) :
    RestrictedUq.braiding C s ρ σ w = 0 := by
  have h0 : rMatrix C s ρ σ w = 0 := by
    unfold rMatrix
    split_ifs with hw
    · have h1 : ∀ x : (I → ℤ) × (I → ℤ), weightProj ρ x.1 ⊗ₜ[k] weightProj σ x.2 = 0 := by
        intro x
        by_cases hρ : IsTypeOne ρ
        · rw [weightProj_eq_zero C s (fun hσ => h ⟨hρ, hσ, hw⟩), tmul_zero]
        · rw [weightProj_eq_zero C s hρ, zero_tmul]
      simp [rMatrixAlong, h1]
    · rfl
  rw [RestrictedUq.braiding, h0, map_zero, LinearMap.comp_zero]

end Braiding

/-- The partial trace of an endomorphism in a basis of the factor that is closed. -/
theorem partialTrace_apply {V W : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup W] [Module k W] [Module.Finite k W] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k W) (f : Module.End k (V ⊗[k] W)) (v : V) :
    LinearMap.partialTrace k V W f v =
      ∑ i, TensorProduct.rid k V (LinearMap.lTensor V (b.coord i) (f (v ⊗ₜ[k] b i))) := by
  induction f using YangBaxter.end_tensor_induction with
  | hmap f g =>
    rw [OpenStrand.partialTrace_map, LinearMap.trace_eq_matrix_trace k b]
    simp [Matrix.trace, LinearMap.toMatrix_apply, Finset.sum_smul]
  | hadd X Y hX hY => simp [hX, hY, Finset.sum_add_distrib]

variable [Algebra ℚ k]

/-- The double braiding of two finite-dimensional representations is a homomorphism of
representations. -/
theorem isRepHom_doubleBraiding (w : List I)
    (M W : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))) :
    Hopf.IsRepHom (M ⊗ W).ρ (M ⊗ W).ρ (Tilting.doubleBraiding C s w M W) := by
  by_cases h : IsTypeOne M.ρ ∧ IsTypeOne W.ρ ∧ C.IsLongestWord w
  · exact Tilting.isRepHom_doubleBraiding_of_isTypeOne h.2.2 h.1 h.2.1
  · have h0 : Tilting.doubleBraiding C s w M W = 0 := by
      rw [Tilting.doubleBraiding, braiding_eq_zero C s h, LinearMap.comp_zero]
    rw [h0]
    exact fun a => (LinearMap.zero_comp _).trans (LinearMap.comp_zero _).symm

/-- **The central operators agree.**  For a Cartan datum of finite type, any word `w` and all
finite-dimensional representations `M` and `W` of the restricted quantum group, the linear map of
the morphism `Tilting.centralOperator` is `Published.QuantumGroup.drinfeldReshetikhin`. -/
theorem centralOperator_val (hC : C.IsFiniteType) (w : List I)
    (M W : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))) :
    (Tilting.centralOperator C s hC w W M).1 =
      Published.QuantumGroup.drinfeldReshetikhin C s M.ρ W.ρ w := by
  classical
  let b := Module.finBasis k W.V
  refine LinearMap.ext fun m => ?_
  rw [Tilting.centralOperator_val_apply C s hC w (isRepHom_doubleBraiding C s w M W) b,
    Published.QuantumGroup.drinfeldReshetikhin, partialTrace_apply b]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rw [LinearMap.comp_apply, ← LinearMap.comp_apply (LinearMap.lTensor M.V (b.coord i)),
    ← LinearMap.lTensor_comp]
  rfl

end Published.Links.DrinfeldReshetikhin
