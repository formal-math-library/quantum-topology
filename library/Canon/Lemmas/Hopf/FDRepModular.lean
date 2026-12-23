import Canon.Hopf.FDRep.RibbonTwist
import Canon.Lemmas.Hopf.FDRepBlocks
import Canon.Lemmas.Hopf.FDRepDrinfeld
import Canon.Lemmas.TensorCat.ModularityCriterion
import Canon.TensorCat.Centralizer
import Mathlib.RingTheory.SimpleModule.IsAlgClosed

/-!
# Representations of a semisimple factorizable Hopf algebra with trivial balancing

Let `A` be a finite-dimensional semisimple Hopf algebra over an algebraically closed field with a
factorizable R-matrix whose Drinfeld element is a ribbon element.  Its category of representations
is modular, the dimension of a representation is that of its space, and the squares of the
dimensions of the simple representations add up to the dimension of `A`.

## Main results

* `Hopf.FDRep.ribbonScalarDim_eq_finrank`: the dimensions.
* `Hopf.FDRep.hasTrivialMugerCenter_of_isFactorizable`: a transparent representation is trivial.
* `Hopf.FDRep.sum_sq_finrank_simpleClass`: the sum of the squares.
* `Hopf.FDRep.isModular_of_isFactorizable`: modularity.
-/

namespace Hopf.FDRep

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct TensorCat

variable {k A : Type u} [Field k] [Ring A] [HopfAlgebra k A] {R : A ⊗[k] A}

/-- The action on the unit object is multiplication by the counit. -/
theorem tensorUnit_ρ_apply (a : A) (c : k) :
    (𝟙_ (FDRep k A)).ρ a c = Coalgebra.counit (R := k) a * c := rfl

/-- With a Drinfeld element that is ribbon, the dimension of a representation is the dimension of
its space. -/
theorem ribbonScalarDim_eq_finrank (hu : IsRibbonElement k R (drinfeldElement k R))
    (M : FDRep k A) :
    letI := ribbonBraiding hu
    TensorCat.ribbonScalarDim k (ribbonTwist hu).1 M = (Module.finrank k M.V : k) := by
  let := ribbonBraiding hu
  have key : TensorCat.ribbonDim (ribbonTwist hu).1 M =
      (Module.finrank k M.V : k) • 𝟙 (𝟙_ (FDRep k A)) := by
    rw [FDRep.ribbonDim_eq_quantumDim_of_braiding R M rfl _ _ rfl, quantumDim_eq_trace]
    change LinearMap.trace k M.V (M.ρ (balancingElement k R (drinfeldElement k R))) • _ = _
    rw [hu.toIsUniversalRMatrix.balancingElement_drinfeldElement, map_one]
    exact congrArg (· • 𝟙 (𝟙_ (FDRep k A))) (LinearMap.trace_id k M.V)
  rw [ribbonScalarDim, key]
  refine endScalar_smul_id k ?_ _
  intro h
  have h1 := congrArg (fun f : 𝟙_ (FDRep k A) ⟶ 𝟙_ (FDRep k A) => f.1 (1 : k)) h
  exact one_ne_zero h1

/-- A representation that double-braids trivially with the regular one sees the image of the
Drinfeld–Reshetikhin map as scalars. -/
theorem apply_drinfeldReshetikhin_of_transparent (hu : IsRibbonElement k R (drinfeldElement k R))
    [Module.Finite k A] (X : FDRep k A)
    (hX : letI := ribbonBraiding hu; TensorCat.Centralize X (regular k A)) (f : Module.Dual k A) :
    X.ρ (TensorProduct.rid k A (f.lTensor A (TensorProduct.comm k A A R * R))) =
      f 1 • LinearMap.id := by
  let := ribbonBraiding hu
  have h := congrArg (fun g : X ⊗ regular k A ⟶ X ⊗ regular k A => g.1) hX
  rw [braiding_comp_braiding_val_of_braiding R (fun _ _ => rfl)] at h
  refine LinearMap.ext fun x => ?_
  let ψ : Module.Dual k (regular k A).V := f ∘ₗ (regularEquiv k A).symm.toLinearMap
  have hx : TensorProduct.rid k X.V (ψ.lTensor X.V
        (extTensorRep X.ρ (regular k A).ρ (TensorProduct.comm k A A R * R)
          (x ⊗ₜ[k] regularEquiv k A 1))) =
      TensorProduct.rid k X.V (ψ.lTensor X.V (x ⊗ₜ[k] regularEquiv k A 1)) :=
    congrArg (fun g : X.V ⊗[k] (regular k A).V →ₗ[k] X.V ⊗[k] (regular k A).V =>
      TensorProduct.rid k X.V (ψ.lTensor X.V (g (x ⊗ₜ[k] regularEquiv k A 1)))) h
  have key : ∀ T : A ⊗[k] A,
      TensorProduct.rid k X.V (ψ.lTensor X.V
        (extTensorRep X.ρ (regular k A).ρ T (x ⊗ₜ[k] regularEquiv k A 1))) =
      X.ρ (TensorProduct.rid k A (f.lTensor A T)) x := by
    intro T
    induction T using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [ψ, regular_ρ_apply, map_smul]
    | add T T' hT hT' => simp only [map_add, LinearMap.add_apply, hT, hT']
  rw [key] at hx
  simpa [ψ] using hx

/-- A transparent representation of a factorizable Hopf algebra is trivial, so the Müger centre
is. -/
theorem hasTrivialMugerCenter_of_isFactorizable [Module.Finite k A]
    (hu : IsRibbonElement k R (drinfeldElement k R)) (hfac : IsFactorizable k R) :
    letI := ribbonBraiding hu
    HasTrivialMugerCenter (FDRep k A) := by
  let := ribbonBraiding hu
  intro X hX
  have hact : ∀ a : A, X.ρ a = Coalgebra.counit (R := k) a • LinearMap.id := by
    intro a
    obtain ⟨f, hf⟩ := hfac.bijective.2 a
    have h1 := apply_drinfeldReshetikhin_of_transparent hu (𝟙_ (FDRep k A)) (by
      simp [TensorCat.Centralize]) f
    have h1' := LinearMap.congr_fun h1 (1 : k)
    have hε : Coalgebra.counit (R := k)
        (TensorProduct.rid k A (f.lTensor A (TensorProduct.comm k A A R * R))) = f 1 := by
      simpa [tensorUnit_ρ_apply] using h1'
    rw [← hf, hε]
    exact apply_drinfeldReshetikhin_of_transparent hu X (hX (regular k A) True.intro) f
  let n := Module.finrank k X.V
  let β := Module.finBasis k X.V
  let b : Bicone (fun _ : Fin n => 𝟙_ (FDRep k A)) :=
    { pt := X
      π := fun i => ⟨β.coord i, mem_intertwiners fun a => by
        refine LinearMap.ext fun x => ?_
        simp [hact a, tensorUnit_ρ_apply]⟩
      ι := fun i => ⟨LinearMap.toSpanSingleton k X.V (β i), mem_intertwiners fun a => by
        refine LinearMap.ext fun (c : k) => ?_
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hact a, tensorUnit_ρ_apply]
        exact mul_smul (Coalgebra.counit (R := k) a) c (β i)⟩
      ι_π := fun i j => by
        split_ifs with h
        · subst h
          refine hom_ext (LinearMap.ext fun (c : k) => ?_)
          change β.repr (c • β i) i = c
          simp
        · refine hom_ext (LinearMap.ext fun (c : k) => ?_)
          change β.repr (c • β i) j = 0
          simp [Finsupp.single_eq_of_ne' h] }
  refine ⟨n, b, ⟨isBilimitOfTotal _ (hom_ext (LinearMap.ext fun x => ?_))⟩, ⟨Iso.refl X⟩⟩
  have hval : ∀ s : Finset (Fin n), (∑ i ∈ s, b.π i ≫ b.ι i).1 x = ∑ i ∈ s, β.repr x i • β i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_val,
        LinearMap.add_apply, ih]; rfl
  rw [hval Finset.univ, β.sum_repr, id_val]
  rfl

variable [IsAlgClosed k] [FiniteDimensional k A] [IsSemisimpleRing A]

/-- The representations of a semisimple ribbon Hopf algebra over an algebraically closed field
form a fusion category. -/
theorem isFusion_of_isSemisimpleRing {v : A} (hv : IsRibbonElement k R v) :
    IsFusion k (FDRep k A) := by
  obtain ⟨N, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k A
  refine SemisimpleAbelian.isFusion_of_split_family (C := FDRep k A) k (FDRep.block e)
    (block_end_eq_smul e) (fun _ _ h f => block_hom_eq_zero e h f)
    (exists_bicone_block e fun j => (hd j).pos)
    ⟨@BraidedCategory.rigidCategoryOfRightRigidCategory (FDRep k A) _ _ (ribbonBraiding hv) _⟩
    inferInstance inferInstance ⟨fun a b h => ?_, fun f => ?_⟩
  · have h1 := congrArg (fun g : 𝟙_ (FDRep k A) ⟶ 𝟙_ (FDRep k A) => g.1 (1 : k))
      (show a • 𝟙 (𝟙_ (FDRep k A)) = b • 𝟙 _ by
        simpa [Algebra.algebraMap_eq_smul_one] using h)
    simpa [smul_val, id_val] using h1
  · exact ⟨_, (Algebra.algebraMap_eq_smul_one _).trans (unit_end_val f).symm⟩

/-- The squares of the dimensions of the simple representations add up to the dimension of the
algebra. -/
theorem sum_sq_finrank_simpleClass [Fintype (SimpleClass (FDRep k A))] :
    ∑ s : SimpleClass (FDRep k A), Module.finrank k s.out.V ^ 2 = Module.finrank k A := by
  obtain ⟨N, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k A
  have hs := simple_block e fun j => (hd j).pos
  let F : Fin N → SimpleClass (FDRep k A) := fun j => @SimpleClass.mk _ _ _ (block e j) (hs j)
  have hF : Function.Bijective F := by
    refine ⟨fun i j h => ?_, fun s => ?_⟩
    · exact eq_of_iso_block e (fun j => (hd j).pos)
        ((@SimpleClass.mk_eq_mk_iff _ _ _ _ _ (hs i) (hs j)).1 h)
    · obtain ⟨j, hj⟩ := exists_iso_block_of_simple e (fun j => (hd j).pos) s.out
      refine ⟨j, ?_⟩
      rw [← SimpleClass.mk_out s]
      exact (@SimpleClass.mk_eq_mk_iff _ _ _ _ _ (hs j) _).2 (hj.map Iso.symm)
  rw [← (Equiv.ofBijective F hF).sum_comp, e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨i⟩ := @SimpleClass.nonempty_out_mk_iso _ _ _ (block e j) (hs j)
  rw [Equiv.ofBijective_apply, finrank_eq_of_iso i]
  change Module.finrank k (Fin (d j) → k) ^ 2 = _
  rw [Module.finrank_fin_fun, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self,
    mul_one, sq]

/-- The sum of the squares of the quantum dimensions is the dimension of the algebra. -/
theorem finsum_sq_ribbonScalarDim (hu : IsRibbonElement k R (drinfeldElement k R)) :
    letI := ribbonBraiding hu
    ∑ᶠ s : SimpleClass (FDRep k A), TensorCat.ribbonScalarDim k (ribbonTwist hu).1 s.out ^ 2 =
      (Module.finrank k A : k) := by
  let := ribbonBraiding hu
  have := isFusion_of_isSemisimpleRing hu
  have : Finite (SimpleClass (FDRep k A)) := SimpleClass.finite_of_isFiniteAbelian k (FDRep k A)
  have := Fintype.ofFinite (SimpleClass (FDRep k A))
  simp only [finsum_eq_sum_of_fintype, ribbonScalarDim_eq_finrank hu, ← Nat.cast_pow,
    ← Nat.cast_sum, sum_sq_finrank_simpleClass]

/-- The representations of a semisimple factorizable ribbon Hopf algebra with trivial balancing
form a modular category, when the dimension of the algebra is invertible. -/
theorem isModular_of_isFactorizable (hu : IsRibbonElement k R (drinfeldElement k R))
    (hfac : IsFactorizable k R) (hdim : (Module.finrank k A : k) ≠ 0) :
    letI := ribbonBraiding hu
    IsModular k (ribbonTwist hu).1 := by
  let := ribbonBraiding hu
  have hF := isFusion_of_isSemisimpleRing hu
  have hp : IsPremodular k (ribbonTwist hu).1 := ⟨hF, (ribbonTwist hu).2⟩
  refine (isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter k _ hp fun X hX => ?_).2
    ⟨?_, hasTrivialMugerCenter_of_isFactorizable hu hfac⟩
  · have := hX
    have := IsLocallyFinite.hasKernels k (FDRep k A)
    exact bijective_algebraMap_end_of_simple k X
  · rw [premodularDim, if_pos hp, premodularDimAux, finsum_sq_ribbonScalarDim hu]
    exact hdim

end Hopf.FDRep
