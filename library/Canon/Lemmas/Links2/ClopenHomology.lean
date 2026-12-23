import Canon.AlgebraicTopology.SingularChainComplex.Homology
import Canon.Lemmas.RelativeCohomology.ClopenCover
import Canon.Lemmas.SingularHomology.PairAdditivity

/-!
# The splitting of homology over a clopen subset

A singular simplex is connected, so it lies in an open and closed subset `U` of `X` or in the
complement of `U`. Hence the singular homology of `X` is the direct sum of that of `U` and that of
`X ∖ U`, and a cohomology class of `X` is the same as a pair of classes on the two parts.

## Main definitions

* `Published2.ClopenHomology.prodEquiv`: the homology of `X` as a direct sum.
* `Published2.ClopenHomology.cohomologyEquivProd`: the cohomology of `X` as a product.
-/

universe u v w

open CategoryTheory AlgebraicTopology SingularHomology Simplicial Opposite

namespace Published2.ClopenHomology

variable (R : Type v) [CommRing R] {X : Type u} [TopologicalSpace X] {U : Set X}

/-- The singular simplices of `X` are those of `U` and those of the complement of `U`. -/
private theorem isDisjointCover (hU : IsClopen U) :
    IsDisjointCover (ι := Bool) (S := fun b => TopCat.toSSet.obj (TopCat.of (cond b U Uᶜ : Set X)))
      fun b => TopCat.toSSet.map (subspaceι (cond b U Uᶜ)) := by
  refine ⟨fun b n => injective_toSSet_map_app _ Subtype.val_injective _, fun n σ => ?_,
    fun n b c σ τ h => ?_⟩
  · obtain ⟨s⟩ : Nonempty (stdSimplex ℝ (Fin (n + 1))) := inferInstance
    have key : ∀ b, SingularSimplex.toMap σ s ∈ (cond b U Uᶜ : Set X) →
        ∃ τ, (TopCat.toSSet.map (subspaceι (cond b U Uᶜ))).app (op ⦋n⦌) τ = σ := fun b hb =>
      exists_toSSet_map_eq_of_mem_range ⟨Subtype.val, continuous_subtype_val⟩
        Topology.IsEmbedding.subtypeVal
        (by
          rw [ContinuousMap.coe_mk, Subtype.range_val]
          cases b
          exacts [hU.compl, hU]) σ ⟨s, ⟨⟨_, hb⟩, rfl⟩⟩
    by_cases hs : SingularSimplex.toMap σ s ∈ U
    exacts [⟨true, key true hs⟩, ⟨false, key false hs⟩]
  · obtain ⟨s⟩ : Nonempty (stdSimplex ℝ (Fin (n + 1))) := inferInstance
    have h' := congrArg (fun ρ => SingularSimplex.toMap ρ s) h
    have hσ := (SingularSimplex.toMap σ s).2
    have hτ := (SingularSimplex.toMap τ s).2
    have e : (SingularSimplex.toMap σ s : X) = SingularSimplex.toMap τ s := h'
    rw [e] at hσ
    cases b <;> cases c
    exacts [rfl, absurd hτ hσ, absurd hσ hτ, rfl]

/-- The homology of a disjoint union of two simplicial sets is the sum of their homologies. -/
private theorem bijective_coprod_of_isDisjointCover {S : Bool → SSet.{u}} {T : SSet.{u}}
    {J : ∀ b, S b ⟶ T} (hJ : IsDisjointCover J) (A : ModuleCat.{max u v} R) (n : ℕ) :
    Function.Bijective
      ((HomologicalComplex.homologyMap (SSet.chainComplexMap (J true) A) n).hom.coprod
        (HomologicalComplex.homologyMap (SSet.chainComplexMap (J false) A) n).hom) := by
  have hself (b : Bool) (y) : (HomologicalComplex.homologyMap (hJ.proj A b) n).hom
      ((HomologicalComplex.homologyMap (SSet.chainComplexMap (J b) A) n).hom y) = y := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.homologyMap_comp,
      hJ.chainComplexMap_comp_proj_self A b, HomologicalComplex.homologyMap_id]
    rfl
  have hne {b c : Bool} (hbc : b ≠ c) (y) : (HomologicalComplex.homologyMap (hJ.proj A c) n).hom
      ((HomologicalComplex.homologyMap (SSet.chainComplexMap (J b) A) n).hom y) = 0 := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.homologyMap_comp,
      hJ.chainComplexMap_comp_proj_of_ne A hbc, HomologicalComplex.homologyMap_zero]
    rfl
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun ⟨a, b⟩ h => Prod.ext ?_ ?_
    · have h' := congrArg (HomologicalComplex.homologyMap (hJ.proj A true) n).hom h
      rwa [LinearMap.coprod_apply, map_add, map_zero, hself, hne (by decide), add_zero] at h'
    · have h' := congrArg (HomologicalComplex.homologyMap (hJ.proj A false) n).hom h
      rwa [LinearMap.coprod_apply, map_add, map_zero, hself, hne (by decide), zero_add] at h'
  · intro x
    obtain ⟨y, rfl⟩ := (bijective_toModule_homologyMap R (fun b => SSet.chainComplexMap (J b) A)
      (hJ.proj A) (hJ.chainComplexMap_comp_proj_self A)
      (fun b c => hJ.chainComplexMap_comp_proj_of_ne A) (hJ.exists_finset_sum_proj A) n).2 x
    refine ⟨(y true, y false), ?_⟩
    conv_rhs => rw [← DirectSum.sum_univ_of y]
    rw [Fintype.sum_bool, map_add, LinearMap.coprod_apply]
    exact congrArg₂ (· + ·) (DirectSum.toModule_lof R (φ := fun b =>
      (HomologicalComplex.homologyMap (SSet.chainComplexMap (J b) A) n).hom) true (y true)).symm
      (DirectSum.toModule_lof R (φ := fun b =>
      (HomologicalComplex.homologyMap (SSet.chainComplexMap (J b) A) n).hom) false (y false)).symm

/-- Every homology class of `X` is the sum of the images of a unique class of `U` and a unique class
of the complement of `U`. -/
private theorem bijective_coprod (hU : IsClopen U) (n : ℕ) : Function.Bijective
    (((singularHomologyB R n).map (subspaceι U)).hom.coprod
      ((singularHomologyB R n).map (subspaceι Uᶜ)).hom) :=
  bijective_coprod_of_isDisjointCover R (isDisjointCover hU) (ModuleCat.of R (ULift.{u} R)) n

/-- For an open and closed subset `U` of `X` the isomorphism from `H_n(U; R) ⊕ H_n(X ∖ U; R)` to
`H_n(X; R)` that sends a pair of classes to the sum of their images under the inclusions. -/
noncomputable def prodEquiv (hU : IsClopen U) (n : ℕ) :
    ((singularHomologyB R n).obj (TopCat.of U) ×
        (singularHomologyB R n).obj (TopCat.of ↥Uᶜ)) ≃ₗ[R]
      (singularHomologyB R n).obj (TopCat.of X) :=
  LinearEquiv.ofBijective _ (bijective_coprod R hU n)

/-- A pair of classes goes to the sum of their images. -/
theorem prodEquiv_apply (hU : IsClopen U) (n : ℕ) (a : (singularHomologyB R n).obj (TopCat.of U))
    (b : (singularHomologyB R n).obj (TopCat.of ↥Uᶜ)) :
    prodEquiv R hU n (a, b) = ((singularHomologyB R n).map (subspaceι U)).hom a +
      ((singularHomologyB R n).map (subspaceι Uᶜ)).hom b :=
  rfl

variable (A : Type w) [AddCommGroup A] [Module R A]

/-- A cohomology class of `X` is determined by its restrictions to `U` and to the complement of
`U`, which are arbitrary. -/
private theorem bijective_prod (hU : IsClopen U) (n : ℕ) : Function.Bijective
    ((singularCohomologyB.map R A n (subspaceι U).hom).prod
      (singularCohomologyB.map R A n (subspaceι Uᶜ).hom)) := by
  set i := (subspaceι U).hom
  set j := (subspaceι Uᶜ).hom
  have hi : Topology.IsEmbedding i := Topology.IsEmbedding.subtypeVal
  have hj : Topology.IsEmbedding j := Topology.IsEmbedding.subtypeVal
  have ri : Set.range i = U := Subtype.range_val
  have rj : Set.range j = Uᶜ := Subtype.range_val
  have hci : IsClopen (Set.range i) := ri.symm ▸ hU
  have hcj : IsClopen (Set.range j) := rj.symm ▸ hU.compl
  have hsum (n : ℕ) (φ : singularCochain X A n) :=
    singularCochainExtend_add_singularCochainExtend (R := R) n i j hi hci hj hcj
      (by rw [ri, rj]; exact disjoint_compl_right) (fun y => by rw [ri, rj]; exact em _) φ
  have hzero {P Q : Set X} (h : Disjoint P Q) (φ : singularCochain P A n) :
      singularCochainMap R A n (subspaceι Q).hom
        (singularCochainExtend R A n (subspaceι P).hom φ) = 0 := by
    refine funext fun σ => singularCochainExtend_apply_of_not_exists (R := R) n _ φ _
      fun ⟨τ, hτ⟩ => ?_
    obtain ⟨s⟩ : Nonempty (stdSimplex ℝ (Fin (n + 1))) := inferInstance
    have e : (SingularSimplex.toMap τ s : X) = SingularSimplex.toMap σ s :=
      congrArg (fun ρ => SingularSimplex.toMap ρ s) hτ
    exact Set.disjoint_left.1 h (SingularSimplex.toMap τ s).2 (e ▸ (SingularSimplex.toMap σ s).2)
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun c h => ?_
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have h₁ : singularCochainMap R A n i φ.1 ∈ singularCoboundariesB R U A n :=
      (Submodule.Quotient.mk_eq_zero (x := singularCocycleMap R A n i φ) _).1 (congrArg Prod.fst h)
    have h₂ : singularCochainMap R A n j φ.1 ∈ singularCoboundariesB R ↥Uᶜ A n :=
      (Submodule.Quotient.mk_eq_zero (x := singularCocycleMap R A n j φ) _).1 (congrArg Prod.snd h)
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    change φ.1 ∈ singularCoboundariesB R X A n
    rw [← hsum n φ.1]
    cases n with
    | zero =>
      rw [(Submodule.mem_bot R).1 h₁, (Submodule.mem_bot R).1 h₂, map_zero, map_zero, add_zero]
      exact Submodule.zero_mem _
    | succ m =>
      obtain ⟨α, hα⟩ := h₁
      obtain ⟨β, hβ⟩ := h₂
      refine ⟨singularCochainExtend R A m i α + singularCochainExtend R A m j β, ?_⟩
      rw [map_add, ← singularCochainExtend_singularCoboundary m i hi hci,
        ← singularCochainExtend_singularCoboundary m j hj hcj, hα, hβ]
  · rintro ⟨a, b⟩
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    have hφ : singularCoboundary R U A n φ.1 = 0 := φ.2
    have hψ : singularCoboundary R ↥Uᶜ A n ψ.1 = 0 := ψ.2
    refine ⟨Submodule.Quotient.mk ⟨singularCochainExtend R A n i φ.1 +
      singularCochainExtend R A n j ψ.1, ?_⟩, Prod.ext ?_ ?_⟩
    · rw [singularCocyclesB, LinearMap.mem_ker, map_add,
        ← singularCochainExtend_singularCoboundary n i hi hci,
        ← singularCochainExtend_singularCoboundary n j hj hcj, hφ, hψ, map_zero, map_zero, add_zero]
    · refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
      change singularCochainMap R A n i (singularCochainExtend R A n i φ.1 +
        singularCochainExtend R A n j ψ.1) = φ.1
      rw [map_add, singularCochainMap_singularCochainExtend n i hi.injective,
        hzero disjoint_compl_left, add_zero]
    · refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
      change singularCochainMap R A n j (singularCochainExtend R A n i φ.1 +
        singularCochainExtend R A n j ψ.1) = ψ.1
      rw [map_add, singularCochainMap_singularCochainExtend n j hj.injective,
        hzero disjoint_compl_right, zero_add]

/-- For an open and closed subset `U` of `X` the isomorphism from `H^n(X; A)` to the product of
`H^n(U; A)` and `H^n(X ∖ U; A)` that sends a class to its restrictions. -/
noncomputable def cohomologyEquivProd (hU : IsClopen U) (n : ℕ) :
    singularCohomologyB R X A n ≃ₗ[R]
      (singularCohomologyB R U A n × singularCohomologyB R ↥Uᶜ A n) :=
  LinearEquiv.ofBijective _ (bijective_prod R A hU n)

end Published2.ClopenHomology
