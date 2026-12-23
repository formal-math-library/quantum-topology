/-
The braiding and the twist of the R-matrix on modules that come from integral lattices.
-/
import Canon.Lemmas.FurtherTheory.TiltingRibbon.IntegralLattice
import Canon.Lemmas.Tilting.Ribbon.Braiding

/-!
# The braiding on modules that come from integral lattices

Let `C` be a Cartan datum of finite type.  On modules of type 1 over `ℤ[T, T⁻¹]` at `T ^ D`, on free
modules of finite rank, the braiding of the R-matrix commutes with the quantum group and satisfies
the hexagon identities, and the twist of the dual is the transpose of the twist: all of this holds
after the base change to the field `ℚ(T)`, which is injective.  The identities between matrices are
carried along `T ↦ s` to the modules that come from integral lattices over any field `k`
(`FurtherTheory.TiltingRibbon.IsIntegralBaseChange`), where `s` may be any unit, roots of unity
included:

* `IsIntegralBaseChange.isRepHom_braiding`, `IsIntegralBaseChange.bijective_braiding`: the braiding
  is an isomorphism of modules;
* `IsIntegralBaseChange.braiding_tensorRep_left`, `IsIntegralBaseChange.braiding_tensorRep_right`:
  the hexagon identities;
* `IsIntegralBaseChange.braiding_eq_of_isLongestWord`: the braiding does not depend on the reduced
  word of the longest element;
* `IsIntegralBaseChange.twist_dualRep`: the twist of the dual is the transpose of the twist.
-/

universe u

namespace FurtherTheory.TiltingRibbon

open QuantumGroup QuantumGroup.RestrictedUq TensorProduct Module

section Lattice

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} (hC : C.IsFiniteType)
  {ι ι' ι'' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype ι'']
  [DecidableEq ι'']
  {U₀ V₀ W₀ : Type*} [AddCommGroup U₀] [Module (laurentSubalgebra ℤ ℚ) U₀] [AddCommGroup V₀]
  [Module (laurentSubalgebra ℤ ℚ) V₀] [AddCommGroup W₀] [Module (laurentSubalgebra ℤ ℚ) W₀]
  {ρ₀ : RestrictedUq (RootDatum.rootLattice C) (laurentSubalgebra ℤ ℚ) (parameterUnit ^ C.index)
    →ₐ[laurentSubalgebra ℤ ℚ] Module.End (laurentSubalgebra ℤ ℚ) U₀}
  {σ₀ : RestrictedUq (RootDatum.rootLattice C) (laurentSubalgebra ℤ ℚ) (parameterUnit ^ C.index)
    →ₐ[laurentSubalgebra ℤ ℚ] Module.End (laurentSubalgebra ℤ ℚ) V₀}
  {τ₀ : RestrictedUq (RootDatum.rootLattice C) (laurentSubalgebra ℤ ℚ) (parameterUnit ^ C.index)
    →ₐ[laurentSubalgebra ℤ ℚ] Module.End (laurentSubalgebra ℤ ℚ) W₀}

/-- On lattices over `ℤ[T, T⁻¹]` the braiding commutes with the elements of Lusztig's integral
form. -/
theorem braiding_comp_tensorRep_ofLusztigForm (hρ₀ : IsTypeOne ρ₀) (hσ₀ : IsTypeOne σ₀)
    (b₀ : Basis ι (laurentSubalgebra ℤ ℚ) U₀) (c₀ : Basis ι' (laurentSubalgebra ℤ ℚ) V₀)
    {w : List I} (hw : C.IsLongestWord w)
    (u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) :
    braiding C parameterUnit ρ₀ σ₀ w ∘ₗ
        tensorRep hC ρ₀ σ₀ (ofLusztigForm _ _ (parameterUnit ^ C.index) u) =
      tensorRep hC σ₀ ρ₀ (ofLusztigForm _ _ (parameterUnit ^ C.index) u) ∘ₗ
        braiding C parameterUnit ρ₀ σ₀ w := by
  have hq := parameterUnit_index_pow_ne_one C hC
  set j : laurentSubalgebra ℤ ℚ →+* RatFunc ℚ := algebraMap _ _ with hj
  have hζ : Units.map (j : laurentSubalgebra ℤ ℚ →* RatFunc ℚ) (parameterUnit ^ C.index) =
      Units.map (j : laurentSubalgebra ℤ ℚ →* RatFunc ℚ) parameterUnit ^ C.index := map_zpow _ _ _
  have hbρ := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) j hζ ρ₀ b₀
  have hbσ := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) j hζ σ₀ c₀
  have hL := isRepHom_braiding C _ (isTypeOne_of_baseChange hζ hbρ hρ₀)
    (isTypeOne_of_baseChange hζ hbσ hσ₀) hw
  rw [← tensorRep_eq hC, ← tensorRep_eq hC] at hL
  have h1 := isBaseChangeAlong_braiding (φ := j) hq hρ₀ hσ₀ rfl hbρ hbσ w
  have h2 : LinearMap.IsBaseChangeAlong j (b₀.tensorProduct c₀) (b₀.tensorProduct c₀) _ _ _ _ :=
    toMatrixAlgEquiv_tensorRep_of_baseChange hC hbρ hbσ u
  have h3 : LinearMap.IsBaseChangeAlong j (c₀.tensorProduct b₀) (c₀.tensorProduct b₀) _ _ _ _ :=
    toMatrixAlgEquiv_tensorRep_of_baseChange hC hbσ hbρ u
  have h4 := h1.comp h2
  rw [hL _] at h4
  exact h4.eq_of_injective (algebraMap_laurentSubalgebra_injective ℤ ℚ) (h3.comp h1)

/-- The first hexagon identity on lattices over `ℤ[T, T⁻¹]`. -/
theorem braiding_tensorRep_left_lattice (hρ₀ : IsTypeOne ρ₀) (hσ₀ : IsTypeOne σ₀)
    (hτ₀ : IsTypeOne τ₀) (b₀ : Basis ι (laurentSubalgebra ℤ ℚ) U₀)
    (c₀ : Basis ι' (laurentSubalgebra ℤ ℚ) V₀) (d₀ : Basis ι'' (laurentSubalgebra ℤ ℚ) W₀)
    {w : List I} (hw : C.IsLongestWord w) :
    braiding C parameterUnit (tensorRep hC ρ₀ σ₀) τ₀ w =
      (TensorProduct.assoc _ W₀ U₀ V₀).toLinearMap ∘ₗ
        (braiding C parameterUnit ρ₀ τ₀ w).rTensor V₀ ∘ₗ
        (TensorProduct.assoc _ U₀ W₀ V₀).symm.toLinearMap ∘ₗ
        (braiding C parameterUnit σ₀ τ₀ w).lTensor U₀ ∘ₗ
        (TensorProduct.assoc _ U₀ V₀ W₀).toLinearMap := by
  have hq := parameterUnit_index_pow_ne_one C hC
  set j : laurentSubalgebra ℤ ℚ →+* RatFunc ℚ := algebraMap _ _ with hj
  have hζ : Units.map (j : laurentSubalgebra ℤ ℚ →* RatFunc ℚ) (parameterUnit ^ C.index) =
      Units.map (j : laurentSubalgebra ℤ ℚ →* RatFunc ℚ) parameterUnit ^ C.index := map_zpow _ _ _
  have hbρ := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) j hζ ρ₀ b₀
  have hbσ := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) j hζ σ₀ c₀
  have hbτ := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) j hζ τ₀ d₀
  have hL := braiding_tensorRep_left C _ (isTypeOne_of_baseChange hζ hbρ hρ₀)
    (isTypeOne_of_baseChange hζ hbσ hσ₀) (isTypeOne_of_baseChange hζ hbτ hτ₀) hw
  rw [← tensorRep_eq hC] at hL
  have h1 := isBaseChangeAlong_braiding (φ := j) hq (isTypeOne_tensorRep hC hρ₀ hσ₀) hτ₀ rfl
    (toMatrixAlgEquiv_tensorRep_of_baseChange hC hbρ hbσ) hbτ w
  rw [hL] at h1
  exact h1.eq_of_injective (algebraMap_laurentSubalgebra_injective ℤ ℚ)
    (isBaseChangeAlong_hexagon_left (φ := j) hq hρ₀ hσ₀ hτ₀ rfl hbρ hbσ hbτ w)

/-- The second hexagon identity on lattices over `ℤ[T, T⁻¹]`. -/
theorem braiding_tensorRep_right_lattice (hρ₀ : IsTypeOne ρ₀) (hσ₀ : IsTypeOne σ₀)
    (hτ₀ : IsTypeOne τ₀) (b₀ : Basis ι (laurentSubalgebra ℤ ℚ) U₀)
    (c₀ : Basis ι' (laurentSubalgebra ℤ ℚ) V₀) (d₀ : Basis ι'' (laurentSubalgebra ℤ ℚ) W₀)
    {w : List I} (hw : C.IsLongestWord w) :
    braiding C parameterUnit ρ₀ (tensorRep hC σ₀ τ₀) w =
      (TensorProduct.assoc _ V₀ W₀ U₀).symm.toLinearMap ∘ₗ
        (braiding C parameterUnit ρ₀ τ₀ w).lTensor V₀ ∘ₗ
        (TensorProduct.assoc _ V₀ U₀ W₀).toLinearMap ∘ₗ
        (braiding C parameterUnit ρ₀ σ₀ w).rTensor W₀ ∘ₗ
        (TensorProduct.assoc _ U₀ V₀ W₀).symm.toLinearMap := by
  have hq := parameterUnit_index_pow_ne_one C hC
  set j : laurentSubalgebra ℤ ℚ →+* RatFunc ℚ := algebraMap _ _ with hj
  have hζ : Units.map (j : laurentSubalgebra ℤ ℚ →* RatFunc ℚ) (parameterUnit ^ C.index) =
      Units.map (j : laurentSubalgebra ℤ ℚ →* RatFunc ℚ) parameterUnit ^ C.index := map_zpow _ _ _
  have hbρ := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) j hζ ρ₀ b₀
  have hbσ := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) j hζ σ₀ c₀
  have hbτ := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) j hζ τ₀ d₀
  have hL := braiding_tensorRep_right C _ (isTypeOne_of_baseChange hζ hbρ hρ₀)
    (isTypeOne_of_baseChange hζ hbσ hσ₀) (isTypeOne_of_baseChange hζ hbτ hτ₀) hw
  rw [← tensorRep_eq hC] at hL
  have h1 := isBaseChangeAlong_braiding (φ := j) hq hρ₀ (isTypeOne_tensorRep hC hσ₀ hτ₀) rfl
    hbρ (toMatrixAlgEquiv_tensorRep_of_baseChange hC hbσ hbτ) w
  rw [hL] at h1
  exact h1.eq_of_injective (algebraMap_laurentSubalgebra_injective ℤ ℚ)
    (isBaseChangeAlong_hexagon_right (φ := j) hq hρ₀ hσ₀ hτ₀ rfl hbρ hbσ hbτ w)

open scoped Matrix in
/-- On lattices over `ℤ[T, T⁻¹]` the matrix of the twist of the dual, in the dual basis, is the
transpose of the matrix of the twist. -/
theorem toMatrixAlgEquiv_twist_dualRep_lattice (hρ₀ : IsTypeOne ρ₀)
    (b₀ : Basis ι (laurentSubalgebra ℤ ℚ) U₀) {w : List I} (hw : C.IsLongestWord w) :
    LinearMap.toMatrixAlgEquiv b₀.dualBasis (twist C parameterUnit (dualRep hC ρ₀) w) =
      (LinearMap.toMatrixAlgEquiv b₀ (twist C parameterUnit ρ₀ w))ᵀ := by
  have hq := parameterUnit_index_pow_ne_one C hC
  set j : laurentSubalgebra ℤ ℚ →+* RatFunc ℚ := algebraMap _ _ with hj
  have hζ : Units.map (j : laurentSubalgebra ℤ ℚ →* RatFunc ℚ) (parameterUnit ^ C.index) =
      Units.map (j : laurentSubalgebra ℤ ℚ →* RatFunc ℚ) parameterUnit ^ C.index := map_zpow _ _ _
  have hbρ := toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) j hζ ρ₀ b₀
  have hfin : Module.Finite (laurentSubalgebra ℤ ℚ) U₀ := Module.Finite.of_basis b₀
  have hfree : Module.Free (laurentSubalgebra ℤ ℚ) U₀ := Module.Free.of_basis b₀
  have hL := congrArg (LinearMap.toMatrixAlgEquiv (Pi.basisFun (RatFunc ℚ) ι).dualBasis)
    (twist_dualRep C _ (isTypeOne_of_baseChange hζ hbρ hρ₀) hw)
  have ht : LinearMap.toMatrixAlgEquiv (Pi.basisFun (RatFunc ℚ) ι).dualBasis
      (Module.Dual.transpose (R := RatFunc ℚ) (twist C _ (baseChangeRep _ j hζ ρ₀ b₀) w)) =
      (LinearMap.toMatrixAlgEquiv (Pi.basisFun (RatFunc ℚ) ι)
        (twist C _ (baseChangeRep _ j hζ ρ₀ b₀) w))ᵀ :=
    LinearMap.toMatrix_transpose (B₁ := Pi.basisFun (RatFunc ℚ) ι)
      (B₂ := Pi.basisFun (RatFunc ℚ) ι) _
  rw [← dualRep_eq hC, toMatrixAlgEquiv_twist_of_baseChange hq (isTypeOne_dualRep hC hρ₀)
    b₀.dualBasis j rfl (Pi.basisFun (RatFunc ℚ) ι).dualBasis
    (toMatrixAlgEquiv_dualRep_of_baseChange hC hbρ) w, ht,
    toMatrixAlgEquiv_twist_of_baseChange hq hρ₀ b₀ j rfl (Pi.basisFun (RatFunc ℚ) ι) hbρ w,
    ← Matrix.transpose_map] at hL
  exact Matrix.map_injective (algebraMap_laurentSubalgebra_injective ℤ ℚ) hL

end Lattice

section BaseChange

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} (hC : C.IsFiniteType)
  {k : Type*} [Field k] {s : kˣ}
  {U V W : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k U}
  {σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V}
  {τ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k W}

/-- The braiding of two modules that come from integral lattices is a homomorphism of modules. -/
theorem IsIntegralBaseChange.isRepHom_braiding (hρ : IsIntegralBaseChange C s ρ)
    (hσ : IsIntegralBaseChange C s σ) {w : List I} (hw : C.IsLongestWord w) :
    Hopf.IsRepHom (TiltingRibbon.tensorRep hC ρ σ) (TiltingRibbon.tensorRep hC σ ρ)
      (braiding C s ρ σ w) := by
  obtain ⟨n, ρ₀, b, hρ₀, hb⟩ := hρ
  obtain ⟨m, σ₀, c, hσ₀, hc⟩ := hσ
  have h1 := isBaseChangeAlong_braiding (parameterUnit_index_pow_ne_one C hC) hρ₀ hσ₀
    (map_parameterUnit k s) hb hc w
  have key : ∀ u : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      braiding C s ρ σ w ∘ₗ TiltingRibbon.tensorRep hC ρ σ (ofLusztigForm _ k (s ^ C.index) u) =
        TiltingRibbon.tensorRep hC σ ρ (ofLusztigForm _ k (s ^ C.index) u) ∘ₗ
          braiding C s ρ σ w := by
    intro u
    have h2 : LinearMap.IsBaseChangeAlong (specializationHom k s) _ _ (b.tensorProduct c)
        (b.tensorProduct c) _ _ := toMatrixAlgEquiv_tensorRep_of_baseChange hC hb hc u
    have h3 : LinearMap.IsBaseChangeAlong (specializationHom k s) _ _ (c.tensorProduct b)
        (c.tensorProduct b) _ _ := toMatrixAlgEquiv_tensorRep_of_baseChange hC hc hb u
    have h4 := h1.comp h2
    rw [braiding_comp_tensorRep_ofLusztigForm hC hρ₀ hσ₀ (Pi.basisFun _ _) (Pi.basisFun _ _) hw u]
      at h4
    exact h4.eq (h3.comp h1)
  refine Hopf.isRepHom_of_adjoin_eq_top
    (adjoin_generators (RootDatum.rootLattice C) k (s ^ C.index)) ?_
  rintro x ((⟨⟨i, n⟩, rfl⟩ | ⟨⟨i, n⟩, rfl⟩) | ⟨μ, rfl⟩)
  · exact key ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩
  · exact key ⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))⟩
  · exact key ⟨_, Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)⟩

include hC in
/-- The braiding of two modules that come from integral lattices is bijective. -/
theorem IsIntegralBaseChange.bijective_braiding (hρ : IsIntegralBaseChange C s ρ)
    (hσ : IsIntegralBaseChange C s σ) {w : List I} (hw : C.IsLongestWord w) :
    Function.Bijective (braiding C s ρ σ w) := by
  obtain ⟨n, ρ₀, b, hρ₀, hb⟩ := hρ
  obtain ⟨m, σ₀, c, hσ₀, hc⟩ := hσ
  exact bijective_braiding_of_isUnit_rMatrixAlong hw
    (isUnit_rMatrixAlong_of_baseChange (parameterUnit_index_pow_ne_one C hC) hρ₀ hσ₀
      (Pi.basisFun _ _) (Pi.basisFun _ _) (specializationHom k s) (map_parameterUnit k s) b c
      hb hc w)

/-- The first hexagon identity on modules that come from integral lattices. -/
theorem IsIntegralBaseChange.braiding_tensorRep_left (hρ : IsIntegralBaseChange C s ρ)
    (hσ : IsIntegralBaseChange C s σ) (hτ : IsIntegralBaseChange C s τ) {w : List I}
    (hw : C.IsLongestWord w) :
    braiding C s (TiltingRibbon.tensorRep hC ρ σ) τ w =
      (TensorProduct.assoc k W U V).toLinearMap ∘ₗ
        (braiding C s ρ τ w).rTensor V ∘ₗ
        (TensorProduct.assoc k U W V).symm.toLinearMap ∘ₗ
        (braiding C s σ τ w).lTensor U ∘ₗ
        (TensorProduct.assoc k U V W).toLinearMap := by
  have hq := parameterUnit_index_pow_ne_one C hC
  obtain ⟨n₁, ρ₀, b, hρ₀, hb⟩ := hρ
  obtain ⟨n₂, σ₀, c, hσ₀, hc⟩ := hσ
  obtain ⟨n₃, τ₀, d, hτ₀, hd⟩ := hτ
  refine (isBaseChangeAlong_braiding hq (isTypeOne_tensorRep hC hρ₀ hσ₀) hτ₀
    (map_parameterUnit k s) (toMatrixAlgEquiv_tensorRep_of_baseChange hC hb hc) hd w).eq ?_
  rw [braiding_tensorRep_left_lattice hC hρ₀ hσ₀ hτ₀ (Pi.basisFun _ _) (Pi.basisFun _ _)
    (Pi.basisFun _ _) hw]
  exact isBaseChangeAlong_hexagon_left hq hρ₀ hσ₀ hτ₀ (map_parameterUnit k s) hb hc hd w

/-- The second hexagon identity on modules that come from integral lattices. -/
theorem IsIntegralBaseChange.braiding_tensorRep_right (hρ : IsIntegralBaseChange C s ρ)
    (hσ : IsIntegralBaseChange C s σ) (hτ : IsIntegralBaseChange C s τ) {w : List I}
    (hw : C.IsLongestWord w) :
    braiding C s ρ (TiltingRibbon.tensorRep hC σ τ) w =
      (TensorProduct.assoc k V W U).symm.toLinearMap ∘ₗ
        (braiding C s ρ τ w).lTensor V ∘ₗ
        (TensorProduct.assoc k V U W).toLinearMap ∘ₗ
        (braiding C s ρ σ w).rTensor W ∘ₗ
        (TensorProduct.assoc k U V W).symm.toLinearMap := by
  have hq := parameterUnit_index_pow_ne_one C hC
  obtain ⟨n₁, ρ₀, b, hρ₀, hb⟩ := hρ
  obtain ⟨n₂, σ₀, c, hσ₀, hc⟩ := hσ
  obtain ⟨n₃, τ₀, d, hτ₀, hd⟩ := hτ
  refine (isBaseChangeAlong_braiding hq hρ₀ (isTypeOne_tensorRep hC hσ₀ hτ₀)
    (map_parameterUnit k s) hb (toMatrixAlgEquiv_tensorRep_of_baseChange hC hc hd) w).eq ?_
  rw [braiding_tensorRep_right_lattice hC hρ₀ hσ₀ hτ₀ (Pi.basisFun _ _) (Pi.basisFun _ _)
    (Pi.basisFun _ _) hw]
  exact isBaseChangeAlong_hexagon_right hq hρ₀ hσ₀ hτ₀ (map_parameterUnit k s) hb hc hd w

include hC in
/-- On modules that come from integral lattices the braiding does not depend on the reduced word
of the longest element. -/
theorem IsIntegralBaseChange.braiding_eq_of_isLongestWord (hρ : IsIntegralBaseChange C s ρ)
    (hσ : IsIntegralBaseChange C s σ) {w w' : List I} (hw : C.IsLongestWord w)
    (hw' : C.IsLongestWord w') : braiding C s ρ σ w = braiding C s ρ σ w' := by
  obtain ⟨n, ρ₀, b, hρ₀, hb⟩ := hρ
  obtain ⟨m, σ₀, c, hσ₀, hc⟩ := hσ
  rw [RestrictedUq.braiding, RestrictedUq.braiding, rMatrix_eq_rMatrixAlong s ρ σ hw,
    rMatrix_eq_rMatrixAlong s ρ σ hw',
    rMatrixAlong_eq_of_isLongestWord_of_baseChange two_ne_zero
      (parameterUnit_index_pow_ne_one C hC) hρ₀ hσ₀ (Pi.basisFun _ _) (Pi.basisFun _ _)
      (specializationHom k s) (map_parameterUnit k s) b c hb hc hw hw']

/-- On a module that comes from an integral lattice the twist of the dual is the transpose of the
twist. -/
theorem IsIntegralBaseChange.twist_dualRep (hρ : IsIntegralBaseChange C s ρ) {w : List I}
    (hw : C.IsLongestWord w) :
    twist C s (TiltingRibbon.dualRep hC ρ) w =
      Module.Dual.transpose (R := k) (twist C s ρ w) := by
  have hq := parameterUnit_index_pow_ne_one C hC
  obtain ⟨n, ρ₀, b, hρ₀, hb⟩ := hρ
  refine (LinearMap.toMatrixAlgEquiv b.dualBasis).injective ?_
  refine Eq.trans ?_ (LinearMap.toMatrix_transpose (B₁ := b) (B₂ := b) (twist C s ρ w)).symm
  rw [toMatrixAlgEquiv_twist_of_baseChange hq (isTypeOne_dualRep hC hρ₀)
      (Pi.basisFun _ (Fin n)).dualBasis (specializationHom k s) (map_parameterUnit k s)
      b.dualBasis (toMatrixAlgEquiv_dualRep_of_baseChange hC hb) w,
    toMatrixAlgEquiv_twist_dualRep_lattice hC hρ₀ (Pi.basisFun _ _) hw, Matrix.transpose_map]
  exact congrArg Matrix.transpose (toMatrixAlgEquiv_twist_of_baseChange hq hρ₀ (Pi.basisFun _ _)
    (specializationHom k s) (map_parameterUnit k s) b hb w).symm

end BaseChange

end FurtherTheory.TiltingRibbon
