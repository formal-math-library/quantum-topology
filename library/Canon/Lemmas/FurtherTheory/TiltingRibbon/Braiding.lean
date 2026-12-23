/-
The braiding and the twist of the R-matrix on finite-dimensional modules of type 1 of the
restricted quantum group of finite type, at every unit of any field.
-/
import Canon.Lemmas.FurtherTheory.TiltingRibbon.IntegralBraiding
import Canon.Lemmas.FurtherTheory.TiltingRibbon.IntegralQuotient
import Canon.Lemmas.Tilting.Ribbon.Descent
import Canon.Lemmas.Tilting.Ribbon.Naturality

/-!
# The braiding of the R-matrix over any field

Let `C` be a Cartan datum of finite type, `k` a field of any characteristic, `s` a unit of `k`
(roots of unity included) and `w` a reduced word of the longest element of the Weyl group.  On the
finite-dimensional modules of type 1 of the restricted quantum group at `q = s ^ D` the product
formula `QuantumGroup.RestrictedUq.braiding` is a bijective homomorphism of modules, satisfies the
hexagon identities and does not depend on the word, and `QuantumGroup.RestrictedUq.twist` is
compatible with duals.  Tensor products and duals are those of the Hopf algebra structure
`QuantumGroup.RestrictedUq.hopfAlgebraOfIsFiniteType`.

* `FurtherTheory.TiltingRibbon.isRepHom_braiding`, `bijective_braiding`: the braiding is an
  isomorphism of modules;
* `braiding_tensorRep_left`, `braiding_tensorRep_right`: the hexagon identities;
* `braiding_eq_of_isLongestWord`: the braiding does not depend on the reduced word;
* `twist_dualRep`: the twist of the dual is the transpose of the twist.

Each of them holds on the modules that come from integral lattices, and every finite-dimensional
module of type 1 is a quotient of one (`exists_isIntegralBaseChange_surjective`).  As the braiding
and the twist are natural, the identities pass to the quotient.
-/

namespace FurtherTheory.TiltingRibbon

open QuantumGroup QuantumGroup.RestrictedUq TensorProduct

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (hC : C.IsFiniteType)
  {k : Type*} [Field k] (s : kˣ)
  {U V W : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k U}
  {σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V}
  {τ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k W}

/-- The braiding of the R-matrix is a homomorphism of modules, over any field. -/
theorem isRepHom_braiding [Module.Finite k U] [Module.Finite k V] (hρ : IsTypeOne ρ)
    (hσ : IsTypeOne σ) {w : List I} (hw : C.IsLongestWord w) :
    Hopf.IsRepHom (tensorRep hC ρ σ) (tensorRep hC σ ρ) (braiding C s ρ σ w) := by
  let _ := hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k (s ^ C.index) hC
  obtain ⟨n, π, f, hπ, hf, hfs⟩ := exists_isIntegralBaseChange_surjective hC hρ
  obtain ⟨m, π', g, hπ', hg, hgs⟩ := exists_isIntegralBaseChange_surjective hC hσ
  exact Hopf.IsRepHom.of_comp_eq_comp (hf.tensor hg) (TensorProduct.map_surjective hfs hgs)
    (hg.tensor hf) (hπ.isRepHom_braiding hC hπ' hw)
    (braiding_naturality C s hπ.isTypeOne hπ'.isTypeOne hρ hσ w hf hg)

include hC in
/-- The braiding of the R-matrix is bijective, over any field. -/
theorem bijective_braiding [Module.Finite k U] [Module.Finite k V] (hρ : IsTypeOne ρ)
    (hσ : IsTypeOne σ) {w : List I} (hw : C.IsLongestWord w) :
    Function.Bijective (braiding C s ρ σ w) := by
  obtain ⟨n, π, f, hπ, hf, hfs⟩ := exists_isIntegralBaseChange_surjective hC hρ
  obtain ⟨m, π', g, hπ', hg, hgs⟩ := exists_isIntegralBaseChange_surjective hC hσ
  exact LinearMap.bijective_of_comp_map_eq_map_comp hfs hgs
    (braiding_naturality C s hπ.isTypeOne hπ'.isTypeOne hρ hσ w hf hg)
    (hπ.bijective_braiding hC hπ' hw).2

/-- The first hexagon identity, over any field. -/
theorem braiding_tensorRep_left [Module.Finite k U] [Module.Finite k V] [Module.Finite k W]
    (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ) (hτ : IsTypeOne τ) {w : List I}
    (hw : C.IsLongestWord w) :
    braiding C s (tensorRep hC ρ σ) τ w =
      (TensorProduct.assoc k W U V).toLinearMap ∘ₗ
        (braiding C s ρ τ w).rTensor V ∘ₗ
        (TensorProduct.assoc k U W V).symm.toLinearMap ∘ₗ
        (braiding C s σ τ w).lTensor U ∘ₗ
        (TensorProduct.assoc k U V W).toLinearMap := by
  let _ := hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k (s ^ C.index) hC
  obtain ⟨n, π, f, hπ, hf, hfs⟩ := exists_isIntegralBaseChange_surjective hC hρ
  obtain ⟨m, π', g, hπ', hg, hgs⟩ := exists_isIntegralBaseChange_surjective hC hσ
  obtain ⟨l, π'', h, hπ'', hh, hhs⟩ := exists_isIntegralBaseChange_surjective hC hτ
  exact TensorProduct.hexagon_left_of_surjective hfs hgs hhs
    (braiding_naturality C s (isTypeOne_tensorRep hC hπ.isTypeOne hπ'.isTypeOne) hπ''.isTypeOne
      (isTypeOne_tensorRep hC hρ hσ) hτ w (hf.tensor hg) hh)
    (braiding_naturality C s hπ.isTypeOne hπ''.isTypeOne hρ hτ w hf hh)
    (braiding_naturality C s hπ'.isTypeOne hπ''.isTypeOne hσ hτ w hg hh)
    (hπ.braiding_tensorRep_left hC hπ' hπ'' hw)

/-- The second hexagon identity, over any field. -/
theorem braiding_tensorRep_right [Module.Finite k U] [Module.Finite k V] [Module.Finite k W]
    (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ) (hτ : IsTypeOne τ) {w : List I}
    (hw : C.IsLongestWord w) :
    braiding C s ρ (tensorRep hC σ τ) w =
      (TensorProduct.assoc k V W U).symm.toLinearMap ∘ₗ
        (braiding C s ρ τ w).lTensor V ∘ₗ
        (TensorProduct.assoc k V U W).toLinearMap ∘ₗ
        (braiding C s ρ σ w).rTensor W ∘ₗ
        (TensorProduct.assoc k U V W).symm.toLinearMap := by
  let _ := hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k (s ^ C.index) hC
  obtain ⟨n, π, f, hπ, hf, hfs⟩ := exists_isIntegralBaseChange_surjective hC hρ
  obtain ⟨m, π', g, hπ', hg, hgs⟩ := exists_isIntegralBaseChange_surjective hC hσ
  obtain ⟨l, π'', h, hπ'', hh, hhs⟩ := exists_isIntegralBaseChange_surjective hC hτ
  exact TensorProduct.hexagon_right_of_surjective hfs hgs hhs
    (braiding_naturality C s hπ.isTypeOne (isTypeOne_tensorRep hC hπ'.isTypeOne hπ''.isTypeOne) hρ
      (isTypeOne_tensorRep hC hσ hτ) w hf (hg.tensor hh))
    (braiding_naturality C s hπ.isTypeOne hπ'.isTypeOne hρ hσ w hf hg)
    (braiding_naturality C s hπ.isTypeOne hπ''.isTypeOne hρ hτ w hf hh)
    (hπ.braiding_tensorRep_right hC hπ' hπ'' hw)

include hC in
/-- The braiding of the R-matrix does not depend on the reduced word of the longest element,
over any field. -/
theorem braiding_eq_of_isLongestWord [Module.Finite k U] [Module.Finite k V] (hρ : IsTypeOne ρ)
    (hσ : IsTypeOne σ) {w w' : List I} (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') :
    braiding C s ρ σ w = braiding C s ρ σ w' := by
  obtain ⟨n, π, f, hπ, hf, hfs⟩ := exists_isIntegralBaseChange_surjective hC hρ
  obtain ⟨m, π', g, hπ', hg, hgs⟩ := exists_isIntegralBaseChange_surjective hC hσ
  refine (LinearMap.cancel_right (TensorProduct.map_surjective hfs hgs)).1 ?_
  rw [braiding_naturality C s hπ.isTypeOne hπ'.isTypeOne hρ hσ w hf hg,
    braiding_naturality C s hπ.isTypeOne hπ'.isTypeOne hρ hσ w' hf hg,
    hπ.braiding_eq_of_isLongestWord hC hπ' hw hw']

/-- The twist of the dual of a module is the transpose of the twist of the module, over any
field. -/
theorem twist_dualRep [Module.Finite k U] (hρ : IsTypeOne ρ) {w : List I}
    (hw : C.IsLongestWord w) :
    twist C s (dualRep hC ρ) w = Module.Dual.transpose (R := k) (twist C s ρ w) := by
  let _ := hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) k (s ^ C.index) hC
  obtain ⟨n, π, f, hπ, hf, hfs⟩ := exists_isIntegralBaseChange_surjective hC hρ
  exact Module.Dual.eq_transpose_of_surjective hfs (twist_naturality hπ.isTypeOne hρ w hf)
    (twist_naturality (isTypeOne_dualRep hC hρ) (isTypeOne_dualRep hC hπ.isTypeOne) w
      hf.transpose) (hπ.twist_dualRep hC hw)

end FurtherTheory.TiltingRibbon
