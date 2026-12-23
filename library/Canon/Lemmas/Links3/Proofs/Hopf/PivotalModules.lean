/-
Modules over a Hopf algebra with a pivotal element: pivotal structure, trace and dimension.
-/
import Canon.Bridge.Proofs.Hopf.FDRepModule
import Canon.Lemmas.SharedLemmasB.Proofs.Spherical
import Canon.Lemmas.Hopf.QuantumTrace
import Canon.Hopf.FDRep.Pivotal
import Canon.Other.Proofs.HopfAlgebra.ModuleCategory
import Canon.Other.Proofs.HopfAlgebra.QuantumTrace
import Canon.TensorCat.PivotalFunctor

/-!
# Modules over a Hopf algebra with a pivotal element

Some proofs use their own pivotal elements `Canon.IsPivotalElement`, and with them their own
pivotal structure on finite-dimensional modules, quantum trace and quantum dimension. We compare
them with the official ones. The functor `Hopf.FDRep.toModule k A`, an equivalence of monoidal
categories, repackages a representation as a module and changes neither spaces nor linear maps.

## Main results

* `Published3.Links.isPivotalElem_iff_isPivotalElement`: the pivotal elements are the same.
* `Published3.Links.toModule_mapIso_pivotalIso`: repackaging carries the official isomorphism from a
  representation to its double dual to `Canon.FinDimModule.pivotalMap`.
* `Published3.Links.isPivotalFunctor_toModule`: repackaging is a pivotal functor to
  `Canon.FinDimModule.pivotalCategory`.
* `Published3.Links.quantumTrace_eq_quantumTraceB`, `Published3.Links.quantumDim_eq_quantumDim`: the
  quantum traces and the quantum dimensions are equal.
-/

universe u v

open CategoryTheory MonoidalCategory

namespace Published3.Links

section Trace

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {g : H}

/-- **Pivotal elements.** The two definitions agree: the inverse of a group-like `g` is `S g`, so
`S (S x) = g x g⁻¹` holds exactly when `g x = S (S x) g`. -/
theorem isPivotalElem_iff_isPivotalElement :
    Hopf.IsPivotalElem k g ↔ Canon.IsPivotalElement k g :=
  ⟨fun hg => ⟨hg.isGroupLikeElem, fun x => (hg.antipode_antipode_mul x).symm⟩,
    fun hg => ⟨hg.isGroupLikeElem, fun x => by
      rw [hg.mul_eq, mul_assoc, hg.isGroupLikeElem.mul_antipode_cancel, mul_one]⟩⟩

variable {M : Type*} [AddCommGroup M] [Module k M] [Module H M] [IsScalarTower k H M]
  [Module.Free k M] [Module.Finite k M]

/-- **Quantum traces.** For an endomorphism `f` of a module `M` over a Hopf algebra with a pivotal
element `g`, the trace `Canon.quantumTrace` is the official quantum trace at `g` of the linear
map `f`, in the representation on `M`. The official trace is defined for any linear endomorphism of
`M` and any element `g`, pivotal or not. -/
theorem quantumTrace_eq_quantumTraceB (hg : Canon.IsPivotalElement k g) (f : Module.End H M) :
    Canon.quantumTrace hg f = Hopf.quantumTraceB (Algebra.lsmul k k M) g (f.restrictScalars k) :=
  rfl

/-- **Quantum dimensions.** For a module `M` over a Hopf algebra with a pivotal element `g`, the
dimension `Canon.quantumDim` is the official quantum dimension at `g` of the representation on `M`.
The official dimension is defined for any element `g`, pivotal or not. -/
theorem quantumDim_eq_quantumDim (hg : Canon.IsPivotalElement k g) :
    Canon.quantumDim M hg = Hopf.quantumDim (Algebra.lsmul k k M) g :=
  rfl

end Trace

section Category

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] {g : A}

/-- **The isomorphism to the double dual.** Repackaging carries the official isomorphism from a
representation to its double dual, in the pivotal category for a pivotal element `g`, to the
isomorphism `Canon.FinDimModule.pivotalMap` for `g`. -/
theorem toModule_mapIso_pivotalIso (hg : Hopf.IsPivotalElem k g) (M : Hopf.FDRep k A) :
    (Hopf.FDRep.toModule k A).mapIso ((Hopf.FDRep.pivotalCategory hg).pivotalIso M) =
      Canon.FinDimModule.pivotalMap (isPivotalElem_iff_isPivotalElement.1 hg)
        ((Hopf.FDRep.toModule k A).obj M) :=
  Iso.ext <| Canon.FinDimModule.hom_ext <| FGModuleCat.hom_ext rfl

/-- **The pivotal structure.** Repackaging is a pivotal functor from the official pivotal category
of the representations, for a pivotal element `g`, to the modules with the pivotal structure
`Canon.FinDimModule.pivotalCategory` for `g`. -/
theorem isPivotalFunctor_toModule (hg : Hopf.IsPivotalElem k g) :
    letI := Hopf.FDRep.pivotalCategory hg
    letI := (SharedLemmasB.Spherical.pivotalEquiv (Canon.FinDimModule k A)).symm
      (Canon.FinDimModule.pivotalCategory (isPivotalElem_iff_isPivotalElement.1 hg))
    TensorCat.IsPivotalFunctor (Hopf.FDRep.toModule k A) := fun _ =>
  ⟨𝟙 _, Canon.FinDimModule.hom_ext <| FGModuleCat.hom_ext <| TensorProduct.ext' fun _ _ => rfl,
    Canon.FinDimModule.hom_ext <| FGModuleCat.hom_ext <| TensorProduct.ext' fun _ _ => rfl⟩

end Category

end Published3.Links
