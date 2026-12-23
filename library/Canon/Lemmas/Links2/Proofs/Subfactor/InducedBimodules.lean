/-
The induced bimodules of a subalgebra are those of the odd vertices of the dual principal graph.
-/
import Canon.Lemmas.Subfactor.TopInduction
import Canon.Published2.DualOddBimodule

/-!
# Induced bimodules

For a subalgebra `N` of a complex algebra `M` the proofs about principal graphs use the class
`Subfactor.IsInducedBimodule N` of the direct summands of the bimodules `M ⊗_N X`, for even
`N`-`N`-bimodules `X`. There the algebra on the left is the subalgebra `⊤` of `M` and not `M`. Apart
from this, these are the official bimodules `Published2.IsDualOddBimodule N` of the odd vertices of
the dual principal graph.

## Main definition and result

* `Published2.Links.Subfactor.overTop`: `M`-`N`-bimodules as bimodules over `⊤` and `N`.
* `Published2.Links.Subfactor.isInducedBimodule_iff`: the two classes of bimodules agree.
-/

open CategoryTheory TensorProduct Subfactor

universe u

noncomputable section

namespace Published2.Links.Subfactor

variable {M : Type u} [Ring M] [Algebra ℂ M] (N : Subalgebra ℂ M)

/-- The functor that sees an `M`-`N`-bimodule as a bimodule over the subalgebra `⊤` of `M` and `N`.
It is an equivalence. -/
def overTop : ModuleCat.{u} (M ⊗[ℂ] (↥N)ᵐᵒᵖ) ⥤
    ModuleCat.{u} (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) :=
  restrictBimod (⊤ : Subalgebra ℂ M).val (AlgHom.id ℂ ↥N)

instance : (overTop N).IsEquivalence := by
  let e := (Algebra.TensorProduct.congr (Subalgebra.topEquiv : ↥(⊤ : Subalgebra ℂ M) ≃ₐ[ℂ] M)
    (AlgEquiv.refl : (↥N)ᵐᵒᵖ ≃ₐ[ℂ] (↥N)ᵐᵒᵖ)).toRingEquiv
  exact inferInstanceAs (ModuleCat.restrictScalars e.toRingHom).IsEquivalence

/-- The bimodule `M` over the subalgebra `⊤` of `M` and `N` is that subalgebra. -/
private def overTopAlgBimodIso :
    (overTop N).obj (algBimod (AlgHom.id ℂ M) N.val) ≅ topLeftBimod N :=
  bimodTensor.isoOfPure
    ((algBimod.equiv (AlgHom.id ℂ M) N.val).symm.trans
      ((Subalgebra.topEquiv : ↥(⊤ : Subalgebra ℂ M) ≃ₐ[ℂ] M).symm.toAddEquiv.trans
        (algBimod.equiv (AlgHom.id ℂ ↥(⊤ : Subalgebra ℂ M)) (topInclusion N))))
    fun a b x => by
      obtain ⟨m, rfl⟩ := (algBimod.equiv (AlgHom.id ℂ M) N.val).surjective x
      exact (congrArg (fun y => algBimod.equiv (AlgHom.id ℂ ↥(⊤ : Subalgebra ℂ M)) (topInclusion N)
        (Subalgebra.topEquiv.symm ((algBimod.equiv (AlgHom.id ℂ M) N.val).symm y)))
          (algBimod.smul_equiv (AlgHom.id ℂ M) N.val (a : M) b m)).trans
        (algBimod.smul_equiv (AlgHom.id ℂ _) (topInclusion N) a b (Subalgebra.topEquiv.symm m)).symm

/-- The official tensor product `M ⊗_N X` is the induced bimodule of the proofs. -/
def overTopTensorIso (X : BimodCatB ℂ ↥N) :
    (overTop N).obj (bimodTensor (algBimod (AlgHom.id ℂ M) N.val) X.toModuleCat) ≅
      (inductionTop N).obj X :=
  (bimodTensor.restrictLeftIso _ _).symm ≪≫
    (bimodTensor.assocIso (algBimod (⊤ : Subalgebra ℂ M).val (AlgHom.id ℂ M))
      (algBimod (AlgHom.id ℂ M) N.val) X.toModuleCat).symm ≪≫
      bimodTensor.mapIso (bimodTensor.restrictLeftIso _ _ ≪≫ overTopAlgBimodIso N)
        (Iso.refl X.toModuleCat)

/-- **The induced bimodules are those of the odd vertices of the dual principal graph.** An
`M`-`N`-bimodule, seen as a bimodule over the subalgebra `⊤` of `M` and `N`, is an induced bimodule
in the sense of the proofs exactly when it is an official `M`-`N`-bimodule of the standard invariant
of `N`. -/
theorem isInducedBimodule_iff (Y : ModuleCat.{u} (M ⊗[ℂ] (↥N)ᵐᵒᵖ)) :
    IsInducedBimodule N ((overTop N).obj Y) ↔ IsDualOddBimodule N Y := by
  refine exists_congr fun X => and_congr_right fun _ => ⟨fun ⟨r⟩ => ⟨?_⟩, fun ⟨r⟩ =>
    ⟨(r.map (overTop N)).trans (Retract.ofIso (overTopTensorIso N X))⟩⟩
  let r' := r.trans (Retract.ofIso (overTopTensorIso N X).symm)
  exact ⟨(overTop N).preimage r'.i, (overTop N).preimage r'.r, (overTop N).map_injective (by simp)⟩

end Published2.Links.Subfactor
