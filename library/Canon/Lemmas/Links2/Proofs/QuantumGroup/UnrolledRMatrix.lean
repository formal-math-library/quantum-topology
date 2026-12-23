import Canon.Bridge.Proofs.CGP.WeightModuleTensor

/-!
# Weight modules of the unrolled quantum group: the proofs' version and the official one

The official weight modules (`QuantumGroup.UnrolledSl2.isWeightModule`) are representations of the
unrolled quantum group of `sl(2)` at `q = exp (π i / r)` on which `E ^ r` and `F ^ r` vanish. The
weight modules of the proofs (`Canon.UnrolledQuantumGroup.isWeightModule`) are modules over the
quotient of that algebra by `E ^ r` and `F ^ r`. A module over the quotient is a representation of
the whole algebra, and in this way the two notions are the same, for every `r ≥ 2`. The R-matrices
of two weight modules are then equal, and so are the braidings.

## Main results

* `Published2.Links.UnrolledRMatrix.isWeightModule_inflate_iff`, `isWeightModule_iff_existsUnique`
* `Published2.Links.UnrolledRMatrix.rMatrixAction_eq`
* `Published2.Links.UnrolledRMatrix.rMatrixBraiding_eq`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open QuantumGroup UnrolledSl2
open CGP.Bridge (restrictedMap restrictedMap_surjective ofOtherObj toOtherObj toOtherObj_ofOtherObj
  ofOtherObj_toOtherObj)
open scoped TensorProduct

namespace Published2.Links.UnrolledRMatrix

variable {r : ℕ} [r.AtLeastTwo]

/-- A finite-dimensional module over the quotient of the unrolled quantum group by `E ^ r` and
`F ^ r`, as a representation of the unrolled quantum group. -/
def inflate (X : Canon.FinDimModule ℂ (Canon.UnrolledQuantumGroup r)) :
    Hopf.FDRep ℂ (UnrolledSl2 ℂ (rootQ r)) :=
  ⟨↥X.toFGModuleCat, X.action.comp (restrictedMap r)⟩

/-- Different modules over the quotient are different representations of the whole algebra. -/
theorem inflate_injective : Function.Injective (inflate (r := r)) := by
  rintro ⟨⟨⟨M⟩, _⟩, σ⟩ ⟨⟨⟨N⟩, _⟩, τ⟩ h
  simp only [inflate, Hopf.FDRep.mk.injEq] at h
  obtain ⟨rfl, hA, hM, hρ⟩ := h
  cases hA
  cases hM
  have hστ : σ = τ := AlgHom.ext fun a => by
    obtain ⟨b, rfl⟩ := restrictedMap_surjective a
    exact DFunLike.congr_fun (eq_of_heq hρ) b
  rw [hστ]

/-- **The two notions of a weight module agree**, for all finite-dimensional modules over the
quotient of the unrolled quantum group by `E ^ r` and `F ^ r`. -/
theorem isWeightModule_inflate_iff (X : Canon.FinDimModule ℂ (Canon.UnrolledQuantumGroup r)) :
    UnrolledSl2.isWeightModule r (inflate X) ↔ Canon.UnrolledQuantumGroup.isWeightModule r X := by
  refine ⟨fun h => ?_, fun h => (ofOtherObj ⟨X, h⟩).property⟩
  have e : (toOtherObj ⟨inflate X, h⟩).obj = X := by
    obtain ⟨M, σ⟩ := X
    refine congrArg (fun σ => Canon.FinDimModule.mk M σ) (AlgHom.ext fun a => ?_)
    obtain ⟨b, rfl⟩ := restrictedMap_surjective a
    exact CGP.Bridge.restrictedAction_restrictedMap _ b
  exact e ▸ (toOtherObj ⟨inflate X, h⟩).property

/-- **Every official weight module is one of the proofs**: it is the inflation of exactly one module
over the quotient algebra, and that is a weight module of the proofs. -/
theorem isWeightModule_iff_existsUnique (M : Hopf.FDRep ℂ (UnrolledSl2 ℂ (rootQ r))) :
    UnrolledSl2.isWeightModule r M ↔
      ∃! X, inflate X = M ∧ Canon.UnrolledQuantumGroup.isWeightModule r X := by
  constructor
  · intro h
    have e : inflate (toOtherObj ⟨M, h⟩).obj = M :=
      congrArg ObjectProperty.FullSubcategory.obj (ofOtherObj_toOtherObj ⟨M, h⟩)
    exact ⟨_, ⟨e, (toOtherObj ⟨M, h⟩).property⟩, fun Y hY => inflate_injective (hY.1.trans e.symm)⟩
  · rintro ⟨X, ⟨rfl, hX⟩, -⟩
    exact (isWeightModule_inflate_iff X).2 hX

/-- **The R-matrices of two weight modules are equal**, for all weight modules `X` and `Y`. -/
theorem rMatrixAction_eq (X Y : Canon.UnrolledWeightModule r) :
    Canon.UnrolledQuantumGroup.rMatrixAction X.obj Y.obj =
      WeightModuleB.rMatrix (ofOtherObj X) (ofOtherObj Y) := by
  have h (Z : Canon.UnrolledWeightModule r) :
      CGP.Bridge.restrictedAction (ofOtherObj Z) = Z.obj.action := AlgHom.ext fun a => by
    obtain ⟨b, rfl⟩ := restrictedMap_surjective a
    exact CGP.Bridge.restrictedAction_restrictedMap (ofOtherObj Z) b
  have key : ∀ σ τ, σ = X.obj.action → τ = Y.obj.action →
      Canon.UnrolledQuantumGroup.rMatrixAction X.obj Y.obj =
        Canon.UnrolledQuantumGroup.rMatrixAction (.mk X.obj.toFGModuleCat σ)
          (.mk Y.obj.toFGModuleCat τ) := by
    rintro _ _ rfl rfl
    rfl
  exact (key _ _ (h X) (h Y)).trans (CGP.Bridge.rMatrixAction_eq (ofOtherObj X) (ofOtherObj Y))

/-- **The braidings of two weight modules are equal**, for all weight modules `X` and `Y`: the flip
after the R-matrix is the official braiding. -/
theorem rMatrixBraiding_eq (X Y : Canon.UnrolledWeightModule r) :
    Canon.UnrolledQuantumGroup.rMatrixBraiding X.obj Y.obj =
      (β_ (ofOtherObj X) (ofOtherObj Y)).hom.hom.1 :=
  congrArg (fun f => (TensorProduct.comm ℂ X.obj Y.obj).toLinearMap ∘ₗ f) (rMatrixAction_eq X Y)

end Published2.Links.UnrolledRMatrix

end
