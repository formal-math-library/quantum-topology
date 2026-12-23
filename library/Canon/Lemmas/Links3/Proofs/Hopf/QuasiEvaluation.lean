/-
Evaluations of representations of a Hopf algebra and of a quasi-Hopf algebra.
-/
import Canon.Lemmas.Hopf.AdicQuasiBialgebra
import Canon.Lemmas.QuasiHopf.Rigid
import Canon.RingTheory.HopfAlgebra.Representation.Rigid

/-!
# Evaluations over a quasi-Hopf algebra

A Hopf algebra `H` is a quasi-bialgebra with associator `1` and antipode `(S, 1, 1)`.  The official
monoidal category `HopfAlgebra.FDRep k H` of its finite-dimensional representations is then
equivalent to the category `Hopf.QuasiBialgebra.Rep` of the proofs, by a monoidal functor that
changes neither the spaces nor the maps.  It carries the official evaluation `X* ⊗ X → 𝟙` to the
evaluation `φ ⊗ x ↦ φ (α x)` of the proofs, which is also defined when `α` is not `1`.

## Main results

* `Published3.Links.toQuasiRep`: the functor, an equivalence of monoidal categories.
* `Published3.Links.toQuasiRep_evaluation`, `Published3.Links.toQuasiRep_coevaluation`: the
  evaluations and the coevaluations agree.
-/

universe u v

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open Hopf.QuasiBialgebra Hopf.AdicQuasiBialgebra
open scoped TensorProduct

namespace Published3.Links

/-- A bialgebra over `k` as a quasi-bialgebra over `k`, with associator `1`. -/
def baseOfBialgebra (k : Type u) [CommRing k] (H : Type v) [Ring H]
    [Bialgebra k H] : Hopf.QuasiBialgebra k H where
  comul := Bialgebra.comulAlgHom k H
  counit := Bialgebra.counitAlgHom k H
  associator := 1
  comul_associator h := by
    rw [Units.val_one, mul_one, one_mul]
    exact Coalgebra.coassoc_symm_apply (R := k) h
  pentagon := by
    simp only [Units.val_one, map_one, mul_one, one_mul]
    rfl
  counit_comul h := by
    have h1 : Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k H)
        (Bialgebra.comulAlgHom k H h) = 1 ⊗ₜ[k] h :=
      Coalgebra.rTensor_counit_comul (R := k) h
    rw [h1]
    simp
  comul_counit h := by
    have h1 : Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.counitAlgHom k H)
        (Bialgebra.comulAlgHom k H h) = h ⊗ₜ[k] 1 :=
      Coalgebra.lTensor_counit_comul (R := k) h
    rw [h1]
    simp
  counit_associator := by simp

variable (k : Type u) (H : Type v) [Field k] [Ring H]

section Bialgebra

variable [Bialgebra k H]

/-- A finite-dimensional representation of a bialgebra as a representation of the quasi-bialgebra
with associator `1`: the same space with the same action. -/
def toQuasiRep : HopfAlgebra.FDRep k H ⥤ Rep (baseOfBialgebra k H) where
  obj X := ({ V := X.carrier, ρ := X.ρ } : Hopf.FDRep k H)
  map f := Hopf.QuasiBialgebra.Rep.homMk (Q := baseOfBialgebra k H)
    (M := ({ V := _, ρ := _ } : Hopf.FDRep k H)) (N := ({ V := _, ρ := _ } : Hopf.FDRep k H))
    f.toLinearMap f.comm

/-- The functor is an equivalence of categories. -/
instance isEquivalence_toQuasiRep : (toQuasiRep k H).IsEquivalence where
  faithful := ⟨fun h => HopfAlgebra.FDRep.Hom.ext (congrArg Subtype.val h)⟩
  full := ⟨fun f => ⟨HopfAlgebra.FDRep.Hom.mk f.1 f.2, rfl⟩⟩
  essSurj := ⟨fun M => ⟨⟨M.V, M.ρ⟩, ⟨Iso.refl _⟩⟩⟩

/-- The functor is monoidal, with identity maps as its constraints. -/
instance monoidal_toQuasiRep : (toQuasiRep k H).Monoidal := Functor.CoreMonoidal.toMonoidal
  { εIso := Iso.refl _
    μIso := fun _ _ => Iso.refl _
    μIso_hom_natural_left := fun _ _ => rfl
    μIso_hom_natural_right := fun _ _ => rfl
    associativity := fun X Y Z => by
      refine Hopf.QuasiBialgebra.Rep.hom_ext (TensorProduct.ext_threefold fun x y z => ?_)
      have h : act₃ X.ρ Y.ρ Z.ρ (baseOfBialgebra k H).associator.val = 1 := map_one _
      exact (congrArg (fun f : Module.End k _ => TensorProduct.assoc k X.carrier Y.carrier Z.carrier
        (f ((x ⊗ₜ[k] y) ⊗ₜ[k] z))) h).symm
    left_unitality := fun X => by
      refine Hopf.QuasiBialgebra.Rep.hom_ext (TensorProduct.ext' fun c x => ?_)
      rfl
    right_unitality := fun X => by
      refine Hopf.QuasiBialgebra.Rep.hom_ext (TensorProduct.ext' fun x c => ?_)
      rfl }

end Bialgebra

section Hopf

variable [HopfAlgebra k H]

/-- The antipode `S` of a Hopf algebra is the antipode `(S, 1, 1)` of the quasi-bialgebra. -/
theorem isAntipode_baseOfBialgebra :
    (baseOfBialgebra k H).IsAntipode (HopfAlgebra.antipode k) 1 1 := by
  have h1 : Hopf.mulInsertThree LinearMap.id (1 : H) (HopfAlgebra.antipode k) 1
      LinearMap.id 1 = 1 := by
    simp [Algebra.TensorProduct.one_def, Hopf.mulInsertThree_tmul]
  have h2 : Hopf.mulInsertThree (HopfAlgebra.antipode k) (1 : H) LinearMap.id 1
      (HopfAlgebra.antipode k) 1 = 1 := by
    simp [Algebra.TensorProduct.one_def, Hopf.mulInsertThree_tmul]
  refine ⟨HopfAlgebra.antipode_one, HopfAlgebra.antipode_mul_antidistrib, fun a => ?_,
    fun a => ?_, h1, h2⟩
  · refine Eq.trans (DFunLike.congr_fun (TensorProduct.ext' fun x y => ?_ :
      Hopf.mulInsertTwo (HopfAlgebra.antipode k) (1 : H) LinearMap.id =
        LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).rTensor H) _)
      ((HopfAlgebra.mul_antipode_rTensor_comul_apply (R := k) a).trans
        (Algebra.algebraMap_eq_smul_one _))
    simp
  · refine Eq.trans (DFunLike.congr_fun (TensorProduct.ext' fun x y => ?_ :
      Hopf.mulInsertTwo LinearMap.id (1 : H) (HopfAlgebra.antipode k) =
        LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).lTensor H) _)
      ((HopfAlgebra.mul_antipode_lTensor_comul_apply (R := k) a).trans
        (Algebra.algebraMap_eq_smul_one _))
    simp

/-- **Duals.**  The dual of a representation of a Hopf algebra is the dual of the proofs for the
antipode `(S, 1, 1)`. -/
theorem toQuasiRep_dual (X : HopfAlgebra.FDRep k H) :
    (toQuasiRep k H).obj X.dual =
      Hopf.QuasiBialgebra.Rep.dual (isAntipode_baseOfBialgebra k H) ((toQuasiRep k H).obj X) := rfl

/-- **Evaluations.**  The official evaluation of a representation of a Hopf algebra is the
evaluation of the proofs for the antipode `(S, 1, 1)`. -/
theorem toQuasiRep_evaluation (X : HopfAlgebra.FDRep k H) :
    μ (toQuasiRep k H) X.dual X ≫ (toQuasiRep k H).map (HopfAlgebra.FDRep.evaluation X) ≫
        η (toQuasiRep k H) =
      Hopf.QuasiBialgebra.Rep.evaluation (isAntipode_baseOfBialgebra k H)
        ((toQuasiRep k H).obj X) := by
  refine Hopf.QuasiBialgebra.Rep.hom_ext
    (TensorProduct.ext' fun (φ : Module.Dual k X.carrier) x => ?_)
  exact congrArg φ (LinearMap.congr_fun (map_one X.ρ) x).symm

/-- **Coevaluations.**  The official coevaluation of a representation of a Hopf algebra is the
coevaluation of the proofs for the antipode `(S, 1, 1)`. -/
theorem toQuasiRep_coevaluation (X : HopfAlgebra.FDRep k H) :
    ε (toQuasiRep k H) ≫ (toQuasiRep k H).map (HopfAlgebra.FDRep.coevaluation X) ≫
        δ (toQuasiRep k H) X X.dual =
      Hopf.QuasiBialgebra.Rep.coevaluation (isAntipode_baseOfBialgebra k H)
        ((toQuasiRep k H).obj X) := by
  refine Hopf.QuasiBialgebra.Rep.hom_ext (LinearMap.ext fun c => ?_)
  have h : TensorProduct.map (X.ρ 1) LinearMap.id (coevaluation k X.carrier c) =
      coevaluation k X.carrier c := by
    rw [map_one]
    exact LinearMap.congr_fun TensorProduct.map_id _
  exact h.symm

end Hopf

end Published3.Links
