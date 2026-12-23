import Canon.Lemmas.SharedLemmasB.FrobeniusCoalgebras
import Canon.Other.Proofs.Lemmas.Category.Frobenius.OfAlgebra
import Canon.Published3.Frobenius.ModuleObject

/-!
# The Frobenius object of a Frobenius algebra: two constructions that agree

A proof in the library turns an algebra `A` with a functional and a copairing
(`Canon.FrobeniusTriple`) into a Frobenius object of the category of modules
(`Canon.FrobeniusAlgebra.ofTriple`).  The official library starts from the coproduct of `A` instead
(`FrobeniusAlgebra.toFrobeniusObj`).  The two kinds of structure on `A` correspond bijectively, and
corresponding ones give the same Frobenius object.

## Main definitions

In the namespace `Published3.Links.FrobeniusModuleObject`:

* `ofFrobeniusObj`: a Frobenius object of modules in the official sense as one of the proof.
* `tripleEquiv`: the coalgebra structures on `A` with the Frobenius law are its Frobenius triples.

## Main result

* `ofTriple_tripleEquiv`: corresponding structures give the same Frobenius object.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u

noncomputable section

namespace Published3.Links.FrobeniusModuleObject

variable {k : Type u} [CommRing k]

/-- A Frobenius object of the category of modules in the official sense, with the same module and
the same four structure maps, as a Frobenius algebra of the proof. -/
def ofFrobeniusObj {X : ModuleCat.{u} k} (F : FrobeniusObj X) : Canon.FrobeniusAlgebra k where
  X := X
  mon := F.toMonObj
  comon := F.toComonObj
  isFrobenius := ⟨F.mul_comul'.symm, F.mul_comul.symm⟩

variable {A : Type u} [Ring A] [Algebra k A]

/-- The coalgebra structures on an algebra with the Frobenius law are its Frobenius triples: the
functional is the counit and the copairing is the coproduct of the unit. -/
def tripleEquiv :
    {c : Coalgebra k A // @FrobeniusAlgebra k A _ _ _ c} ≃ Canon.FrobeniusTriple k A :=
  SharedLemmasB.FrobeniusCoalgebras.equivCoalgebra.symm.trans
    { toFun F := ⟨F.counit, F.copairing, F.isBimoduleCentral, F.lid_rTensor_copairing,
        F.rid_lTensor_copairing⟩
      invFun F := ⟨F.counit, F.copairing, F.central, F.counit_left, F.counit_right⟩
      left_inv _ := rfl
      right_inv _ := rfl }

/-- The functional of the triple is the counit of the coalgebra. -/
theorem tripleEquiv_counit (c : {c : Coalgebra k A // @FrobeniusAlgebra k A _ _ _ c}) :
    (tripleEquiv c).counit = c.1.counit :=
  rfl

/-- The copairing of the triple is the coproduct of the unit. -/
theorem tripleEquiv_copairing (c : {c : Coalgebra k A // @FrobeniusAlgebra k A _ _ _ c}) :
    (tripleEquiv c).copairing = c.1.comul 1 :=
  rfl

/-- **The two constructions agree.** The Frobenius object which the proof attaches to the triple of
a Frobenius algebra is the Frobenius object of this algebra in the official sense. -/
theorem ofTriple_tripleEquiv (c : {c : Coalgebra k A // @FrobeniusAlgebra k A _ _ _ c}) :
    Canon.FrobeniusAlgebra.ofTriple (tripleEquiv c) =
      ofFrobeniusObj (@FrobeniusAlgebra.toFrobeniusObj k A _ _ _ c.1 c.2) := by
  obtain ⟨c, hc⟩ := c
  have hΔ : Canon.comulOf (tripleEquiv ⟨c, hc⟩).copairing = c.comul :=
    LinearMap.ext fun a => by
      rw [Canon.comulOf_apply, tripleEquiv_copairing, ← FrobeniusAlgebra.comul_mul_eq_tmul_one_mul,
        mul_one]
  have h : (tripleEquiv ⟨c, hc⟩).comonObj_o =
      (@FrobeniusAlgebra.toFrobeniusObj k A _ _ _ c hc).toComonObj := by
    simp only [Canon.FrobeniusTriple.comonObj_o, hΔ]
    rfl
  unfold Canon.FrobeniusAlgebra.ofTriple ofFrobeniusObj
  congr 1
  exact proof_irrel_heq _ _

end Published3.Links.FrobeniusModuleObject
