import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.PositivePart.Form
import Canon.Lemmas.QuantumGroup.DCK.BraidBound
import Canon.Lemmas.QuantumGroup.RootVectorMap

/-!
# The De Concini–Kac form at a root of unity by generators and relations

At a root of unity of odd order, prime to the scalars `d_i`, the De Concini–Kac form of a quantum
group has the presentation of the quantum group by generators and relations, unless the order is
three at a double bond with a further neighbour.  So root vectors have the same preimages in the
free algebra for both.

## Main statements

* `FurtherTheorems.PointedHopf.specHom_bijective_of_isPrimitiveRoot`: the two algebras are isomorphic.
* `FurtherTheorems.PointedHopf.lift_E_eq_posRootVector_iff`: the preimages of the root vectors.
-/

noncomputable section

open QuantumGroup QuantumGroup.Uq FreeAlgebra
open GarsideBaxter.FiniteGeneration.Pointed (toSpec)

namespace FurtherTheorems.PointedHopf

variable {ι k : Type*} [Field k] [Fintype ι] [DecidableEq ι] {C : CartanDatum ι} {ζ : kˣ}
  (hC : C.IsFiniteType) {l : ℕ} (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
  (hζ : IsPrimitiveRoot (ζ : k) l)
  (h3 : l = 3 → ∀ i j, C.cartan i j = -2 →
    ∀ m, m ≠ i → m ≠ j → C.cartan i m = 0 ∧ C.cartan j m = 0)
include hC hl hodd hd hζ h3

/-- **The presented quantum group and the specialised form have the same relations.** -/
theorem specHom_bijective_of_isPrimitiveRoot :
    Function.Bijective (Uq.specHom (isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ)) :=
  Uq.specHom_bijective hC _ fun i =>
    (Uq.exists_braidEnd hC hl hodd hd hζ h3 i).imp fun _ h => h.1

/-- The preimages of a root vector do not depend on the form of the quantum group. -/
theorem lift_E_eq_posRootVector_iff {w : List ι} (r : Fin w.length) (u : FreeAlgebra k ι) :
    lift k (Uq.E k ζ (RootDatum.rootLattice C)) u = Uq.posRootVector k ζ C w r ↔
      toSpec C ζ u = deConciniKacSpecialization.posRootVector k C ζ w r := by
  have hb := specHom_bijective_of_isPrimitiveRoot hC hl hodd hd hζ h3
  rw [← hb.injective.eq_iff]
  refine Eq.congr ?_ ?_
  · refine DFunLike.congr_fun (f := (Uq.specHom _).comp (lift k _)) (g := toSpec C ζ) ?_ u
    exact FreeAlgebra.hom_ext (funext fun i => by simp [Uq.specHom_E])
  · rw [Uq.posRootVector, map_rootVectorE]
    simp only [Uq.specHom_E, Uq.specHom_F, Uq.specHom_K]
    rfl

end FurtherTheorems.PointedHopf
