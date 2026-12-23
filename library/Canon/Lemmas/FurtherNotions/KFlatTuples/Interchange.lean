/-
The sign of interchanging two entries of a tuple of K-flat complexes.
-/
import Canon.DerivedGeometry.QuasiCoherentComplexes

/-!
# Interchanging two entries of a tuple

Interchanging the two entries of a pair of K-flat complexes and then applying a bilinear map `φ`
gives `(-1)^(pq) φ(y, x)` on sections `x`, `y` of degrees `p` and `q`: there is a sign only when
both degrees are odd.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme ComplexMultilinearMap

noncomputable section

namespace FurtherNotions.KFlatTuples

universe u

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} (Y : P.FullSubcategory)
  (K : Fin 2 → (isKFlatQuasicoherent Y.obj.left).FullSubcategory)

/-- The entries sent to a given one by the interchange are one. -/
@[reducible] def uniqueReverse (j : Fin 2) : Unique {i : Fin 2 // some i.rev = some j} where
  default := ⟨j.rev, congrArg some (Fin.rev_rev j)⟩
  uniq a := Subtype.ext (Fin.rev_injective
    ((Option.some_injective _ a.2).trans (Fin.rev_rev j).symm))

/-- The interchange of the two entries of a pair. -/
def interchange : (⟨Y, 2, K⟩ : KFlatTuple P) ⟶ ⟨Y, 2, fun i => K i.rev⟩ where
  base := 𝟙 Y.obj
  index i := some (Fin.rev (n := 2) i)
  map (j : Fin 2) := @ComplexMultilinearMap.ofUnique Y.obj.left
    {i : Fin 2 // some (Fin.rev i) = some j} inferInstance inferInstance (uniqueReverse j)
      fun i => (K i.1).obj

/-- **The sign of an interchange.**  A bilinear map after the interchange of two sections of
degrees `p` and `q` is the bilinear map on the exchanged sections with the sign `(-1)^(pq)`. -/
theorem interchange_comp {B : KFlatTuple P} (φ : (⟨Y, 2, fun i => K i.rev⟩ : KFlatTuple P) ⟶ B)
    (j : Fin B.arity) (hφ : ∀ i, φ.index i = some j) (U : Y.obj.left.Opens)
    (x : ∀ i, GradedSection (K i).obj U) (n : ℤ) :
    ((interchange Y K ≫ φ).map j).app U (fun a => x a.1) n =
      ((x 0).1 * (x 1).1).negOnePow • (φ.map j).app U (fun a => x (Fin.rev (n := 2) a.1)) n := by
  have hall : ∀ i : Fin 2, (some i.rev).bind φ.index = some j := fun i => hφ i.rev
  have hexp : ∀ d : Fin 2 → ℤ, koszulExponent
      (fun i => ((KFlatTuple.fiberEquiv (fun i : Fin 2 => some i.rev) φ.index j).symm i).1)
        (fun i => d i.1) = d 0 * d 1 := fun d => by
    have hπ : ∀ i, (((KFlatTuple.fiberEquiv (fun i : Fin 2 => some i.rev) φ.index j).symm i).1).1 =
        i.1.rev := fun i => (Option.some_injective _
      (KFlatTuple.fiberEquiv_symm_fst (fun i : Fin 2 => some i.rev) φ.index j i)).symm
    unfold koszulExponent
    simp only [← Subtype.coe_lt_coe, hπ]
    obtain ⟨e, he⟩ : ∃ e : Fin 2 ≃ {i // (some i.rev).bind φ.index = some j}, ∀ i, (e i).1 = i :=
      ⟨(Equiv.subtypeUnivEquiv hall).symm, fun _ => rfl⟩
    rw [← Equiv.sum_comp e]
    simp only [← Equiv.sum_comp e, he]
    simpa [Fin.sum_univ_two] using mul_comm (d 1) (d 0)
  refine Eq.trans (congrArg₂ (fun t y => t • y) (congrArg Int.negOnePow (hexp fun i => (x i).1))
    (congrArg (fun t => (φ.map j).app U t n)
      (funext fun k : {i : Fin 2 // φ.index i = some j} => ?_ :
        _ = fun a => x (Fin.rev (n := 2) a.1)))) rfl
  refine (ComplexMultilinearMap.out_eq _ U _ ?_).trans
    (Sigma.ext rfl (heq_of_eq (GradedSection.component_self (x (Fin.rev (n := 2) k.1)))))
  exact (Finset.sum_eq_single (uniqueReverse k.1).default
    (fun a _ ha => absurd ((uniqueReverse k.1).uniq a) ha)
    (fun ha => absurd (Finset.mem_univ _) ha)).trans rfl

end FurtherNotions.KFlatTuples

end
