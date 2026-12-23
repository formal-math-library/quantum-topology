/-
Morphisms between tuples of one complex are maps of complexes.
-/
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Vertical

/-!
# Tuples of one complex

The functor that sends a K-flat complex to the tuple of length one is fully faithful onto the
fibre over a scheme and the pointed set with one point.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

namespace FurtherNotions.KFlatTuples

universe u

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} (X : P.FullSubcategory)

/-- **Tuples of one complex.**  A morphism between tuples of one complex over the identity of the
scheme and of the pointed set comes from exactly one map of complexes. -/
theorem existsUnique_single_map {K L : (isKFlatQuasicoherent X.obj.left).FullSubcategory}
    (g : (KFlatTuple.single X).obj K ⟶ (KFlatTuple.single X).obj L) (hb : g.base = 𝟙 X.obj)
    (hi : g.index = some) : ∃! φ : K ⟶ L, (KFlatTuple.single X).map φ = g := by
  obtain ⟨φ, hφ⟩ := KFlatTuple.exists_ofHoms_eq (K := fun _ : Fin 1 => K) (L := fun _ => L) g hb hi
  refine ⟨φ 0, Eq.trans ?_ hφ, fun ψ hψ => ?_⟩
  · exact congrArg KFlatTuple.ofHoms (funext fun i => by rw [Fin.fin_one_eq_zero i])
  · exact congrFun (KFlatTuple.ofHoms_injective (K := fun _ : Fin 1 => K) (L := fun _ => L)
      (a₁ := fun _ => ψ) (hψ.trans hφ.symm)) 0

end FurtherNotions.KFlatTuples

end
