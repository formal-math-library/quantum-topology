import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Descent.OpensDiagram
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Sifted.ManifoldSlices
import Canon.Lemmas.FurtherTheory.GluedHomology.Proofs.Small.MemberSlices

/-!
# The coherent nerve of the manifolds of a class as their underlying ∞-category

Through families with one member, the coherent nerve of the topological category of manifolds of
a class is the underlying ∞-category of their operadic nerve.  A chain of embeddings goes to its
simplex, and the disks of the one correspond to the disks of the other.

## Main definitions

* `FurtherTheory.GluedHomology.toObjsFunctor P`
* `FurtherTheory.GluedHomology.nerveToUnderlying P`, an isomorphism

## Main results

* `FurtherTheory.GluedHomology.nerveToUnderlying_opens`
* `FurtherTheory.GluedHomology.nerveToUnderlying_mem_disksPart_iff`
* `FurtherTheory.GluedHomology.preimage_disksPart`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat

universe u

noncomputable section

namespace FurtherTheory.GluedHomology

variable {n : ℕ} (P : ManifoldClass.{u} n)

/-- The identity on objects from the manifolds of a class to their simplicial category. -/
def toObjsFunctor : Mfld P ⥤ Mfld.Objs P :=
  𝟭 (Mfld P)

/-- The coherent nerve of the manifolds of a class into their underlying ∞-category. -/
abbrev nerveToUnderlying :
    SimplicialNerve (Mfld.Objs P) ⟶ (underlying (MfldOp.proj P) : SSet.{u + 1}) :=
  InfinityCat.OperadicNerve.toUnderlying (Mfld.forget P) fun f => Mfld.injective_forget_map f

variable {P}

/-- A chain of embeddings goes to its simplex of families with one member. -/
theorem nerveToUnderlying_ofNerve {m : SimplexCategoryᵒᵖ} (c : (nerve (Mfld P)).obj m) :
    ((nerveToUnderlying P).app m
        ((CoherentNerve.ofNerve (Mfld.Objs P)).app m (c ⋙ toObjsFunctor P))).1 =
      (MfldOp.ofNerve P).app m c :=
  SSet.coneSlice.simplex_ext (m := m) (fun _ => rfl) fun a b L p => heq_of_eq <|
    (InfinityCat.OperadicNerve.single_map_constSimplex (Mfld.forget P)
      (fun f => Mfld.injective_forget_map f)
      (c.map (homOfLE (SimplicialNerve.HornFilling.le_of_chain p))) L).trans <|
        congrArg (CoherentNerve.constSimplex · L) <| Subtype.ext <| funext fun i => by
          obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
          rfl

/-- The vertex of a manifold goes to the vertex of this manifold. -/
theorem nerveToUnderlying_vertex (M : Mfld P) :
    (nerveToUnderlying P).app (op ⦋0⦌) (Mfld.nerveVertex M) = mfldVertex M :=
  Subtype.ext (CoherentNerve.vertex_ext rfl)

/-- The open subsets of a manifold in the class followed by it, in the simplicial category. -/
abbrev opensCat (M : Mfld P) : OpensOver M ⥤ Mfld.Objs P :=
  opensFunctor M ⋙ toObjsFunctor P

/-- A chain of open subsets in the class goes to its simplex in the diagram of open subsets. -/
theorem nerveToUnderlying_opens (M : Mfld P) {m : SimplexCategoryᵒᵖ}
    (c : (nerve (OpensOver M)).obj m) :
    (nerveToUnderlying P).app m
        ((CoherentNerve.ofNerve (Mfld.Objs P)).app m (c ⋙ opensCat M)) =
      (opensMap M).app m c :=
  Subtype.ext (nerveToUnderlying_ofNerve (c ⋙ opensFunctor M))

/-- A simplex of manifolds consists of disks exactly if its image in the underlying ∞-category
does. -/
theorem nerveToUnderlying_mem_disksPart_iff {m : SimplexCategoryᵒᵖ}
    (σ : (SimplicialNerve (Mfld.Objs P)).obj m) :
    (nerveToUnderlying P).app m σ ∈ (disksPart P).obj m ↔
      σ ∈ ((SimplicialNerve (Mfld.Objs P)).fullSubcomplex_o Mfld.IsNerveDiskVertex).obj m :=
  ⟨fun h i => h (SimplexCategory.const ⦋0⦌ m.unop i) (0 : Fin 1),
    fun h v => fun _ => h (v.toOrderHom 0)⟩

variable (P) in
/-- The disks correspond to the disks in the coherent nerve. -/
theorem preimage_disksPart :
    (disksPart P).preimage (nerveToUnderlying P) =
      (SimplicialNerve (Mfld.Objs P)).fullSubcomplex_o Mfld.IsNerveDiskVertex :=
  Subfunctor.ext (funext fun _ => Set.ext nerveToUnderlying_mem_disksPart_iff)

end FurtherTheory.GluedHomology
