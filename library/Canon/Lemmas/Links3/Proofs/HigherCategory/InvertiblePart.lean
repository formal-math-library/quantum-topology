import Canon.Bridge.Proofs.HigherCat.InvertibleEdge
import Canon.HigherCat.GroupoidAbove
import Canon.Lemmas.HigherCat.OneFold
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.InvertiblePart

/-!
# The invertible part of a simplicial space

A simplicial space is an n-uple simplicial space with one direction.  When its levels are Kan
complexes, as those of a Segal space are, the invertible part of the proofs is the groupoid above
the objects.

## Main results

* `Published3.Links.InvertiblePart.level_eq`: the two versions keep the same simplices.
* `Published3.Links.InvertiblePart.exists_iso`: they are isomorphic over the simplicial space.
-/

open CategoryTheory Simplicial Opposite
open HigherCat NUpleSimplicialSpace

universe u

namespace Published3.Links.InvertiblePart

variable {Z : Canon.SimplicialSpace.{u}}

/-- An edge in the component of an invertible one is invertible. -/
theorem mk_mem_invertibleClasses_iff (f : (Z _⦋1⦌) _⦋0⦌) :
    SSet.π₀.mk f ∈ Z.invertibleClasses ↔ Z.IsInvertibleEdge f := by
  refine ⟨fun ⟨g, hg, h⟩ => ?_, fun h => ⟨f, rfl, h⟩⟩
  rwa [Canon.SimplicialSpace.IsInvertibleEdge, hg] at h

/-- **The two versions keep the same simplices** of the levels, if these are Kan complexes. -/
theorem level_eq (hZ : ∀ m : ℕ, SSet.KanComplex (Z _⦋m⦌)) (m : (Fin 1 → SimplexCategory)ᵒᵖ) :
    Canon.componentsSubcomplex (Z.obj (op (m.unop 0))) (Z.invertibleSimplices (m.unop 0)) =
      groupoidAbove.level 0 (ofSimplicial.obj Z) m := by
  ext Δ s
  have key (v : ⦋0⦌ ⟶ Δ.unop) (e : ⦋1⦌ ⟶ m.unop 0) :
      SSet.mapπ₀ (Z.map e.op) (SSet.π₀.mk ((Z.obj (op (m.unop 0))).map v.op s)) ∈
        Z.invertibleClasses ↔
      IsInvertible Z ((Z.map e.op).app (op ⦋0⦌) ((Z.obj (op (m.unop 0))).map v.op s)) := by
    rw [SSet.mapπ₀_mk, mk_mem_invertibleClasses_iff, Bridge.isInvertibleEdge_iff hZ]
  constructor
  · intro h v j hj hj1 g
    obtain rfl : j = 1 := le_antisymm hj1 hj
    obtain ⟨i, rfl⟩ := SimplexCategory.exists_eq_const_of_zero v
    exact (key _ (g 0)).1 (h i (g 0))
  · intro h i e
    exact (key _ e).2 (h (SimplexCategory.const ⦋0⦌ Δ.unop i) 1 Nat.zero_lt_one le_rfl fun
      | 0 => e)

/-- **The two versions are isomorphic** over the simplicial space, if its levels are Kan
complexes. -/
theorem exists_iso (hZ : ∀ m : ℕ, SSet.KanComplex (Z _⦋m⦌)) :
    ∃ e : ofSimplicial.obj Z.invertiblePart ≅ groupoidAbove 0 (ofSimplicial.obj Z),
      e.hom ≫ groupoidAbove.inclusion 0 (ofSimplicial.obj Z) =
        ofSimplicial.map Z.invertiblePartι :=
  ⟨NatIso.ofComponents (fun m => SSet.Subcomplex.eqToIso (level_eq hZ m)) fun _ => rfl, rfl⟩

end Published3.Links.InvertiblePart
