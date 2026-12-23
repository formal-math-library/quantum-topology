import Canon.CobordismProgram.Stabilisation.Proofs.LoopClass
import Canon.Lemmas.Links2.Proofs.RepresentingSpace.FamilyClass
import Canon.Published2.FamilyLoops

/-!
# Loops in classes of families

The proofs about the cobordism category form loop spaces of classes of families: a family of loops
over `P` is a family over the product of `P` with a cube that has the base member at the boundary of
the cube. The families of a class are a presheaf on topological spaces, and the families of loops
are the official loops in this presheaf.

## Main results

* `Published2.Links.FamilyLoops.loopsIso`: the families of loops.
* `Published2.Links.FamilyLoops.familiesMap_loopsHom`: the maps that an operation on members induces
  on families of loops.
-/

open CategoryTheory Opposite CobordismProgram.Submanifolds Published2.FamilyLoops
open Published2.Links.RepresentingSpace
open scoped unitInterval

namespace Published2.Links.FamilyLoops

universe u

variable {M N : Type} {F : FamilyClass M} {G : FamilyClass N}

/-- The map of presheaves of families that an operation on members induces. -/
def familiesMap (f : M → N)
    (hf : ∀ {P : Type} [TopologicalSpace P] (v : P → M), F.IsMember v → G.IsMember (f ∘ v)) :
    families F ⟶ families G where
  app _ := ↾fun v => ⟨f ∘ v.1, hf v.1 v.2⟩

/-- Isomorphic presheaves have isomorphic loops. -/
def loopsMapIso {F G : TopCat.{0}ᵒᵖ ⥤ Type u} (e : F ≅ G) {b : F.obj (op (TopCat.of PUnit))}
    {b' : G.obj (op (TopCat.of PUnit))} (h : e.hom.app _ b = b') (q : ℕ) :
    loops F b q ≅ loops G b' q where
  hom := loopsMap e.hom h q
  inv := loopsMap e.inv (h ▸ e.hom_inv_id_app_apply _ b) q
  hom_inv_id := by
    ext P s
    exact LoopFamily.ext (e.hom_inv_id_app_apply (op (.of (P.unop × (Fin q → I)))) s.family :)
  inv_hom_id := by
    ext P s
    exact LoopFamily.ext (e.inv_hom_id_app_apply (op (.of (P.unop × (Fin q → I)))) s.family :)

/-- **Loops.** The families of `q`-fold loops of a class of families in the proofs are the official
`q`-fold loops in the presheaf of the families of this class, for every class and every base
member. -/
def loopsIso (F : FamilyClass M) (b : (families F).obj (op (TopCat.of PUnit))) (q : ℕ) :
    families (F.loops q (b.1 PUnit.unit)) ≅ loops (families F) b q :=
  NatIso.ofComponents fun P => Equiv.toIso
    { toFun := fun v =>
        { family := ⟨fun p => v.1 p.1 p.2, v.2.1⟩
          restrict_boundary := Subtype.ext (funext fun p => v.2.2 p.1 p.2 p.2.2) }
      invFun := fun s => ⟨fun x t => s.family.1 (x, t), s.family.2, fun x t ht =>
        congrFun (congrArg Subtype.val s.restrict_boundary) (x, ⟨t, ht⟩)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- An operation on members that fixes the base members acts on families of loops as officially. -/
theorem familiesMap_loopsHom (b : (families F).obj (op (TopCat.of PUnit)))
    (b' : (families G).obj (op (TopCat.of PUnit))) (q : ℕ) (f : M → N)
    (hf : ∀ {P : Type} [TopologicalSpace P] (v : P → M), F.IsMember v → G.IsMember (f ∘ v))
    (hb : (familiesMap f hf).app _ b = b') :
    Functor.whiskerLeft SimplexCategory.toTop₀.op (loopsIso F b q).hom ≫
        Functor.whiskerLeft SimplexCategory.toTop₀.op (loopsMap (familiesMap f hf) hb q) =
      FamilyClass.loopsHom q f (congrFun (congrArg Subtype.val hb) PUnit.unit) hf ≫
        Functor.whiskerLeft SimplexCategory.toTop₀.op (loopsIso G b' q).hom :=
  rfl

end Published2.Links.FamilyLoops
