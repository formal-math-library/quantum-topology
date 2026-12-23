import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.States
import Canon.Published2.Clasp.Invariants

/-!
# Invariants at a vertex and invariants of clasped strands

The proof that skein modules are finitely generated colours the ends at a vertex by objects of a
ribbon category with endomorphisms, where an end pointing down stands for the dual object with the
transposed endomorphism. Take the coloured ends as the colours of the official notion and these
endomorphisms as the clasps. Then the morphisms to the unit that pass through the colours of a line
of ends are the official invariants of a row of clasped strands.

## Main statements

* `Published2.Links.ClaspInvariants.endsProj_eq`: the endomorphisms of a line of ends.
* `Published2.Links.ClaspInvariants.mem_invariants_iff`: the invariants of a line of ends.
-/

open CategoryTheory MonoidalCategory Canon

universe w v u

namespace Published2.Links.ClaspInvariants

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

private theorem tensorHom_conj {X Y Z : V} (h : Y = Z) (f : X ⟶ X) (g : Z ⟶ Z) :
    f ⊗ₘ (eqToHom h ≫ g ≫ eqToHom h.symm) =
      eqToHom (congrArg (X ⊗ ·) h) ≫ (f ⊗ₘ g) ≫ eqToHom (congrArg (X ⊗ ·) h.symm) := by
  subst h
  simp

variable [RightRigidCategory V]

section Line

variable {C : Type} {obj : C → V} (proj : ∀ a, obj a ⟶ obj a)

/-- The clasp on a coloured end: the endomorphism of its colour, or the transposed one if the end
points down. -/
def endClasp : ∀ a : C × Bool, endObject obj a ⟶ endObject obj a
  | (a, true) => proj a
  | (a, false) => (proj a)ᘁ

variable (obj) in
/-- The objects of a line of coloured ends agree. -/
theorem endsObject_eq : ∀ s : List (C × Bool),
    endsObject id (s.map (Prod.map obj id)) = Skein.tensorWord (endObject obj) s
  | [] => rfl
  | _ :: s => congrArg (_ ⊗ ·) (endsObject_eq s)

/-- The endomorphisms of a line of coloured ends agree. -/
theorem endsProj_eq : ∀ s : List (C × Bool), Canon.Skein.endsProj proj s =
    eqToHom (endsObject_eq obj s) ≫ Clasp.row (endClasp proj) s ≫
      eqToHom (endsObject_eq obj s).symm
  | [] => (Category.id_comp _).symm.trans (congrArg _ (Category.id_comp _).symm)
  | (a, true) :: s => (congrArg (proj a ⊗ₘ ·) (endsProj_eq s)).trans (tensorHom_conj ..)
  | (a, false) :: s => (congrArg ((proj a)ᘁ ⊗ₘ ·) (endsProj_eq s)).trans (tensorHom_conj ..)

end Line

variable [Preadditive V] {R : Type w} [CommRing R] [Linear R V] [BraidedCategory V]
  [RibbonCategory V] (C : Canon.Skein.SkeinColours V R)

/-- The invariants of a line of coloured ends are those of the row of clasped strands. -/
theorem mem_invariants_iff (s : List (C.Colour × Bool)) (f : C.lineObject s ⟶ 𝟙_ V) :
    f ∈ C.invariants s ↔
      eqToHom (endsObject_eq C.obj s).symm ≫ f ∈ Clasp.invariants R (endClasp C.proj) s := by
  rw [Canon.Skein.SkeinColours.invariants, endsProj_eq]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨eqToHom (endsObject_eq C.obj s).symm ≫ g, by simp⟩
  · rintro ⟨g, hg⟩
    have hg : Clasp.row (endClasp C.proj) s ≫ g = _ := hg
    exact ⟨eqToHom (endsObject_eq C.obj s) ≫ g, by simp [hg]⟩

end Published2.Links.ClaspInvariants
