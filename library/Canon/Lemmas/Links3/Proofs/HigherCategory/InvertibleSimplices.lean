/-
Simplices with invertible edges of a simplicial space.
-/
import Canon.Bridge.Proofs.HigherCat.InvertibleEdge
import Canon.HigherCat.GroupoidAbove
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InvertibleSimplices

/-!
# Simplices with invertible edges

The proofs use the path components of the levels of a simplicial space all whose edges are
invertible.  They are the path components that meet the groupoid above the objects, which is what is
left when the arrows that are not invertible are discarded.

## Main result

* `Published3.Links.InvertibleSimplices.invertibleSimplices_eq`
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace Opposite Simplicial

universe u

namespace Published3.Links.InvertibleSimplices

/-- **Components with invertible edges.**  If the levels of a simplicial space are Kan complexes,
the components of a level all whose edges are invertible are those of the groupoid above the
objects. -/
theorem invertibleSimplices_eq (X : Canon.SimplicialSpace.{u})
    (hX : ∀ m : ℕ, SSet.KanComplex (X _⦋m⦌)) (a : SimplexCategory) :
    X.invertibleSimplices a = Set.range (SSet.mapπ₀
      ((groupoidAbove.inclusion 0 (ofSimplicial.obj X)).app (op fun _ => a))) := by
  have h (f : (X _⦋1⦌) _⦋0⦌) : SSet.π₀.mk f ∈ X.invertibleClasses ↔ IsInvertible X f := by
    rw [← Bridge.isInvertibleEdge_iff hX]
    refine ⟨?_, fun h => ⟨f, rfl, h⟩⟩
    rintro ⟨g, hg, h⟩
    unfold Canon.SimplicialSpace.IsInvertibleEdge
    rwa [← hg]
  have hid (x : (X.obj (op a)) _⦋0⦌) : (X.obj (op a)).map (𝟙 (⦋0⦌ : SimplexCategory)).op x = x :=
    ConcreteCategory.congr_hom ((X.obj (op a)).map_id (op ⦋0⦌)) x
  have key (x : (X.obj (op a)) _⦋0⦌) : SSet.π₀.mk x ∈ X.invertibleSimplices a ↔
      x ∈ (groupoidAbove.level 0 (ofSimplicial.obj X) (op fun _ => a)).obj (op ⦋0⦌) := by
    constructor
    · intro hx v j h0 h1 g
      obtain rfl : j = 1 := by omega
      obtain rfl : v = 𝟙 _ := Subsingleton.elim _ _
      have h2 := hx (g 0)
      rw [SSet.mapπ₀_mk, h, ← hid x] at h2
      exact h2
    · intro hx e
      have h2 : IsInvertible X ((X.map e.op).app (op ⦋0⦌) ((X.obj (op a)).map (𝟙 _).op x)) :=
        hx (𝟙 _) 1 one_pos le_rfl (Fin.cases
          (motive := fun i => (cellIndexFunctor 1 1).obj (⦋1⦌, ⦋0⦌) i ⟶ a) e fun i => i.elim0)
      rwa [SSet.mapπ₀_mk, h, ← hid x]
  ext c
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  refine ⟨fun hx => ⟨SSet.π₀.mk ⟨x, (key x).1 hx⟩, SSet.mapπ₀_mk _ _⟩, ?_⟩
  rintro ⟨c, hc⟩
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective c
  rw [← hc]
  exact (key y.1).2 y.2

end Published3.Links.InvertibleSimplices
