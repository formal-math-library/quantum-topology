import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
import Mathlib.CategoryTheory.Join.Basic
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Colimit cones relative to a map, on nerves of categories

A cone on a category `K` in `X` is a map on the nerve of `K ⋆ [0]`.  For `p : X ⟶ S` it is a
colimit cone over `p` if every map on the chains of `K ⋆ [r + 1]` that miss a vertex of
`[r + 1]`, which restricts to the cone at the vertex `0`, extends over every given extension of
its image in `S` (Lurie, *Higher topos theory*, Definition 4.3.1.1).

## Main definitions

* `InfinityCat.NerveCone.rim`: the chains missing a vertex of `[r]`.
* `InfinityCat.NerveCone.IsColimitOver`: colimit cones over a map.
-/

universe v u

open CategoryTheory Simplicial SSet Opposite

namespace InfinityCat.NerveCone

variable (K : Type u) [Category.{v} K]

/-- The chains of `K ⋆ [r]` that miss a vertex of `[r]`. -/
def rim (r : ℕ) : (nerve (Join K (Fin (r + 1)))).Subcomplex where
  obj _ := {x | ∃ l : Fin (r + 1), ∀ i,
    (x : ComposableArrows (Join K (Fin (r + 1))) _).obj i ≠ .right l}
  map _ _ hx := ⟨hx.choose, fun _ ↦ hx.choose_spec _⟩

/-- The cone at the vertex `0` of `K ⋆ [r]`. -/
def inclZero (r : ℕ) : Join K (Fin 1) ⥤ Join K (Fin (r + 1)) :=
  Join.mapPair (𝟭 K) ((Functor.const _).obj 0)

variable {K}

/-- The cone at the vertex `0` of `K ⋆ [r + 1]` misses the vertex `1`. -/
theorem nerveMap_inclZero_mem_rim (r : ℕ) {d : SimplexCategoryᵒᵖ}
    (x : (nerve (Join K (Fin 1))).obj d) :
    (nerveMap (inclZero K (r + 1))).app d x ∈ (rim K (r + 1)).obj d := by
  refine ⟨Fin.last _, fun i ↦ ?_⟩
  change (inclZero K (r + 1)).obj ((x : ComposableArrows (Join K (Fin 1)) _).obj i) ≠ _
  rcases (x : ComposableArrows (Join K (Fin 1)) _).obj i with a | b
  · simp [inclZero]
  · intro h
    have h' : (0 : Fin (r + 2)) = Fin.last _ := by injection h
    simp [Fin.ext_iff] at h'

/-- The cone at the vertex `0`, as a map to the rim. -/
def toRim (r : ℕ) : nerve (Join K (Fin 1)) ⟶ (rim K (r + 1) : SSet.{max u v}) :=
  Subcomplex.lift (nerveMap (inclZero K (r + 1))) (by
    rintro d _ ⟨x, rfl⟩
    exact nerveMap_inclZero_mem_rim r x)

variable {X S : SSet.{max u v}}

/-- A cone on `K` is a colimit cone over `p`: every map on a rim that restricts to it at the
vertex `0` extends, over every given extension of its image in the base. -/
def IsColimitOver (p : X ⟶ S) (F : nerve (Join K (Fin 1)) ⟶ X) : Prop :=
  ∀ (r : ℕ) (f : (rim K (r + 1) : SSet.{max u v}) ⟶ X) (w : nerve (Join K (Fin (r + 2))) ⟶ S),
    f ≫ p = (rim K (r + 1)).ι ≫ w → toRim r ≫ f = F →
      ∃ G : nerve (Join K (Fin (r + 2))) ⟶ X, (rim K (r + 1)).ι ≫ G = f ∧ G ≫ p = w

end InfinityCat.NerveCone
