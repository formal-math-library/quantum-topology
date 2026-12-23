/-
The group of a pair of pants times the circle with trees of pieces glued to its tori.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.Code

/-!
# The groups of the nodes of a code

At a node of a code the boundary tori of some trees are glued to tori of the pair of pants times the
circle.  The group of the result is an amalgam of the group of the pair of pants times the circle
with the groups of the trees.  Here is the notion for rooted and closed codes alike: each of the
three tori may carry a tree or be free.

## Main definitions

* `GraphManifold.IsAmalgam`: the amalgam of two groups, by its universal property.
* `GraphManifold.IsFilled`: the group of the pair of pants times the circle after fillings.
* `GraphManifold.IsNodeGroup`: the group of a node.
-/

open Function

noncomputable section

universe u

namespace FurtherProofs.GraphManifold

/-- The group `G`, with the maps `k` and `l`, is the amalgam of the maps `f` and `g`. -/
structure IsAmalgam {C : Type*} {S T G : Type u} [Group C] [Group S] [Group T] [Group G]
    (f : C →* S) (g : C →* T) (k : S →* G) (l : T →* G) : Prop where
  comp_eq : l.comp g = k.comp f
  existsUnique : ∀ (H : Type u) [Group H] (k' : S →* H) (l' : T →* H), l'.comp g = k'.comp f →
    ∃! h : G →* H, h.comp k = k' ∧ h.comp l = l'

/-- The group `V`, with the map `p`, is that of the pair of pants times the circle with solid tori
glued to the tori of `F` so that the curves `v j` bound discs in them. -/
structure IsFilled {V : Type*} [Group V] (F : Set (Fin 3)) (v : Fin 3 → Lattice)
    (p : PantsGroup →* V) : Prop where
  surjective : Surjective p
  ker_eq : p.ker = Subgroup.normalClosure {x | ∃ j ∈ F, x = peripheral j (v j)}

/-- The curve on the first torus of a gluing that bounds a disc if the second one bounds a solid
torus. -/
def Gluing.meridian (A : Gluing) : Lattice :=
  A.hom (.ofAdd ![1, 0])

/-- The coordinates of the meridian are the first column of the matrix. -/
theorem Gluing.toAdd_meridian (A : Gluing) : A.meridian.toAdd = ![A.1 0 0, A.1 1 0] := by
  ext i
  fin_cases i <;> simp [Gluing.meridian, Gluing.hom, Matrix.mulVec, dotProduct]

/-- The curve `v` on a boundary torus is simple and winds at least twice around the fibre: it bounds
a disc in the neighbourhood of an exceptional fibre. -/
def IsExceptional (v : Lattice) : Prop :=
  IsCoprime (v.toAdd 0) (v.toAdd 1) ∧ 2 ≤ |v.toAdd 0|

/-- The meridian of a reduced gluing of a solid torus is exceptional. -/
theorem Gluing.isExceptional_meridian {A : Gluing} (h : 2 ≤ |A.1 0 0|) :
    IsExceptional A.meridian := by
  have := A.2
  rw [Matrix.det_fin_two] at this
  refine ⟨⟨-A.1 1 1, A.1 0 1, ?_⟩, ?_⟩ <;> simp only [Gluing.toAdd_meridian, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  · linarith
  · exact h

/-- The tori of a pair of pants times the circle that carry a solid torus, where `c i` is the tree
at the torus `i`, if there is one. -/
def solidSlots (c : Fin 3 → Option Code) : Set (Fin 3) :=
  {i | c i = some .solid}

/-- The group `G`, with the map `p`, is the amalgam of the group of the pair of pants times the
circle with the groups of the trees `c i`, each glued to the torus `i` by `A i`. -/
def IsNodeGroup (A : Fin 3 → Gluing) (c : Fin 3 → Option Code) (G : Type u) [Group G]
    (p : PantsGroup →* G) : Prop :=
  ∃ (S : Fin 3 → Type u) (_ : ∀ i, Group (S i)) (f : ∀ i, Lattice →* S i) (k : ∀ i, S i →* G),
    (∀ i, c i = none → Subsingleton (S i)) ∧ (∀ i, ∀ s ∈ c i, s.IsGroup (S i) (f i)) ∧
      (∀ i, c i ≠ none → (k i).comp (f i) = (p.comp (peripheral i)).comp (A i).hom) ∧
        ∀ (H : Type u) [Group H] (p' : PantsGroup →* H) (k' : ∀ i, S i →* H),
          (∀ i, c i ≠ none → (k' i).comp (f i) = (p'.comp (peripheral i)).comp (A i).hom) →
            ∃! h : G →* H, h.comp p = p' ∧ ∀ i, h.comp (k i) = k' i

end FurtherProofs.GraphManifold
