import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.PivotColumn
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.NormalCoordinates

/-!
# Entries of matrices as coordinates

Let the strands of a web on both sides of some entries of its matrices have the colour one. If the
entries lie in the blocks of the vertices, then they are coordinates of a sum of line bundles.

## Main definitions

* `WebsterWilliamson.Web.IsEntryFamily e`: such families of entries.
* `WebsterWilliamson.Web.IsEntryFamily.coordinates`: the entries as coordinates.
-/

open CategoryTheory Matrix

noncomputable section

namespace WebsterWilliamson.Web

open QuotientStack

variable {N : ℕ} {V : Web N} {ι : Type}

/-- Different entries in the blocks of the vertices, such that their rows and columns are strands of
colour one. -/
structure IsEntryFamily (e : ι → V.Vertex × Fin N × Fin N) : Prop where
  injective : Function.Injective e
  vertex_eq t : V.vertex (e t).1 (e t).2.1 = V.vertex (e t).1 (e t).2.2
  eq_of_left t i : V.edge (V.left (e t).1) i = V.edge (V.left (e t).1) (e t).2.1 → i = (e t).2.1
  eq_of_right t i : V.edge (V.right (e t).1) i = V.edge (V.right (e t).1) (e t).2.2 → i = (e t).2.2

namespace IsEntryFamily

variable {e : ι → V.Vertex × Fin N × Fin N} (h : IsEntryFamily e) (k : Type)

section

variable [CommRing k]

/-- The character of an entry. -/
def weight (t : ι) : Character (V.edges.stack k) :=
  V.edges.strandCharacter k (V.left (e t).1) (e t).2.1 (h.eq_of_left t) /
    V.edges.strandCharacter k (V.right (e t).1) (e t).2.2 (h.eq_of_right t)

/-- The entries, as a map to a sum of line bundles. -/
def map : Map (V.stack k) (lineSum (h.weight k)) where
  onGroup A _ _ := (V.toEdges.map k).onGroup A
  onPoints {A} _ _ x := lineSum.point _ ((V.toEdges.map k).onPoints x)
    fun t ↦ (V.points A x (e t).1).1.1 (e t).2.1 (e t).2.2
  onGroup_mapGroup _ _ := rfl
  onPoints_mapPoint _ _ := rfl
  onPoints_smul {A} _ _ g x := Prod.ext ((V.toEdges.map k).onPoints_smul g x) <| funext fun t ↦
    Pivot.mul_mul_apply (h.eq_of_left t) (h.eq_of_right t) (V.group A g (V.left (e t).1)) _
      (V.group A g (V.right (e t).1))

end

variable [Field k]

/-- The entries are coordinates. -/
theorem isSmooth_map : (h.map k).IsSmooth := by
  classical
  refine QuotientStack.Map.IsSmooth.of_exists_lift (φ := h.map k)
    (fun A _ _ I hI x y hxy ↦ ?_) fun A _ _ I hI t ↦ V.edges.surjective_mapGroup hI t
  choose z hz using fun a ↦ blockSubgroup.surjective_map (V.vertex a) hI (V.points _ x a)
  let y' : ι → A := y.2
  let M (a : V.Vertex) : Matrix (Fin N) (Fin N) A := .of fun i j ↦
    if h : ∃ t, e t = (a, i, j) then y' h.choose else (z a).1.1 i j
  have hM (t : ι) : M (e t).1 (e t).2.1 (e t).2.2 = y' t := by
    have h₁ : ∃ t', e t' = e t := ⟨t, rfl⟩
    exact (dif_pos h₁).trans (congrArg y' (h.injective h₁.choose_spec))
  choose g hg hg' using fun a ↦ blockSubgroup.exists_map_eq hI (M := M a) (g := V.points _ x a)
    (by
      ext i j
      by_cases h₁ : ∃ t, e t = (a, i, j)
      · obtain ⟨t, ht⟩ := h₁
        obtain ⟨rfl, rfl, rfl⟩ : (e t).1 = a ∧ (e t).2.1 = i ∧ (e t).2.2 = j := by simp [ht]
        exact (congrArg _ (hM t)).trans (congrFun congr(($hxy).2) t).symm
      · exact (congrArg _ (dif_neg h₁)).trans congr(($(hz a)).1.1 i j)) fun i j hij ↦
        (dif_neg (by
          rintro ⟨t, ht⟩
          have := h.vertex_eq t
          rw [ht] at this
          exact hij this)).trans ((z a).2 i j hij)
  refine ⟨(V.points A).symm g, (V.points _).injective (funext hg'),
    Prod.ext (funext nofun) (funext fun t ↦ ?_)⟩
  exact congr($(hg (e t).1) (e t).2.1 (e t).2.2).trans (hM t)

end IsEntryFamily

/-- Different entries in strands of colour one are coordinates, whose common zeros belong to the
whole stack. -/
def IsEntryFamily.coordinates {m : ℕ} {e : Fin m → V.Vertex × Fin N × Fin N} (h : IsEntryFamily e)
    (k : Type) [Field k] {U : OpenPart (V.stack k)} (hU : ∀ (L : Type) [Field L] [Algebra k L]
      (x : (V.stack k).Points L), (∀ t, (V.points L x (e t).1).1.1 (e t).2.1 (e t).2.2 = 0) →
        x ∈ U.1 L) : U.Coordinates m where
  base := V.edges.stack k
  weight := h.weight k
  map := h.map k
  isSmooth_map := h.isSmooth_map k
  mem x hx := hU _ x hx

end WebsterWilliamson.Web
