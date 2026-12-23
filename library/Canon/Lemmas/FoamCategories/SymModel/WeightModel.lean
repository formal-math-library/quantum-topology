/-
Path models given by weights of local moves.
-/
import Canon.Lemmas.FoamCategories.SymModel.PathState
import Mathlib.Data.Finset.Union

/-!
# Path models from weights

When every label has finitely many successors along a letter, a table of weights, one for each
generator, path of its source and path of its target with the same ends, gives a path model.

* `FoamCat.SymModel.pathsBetween`: the finitely many paths between two labels.
* `FoamCat.SymModel.weightLoc`: the local operators of a table of weights.
* `FoamCat.SymModel.keepsEnds_weightLoc`: they keep the ends.
* `FoamCat.SymModel.stateOp_layer_weightLoc`: the value of one layer on a path.
-/

namespace FoamCat.SymModel

open PresentedBicategory

universe u₁ u₂ u₃ u₄ u₅

variable {X : Type u₁} {L : Type u₂} {G : Type u₃} {Λ : Type u₅} {k : Type u₄} [CommRing k]
  [DecidableEq Λ] (succ : L → Λ → Finset Λ)

/-- The step relation of finitely many successors. -/
def succStep (l : L) (c c' : Λ) : Prop := c' ∈ succ l c

/-- The paths of the word `w` from `c` to any label, each with its left end. -/
def pathsFrom : List L → Λ → Finset (Λ × List Λ)
  | [], c => {(c, [c])}
  | l :: w, c => (pathsFrom w c).biUnion fun p => (succ l p.1).image fun c' => (c', c' :: p.2)

/-- The paths of the word `w` from `c` to `c'`. -/
def pathsBetween (w : List L) (c c' : Λ) : Finset (List Λ) :=
  ((pathsFrom succ w c).filter fun p => p.1 = c').image Prod.snd

/-- The enumerated paths are the paths. -/
theorem mem_pathsFrom {w : List L} {c c' : Λ} {s : List Λ} :
    (c', s) ∈ pathsFrom succ w c ↔ IsPath (succStep succ) w c c' s := by
  induction w generalizing c' s with
  | nil => simp [pathsFrom, IsPath]
  | cons l w ih =>
    simp only [pathsFrom, Finset.mem_biUnion, Finset.mem_image, Prod.exists, Prod.mk.injEq,
      IsPath, succStep]
    constructor
    · rintro ⟨d, s', hd, e, he, rfl, rfl⟩
      exact ⟨d, s', ih.1 hd, he, rfl⟩
    · rintro ⟨d, s', hd, he, rfl⟩
      exact ⟨d, s', ih.2 hd, c', he, rfl, rfl⟩

/-- The enumerated paths between two labels are the paths between them. -/
theorem mem_pathsBetween {w : List L} {c c' : Λ} {s : List Λ} :
    s ∈ pathsBetween succ w c c' ↔ IsPath (succStep succ) w c c' s := by
  rw [← mem_pathsFrom, pathsBetween, Finset.mem_image]
  refine ⟨fun ⟨p, hp, e⟩ => ?_, fun h => ⟨(c', s), Finset.mem_filter.2 ⟨h, rfl⟩, rfl⟩⟩
  obtain ⟨hp', h1⟩ := Finset.mem_filter.1 hp
  obtain ⟨p1, p2⟩ := p
  simp only at h1 e
  subst h1 e
  exact hp'

variable (cod : G → List L)

/-- The local operators of a table `wt` of weights: a path `t` goes to the combination of the
paths `t'` of the target with the same ends, with the coefficients `wt g t t'`. -/
noncomputable def weightLoc (wt : G → List Λ → List Λ → k) (g : G) :
    List Λ → (List Λ →₀ k)
  | [] => 0
  | c' :: t => ∑ t' ∈ pathsBetween succ (cod g) ((c' :: t).getLast (List.cons_ne_nil _ _)) c',
      Finsupp.single t' (wt g (c' :: t) t')

/-- The local operator on a path. -/
theorem weightLoc_of_isPath (wt : G → List Λ → List Λ → k) (g : G) {w : List L} {c c' : Λ}
    {t : List Λ} (h : IsPath (succStep succ) w c c' t) :
    weightLoc succ cod wt g t =
      ∑ t' ∈ pathsBetween succ (cod g) c c', Finsupp.single t' (wt g t t') := by
  obtain ⟨r, hr⟩ := h.exists_cons
  obtain ⟨r', hr'⟩ := h.exists_concat
  subst hr
  have e : (c' :: r).getLast (List.cons_ne_nil _ _) = c := by
    simp only [hr', List.getLast_concat]
  rw [weightLoc, e]

/-- A table of weights gives operators that keep the ends. -/
theorem keepsEnds_weightLoc (ok : X → Λ → Prop) (reg : G → X) (dom : G → List L)
    (wt : G → List Λ → List Λ → k) :
    KeepsEnds (succStep succ) ok reg dom cod (weightLoc succ cod wt) := by
  intro g t c c' _ h
  rw [weightLoc_of_isPath succ cod wt g h]
  exact Submodule.sum_mem _ fun t' ht' =>
    Finsupp.single_mem_supported k _ ((mem_pathsBetween succ).1 ht')

/-- One layer on a path with the part of its generator marked. -/
theorem stateOp_layer_weightLoc (wt : G → List Λ → List Λ → k) (l : Layer L G) {w : List L}
    {c c' : Λ} {pre t post : List Λ} (hpre : pre.length = l.1.length)
    (hpost : post.length = l.2.2.length) (h : IsPath (succStep succ) w c c' t) :
    stateOp (weightLoc succ cod wt) (FreeAlgebra.ι k l) (Finsupp.single (pre ++ t ++ post) 1) =
      ∑ t' ∈ pathsBetween succ (cod l.2.1) c c',
        Finsupp.single (pre ++ t' ++ post) (wt l.2.1 t t') := by
  rw [stateOp_ι, labelOp_single_context _ _ hpre hpost, weightLoc_of_isPath succ cod wt _ h,
    map_sum]
  exact Finset.sum_congr rfl fun t' _ => embed_single pre post t' _

end FoamCat.SymModel
