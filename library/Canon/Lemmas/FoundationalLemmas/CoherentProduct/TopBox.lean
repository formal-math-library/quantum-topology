import Canon.Lemmas.InfinityCat.CoherentHomotopyCoCartesian

/-!
# The cube of chains of paths with its last coordinate split off

For `z < o < t` with no element strictly between `o` and `t`, the chains of paths from `z` to `t`
are the product of those from `z` to `o` and the interval, the coordinate saying whether a path
passes through `o`.  This file gives the boundary of the first cube and the part of the boundary
of the second that a horn at `t` prescribes.

## Main definitions

* `FoundationalLemmas.CoherentNerve.cubeBoundary z o`, `FoundationalLemmas.CoherentNerve.topBox z o t`
* `FoundationalLemmas.CoherentNerve.appendMap`: the product decomposition.
-/

universe v

open CategoryTheory Simplicial Opposite SSet MonoidalCategory
open CoherentNerve

namespace FoundationalLemmas.CoherentNerve

variable {J : Type v} [LinearOrder J]

/-- The chains of paths from `z` to `o` that avoid, or all pass through, an element strictly
between `z` and `o`: the boundary of the cube of chains. -/
def cubeBoundary (z o : J) : (Chains z o).Subcomplex where
  obj d := {s | ∃ c, z < c ∧ c < o ∧
    (s ∈ (Chains.avoid c z o).obj d ∨ s ∈ (Chains.through c z o).obj d)}
  map θ := by
    rintro s ⟨c, h₁, h₂, hs | hs⟩
    · exact ⟨c, h₁, h₂, Or.inl ((Chains.avoid c z o).map θ hs)⟩
    · exact ⟨c, h₁, h₂, Or.inr ((Chains.through c z o).map θ hs)⟩

/-- The chains of paths from `z` to `t` that avoid an element strictly between `z` and `t`, or all
pass through an element strictly between `z` and `o`: the boundary of the cube of chains without
the face of the chains through `o`. -/
def topBox (z o t : J) : (Chains z t).Subcomplex where
  obj d := {s | (∃ c, z < c ∧ c < t ∧ s ∈ (Chains.avoid c z t).obj d) ∨
    ∃ c, z < c ∧ c < o ∧ s ∈ (Chains.through c z t).obj d}
  map θ := by
    rintro s (⟨c, h₁, h₂, hs⟩ | ⟨c, h₁, h₂, hs⟩)
    · exact Or.inl ⟨c, h₁, h₂, (Chains.avoid c z t).map θ hs⟩
    · exact Or.inr ⟨c, h₁, h₂, (Chains.through c z t).map θ hs⟩

/-- The part up to `c` of a chain, as a map of simplicial sets. -/
def cutLeftMap {a b : J} (c : J) (hac : a ≤ c) : Chains a b ⟶ Chains a c where
  app d := ↾fun s => Chains.cutLeft c hac s
  naturality d d' θ := by
    ext s
    rfl

/-- A chain of paths from `z` to `o` and a simplex of the interval give the chain of paths from `z`
to `t` in which a path is continued by `t`, through `o` over the vertex `1` and without it over
the vertex `0`. -/
noncomputable def appendMap {z o t : J} (hzo : z < o) (hot : o < t) :
    Chains z o ⊗ (Δ[1] : SSet.{v}) ⟶ Chains z t where
  app d := ↾fun x =>
    (Chains.toggleMap hzo hot).app d (Chains.comp x.1 (Chains.edge o t hot.le d), x.2)
  naturality d d' θ := by
    ext x
    exact Chains.ext fun l => rfl

/-- The paths of a continued chain. -/
theorem appendMap_app_obj {z o t : J} (hzo : z < o) (hot : o < t) {d : SimplexCategoryᵒᵖ}
    (x : (Chains z o ⊗ (Δ[1] : SSet.{v}) : SSet.{v}).obj d) (l : Fin (d.unop.len + 1)) :
    (((appendMap hzo hot).app d x).obj l).I =
      {y | y ∈ ((x.1.obj l).I ∪ {o, t} : Set J) ∧ y ≠ o} ∪
        {y | y = o ∧ stdSimplex.asOrderHom x.2 l = 1} :=
  rfl

/-- A continued chain lies in the box when the chain lies in the boundary or the simplex of the
interval is constant at `0`. -/
theorem appendMap_app_mem_topBox {z o t : J} (hzo : z < o) (hot : o < t)
    {d : SimplexCategoryᵒᵖ} (x : (Chains z o ⊗ (Δ[1] : SSet.{v}) : SSet.{v}).obj d)
    (hx : x.1 ∈ (cubeBoundary z o).obj d ∨ ∀ l, stdSimplex.asOrderHom x.2 l = 0) :
    (appendMap hzo hot).app d x ∈ (topBox z o t).obj d := by
  rcases hx with ⟨c, h₁, h₂, hs | hs⟩ | h
  · refine Or.inl ⟨c, h₁, h₂.trans hot, Chains.toggleMap_app_mem_avoid hzo hot h₂.ne _ ?_⟩
    exact fun i hi => hi.elim (hs i) fun hi => hi.elim h₂.ne (h₂.trans hot).ne
  · exact Or.inr ⟨c, h₁, h₂,
      Chains.toggleMap_app_mem_through hzo hot h₂.ne _ fun l => Or.inl (hs l)⟩
  · refine Or.inl ⟨o, hzo, hot, fun l hl => ?_⟩
    rw [appendMap_app_obj] at hl
    rcases hl with ⟨-, hl⟩ | ⟨-, hl⟩
    · exact hl rfl
    · rw [h l] at hl
      exact absurd hl (by decide)

/-- Over the vertex `1` a chain is continued by the path from `o` to `t`. -/
theorem appendMap_app_of_one {z o t : J} (hzo : z < o) (hot : o < t) {d : SimplexCategoryᵒᵖ}
    (x : (Chains z o ⊗ (Δ[1] : SSet.{v}) : SSet.{v}).obj d)
    (hx : ∀ l, stdSimplex.asOrderHom x.2 l = 1) :
    (appendMap hzo hot).app d x = Chains.comp x.1 (Chains.edge o t hot.le d) := by
  refine Chains.ext fun l => ?_
  rw [appendMap_app_obj, Chains.comp_obj, Chains.edge_obj]
  ext y
  constructor
  · rintro (⟨hy, -⟩ | ⟨rfl, -⟩)
    · exact hy
    · exact Or.inr (Or.inl rfl)
  · intro hy
    by_cases hyo : y = o
    · exact Or.inr ⟨hyo, hx l⟩
    · exact Or.inl ⟨hy, hyo⟩

/-- A chain of paths from `z` to `t` is recovered from its part up to `o` and the indicator of
`o`, when no element lies strictly between `o` and `t`. -/
theorem appendMap_app_cutLeft_indicator {z o t : J} (hzo : z < o)
    (hcov : ∀ x, x < t → x ≤ o) (hot : o < t) {d : SimplexCategoryᵒᵖ}
    (s : (Chains z t).obj d) :
    (appendMap hzo hot).app d (Chains.cutLeft o hzo.le s, (Chains.indicator o z t).app d s) =
      s := by
  classical
  refine Chains.ext fun l => ?_
  change {y | y ∈ (({x | x ∈ (s.obj l).I ∧ x ≤ o} ∪ {o}) ∪ {o, t} : Set J) ∧ y ≠ o} ∪
    {y | y = o ∧ stdSimplex.asOrderHom ((Chains.indicator o z t).app d s) l = 1} = (s.obj l).I
  rw [Chains.asOrderHom_indicator_app]
  ext y
  constructor
  · rintro (⟨((⟨hy, -⟩ | hy) | hy | hy), hyo⟩ | ⟨rfl, hy⟩)
    · exact hy
    · exact absurd hy hyo
    · exact absurd hy hyo
    · exact (Set.mem_singleton_iff.1 hy) ▸ (s.obj l).right
    · by_contra h
      rw [if_neg h] at hy
      exact absurd hy (by decide)
  · intro hy
    by_cases hyo : y = o
    · subst hyo
      exact Or.inr ⟨rfl, if_pos hy⟩
    · refine Or.inl ⟨?_, hyo⟩
      rcases eq_or_lt_of_le ((s.obj l).le_right y hy) with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl (Or.inl ⟨hy, hcov y h⟩)

/-- A chain in the box that does not avoid `o` has its part up to `o` in the boundary. -/
theorem cutLeft_mem_cubeBoundary {z o t : J} (hzo : z < o) (hcov : ∀ x, x < t → x ≤ o)
    {d : SimplexCategoryᵒᵖ} (s : (Chains z t).obj d) (hs : s ∈ (topBox z o t).obj d) :
    s ∈ (Chains.avoid o z t).obj d ∨ Chains.cutLeft o hzo.le s ∈ (cubeBoundary z o).obj d := by
  rcases hs with ⟨c, h₁, h₂, hs⟩ | ⟨c, h₁, h₂, hs⟩
  · by_cases hco : c = o
    · exact Or.inl (hco ▸ hs)
    · refine Or.inr ⟨c, h₁, lt_of_le_of_ne (hcov c h₂) hco, Or.inl fun i hi => ?_⟩
      exact hi.elim (fun hi => hs i hi.1) hco
  · exact Or.inr ⟨c, h₁, h₂, Or.inr fun i => Or.inl ⟨hs i, h₂.le⟩⟩

end FoundationalLemmas.CoherentNerve
