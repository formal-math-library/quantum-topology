import Canon.Lemmas.InfinityCat.PrRLimits.InitialHom
import Canon.Lemmas.InfinityCat.PrRLimits.OrthHom

/-!
# Local objects over the arrows out of values of a functor

Let `M` lie over the arrows out of values of `f : C ⟶ D` by `q`.  Suppose that for each object `x`
of `C` there are an edge `s : n ⟶ m` of `M`, with `m` initial over `C` at an invertible arrow
`f x ⟶ d₀` and `n` initial over `D`, whose image in `D` is invertible.  Then an object `z` whose
fat slice has all these edges orthogonal has a terminal arrow, as soon as its target has one: the
morphisms `x ⟶ c` are the morphisms `m ⟶ z`, these are the morphisms `n ⟶ z`, and these are the
morphisms `f x ⟶ d`.

This is how the objects of a pullback of infinity-categories along right adjoints are found among
the local objects of a comma category (Lurie, *Higher topos theory*, Theorem 5.5.3.18).

## Main results

* `InfinityCat.LocalityData`: the edge at an object.
* `InfinityCat.isHomUniversal_arrowsFromEdge`: local objects have universal arrows.
* `InfinityCat.isTerminalArrow_of_isOrth`: they are terminal.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {C D M : SSet.{u}} {f : C ⟶ D}

/-- An edge of `M` that tests locality at the object `x` of `C`. -/
structure LocalityData (q : M ⟶ arrowsFrom f) (x : C _⦋0⦌) where
  /-- The source, initial over `D`. -/
  src : M _⦋0⦌
  /-- The target, initial over `C`. -/
  tgt : M _⦋0⦌
  /-- The edge. -/
  edge : Edge src tgt
  /-- The source is initial over `D`. -/
  isInitialOver_src : IsInitialOver (q ≫ arrowsFrom.π f) src
  /-- The target is initial over `C`. -/
  isInitialOver_tgt : IsInitialOver (q ≫ arrowsFrom.base f) tgt
  /-- The target lies over `x`. -/
  base_tgt : (arrowsFrom.base f).app _ (q.app _ tgt) = x
  /-- The arrow of the target is invertible. -/
  isIso_arrow : IsIso (HomotopyCategory.homMk (arrowsFromEdge (q.app _ tgt)).toTruncated)
  /-- The image of the edge in `D` is invertible. -/
  isIso_target : IsIso (HomotopyCategory.homMk (edge.map (q ≫ arrowsFrom.π f)).toTruncated)

/-- An object with the test edges orthogonal has an arrow that is universal for the homotopy
categories. -/
theorem isHomUniversal_arrowsFromEdge [Quasicategory C] [Quasicategory D] [Quasicategory M]
    (q : M ⟶ arrowsFrom f) (w : ∀ x, LocalityData q x) (z : M _⦋0⦌)
    (h : ∀ x, IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ M))
      (SSet.yonedaEquiv.symm (w x).edge.edge)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1])) :
    IsHomUniversal f (arrowsFromEdge (q.app _ z)) := by
  intro x
  have hx := h x
  generalize w x = δ at hx
  obtain ⟨n, m, s, hn, hm, rfl, hα, hs⟩ := δ
  let P := SSet.Truncated.mapHomotopyCategory ((truncation 2).map (q ≫ arrowsFrom.π f))
  let B := SSet.Truncated.mapHomotopyCategory ((truncation 2).map (q ≫ arrowsFrom.base f))
  let F := SSet.Truncated.mapHomotopyCategory ((truncation 2).map f)
  -- the morphisms from `m` to `z` are those from the target of `m` to that of `z`
  have hcod : Function.Bijective fun k : HomotopyCategory.mk (V := (truncation 2).obj M) m ⟶
      HomotopyCategory.mk z => P.map k := by
    have hiso : Function.Bijective fun e => P.map (HomotopyCategory.homMk s.toTruncated) ≫
        (e : P.obj (HomotopyCategory.mk m) ⟶ P.obj (HomotopyCategory.mk z)) := by
      have : IsIso (P.map (HomotopyCategory.homMk s.toTruncated)) := hs
      exact (Iso.homFromEquiv (asIso (P.map (HomotopyCategory.homMk s.toTruncated)))).symm.bijective
    refine (Function.Bijective.of_comp_iff' hiso _).1 ?_
    have hP : Function.Bijective fun e : HomotopyCategory.mk (V := (truncation 2).obj M) n ⟶
        HomotopyCategory.mk z => P.map e := hn.bijective_map z
    exact Eq.mpr (congrArg Function.Bijective (funext fun k => (P.map_comp _ k).symm))
      (hP.comp (hx.bijective_homMk_comp s))
  -- the comparison with the morphisms of `C`
  have harrow : Function.Bijective fun e : P.obj (HomotopyCategory.mk m) ⟶
      P.obj (HomotopyCategory.mk z) =>
      HomotopyCategory.homMk (arrowsFromEdge (q.app _ m)).toTruncated ≫ e :=
    (Iso.homFromEquiv (asIso (HomotopyCategory.homMk
      (arrowsFromEdge (q.app _ m)).toTruncated))).symm.bijective
  refine (Function.Bijective.of_comp_iff _ (hm.bijective_map z)).1 ?_
  refine Eq.mpr (congrArg Function.Bijective (funext fun k => ?_)) (harrow.comp hcod)
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq k
  exact homMk_map_base_comp_arrowsFromEdge (e.map q)

/-- **Local objects have terminal arrows.** -/
theorem isTerminalArrow_of_isOrth [Quasicategory C] [Quasicategory D] [Quasicategory M]
    (q : M ⟶ arrowsFrom f) (w : ∀ x, LocalityData q x)
    (hex : ∀ d : D _⦋0⦌, ∃ c α, D.δ 1 α = f.app _ c ∧ D.δ 0 α = d ∧ IsTerminalArrow f c α)
    (z : M _⦋0⦌)
    (h : ∀ x, IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ M))
      (SSet.yonedaEquiv.symm (w x).edge.edge)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1])) :
    IsTerminalArrow f ((arrowsFrom.base f).app _ (q.app _ z)) (vertexArrow (q.app _ z)) := by
  obtain ⟨c₀, α₀, h₁, h₀, ht⟩ := hex ((arrowsFrom.π f).app _ (q.app _ z))
  rw [← arrowsFromEdge_edge]
  exact (isHomUniversal_arrowsFromEdge q w z h).isTerminalArrow (α₀ := Edge.mk α₀ h₁ h₀)
    (IsTerminalArrow.isHomUniversal hex _ ht) ht

end InfinityCat
