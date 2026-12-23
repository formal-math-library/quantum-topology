import Canon.Lemmas.InfinityCat.CoherentNerveClasses
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.RestrictionWhisker
import Canon.Lemmas.InfinityCat.Stable.Sign.SuspensionSign
import Canon.Lemmas.InfinityCat.UniversalArrowEdges

/-!
# Elements universal for the value at a vertex

Let `f : K ⟶ E` be a functor to a quasicategory and `η` an element of its value at `k` that is
universal for evaluation at `k`.  Then every element of the value at `k` of a functor `g` comes from
a homotopy from `f` to `g`, and the element determines the components of the homotopy.

## Main results

* `FurtherNotions.YonedaRigid.exists_component_eq`
* `FurtherNotions.YonedaRigid.component_eq_of_comp_eq`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite SSet InfinityCat
open CartesianMonoidalCategory (fst snd lift)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace FurtherNotions.YonedaRigid

variable {K E : SSet.{u}} {f g : K ⟶ E}

/-- The edge of the functor complex given by a homotopy. -/
def homotopyEdge (h : K ⊗ Δ[1] ⟶ E) (h₀ : ι₀ ≫ h = f) (h₁ : ι₁ ≫ h = g) :
    SSet.Edge (diagramVertex f) (diagramVertex g) :=
  SSet.Edge.mk (MapEdge.mapEdge h h₀ h₁).edge
    ((MapEdge.mapEdge h h₀ h₁).src_eq.trans (TwoCells.funSimplex_eq_yonedaEquiv_curry _))
    ((MapEdge.mapEdge h h₀ h₁).tgt_eq.trans (TwoCells.funSimplex_eq_yonedaEquiv_curry _))

/-- Every edge between the vertices of two maps is given by a homotopy. -/
theorem exists_homotopyEdge_eq (γ : SSet.Edge (diagramVertex f) (diagramVertex g)) :
    ∃ (h : K ⊗ Δ[1] ⟶ E) (h₀ : ι₀ ≫ h = f) (h₁ : ι₁ ≫ h = g), homotopyEdge h h₀ h₁ = γ := by
  obtain ⟨h, hh⟩ := TwoCells.exists_funSimplex_eq γ.edge
  let δ := homotopyEdge h rfl rfl
  exact ⟨h, diagramVertex_injective (δ.src_eq.symm.trans ((congrArg _ hh).trans γ.src_eq)),
    diagramVertex_injective (δ.tgt_eq.symm.trans ((congrArg _ hh).trans γ.tgt_eq)),
    SSet.Edge.ext hh⟩

/-- The value of the edge of a homotopy at a vertex is its component. -/
theorem evalAt_app_homotopyEdge (h : K ⊗ Δ[1] ⟶ E) (h₀ : ι₀ ≫ h = f) (h₁ : ι₁ ≫ h = g)
    (k : K _⦋0⦌) : ((homotopyEdge h h₀ h₁).map (evalAt E k)).edge =
      (MapEdge.component h h₀ h₁ k).edge :=
  evalAt_app_mapEdge h h₀ h₁ k

variable [Quasicategory E] {k : K _⦋0⦌} {e : E _⦋0⦌} {η : SSet.Edge e (f.app _ k)}
  {ψ : SSet.Edge e ((evalAt E k).app _ (diagramVertex f))}

/-- An element universal for the value at a vertex: every element of the value of a functor comes
from a homotopy. -/
theorem exists_component_eq (hψ : ψ.edge = η.edge) (hu : IsUniversalArrow (evalAt E k) ψ)
    (θ : SSet.Edge e (g.app _ k)) :
    ∃ (h : K ⊗ Δ[1] ⟶ E) (h₀ : ι₀ ≫ h = f) (h₁ : ι₁ ≫ h = g),
      HomotopyCategory.homMk η.toTruncated ≫
        HomotopyCategory.homMk (MapEdge.component h h₀ h₁ k).toTruncated =
          HomotopyCategory.homMk θ.toTruncated := by
  obtain ⟨γ, ⟨s⟩⟩ := hu.exists_compStruct (y := diagramVertex g)
    (SSet.Edge.mk θ.edge θ.src_eq (θ.tgt_eq.trans (evalAt_app_diagramVertex g k).symm))
  obtain ⟨h, h₀, h₁, rfl⟩ := exists_homotopyEdge_eq γ
  exact ⟨h, h₀, h₁, (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨SSet.Edge.CompStruct.mk s.simplex
    (s.d₂.trans hψ) (s.d₀.trans (evalAt_app_homotopyEdge h h₀ h₁ k)) s.d₁⟩⟩

/-- Homotopies with the same composite with an element universal for the value at a vertex have
the same components. -/
theorem component_eq_of_comp_eq (hψ : ψ.edge = η.edge) (hu : IsUniversalArrow (evalAt E k) ψ)
    {a b : K ⊗ Δ[1] ⟶ E} {a₀ : ι₀ ≫ a = f} {a₁ : ι₁ ≫ a = g} {b₀ : ι₀ ≫ b = f} {b₁ : ι₁ ≫ b = g}
    (h : HomotopyCategory.homMk η.toTruncated ≫
        HomotopyCategory.homMk (MapEdge.component a a₀ a₁ k).toTruncated =
      HomotopyCategory.homMk η.toTruncated ≫
        HomotopyCategory.homMk (MapEdge.component b b₀ b₁ k).toTruncated) (l : K _⦋0⦌) :
    HomotopyCategory.homMk (MapEdge.component a a₀ a₁ l).toTruncated =
      HomotopyCategory.homMk (MapEdge.component b b₀ b₁ l).toTruncated := by
  obtain ⟨θ, hθ⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk η.toTruncated ≫
        HomotopyCategory.homMk (MapEdge.component b b₀ b₁ k).toTruncated)
  have key : ∀ {c : K ⊗ Δ[1] ⟶ E} (c₀ : ι₀ ≫ c = f) (c₁ : ι₁ ≫ c = g),
      HomotopyCategory.homMk η.toTruncated ≫
        HomotopyCategory.homMk (MapEdge.component c c₀ c₁ k).toTruncated =
          HomotopyCategory.homMk θ.toTruncated →
      Nonempty (SSet.Edge.CompStruct ψ ((homotopyEdge c c₀ c₁).map (evalAt E k))
        (SSet.Edge.mk θ.edge θ.src_eq
          (θ.tgt_eq.trans (evalAt_app_diagramVertex g k).symm))) := by
    intro c c₀ c₁ hc
    obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 hc
    exact ⟨SSet.Edge.CompStruct.mk s.simplex (s.d₂.trans hψ.symm)
      (s.d₀.trans (evalAt_app_homotopyEdge c c₀ c₁ k).symm) s.d₁⟩
  have := congrArg (SSet.Truncated.mapHomotopyCategory ((truncation 2).map (evalAt E l))).map
    (hu.homotopic (key a₀ a₁ (h.trans hθ.symm)) (key b₀ b₁ hθ.symm))
  exact CoherentNerve.homMk_congr_of_edge_eq (a := (homotopyEdge a a₀ a₁).map (evalAt E l))
    (b := (homotopyEdge b b₀ b₁).map (evalAt E l)) (evalAt_app_homotopyEdge a a₀ a₁ l)
    (evalAt_app_homotopyEdge b b₀ b₁ l) (evalAt_app_diagramVertex f l)
    (evalAt_app_diagramVertex g l) this

end FurtherNotions.YonedaRigid
