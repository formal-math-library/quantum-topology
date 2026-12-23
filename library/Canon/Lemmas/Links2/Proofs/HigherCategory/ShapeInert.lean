/-
The inert edges of a shape and the official ones.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.Algebras
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Straightened
import Canon.Published2.InfinityPreoperad

/-!
# The inert edges of a shape

A shape is a simplicial set over the multi-simplices in `r` directions.  The proofs call an edge of
it inert if it lies over an inert map of multi-simplices.  A shape is also a simplicial set over the
nerve of pointed finite sets: a multi-simplex goes to the set of its cells, with a base point.  Its
inert edges lie over inert maps of pointed finite sets.  So it is an ∞-preoperad, whose marked edges
are the inert ones.

## Main definitions

* `Published2.Links.ShapeInert.cells p`: a shape as a simplicial set over the nerve of pointed
  finite sets.
* `Published2.Links.ShapeInert.preoperad p`: a shape as an ∞-preoperad.

## Main results

* `Published2.Links.ShapeInert.isInertEdge_cells_iff`: the edges over inert maps of pointed finite
  sets are the inert ones and those that end over a multi-simplex without cells.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open Canon (SegalGamma MultiSimplex)
open Canon.SymmetricMonoidalQuasicategory (inertEdges)

noncomputable section

namespace Published2.Links.ShapeInert

variable {r : ℕ}

/-- A map of multi-simplices gives an inert map of pointed finite sets exactly when it is inert or
its source has no cells. -/
theorem isInert_ofSimplicesHom_iff {a b : MultiSimplex r} (θ : a ⟶ b) :
    FinPtd.IsInert (FinPtd.ofSegal.{u}.map (SegalGamma.ofSimplicesHom θ)) ↔
      MultiSimplex.IsInert θ ∨ ∃ i, (a i).len = 0 := by
  let ea : Fin (∏ i, (a i).len) ≃ MultiSimplex.Cell a := finPiFinEquiv.symm
  let eb : Fin (∏ i, (b i).len) ≃ MultiSimplex.Cell b := finPiFinEquiv.symm
  have key : FinPtd.IsInert (FinPtd.ofSegal.{u}.map (SegalGamma.ofSimplicesHom θ)) ↔
      ∀ γ : MultiSimplex.Cell a, ∃! β : MultiSimplex.Cell b,
        ∀ i, SegalGamma.Covers (θ i) (γ i) (β i) := by
    rw [← ea.forall_congr_right]
    refine forall_congr' fun γ => ?_
    rw [← eb.existsUnique_congr_right]
    exact existsUnique_congr fun β => SegalGamma.ofSimplicesHom_eq_some_iff θ β γ
  rw [key]
  constructor
  · intro h
    by_contra! hc
    obtain ⟨h₁, h₂⟩ := hc
    refine h₁ fun i j => ?_
    obtain ⟨β, hβ, hu⟩ := h (Function.update (fun i => ⟨0, Nat.pos_of_ne_zero (h₂ i)⟩) i j)
    have hi : SegalGamma.Covers (θ i) j (β i) := by simpa using hβ i
    have hlt := hi.1.trans_lt hi.2
    have huniq (l : ℕ) (h₁ : ((θ i).toOrderHom j.castSucc : ℕ) ≤ l)
        (h₂ : l < (θ i).toOrderHom j.succ) : l = β i := by
      have hl : l < (b i).len := by have := ((θ i).toOrderHom j.succ).isLt; omega
      have := congrFun (hu (Function.update β i ⟨l, hl⟩) fun i' => ?_) i
      · simpa using (congrArg Fin.val this)
      · by_cases e : i' = i
        · subst e
          simpa [SegalGamma.Covers] using And.intro h₁ h₂
        · simpa [e] using hβ i'
    have h₃ := huniq _ le_rfl hlt
    have h₄ := huniq ((θ i).toOrderHom j.succ - 1) (by omega) (by omega)
    omega
  · rintro (h | ⟨i, hi⟩) γ
    · have hc : ∀ i (j : Fin (b i).len), SegalGamma.Covers (θ i) (γ i) j ↔
          (j : ℕ) = (θ i).toOrderHom (γ i).castSucc := fun i j => by
        have := h i (γ i)
        unfold SegalGamma.Covers
        omega
      refine ⟨fun i => ⟨(θ i).toOrderHom (γ i).castSucc, ?_⟩, fun i => (hc i _).2 rfl, fun β hβ =>
        funext fun i => Fin.ext ((hc i _).1 (hβ i))⟩
      have := h i (γ i)
      have hs := ((θ i).toOrderHom (γ i).succ).isLt
      omega
    · exact (Fin.cast hi (γ i)).elim0

variable {X : SSet.{0}} (p : X ⟶ nerve (MultiSimplex r)ᵒᵖ)

/-- The map of a shape to the nerve of pointed finite sets that sends a point over a multi-simplex
to the set of the cells of the multi-simplex, with a base point. -/
def cells : SSet.uliftFunctor.{u, 0}.obj X ⟶ NFin.{u} where
  app _ := ↾fun x => p.app _ x.down ⋙ SegalGamma.ofSimplices r ⋙ FinPtd.ofSegal.{u}
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun x =>
    congrArg (· ⋙ SegalGamma.ofSimplices r ⋙ FinPtd.ofSegal.{u})
      (NatTrans.naturality_apply p g x.down)

/-- **The inert edges of a shape are the official ones**, except that an edge that ends over a
multi-simplex without cells lies over an inert map of pointed finite sets too. -/
theorem isInertEdge_cells_iff (e : (SSet.uliftFunctor.{u, 0}.obj X) _⦋1⦌) :
    NFin.IsInertEdge ((cells p).app _ e) ↔ e.down ∈ inertEdges p ∨
      ∃ i, ((Canon.NerveSection.chain p e.down).right.unop i).len = 0 :=
  isInert_ofSimplicesHom_iff _

/-- A shape as an ∞-preoperad: its marked edges are the inert ones. -/
def preoperad : InfinityPreoperad.{u} where
  carrier := SSet.uliftFunctor.obj X
  proj := cells p
  marked := {e | e.down ∈ inertEdges p}
  degenerate_mem x := by
    change MultiSimplex.inert r (ComposableArrows.hom (p.app _ (X.σ 0 x.down)))
    have h : ComposableArrows.hom ((nerve (MultiSimplex r)ᵒᵖ).σ 0 (p.app _ x.down)) = 𝟙 _ :=
      (p.app _ x.down).map_id _
    rw [SSet.σ_naturality_apply, h]
    exact fun i j => rfl
  isInertEdge e he := (isInertEdge_cells_iff p e).2 (.inl he)

end Published2.Links.ShapeInert
