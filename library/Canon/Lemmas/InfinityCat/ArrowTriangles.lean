import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.FreeLinear.CoCartesianLift
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction

/-!
# Edges between arrows and commutative triangles

A vertex of `S^Δ[1]` gives a morphism of the homotopy category of `S`.  An edge of `S^Δ[1]` gives
a commutative square, and a commutative triangle on the arrows of two vertices with a common start
gives an edge between them that is degenerate at the start.

## Main definitions and results

* `InfinityCat.homOfArrow`: the morphism of an arrow.
* `InfinityCat.homOfArrow_comp_homMk`: the square of an edge of arrows.
* `InfinityCat.exists_arrows_edge`: the edge of a commutative triangle.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

variable {S : SSet.{u}}

/-- An end of an arrow is the end of its edge. -/
theorem evalAt_app_eq (α : ((ihom (Δ[1] : SSet.{u})).obj S) _⦋0⦌) (i : Fin 2) :
    (lift (𝟙 Δ[1]) (SSet.const α) ≫ (ihom.ev Δ[1]).app S).app _
        (stdSimplex.obj₀Equiv.symm i) =
      (SSet.evalAt S (stdSimplex.obj₀Equiv.symm i)).app _ α := by
  change ((ihom.ev (Δ[1] : SSet.{u})).app S).app _ (_, _) =
    ((ihom.ev (Δ[1] : SSet.{u})).app S).app _ (_, _)
  exact congrArg _ (Prod.ext
    (SSet.const_app_vertex (stdSimplex.obj₀Equiv.symm i) α).symm
    (SSet.const_app_vertex α (stdSimplex.obj₀Equiv.symm i)))

/-- The morphism of the homotopy category given by an arrow with given ends. -/
def homOfArrow (α : ((ihom (Δ[1] : SSet.{u})).obj S) _⦋0⦌) {x y : S _⦋0⦌}
    (hx : (SSet.evalAt S (stdSimplex.obj₀Equiv.symm 0)).app _ α = x)
    (hy : (SSet.evalAt S (stdSimplex.obj₀Equiv.symm 1)).app _ α = y) :
    HomotopyCategory.mk (V := (truncation 2).obj S) x ⟶ HomotopyCategory.mk y :=
  HomotopyCategory.homMk (Edge.mk (ihomEdge α)
    (by rw [ihomEdge, δ_one_yonedaEquiv, evalAt_app_eq, hx])
    (by rw [ihomEdge, δ_zero_yonedaEquiv, evalAt_app_eq, hy])).toTruncated

/-- The morphism of an arrow is the class of every edge with the same simplex. -/
theorem homOfArrow_eq_homMk (α : ((ihom (Δ[1] : SSet.{u})).obj S) _⦋0⦌) {x y : S _⦋0⦌}
    (hx : (SSet.evalAt S (stdSimplex.obj₀Equiv.symm 0)).app _ α = x)
    (hy : (SSet.evalAt S (stdSimplex.obj₀Equiv.symm 1)).app _ α = y) (e : Edge x y)
    (he : ihomEdge α = e.edge) : homOfArrow α hx hy = HomotopyCategory.homMk e.toTruncated :=
  congrArg (fun d => HomotopyCategory.homMk d) (Truncated.Edge.ext he)

/-- Every edge is the edge of an arrow with the same ends. -/
theorem exists_arrow_eq {x y : S _⦋0⦌} (e : Edge x y) :
    ∃ α : ((ihom (Δ[1] : SSet.{u})).obj S) _⦋0⦌,
      (SSet.evalAt S (stdSimplex.obj₀Equiv.symm 0)).app _ α = x ∧
      (SSet.evalAt S (stdSimplex.obj₀Equiv.symm 1)).app _ α = y ∧ ihomEdge α = e.edge := by
  obtain ⟨α, hα⟩ := exists_ihomEdge_eq e.edge
  refine ⟨α, ?_, ?_, hα⟩
  · rw [← evalAt_app_eq, ← δ_one_yonedaEquiv, ← e.src_eq, ← hα, ihomEdge]
    rfl
  · rw [← evalAt_app_eq, ← δ_zero_yonedaEquiv, ← e.tgt_eq, ← hα, ihomEdge]
    rfl

variable [Quasicategory S]

/-- **The square of an edge of arrows.** -/
theorem homOfArrow_comp_homMk {α β : ((ihom (Δ[1] : SSet.{u})).obj S) _⦋0⦌} (E : Edge α β)
    {x y x' y' : S _⦋0⦌}
    (hx : (SSet.evalAt S (stdSimplex.obj₀Equiv.symm 0)).app _ α = x)
    (hy : (SSet.evalAt S (stdSimplex.obj₀Equiv.symm 1)).app _ α = y)
    (hx' : (SSet.evalAt S (stdSimplex.obj₀Equiv.symm 0)).app _ β = x')
    (hy' : (SSet.evalAt S (stdSimplex.obj₀Equiv.symm 1)).app _ β = y')
    (p : Edge x x') (q : Edge y y')
    (hp : (SSet.evalAt S (stdSimplex.obj₀Equiv.symm 0)).app _ E.edge = p.edge)
    (hq : (SSet.evalAt S (stdSimplex.obj₀Equiv.symm 1)).app _ E.edge = q.edge) :
    homOfArrow α hx hy ≫ HomotopyCategory.homMk q.toTruncated =
      HomotopyCategory.homMk p.toTruncated ≫ homOfArrow β hx' hy' := by
  let ev : (Δ[1] : SSet.{u}) ⊗ (ihom (Δ[1] : SSet.{u})).obj S ⟶ S := (ihom.ev Δ[1]).app S
  let I : Edge (X := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)
      (stdSimplex.obj₀Equiv.symm 1) :=
    Edge.mk (SSet.yonedaEquiv (𝟙 Δ[1])) (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
      (SSet.stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
  have harr : ∀ γ : ((ihom (Δ[1] : SSet.{u})).obj S) _⦋0⦌,
      ev.app _ (I.edge, (Edge.id γ).edge) = ihomEdge γ := fun γ => by
    rw [← SSet.const_app_edge γ I.edge]
    rfl
  have hend : ∀ i : Fin 2,
      ev.app _ ((Edge.id (stdSimplex.obj₀Equiv.symm i)).edge, E.edge) =
        (SSet.evalAt S (stdSimplex.obj₀Equiv.symm i)).app _ E.edge := fun i => by
    rw [← SSet.const_app_edge (stdSimplex.obj₀Equiv.symm i) E.edge]
    rfl
  refine HoCat.square_congr (LocalizationExistence.homMk_square ev I E) ?_ ?_ ?_ ?_
  · exact harr α
  · exact (hend 1).trans hq
  · exact (hend 0).trans hp
  · exact harr β

/-- The edge of a swapped square collapsed to a triangle. -/
private theorem lift_const_squareToTriangle (j : Fin 3) (i : Fin 2)
    (h : ∀ a : Fin 2, (![![0, 1], ![0, 2]] : Fin 2 → Fin 2 → Fin 3) i a = j.succAbove a) :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
      lift (snd Δ[1] Δ[1]) (fst Δ[1] Δ[1]) ≫ squareToTriangle = stdSimplex.δ j := by
  ext m t
  exact SSet.stdSimplex.ext _ _ fun l => h (stdSimplex.asOrderHom t l)

/-- **An edge from a commutative triangle of arrows with a common start.** -/
theorem exists_arrows_edge {α β : ((ihom (Δ[1] : SSet.{u})).obj S) _⦋0⦌} {x y y' : S _⦋0⦌}
    (hx : (SSet.evalAt S (stdSimplex.obj₀Equiv.symm 0)).app _ α = x)
    (hy : (SSet.evalAt S (stdSimplex.obj₀Equiv.symm 1)).app _ α = y)
    (hx' : (SSet.evalAt S (stdSimplex.obj₀Equiv.symm 0)).app _ β = x)
    (hy' : (SSet.evalAt S (stdSimplex.obj₀Equiv.symm 1)).app _ β = y') (h : Edge y y')
    (hh : homOfArrow α hx hy ≫ HomotopyCategory.homMk h.toTruncated = homOfArrow β hx' hy') :
    ∃ E : Edge α β, (SSet.evalAt S (stdSimplex.obj₀Equiv.symm 0)).app _ E.edge = S.σ 0 x ∧
      (SSet.evalAt S (stdSimplex.obj₀Equiv.symm 1)).app _ E.edge = h.edge := by
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff _ h _).2 hh
  let G : (Δ[2] : SSet.{u}) ⟶ S := SSet.yonedaEquiv.symm c.simplex
  have hG : ∀ j, stdSimplex.δ j ≫ G = SSet.yonedaEquiv.symm (S.δ j c.simplex) := fun j =>
    SSet.δ_comp_yonedaEquiv_symm j c.simplex
  let F : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ S :=
    lift (snd Δ[1] Δ[1]) (fst Δ[1] Δ[1]) ≫ squareToTriangle ≫ G
  let k : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj S := curry F
  -- the two ends of the edge
  have hv : ∀ (γ : ((ihom (Δ[1] : SSet.{u})).obj S) _⦋0⦌) (j : Fin 3) (i : Fin 2),
      (∀ a : Fin 2, (![![0, 1], ![0, 2]] : Fin 2 → Fin 2 → Fin 3) i a = j.succAbove a) →
      S.δ j c.simplex = ihomEdge γ → k.app _ (stdSimplex.obj₀Equiv.symm i) = γ := by
    intro γ j i hij hγ
    refine ihomEdge_injective ?_
    rw [ihomEdge_app, uncurry_curry, ← Category.assoc, ← Category.assoc,
      Category.assoc (lift (𝟙 _) _), lift_const_squareToTriangle j i hij, hG,
      Equiv.apply_symm_apply, hγ]
  refine ⟨Edge.mk (SSet.yonedaEquiv k) ?_ ?_, ?_, ?_⟩
  · rw [δ_one_yonedaEquiv]
    exact hv α 2 0 (by decide) c.d₂
  · rw [δ_zero_yonedaEquiv]
    exact hv β 1 1 (by decide) c.d₁
  · have e : k ≫ SSet.evalAt S (stdSimplex.obj₀Equiv.symm 0) =
        SSet.const ((SSet.yonedaEquiv.symm c.simplex).app _ (stdSimplex.obj₀Equiv.symm 0)) := by
      rw [SSet.evalAt, comp_lift_assoc, comp_const, Category.comp_id, ← const_comp _ G]
      rw [show lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) k ≫
          (ihom.ev (Δ[1] : SSet.{u})).app S =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ F from by
          conv_rhs => rw [← uncurry_curry F, uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp]]
      simp only [F, ← Category.assoc]
      congr 1
      ext m r
      exact SSet.stdSimplex.ext _ _ fun l =>
        (by decide : ∀ b : Fin 2, (![![0, 1], ![0, 2]] : Fin 2 → Fin 2 → Fin 3) b 0 = 0)
          (stdSimplex.asOrderHom r l)
    refine (SSet.yonedaEquiv_comp k _).symm.trans ((congrArg SSet.yonedaEquiv e).trans ?_)
    have hx₀ : (SSet.yonedaEquiv.symm c.simplex).app _ (stdSimplex.obj₀Equiv.symm 0) = x := by
      have hd := congrArg (fun w : (Δ[1] : SSet.{u}) ⟶ S =>
        w.app _ (stdSimplex.obj₀Equiv.symm 0)) (hG 2)
      rw [c.d₂] at hd
      refine (Eq.trans ?_ hd).trans ?_
      · exact congrArg (G.app _) (SSet.stdSimplex.ext _ _ fun _ => rfl)
      · rw [← δ_one_yonedaEquiv, Equiv.apply_symm_apply]
        exact Edge.src_eq _
    rw [hx₀]
    exact InfinityCat.const_app_edge x (SSet.yonedaEquiv (𝟙 _))
  · have e : k ≫ SSet.evalAt S (stdSimplex.obj₀Equiv.symm 1) = stdSimplex.δ 0 ≫ G := by
      rw [SSet.evalAt, comp_lift_assoc, comp_const, Category.comp_id]
      rw [show lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) k ≫
          (ihom.ev (Δ[1] : SSet.{u})).app S =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ F from by
          conv_rhs => rw [← uncurry_curry F, uncurry_eq, lift_whiskerLeft_assoc, Category.id_comp]]
      simp only [F, ← Category.assoc]
      congr 1
      ext m r
      exact SSet.stdSimplex.ext _ _ fun l =>
        (by decide : ∀ b : Fin 2, (![![0, 1], ![0, 2]] : Fin 2 → Fin 2 → Fin 3) b 1 =
          (0 : Fin 3).succAbove b) (stdSimplex.asOrderHom r l)
    refine (SSet.yonedaEquiv_comp k _).symm.trans ((congrArg SSet.yonedaEquiv e).trans ?_)
    rw [hG, c.d₀]
    exact Equiv.apply_symm_apply _ _

end InfinityCat
