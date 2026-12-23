import Canon.Lemmas.InfinityCat.Stable.Additive.IsoEdge
import Canon.Lemmas.InfinityCat.Stable.StablePushouts

/-!
# Squares with prescribed sides

Two pairs of edges with equal composites in the homotopy category are the sides of a square, and
in a stable ∞-category a square whose horizontal sides are invertible is a pushout square.

## Main results

* `InfinityCat.exists_square_of_homMk_eq`: squares from commutative squares in the homotopy
  category.
* `InfinityCat.isPushoutSquare_of_isIso_horizontal`: squares with invertible horizontal sides.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated.HomotopyCategory (homMk homMk_id homMk_comp_homMk)

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C]

omit [Quasicategory C] in
/-- The edge of a map along a composable pair, read in the homotopy category. -/
theorem homMk_map_comp {K : SSet.{u}} (z : K ⟶ C) {a b c : K _⦋0⦌} {f : Edge a b} {g : Edge b c}
    {h : Edge a c} (s : Edge.CompStruct f g h) :
    homMk (f.map z).toTruncated ≫ homMk (g.map z).toTruncated = homMk (h.map z).toTruncated :=
  homMk_comp_homMk (s.map z).toTruncated

omit [Quasicategory C] in
/-- The two ways around a square agree in the homotopy category. -/
theorem homMk_square_comm (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    homMk ((unitSquareEdge 0 0 1 0).map z).toTruncated ≫
        homMk ((unitSquareEdge 1 0 1 1).map z).toTruncated =
      homMk ((unitSquareEdge 0 0 0 1).map z).toTruncated ≫
        homMk ((unitSquareEdge 0 1 1 1).map z).toTruncated :=
  (homMk_map_comp z (unitSquareTriangle 1 0)).trans (homMk_map_comp z (unitSquareTriangle 0 1)).symm

/-- **Edges that commute in the homotopy category are the sides of a square.** -/
theorem exists_square_of_homMk_eq {a b c d : C _⦋0⦌} (top : Edge a b) (right : Edge b d)
    (left : Edge a c) (bot : Edge c d)
    (h : homMk top.toTruncated ≫ homMk right.toTruncated =
      homMk left.toTruncated ≫ homMk bot.toTruncated) :
    ∃ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, z.app _ (unitSquareEdge 0 0 1 0).edge = top.edge ∧
      z.app _ (unitSquareEdge 1 0 1 1).edge = right.edge ∧
      z.app _ (unitSquareEdge 0 0 0 1).edge = left.edge ∧
      z.app _ (unitSquareEdge 0 1 1 1).edge = bot.edge := by
  obtain ⟨D, hD⟩ := TwoCells.exists_homMk_eq (homMk top.toTruncated ≫ homMk right.toTruncated)
  obtain ⟨τ₂⟩ := (TwoCells.nonempty_compStruct_iff top right D).2 hD.symm
  obtain ⟨τ₁⟩ := (TwoCells.nonempty_compStruct_iff left bot D).2 (h.symm.trans hD.symm)
  obtain ⟨z, h₁, h₂⟩ := exists_square_map τ₁ τ₂
  exact ⟨z, ((unitSquareTriangle 1 0).map z).d₂.symm.trans ((congrArg (C.δ 2) h₂).trans τ₂.d₂),
    ((unitSquareTriangle 1 0).map z).d₀.symm.trans ((congrArg (C.δ 0) h₂).trans τ₂.d₀),
    ((unitSquareTriangle 0 1).map z).d₂.symm.trans ((congrArg (C.δ 2) h₁).trans τ₁.d₂),
    ((unitSquareTriangle 0 1).map z).d₀.symm.trans ((congrArg (C.δ 0) h₁).trans τ₁.d₀)⟩

omit [Quasicategory C] in
/-- A vertex of the square lies on a corner. -/
theorem exists_eq_unitSquareVertex (v : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) :
    ∃ i j, v = unitSquareVertex i j :=
  ⟨stdSimplex.asOrderHom v.1 0, stdSimplex.asOrderHom v.2 0,
    Prod.ext (SSet.stdSimplex.ext _ _ fun l => by
      obtain rfl := Subsingleton.elim (α := Fin 1) l 0
      rfl) (SSet.stdSimplex.ext _ _ fun l => by
      obtain rfl := Subsingleton.elim (α := Fin 1) l 0
      rfl)⟩

/-- **In a stable ∞-category a square with invertible horizontal sides is a pushout square.** -/
theorem isPushoutSquare_of_isIso_horizontal (hC : IsStableCategory C)
    (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (htop : IsIso (homMk ((unitSquareEdge 0 0 1 0).map z).toTruncated))
    (hbot : IsIso (homMk ((unitSquareEdge 0 1 1 1).map z).toTruncated)) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) := by
  let S : SSet.{u} := (Δ[1] : SSet.{u}) ⊗ Δ[1]
  let π := (MonoidalClosed.pre squareSpan.{u}.ι).app C
  have : Quasicategory ((ihom S).obj C) := inferInstance
  obtain ⟨w, hw, hpo⟩ := exists_pushoutSquare_of_stable hC (squareSpan.ι ≫ z)
  have hb : π.app _ (homVertexEquiv S C w) = π.app _ (homVertexEquiv S C z) :=
    (pre_app_homVertexEquiv _ w).trans ((congrArg _ hw).trans (pre_app_homVertexEquiv _ z).symm)
  obtain ⟨E, hE⟩ := IsInitialOver.exists_edge (π := π) (z' := homVertexEquiv S C z)
    (isInitialExtension_squareSpan_of_isPushoutSquare w hpo) ((Edge.id _).ofEq rfl hb)
  -- the components on the span are identities
  have hs : ∀ (k : (squareSpan : SSet.{u}) _⦋0⦌),
      ∃ hk : w.app _ k.1 = z.app _ k.1,
        (vertexEdge E k.1).edge = C.σ 0 (z.app _ k.1) := by
    intro k
    have hk : w.app _ k.1 = z.app _ k.1 := congrArg (fun φ => φ.app _ k) hw
    refine ⟨hk, ?_⟩
    have hpre : π ≫ SSet.evalAt C k = SSet.evalAt C k.1 := by
      rw [comp_evalAt, MonoidalClosed.uncurry_pre, lift_whiskerRight_assoc, const_comp]
      rfl
    have e : (SSet.evalAt C k.1).app (op ⦋1⦌) E.edge =
        (SSet.evalAt C k).app (op ⦋1⦌) (π.app (op ⦋1⦌) E.edge) := by
      rw [← hpre]
      rfl
    have e₁ : π.app (op ⦋0⦌) (homVertexEquiv S C w) =
        homVertexEquiv (squareSpan : SSet.{u}) C (squareSpan.ι ≫ w) :=
      pre_app_homVertexEquiv squareSpan.ι w
    have e₂ : (SSet.evalAt C k).app (op ⦋0⦌)
        (homVertexEquiv (squareSpan : SSet.{u}) C (squareSpan.ι ≫ w)) =
          (squareSpan.ι ≫ w).app (op ⦋0⦌) k :=
      evalAt_app_diagramVertex (squareSpan.ι ≫ w) k
    have e' : (SSet.evalAt C k).app (op ⦋0⦌) (π.app (op ⦋0⦌) (homVertexEquiv S C w)) =
        z.app (op ⦋0⦌) k.1 := by
      rw [e₁, e₂]
      exact hk
    change (SSet.evalAt C k.1).app (op ⦋1⦌) E.edge = _
    rw [e, hE, ← e']
    exact congrArg Edge.edge (Edge.map_id (π.app _ (homVertexEquiv S C w)) (SSet.evalAt C k))
  have hspan : ∀ i j : Fin 2, (i = 0 ∨ j = 0) →
      IsIso (homMk (vertexEdge E (unitSquareVertex i j)).toTruncated) := fun i j hij => by
    obtain ⟨hk, he⟩ := hs ⟨unitSquareVertex i j,
      hij.imp (fun h l => h) fun h l => h⟩
    rw [← SSet.isInvertibleEdge_iff_isIso_homMk, he]
    exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩
  have hlast : IsIso (homMk (vertexEdge E (unitSquareVertex 1 1)).toTruncated) := by
    have n := vertexEdge_naturality E (unitSquareEdge.{u} 0 1 1 1)
    have : IsIso (homMk ((unitSquareEdge 0 1 1 1).map z).toTruncated) := hbot
    have := hspan 0 1 (Or.inl rfl)
    have : IsIso (homMk ((unitSquareEdge 0 1 1 1).map w).toTruncated) := by
      refine isIso_homMk_bottom w hpo ?_
      rw [← SSet.isInvertibleEdge_iff_isIso_homMk] at htop ⊢
      have e : ((unitSquareEdge 0 0 1 0).map w).edge = ((unitSquareEdge 0 0 1 0).map z).edge :=
        congrArg (fun φ : (squareSpan : SSet.{u}) ⟶ C => φ.app (op ⦋1⦌)
          ⟨(unitSquareEdge 0 0 1 0).edge, Or.inr fun l => by fin_cases l <;> rfl⟩) hw
      rw [e]
      exact htop
    have hc : IsIso (homMk ((unitSquareEdge 0 1 1 1).map w).toTruncated ≫
        homMk (vertexEdge E (unitSquareVertex 1 1)).toTruncated) := by
      rw [← n]; infer_instance
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ this hc
  have hEiso : ((ihom S).obj C).IsInvertibleEdge E.edge := by
    let H := MonoidalClosed.uncurry (SSet.yonedaEquiv.symm E.edge)
    have e : E.edge = SSet.yonedaEquiv (MonoidalClosed.curry H) := by
      rw [MonoidalClosed.curry_uncurry, Equiv.apply_symm_apply]
    rw [e]
    refine isInvertibleEdge_curry_of_components H fun v => ?_
    rw [← comp_evalAt, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    obtain ⟨i, j, rfl⟩ := exists_eq_unitSquareVertex v
    refine (SSet.isInvertibleEdge_iff_isIso_homMk (vertexEdge E (unitSquareVertex i j))).2 ?_
    by_cases hij : i = 0 ∨ j = 0
    · exact hspan i j hij
    · rw [not_or] at hij
      obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = 1 := ⟨by omega, by omega⟩
      exact hlast
  have := (SSet.isInvertibleEdge_iff_isIso_homMk E).1 hEiso
  obtain ⟨J⟩ := SSet.nonempty_invStruct_of_isIso_homMk E this
  exact isPushoutSquare_of_invertible J.inv ⟨(Edge.InvStruct.invStructInv J).ofEq rfl⟩ hpo

end InfinityCat
