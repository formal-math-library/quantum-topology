/-
The contents of the boxes of the vertices as coupons on the rows of the legs.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.EndMaps
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.FusedChart
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.FusedFigure

/-!
# The contents as coupons

With the stack of a vertex replaced by one coupon and the lanes at the ends of the bands fused
by any maps, the content of a vertex is the image in its box of a diagram on the row of its three
legs, and the value of the diagram is the coupon followed by the maps.

## Main results

* `LatticeConjectures.Skein.ThickGraph.exists_contentCoupon`: the diagram at a vertex.
* `LatticeConjectures.Skein.ThickGraph.exists_contentBoxes`: boxes with room for these.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Function RibbonGraphB RibbonDiagramB
open scoped ContDiff Manifold

noncomputable section

namespace LatticeConjectures.Skein.ThickGraph

universe u w v

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  (G : ThickGraph Γ) {C : Type w} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {n : E → ℕ} (a : ∀ e, Fin (n e) → C × Bool) (up : E → Bool) (col : E → C)

/-- The signed colours of the legs of a vertex. -/
abbrev legColours (v : V) : Fin 3 → C × Bool :=
  fun i => G.legEnd up col ((G.legDarts v)[i.1]'i.2)

/-- Data that are a drawing in the chart give a diagram on the row of the legs with the value
of the coupon followed by the maps. -/
theorem exists_legDiagram (hθ : TensorCat.IsRibbon θ) {P : BoxProfile} (hP : P.IsContent) (v : V)
    {Fd : FusedData (G.windowRow a v)} (h : Fd.IsChartGood)
    (φ : 𝟙_ C ⟶ obj (bottomRow (G.windowRow a v)))
    (f : ∀ d, obj (listRow (G.endList a d)) ⟶
      obj (FreeMonoidalCategory.of (G.legEnd up col d))) :
    ∃ Λ : Diagram (boundary (C := C) FreeMonoidalCategory.unit)
        (boundary (G.vertexRow up col v)),
      Λ.presentedVal hθ (isCentred_boundary _) (isCentred_boundary _) =
          (rowEval FreeMonoidalCategory.unit).hom ≫ (φ ≫ G.windowEnds a up col f v) ≫
            (rowEval (G.vertexRow up col v)).inv ∧
        Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (Λ.figure.map (P.vertexBox G v)) =
          Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (Fd.chartFigure G v (G.legColours up col v) φ
            fun i => f ((G.legDarts v)[i.1]'i.2)) := by
  obtain ⟨Λ, hval, hfig⟩ := h.exists_diagram_chartFigure G hθ hP v φ
    (t := G.legColours up col v) fun i => f ((G.legDarts v)[i.1]'i.2)
  erw [FusedData.eval_fusedExpr] at hval
  exact ⟨Λ, hval, hfig⟩

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The colour of the coupon of the map at a dart is that of the map at the end of its band. -/
theorem arrow_endMap (atTail : ∀ e, obj (listRow (List.ofFn (a e))) ⟶
      obj (FreeMonoidalCategory.of (col e, up e)))
    (atHead : ∀ e, obj (listRow (List.ofFn fun j => ((a e j.rev).1, !(a e j.rev).2))) ⟶
      obj (FreeMonoidalCategory.of (col e, !up e))) (e : E) (b : Bool) :
    Arrow.mk ((rowIso (listRow (G.endList a (G.endDart e b)))).hom ≫
        G.endMap a up col atTail atHead (G.endDart e b) ≫
          (rowIso (FreeMonoidalCategory.of (G.legEnd up col (G.endDart e b)))).inv) =
      bif b then Arrow.mk ((rowIso _).hom ≫ atHead e ≫
          (rowIso (FreeMonoidalCategory.of (col e, !up e))).inv)
      else Arrow.mk ((rowIso _).hom ≫ atTail e ≫
          (rowIso (FreeMonoidalCategory.of (col e, up e))).inv) := by
  have key : ∀ {X X' : FreeMonoidalCategory (C × Bool)} {p p' : C × Bool} (hX : X' = X)
      (hp : p = p') (m : obj X ⟶ obj (FreeMonoidalCategory.of p)) (h₁ h₂),
      Arrow.mk ((rowIso X').hom ≫ (eqToHom h₁ ≫ m ≫ eqToHom h₂) ≫
          (rowIso (FreeMonoidalCategory.of p')).inv) =
        Arrow.mk ((rowIso X).hom ≫ m ≫ (rowIso (FreeMonoidalCategory.of p)).inv) := by
    rintro X X' p p' rfl rfl m h₁ h₂
    simp
  have h : ∀ d, Arrow.mk ((rowIso (listRow (G.endList a d))).hom ≫
        G.endMap a up col atTail atHead d ≫
          (rowIso (FreeMonoidalCategory.of (G.legEnd up col d))).inv) =
      bif G.isHead d then Arrow.mk ((rowIso _).hom ≫ atHead (Γ.edge d) ≫
          (rowIso (FreeMonoidalCategory.of (col (Γ.edge d), !up (Γ.edge d)))).inv)
      else Arrow.mk ((rowIso _).hom ≫ atTail (Γ.edge d) ≫
          (rowIso (FreeMonoidalCategory.of (col (Γ.edge d), up (Γ.edge d)))).inv) := fun d => by
    cases hd : G.isHead d
    · rw [endMap, dif_neg (by simp [hd]), cond_false]
      exact key (by simp [endList, hd]) (by simp [legEnd, hd]) _ _ _
    · rw [endMap, dif_pos hd, cond_true]
      exact key (by simp [endList, hd]) (by simp [legEnd, hd]) _ _ _
  rw [h, isHead_endDart, edge_endDart]

section Content

variable {P : Type*} {L : PlaquetteCurves Γ P} {p : P} {v : V}
  {line : ∀ e, Fin (n e) → LineIndex L p}
  (hline : ∀ i, ∃ k, line (lineEdge L p i) k = i)
  (hedge : ∀ e k, lineEdge L p (line e k) = e)
  (hanti : ∀ e, StrictAnti fun k => G.lineU L p (line e k))
  {X : C} {dir : Bool} {up₀ : E → Bool} {col₀ : E → C}
  (ha : ∀ e k, a e k = (Sum.elim (fun _ => X) col₀ (line e k),
    G.lineDir L p dir up₀ (line e k)))
  {K : StackProfile}
  (hKtop : ∀ i : TopLabel L p v, K.across (G.topPlace L p v i) = G.topPosition i.1)
  {lo hi : E → ℝ}
include hline hedge hanti ha hKtop

/-- **The content of a vertex as a coupon.** With the stack replaced by one coupon `φ₀` and the
ends of the lanes fused by maps `f`, the content of a vertex is the image in its box of a diagram
on the row of the legs, whose value is `φ₀` followed by the maps. -/
theorem exists_contentCoupon (hθ : TensorCat.IsRibbon θ) (hK : K.upright 1 ≤ 37 / 32)
    (hlo : ∀ e, lo e ∈ Ioo (-1 : ℝ) 1) (hhi : ∀ e, hi e ∈ Ioo (-1 : ℝ) 1)
    (hu : ∀ x, G.lineU L p x ∈ Ioo (lo (lineEdge L p x)) (hi (lineEdge L p x)))
    {Q : BoxProfile} (hQ : Q.IsContent) (φ₀ : 𝟙_ C ⟶ obj (G.topRow L p v X dir up₀ col₀))
    (f : ∀ d, obj (listRow (G.endList a d)) ⟶
      obj (FreeMonoidalCategory.of (G.legEnd up col d))) :
    ∃ Λ : Diagram (boundary (C := C) FreeMonoidalCategory.unit)
        (boundary (G.vertexRow up col v)),
      Λ.presentedVal hθ (isCentred_boundary _) (isCentred_boundary _) =
          (rowEval FreeMonoidalCategory.unit).hom ≫
            ((φ₀ ≫ (rowTransport (ends_topRow_eq_windows hline hedge hanti ha)).hom) ≫
              G.windowEnds a up col f v) ≫
            (rowEval (G.vertexRow up col v)).inv ∧
        Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id (Λ.figure.map (Q.vertexBox G v)) =
          Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id
            ((RibbonDiagramB.coupon FreeMonoidalCategory.unit (G.topRow L p v X dir up₀ col₀)
                φ₀).figure.map (K.stackBox G v) ⊔
              ⨆ d : {d // Γ.vert d = v}, G.fusedEnd (lineEdge L p) (G.lineU L p)
                (G.lineDir L p dir up₀) (Sum.elim (fun _ => X) col₀) (K.upright 1) lo hi up col
                (fun d => Arrow.mk ((rowIso (listRow (G.endList a d))).hom ≫ f d ≫
                  (rowIso (FreeMonoidalCategory.of (G.legEnd up col d))).inv)) d.1) := by
  obtain ⟨Fd, hFd, hfig⟩ :=
    G.exists_isChartGood_fused K v hK hKtop hline hedge hanti ha hlo hhi hu up col φ₀ f
  obtain ⟨Λ, hval, hΛ⟩ := G.exists_legDiagram a up col hθ hQ v hFd _ f
  exact ⟨Λ, hval, hΛ.trans hfig⟩

end Content

/-- There are boxes of the vertices with room for the contents. -/
theorem exists_contentBoxes :
    ∃ Q : V → BoxProfile, (∀ v, (Q v).IsContent) ∧
      ∀ v, (Q v).across (1 / 4) = -1 ∧ (Q v).across (5 / 8) = 0 ∧ (Q v).across (7 / 8) = 1 := by
  obtain ⟨P, hP, -⟩ :=
    exists_boxProfile_isContent (y₀ := 0) (δ := 1 / 8) (by norm_num) (by norm_num)
  exact ⟨fun _ => P, fun _ => hP, fun _ => hP.across_top⟩

end LatticeConjectures.Skein.ThickGraph
