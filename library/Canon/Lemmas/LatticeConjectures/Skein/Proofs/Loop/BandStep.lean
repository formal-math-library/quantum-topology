/-
The moved loop beside a state, resolved at the bent boxes of the edges.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.BandLanes
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.Column
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.FusedFigure
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loop.VertexStep

/-!
# The moved loop resolved

At the end of the move a loop and a state consist of diagrams in the boxes of the vertices and of
lanes in the bent boxes of the edges, with short pieces between. When the value of the lanes of
every edge is a sum of values of fused diagrams, an invariant takes on the graph the sum of its
values on graphs of coupons, whose coupons are the values of the fused contents of the vertices.

## Main results

* `LatticeConjectures.Skein.exists_couponDiagram_unit`: coupons over two empty rows.
* `LatticeConjectures.Skein.IsRegionInvariant.map_movedRing_eq_sum_couponGraph`: the resolution.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Function RibbonGraphB RibbonDiagramB
open RibbonSkein
open scoped ContDiff Manifold Topology

noncomputable section

namespace LatticeConjectures.Skein

universe u v w

open ThickGraph (lineEdge)

variable {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*} [Fintype V]
  [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F} {P : Type*}
  {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {θ : 𝟭 C ≅ 𝟭 C}
  {Z : Type*} [AddCommGroup Z] [Module ℂ Z] {U : Set (ℝ × ℝ × ℝ)}
  {f : InManifold C spaceManifoldOrientation → Z}

omit [Fintype D] [DecidableEq D] [Fintype V] [Fintype E] [DecidableEq E] [Linear ℂ C]
  [MonoidalLinear ℂ C] in
/-- A coupon over the empty row, as a diagram over two empty rows side by side with the same
figure. -/
theorem exists_couponDiagram_unit (hθ : TensorCat.IsRibbon θ)
    {Y : FreeMonoidalCategory (C × Bool)} (φ₀ : 𝟙_ C ⟶ obj Y)
    (hX : (boundary (FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit :
      FreeMonoidalCategory (C × Bool))).IsCentred) (hY : (boundary Y).IsCentred) :
    ∃ Λ : Diagram
        (boundary (FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit :
          FreeMonoidalCategory (C × Bool))) (boundary Y),
      Λ.figure = RibbonDiagramB.figure
          (RibbonDiagramB.coupon FreeMonoidalCategory.unit Y φ₀) ∧
        Λ.presentedVal hθ hX hY = (rowEval _).hom ≫ ((λ_ (𝟙_ C)).hom ≫ φ₀) ≫ (rowEval Y).inv := by
  obtain ⟨Λ, hΛ⟩ := RibbonDiagramB.isDrawn (RibbonDiagramB.coupon
    (FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit) Y ((λ_ (𝟙_ C)).hom ≫ φ₀))
  refine ⟨Λ, ?_, (hasValue_presentedVal hθ _ Λ hΛ).trans (by rw [RibbonDiagramB.eval_coupon])⟩
  have key : (RibbonDiagramB.rowIso (FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit :
        FreeMonoidalCategory (C × Bool))).hom ≫ ((λ_ (𝟙_ C)).hom ≫ φ₀) ≫
          (RibbonDiagramB.rowIso Y).inv = φ₀ ≫ (RibbonDiagramB.rowIso Y).inv := by
    change ((λ_ (𝟙_ C)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ 𝟙 (𝟙_ C))) ≫ _ = _
    simp only [id_tensorHom_id, Category.comp_id]
    have cancel : ∀ {A A' Z W : C} (l : A ⟶ A') (r : A' ⟶ A) (g : A ⟶ Z) (h : Z ⟶ W),
        l ≫ r = 𝟙 A → l ≫ (r ≫ g) ≫ h = g ≫ h := fun l r g h e => by
      rw [Category.assoc, ← Category.assoc, e, Category.id_comp]
    exact cancel _ _ _ _ (λ_ (𝟙_ C)).inv_hom_id
  rw [hΛ]
  simp only [RibbonDiagramB.figure, key]
  refine congrArg₂ (· ⊔ ·) rfl (congrArg (fun a => ((∅, {(unitSquare.domRestrict square, a)}) :
    Figure C)) (congrArg Arrow.mk ?_))
  exact (Category.id_comp _).symm

/-- **The moved loop beside a state resolved.** The diagrams `Λ₀` at the vertices are their
layers and the diagrams `Ξ₀` on the edges their lanes, of values `φ₀` and `φb`; each `φb e` is
a sum over choices of the values `φ' e x` of diagrams `Ξ` that fuse the lanes into one line of
colour `col' e x`. If for every choice the diagrams `Λ₁` of the values `φ₀` and the fused ends
are the diagrams `Λ` in boxes of the vertices, an invariant of the graph is the sum over the
choices of the graphs of coupons with the values of `Λ`. -/
theorem IsRegionInvariant.map_movedRing_eq_sum_couponGraph (hf : IsRegionInvariant ℂ θ U f)
    (hθ : TensorCat.IsRibbon θ) {G : ThickGraph Γ} (hU : G.core ⊆ U) (hΓ : Γ.IsTrivalent)
    (L : PlaquetteCurves Γ P) (p : P) (X : C) (dir : Bool) (up : E → Bool) (col : E → C)
    (φ : ∀ v, 𝟙_ C ⟶ G.coupColour up col v) {K : V → StackProfile} {top : ℝ}
    (htop : top ∈ Ioo (1 : ℝ) (147 / 128)) (hK : ∀ v, (K v).upright 1 = top)
    (hKtop : ∀ (v : V) (i : TopLabel L p v),
      (K v).across (G.topPlace L p v i) = G.topPosition i.1)
    {Bd : E → BendProfile} (hBd : ∀ e, (Bd e).HasLanes (G.bandU L p e))
    -- the vertices
    (hc : (boundary (FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit :
      FreeMonoidalCategory (C × Bool))).IsCentred)
    (φ₀ : ∀ v, obj (FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit :
      FreeMonoidalCategory (C × Bool)) ⟶ obj (G.topRow L p v X dir up col))
    (Λ₀ Λ₁ : ∀ v, Diagram
      (boundary (FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit :
        FreeMonoidalCategory (C × Bool)))
      (boundary (G.topRow L p v X dir up col)))
    (hrow : ∀ v, (boundary (G.topRow L p v X dir up col)).IsCentred)
    (hΛ₀ : ∀ v, (Λ₀ v).presentedVal hθ hc (hrow v) =
      (rowEval _).hom ≫ φ₀ v ≫ (rowEval _).inv)
    (hΛ₁ : ∀ v, (Λ₁ v).presentedVal hθ hc (hrow v) =
      (rowEval _).hom ≫ φ₀ v ≫ (rowEval _).inv)
    (hfig₀ : ∀ v, (Λ₀ v).figure.map ((K v).stackBox G v) =
      G.lowLayer L p X dir up col φ v ⊔ G.crossLayer L p X dir up col v ⊔
        G.topLayer L top p X dir up col v)
    -- the edges
    (hband : ∀ e, (boundary (bandRow (G.bandColour L p X dir up col e))).IsCentred)
    (hunit : (boundary (FreeMonoidalCategory.unit :
      FreeMonoidalCategory (C × Bool))).IsCentred)
    (φb : ∀ e, obj (bandRow (G.bandColour L p X dir up col e)) ⟶
      obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)))
    (Ξ₀ : ∀ e, Diagram (boundary (bandRow (G.bandColour L p X dir up col e)))
      (boundary FreeMonoidalCategory.unit))
    (hΞ₀ : ∀ e, (Ξ₀ e).presentedVal hθ (hband e) hunit =
      (rowEval _).hom ≫ φb e ≫ (rowEval _).inv)
    (hΞ₀fig : ∀ e, (Ξ₀ e).figure.map ((Bd e).bendBox G e) =
      ⨆ i, curveFigureOn (Icc (19 / 512) (493 / 512)) (G.lanePoint e (G.bandU L p e i))
        (G.laneFraming e (G.bandU L p e i))
        (outward (G.bandColour L p X dir up col e i).2) (G.bandColour L p X dir up col e i).1)
    -- the choices
    {κ : E → Type*} [∀ e, Fintype (κ e)]
    (φ' : ∀ e, κ e → (obj (bandRow (G.bandColour L p X dir up col e)) ⟶
      obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))))
    (hφ' : ∀ e, φb e = ∑ x, φ' e x)
    (col' : ∀ e, κ e → C) (lo hi : E → ℝ) (sq : (∀ e, κ e) → D → Arrow C)
    (Ξ : (∀ e, κ e) → ∀ e, Diagram (boundary (bandRow (G.bandColour L p X dir up col e)))
      (boundary FreeMonoidalCategory.unit))
    (hΞ : ∀ k e, (Ξ k e).presentedVal hθ (hband e) hunit =
      (rowEval _).hom ≫ φ' e (k e) ≫ (rowEval _).inv)
    (hΞfig : ∀ k e,
      Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id ((Ξ k e).figure.map ((Bd e).bendBox G e)) =
        Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id
          ((⨆ i, curveFigureOn (Icc (19 / 512) (10 / 256)) (G.lanePoint e (G.bandU L p e i))
              (G.laneFraming e (G.bandU L p e i))
              (outward (G.bandColour L p X dir up col e i).2)
              (G.bandColour L p X dir up col e i).1) ⊔
            (⨆ i, curveFigureOn (Icc (246 / 256) (493 / 512)) (G.lanePoint e (G.bandU L p e i))
              (G.laneFraming e (G.bandU L p e i))
              (outward (G.bandColour L p X dir up col e i).2)
              (G.bandColour L p X dir up col e i).1) ⊔
            curveFigureOn (Icc (11 / 256) (245 / 256)) (G.corePoint e) (G.coreFraming e)
              (outward (up e)) (col' e (k e)) ⊔
            (∅, {(unitSquare.domRestrict fun q =>
                  G.bandMap e (bandSquare false (lo e) (hi e) q), sq k (G.endDart e false)),
                (unitSquare.domRestrict fun q =>
                  G.bandMap e (bandSquare true (lo e) (hi e) q), sq k (G.endDart e true))})))
    -- the contents
    {Q : V → BoxProfile}
    (hQ : ∀ v, (Q v).across (1 / 4) = -1 ∧ (Q v).across (5 / 8) = 0 ∧ (Q v).across (7 / 8) = 1)
    (ψ : ∀ (k : ∀ e, κ e) v, 𝟙_ C ⟶ G.coupColour up (fun e => col' e (k e)) v)
    (Λ : ∀ (k : ∀ e, κ e) v, Diagram
      (boundary (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)))
      (boundary (G.vertexRow up (fun e => col' e (k e)) v)))
    (hY : ∀ (k : ∀ e, κ e) v,
      (boundary (G.vertexRow up (fun e => col' e (k e)) v)).IsCentred)
    (hΛ : ∀ k v, (Λ k v).presentedVal hθ hunit (hY k v) =
      (rowEval FreeMonoidalCategory.unit).hom ≫
        (ψ k v ≫ eqToHom (G.obj_vertexRow up (fun e => col' e (k e)) v).symm) ≫
          (rowEval (G.vertexRow up (fun e => col' e (k e)) v)).inv)
    (hcontent : ∀ (k : ∀ e, κ e) v,
      Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id ((Λ k v).figure.map ((Q v).vertexBox G v)) =
        Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id ((Λ₁ v).figure.map ((K v).stackBox G v) ⊔
          ⨆ d : {d // Γ.vert d = v}, G.fusedEnd (lineEdge L p) (G.lineU L p)
            (G.lineDir L p dir up) (Sum.elim (fun _ => X) col) top lo hi up
            (fun e => col' e (k e)) (sq k) d.1))
    {W : Set (ℝ × ℝ × ℝ)} {T' : InManifold C spaceManifoldOrientation}
    (hT' : IsSpaceShape W T'
      (unionShape (G.stateShape hΓ up col φ) (G.movedRing L X dir p 1))) :
    f T' = ∑ k : ∀ e, κ e, f (G.couponGraph hΓ isSpaceChart_id (subset_univ _) up
      (fun e => col' e (k e)) (ψ k)) := by
  classical
  set vt := (Fintype.equivFin V).symm
  set et := (Fintype.equivFin E).symm
  obtain ⟨S₁, hS₁, hcore, hfig₁, hlines⟩ := G.exists_bandLanes L p K htop hK hKtop
    vt.surjective et.surjective X dir up col hBd
  let A : Fin (Fintype.card V) ⊕ Fin (Fintype.card E) → FreeMonoidalCategory (C × Bool) :=
    Sum.elim (fun _ => FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit)
      fun j => bandRow (G.bandColour L p X dir up col (et j))
  let A' : Fin (Fintype.card V) ⊕ Fin (Fintype.card E) → FreeMonoidalCategory (C × Bool) :=
    Sum.elim (fun j => G.topRow L p (vt j) X dir up col) fun _ => FreeMonoidalCategory.unit
  set σ := Sum.elim (fun j => (K (vt j)).stackBox G (vt j))
    fun j => (Bd (et j)).bendBox G (et j) with hσdef
  have hempty : boundary (FreeMonoidalCategory.unit.tensor FreeMonoidalCategory.unit :
      FreeMonoidalCategory (C × Bool)) = Boundary.empty := by
    simp [boundary, Boundary.tensor, Boundary.empty]
  have hS : IsOuter σ (fun j => boundary (A j)) (fun j => boundary (A' j)) S₁ := by
    convert hS₁ using 1
    · funext j
      rcases j with j | j
      · exact hempty
      · rfl
    · funext j
      rcases j with j | j <;> rfl
  have hboxes : ∀ (g : Fin (Fintype.card V) ⊕ Fin (Fintype.card E) → Figure C) (a : V → Figure C)
      (b : E → Figure C), (∀ j, g (Sum.inl j) = a (vt j)) → (∀ j, g (Sum.inr j) = b (et j)) →
      ⨆ j, g j = (⨆ v, a v) ⊔ ⨆ e, b e := fun g a b ha hb => by
    simp only [iSup_sum, ha, hb, vt.iSup_comp (g := a), et.iSup_comp (g := b)]
  have hσU : ∀ j, σ j '' Icc 0 1 ⊆ U := by
    rintro (j | j) _ ⟨x, -, rfl⟩
    · exact hU ((K _).stackBox_mem_core G _ x)
    · exact hU ((Bd _).range_bendBox_subset_core G _ (mem_range_self x))
  have het : ∀ e, et (Fintype.equivFin E e) = e := (Fintype.equivFin E).symm_apply_apply
  have hsum' : ∀ e e' (h : e = e'), φb e' = ∑ x : κ e, φ' e' (h ▸ x) := by
    rintro e _ rfl
    exact hφ' e
  have hchoice : ∀ (k : ∀ e, κ e) e e' (h : e = e'), k e' = h ▸ k e := by
    rintro k e _ rfl
    rfl
  refine hf.map_eq_sum_couponGraph hθ hU hΓ hQ
    (hσ := G.isBoxes_stackBendBox K Bd htop.2 hK vt.injective et.injective) (hS := hS)
    (hcore.trans hU) hσU (Sum.rec (fun _ => hc) fun j => hband (et j))
    (Sum.rec (fun j => hrow (vt j)) fun _ => hunit)
    (band := fun e => Sum.inr (Fintype.equivFin E e))
    (fun e e' h => (Fintype.equivFin E).injective (Sum.inr.inj h)) (K := κ)
    (Sum.rec (fun j => φ₀ (vt j)) fun j => φb (et j))
    (Sum.rec (fun j => Λ₀ (vt j)) fun j => Ξ₀ (et j))
    (Sum.rec (fun j => hΛ₀ (vt j)) fun j => hΞ₀ (et j)) ?_
    (fun e x => φ' (et (Fintype.equivFin E e)) ((het e).symm ▸ x)) ?_
    (fun k => Sum.rec (fun j => Λ₁ (vt j)) fun j => Ξ k (et j)) ?_ ?_
    up (fun k e => col' e (k e)) ψ Λ hunit hY hΛ fun k => ?_
  · rw [hT'.figure_eq, G.shapeFigure_union_movedRing_eq_lines hΓ up col φ X dir p
      ⟨htop.1, by linarith [htop.2]⟩]
    refine congrArg (Figure.image _ _) (Eq.trans ?_ (congrArg (_ ⊔ ·)
      (hboxes _ (fun v => G.lowLayer L p X dir up col φ v ⊔ G.crossLayer L p X dir up col v ⊔
        G.topLayer L top p X dir up col v)
        (fun e => ⨆ i, curveFigureOn (Icc (19 / 512) (493 / 512))
          (G.lanePoint e (G.bandU L p e i)) (G.laneFraming e (G.bandU L p e i))
          (outward (G.bandColour L p X dir up col e i).2) (G.bandColour L p X dir up col e i).1)
        (fun j => hfig₀ (vt j)) fun j => hΞ₀fig (et j)).symm))
    rw [← hlines, et.iSup_comp (g := fun e => ⨆ i, curveFigureOn (Icc (19 / 512) (493 / 512))
      (G.lanePoint e (G.bandU L p e i)) (G.laneFraming e (G.bandU L p e i))
      (outward (G.bandColour L p X dir up col e i).2) (G.bandColour L p X dir up col e i).1)]
    ac_rfl
  · exact fun e => hsum' e _ (het e).symm
  · intro k e
    exact (hΞ k _).trans (by rw [hchoice k e _ (het e).symm]; rfl)
  · rintro k (j | j) hj
    · exact hΛ₁ (vt j)
    · exact absurd (by simp [et]) (hj (et j))
  · refine Eq.trans (congrArg (Figure.image _ _) (congrArg (_ ⊔ ·) (hboxes _
      (fun v => (Λ₁ v).figure.map ((K v).stackBox G v))
      (fun e => (Ξ k e).figure.map ((Bd e).bendBox G e)) (fun _ => rfl) fun _ => rfl))) ?_
    rw [hfig₁]
    exact G.image_segments_sup_fused htop.2.le (fun e => (hΞfig k e).trans (by
      rw [ThickGraph.iSup_bandU X dir up col e fun u d c =>
          curveFigureOn (Icc (19 / 512) (10 / 256)) (G.lanePoint e u) (G.laneFraming e u)
            (outward d) c,
        ThickGraph.iSup_bandU X dir up col e fun u d c =>
          curveFigureOn (Icc (246 / 256) (493 / 512)) (G.lanePoint e u) (G.laneFraming e u)
            (outward d) c])) (hcontent k)

end LatticeConjectures.Skein
