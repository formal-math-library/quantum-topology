/-
Framed tangles put into an embedded cube of the cylinder over the open square.
-/
import Canon.Lemmas.FurtherTheory.HomflySkein.PointTangles
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.StackRelation
import Canon.Lemmas.RibbonGraph.Surface.Locality.CubePicture

/-!
# Framed tangles in an embedded cube

A local relation between framed tangles is applied inside a larger framed tangle: the larger ones
agree outside an embedded cube, and inside it they are the framed tangles of the relation.  The cube
may lie anywhere and need not be upright.

## Main definitions

* `FurtherTheory.HomflySkein.IsInserted`: framed tangles that agree outside an embedded cube and
  are given framed tangles inside it.

## Main statements

* `FurtherTheory.HomflySkein.IsInserted.comp_left`: one framed tangle may be put below all of them.
* `FurtherTheory.HomflySkein.IsInserted.comp_right`: one framed tangle may be put above all of them.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB TangleB
open scoped ContDiff Manifold

noncomputable section

namespace FurtherTheory.HomflySkein

attribute [local instance] DefectTQFT.PointCategory.rightRigid

variable {A A' B B' : Boundary Strand} {n : ℕ}

/-- Diagrams whose figures are one figure `O` and the images under an injective map of figures
pictured in a cube are pictured in the moved cube, if `O` has there only points of these images. -/
theorem isCubePicture_of_union {ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ} {F : Fin n → Figure Strand}
    {S : Fin n → SurfaceFigure (ℝ × ℝ) Strand}
    (hε : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ε)
    (hin : ∀ i, (S i).inside (ε '' Icc 0 1) = (F i).push ε)
    (hout : ∀ i j, (S i).outside (ε '' Icc 0 1) = (S j).outside (ε '' Icc 0 1))
    {Θ : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ}
    (hΘ : MDifferentiable (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Θ)
    (hinj : Function.Injective Θ) (hcube : IsSurfaceCube openSquareOpens (Θ ∘ ε))
    (O : SurfaceFigure (ℝ × ℝ) Strand) {T : Fin n → Diagram A B}
    (hT : ∀ i, (T i).toSurface.figure = O ⊔ (S i).mapSpace Θ)
    (hO : ∀ i, (∀ z ∈ O.1, z.1 ∈ Θ '' (ε '' Icc 0 1) → z ∈ ((S i).mapSpace Θ).1) ∧
      ∀ w ∈ O.2, Disjoint (range w.1) (Θ '' (ε '' Icc 0 1))) :
    SurfaceDiagram.IsCubePicture (Θ ∘ ε) F fun i => (T i).toSurface where
  cube := hcube
  inside_eq i := by
    rw [image_comp, ← Figure.mapSpace_push hε hΘ, ← hin, ← SurfaceFigure.inside_mapSpace hinj, hT]
    refine Prod.ext (Set.ext fun z => ⟨?_, fun h => ⟨Or.inr h.1, h.2⟩⟩)
      (Set.ext fun w => ⟨?_, fun h => ⟨Or.inr h.1, h.2⟩⟩)
    · rintro ⟨hz | hz, hK⟩
      exacts [⟨(hO i).1 z hz hK, hK⟩, ⟨hz, hK⟩]
    · rintro ⟨hw | hw, hK⟩
      exacts [absurd hK (not_nonempty_iff_eq_empty.2 ((hO i).2 w hw).inter_eq), ⟨hw, hK⟩]
  outside_eq i j := by
    have key : ∀ i, (T i).toSurface.figure.outside (Θ '' (ε '' Icc 0 1)) =
        O.outside (Θ '' (ε '' Icc 0 1)) ⊔ ((S i).outside (ε '' Icc 0 1)).mapSpace Θ := fun i => by
      rw [hT, ← SurfaceFigure.outside_mapSpace hinj]
      refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
      · rintro ⟨hz | hz, hK⟩
        exacts [Or.inl ⟨hz, hK⟩, Or.inr ⟨hz, hK⟩]
      · rintro (h | h)
        exacts [⟨Or.inl h.1, h.2⟩, ⟨Or.inr h.1, h.2⟩]
      · rintro ⟨hw | hw, hK⟩
        exacts [Or.inl ⟨hw, hK⟩, Or.inr ⟨hw, hK⟩]
      · rintro (h | h)
        exacts [⟨Or.inl h.1, h.2⟩, ⟨Or.inr h.1, h.2⟩]
    rw [image_comp, key, key, hout i j]

/-- The framed tangles `T i` between two framed point sets agree outside an embedded cube, and
inside it they are the framed tangles `t i`. -/
def IsInserted {u w : List Bool} (t : Fin n → (FT.of u ⟶ FT.of w))
    (T : Fin n → PointTangle A B) : Prop :=
  ∃ (D : Fin n → Diagram A B) (h : ∀ i, (D i).graph.coupons = 0),
    (fun i => PointTangle.mk (D i) (h i)) = T ∧
    ∃ (ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ) (X Y : Boundary Strand) (E : Fin n → Diagram X Y),
      X.IsCentred ∧ Y.IsCentred ∧ (∀ i, IsDrawing (t i) (E i)) ∧
        SurfaceDiagram.IsCubePicture ε (fun i => (E i).figure) fun i => (D i).toSurface

variable {u w : List Bool} {t : Fin n → (FT.of u ⟶ FT.of w)} {T : Fin n → PointTangle A B}

/-- The retraction to a half of the heights is differentiable. -/
theorem mdifferentiable_surfaceSqueeze (b : Bool) :
    MDifferentiable (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
      (surfaceSqueeze (M := ℝ × ℝ) b) :=
  (contMDiff_fst.prodMk (((contDiff_const.add contDiff_id).div_const 2).contMDiff.comp
    contMDiff_snd) : ContMDiff _ _ 1 _).mdifferentiable one_ne_zero

/-- A framed tangle below framed tangles that agree outside a cube. -/
theorem IsInserted.comp_left (h : IsInserted t T) (a : PointTangle A' A) :
    IsInserted t fun i => a.comp (T i) := by
  obtain ⟨D, h0, rfl, ε, X, Y, E, hX, hY, ht, hD⟩ := h
  obtain ⟨F, hF, rfl⟩ := PointTangle.exists_mk a
  choose S hS using fun i => F.exists_isStack (D i)
  have hS' := fun i => (Diagram.isStack_toSurface_iff F (D i) (S i)).2 (hS i)
  refine ⟨S, fun i => (hS i).coupons_eq_zero hF (h0 i),
    funext fun i => (PointTangle.mk_comp_mk (hS i) hF (h0 i)).symm, surfaceSqueeze true ∘ ε,
    X, Y, E, hX, hY, ht, isCubePicture_of_union (hD.cube.contMDiff.mdifferentiable (by simp))
      hD.inside_eq hD.outside_eq (mdifferentiable_surfaceSqueeze true)
      (surfaceSqueeze_injective true) (hD.cube.squeeze true)
      (F.toSurface.figure.mapSpace (surfaceSqueeze false))
      (fun i => Prod.ext (hS' i).1 (hS' i).2) fun i => ?_⟩
  refine SurfaceDiagram.mem_mapSpace_squeeze_of_mem true F.toSurface (D i).toSurface rfl rfl ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (hD.cube.2.2.2 x hx).2.1

/-- A framed tangle above framed tangles that agree outside a cube. -/
theorem IsInserted.comp_right (h : IsInserted t T) (b : PointTangle B B') :
    IsInserted t fun i => (T i).comp b := by
  obtain ⟨D, h0, rfl, ε, X, Y, E, hX, hY, ht, hD⟩ := h
  obtain ⟨G, hG, rfl⟩ := PointTangle.exists_mk b
  choose S hS using fun i => (D i).exists_isStack G
  have hS' := fun i => (Diagram.isStack_toSurface_iff (D i) G (S i)).2 (hS i)
  refine ⟨S, fun i => (hS i).coupons_eq_zero (h0 i) hG,
    funext fun i => (PointTangle.mk_comp_mk (hS i) (h0 i) hG).symm, surfaceSqueeze false ∘ ε,
    X, Y, E, hX, hY, ht, isCubePicture_of_union (hD.cube.contMDiff.mdifferentiable (by simp))
      hD.inside_eq hD.outside_eq (mdifferentiable_surfaceSqueeze false)
      (surfaceSqueeze_injective false) (hD.cube.squeeze false)
      (G.toSurface.figure.mapSpace (surfaceSqueeze true))
      (fun i => Prod.ext ((hS' i).1.trans (union_comm _ _)) ((hS' i).2.trans (union_comm _ _)))
      fun i => ?_⟩
  refine SurfaceDiagram.mem_mapSpace_squeeze_of_mem false G.toSurface (D i).toSurface rfl rfl ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (hD.cube.2.2.2 x hx).2.1

end FurtherTheory.HomflySkein

end
