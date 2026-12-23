import Canon.Lemmas.InfinityCat.PathFibreProductEdges
import Canon.Lemmas.InfinityCat.SquareBaseChange

/-!
# Universal points over strictly commutative squares

Let a point of the fibre product by paths come from a strict square whose corner is, up to
invertible arrows, the cobase `S` of a pushout square, and let some arrow over the composite to
`A` be universal.  Then the pushout carries a point whose arrow in `X` is universal, and an edge
to the given point over the map out of the pushout.

## Main results

* `InfinityCat.pathFibreProduct.exists_universal_point`: the point over a pushout square.
* `InfinityCat.IsSquarePoint.exists_universal_edge`: the point and the edge.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet

noncomputable section

namespace InfinityCat

variable {D : Type u} [SmallCategory D] {B : SSet.{u}} {X U V : Over B} {f : X ⟶ V} {g : U ⟶ V}
  {Θ : nerve D ⟶ B}

/-- **The point over a pushout square** whose arrow in `X` is universal. -/
theorem pathFibreProduct.exists_universal_point [Quasicategory B] (hX : leftFibrations X.hom)
    (hU : leftFibrations U.hom) (hV : leftFibrations V.hom) {P S C R : D} {ι : P ⟶ S} {γ : P ⟶ C}
    {σ : S ⟶ R} {j : C ⟶ R} (u : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ B)
    (hι : u.app _ (unitSquareTriangle 1 0).simplex =
      Θ.app (op ⦋2⦌) (ComposableArrows.mk₂ ι σ))
    (hγ : u.app _ (unitSquareTriangle 0 1).simplex =
      Θ.app (op ⦋2⦌) (ComposableArrows.mk₂ γ j))
    (hu : IsPushoutSquare ((unitSquareTriangle 0 1).map u) ((unitSquareTriangle 1 0).map u))
    {v : V.left _⦋0⦌} {xS : X.left _⦋0⦌} {ES : Edge v (f.left.app _ xS)}
    (hES : IsOverArrow Θ V.hom ι ES) (huniv : IsUniversalArrow f.left ES) {w : U.left _⦋0⦌}
    (hw : U.hom.app _ w = Θ.app (op ⦋0⦌) (ComposableArrows.mk₀ C))
    {c : Edge v (g.left.app _ w)} (hc : IsOverArrow Θ V.hom γ c) :
    ∃ (z : (pathFibreProduct f g).left _⦋0⦌)
      (bR : Edge w ((pathFibreProduct.snd f g).left.app _ z))
      (d : Edge (g.left.app _ w) (f.left.app _ ((pathFibreProduct.fst f g).left.app _ z))),
      (pathFibreProduct f g).hom.app _ z = Θ.app (op ⦋0⦌) (ComposableArrows.mk₀ R) ∧
      IsOverArrow Θ U.hom j bR ∧ IsUniversalArrow f.left d ∧
      IsOverComposite Θ V.hom j (𝟙 R) d (pathFibreProduct.vertexPath f g z) (mapEdge g bR) ∧
      IsCornerPoint f g Θ ι γ σ j ES c bR (pathFibreProduct.vertexPath f g z) := by
  have := DerivedGeometry.quasicategory_of_leftFibrations hV
  obtain ⟨xR, aR, d, M, haR, tM, td, hd⟩ := exists_universalArrow_of_pushoutSquare f Θ hX hV u hι
    hγ hu hES huniv hc
  obtain ⟨l', hl', hlq'⟩ := hU.exists_lift_edge w (Θ.app (op ⦋1⦌) (ComposableArrows.mk₁ j))
    ((δ_app_nerve (t := ComposableArrows.mk₀ C) (ComposableArrows.ext₀ rfl)).trans hw.symm)
  let bR : Edge w (U.left.δ 0 l') := Edge.mk l' hl' rfl
  have hbR : IsOverArrow Θ U.hom j bR := hlq'
  obtain ⟨N, tN⟩ := hV.exists_overComposite_comp hc
    (e₂ := mapEdge g bR) ((congrArg (fun ψ : U.left ⟶ B => ψ.app _ l') (Over.w g)).trans hlq')
  obtain ⟨path, tp⟩ := hV.exists_overComposite_left (Category.comp_id _) td.long tN.long
  have tz : IsOverComposite Θ V.hom j (𝟙 R) d path (mapEdge g bR) :=
    hV.overComposite_face₀ (Category.comp_id j) rfl td tN tp
  obtain ⟨z, hz, hzx, hzw, hzp⟩ := pathFibreProduct.exists_vertex_of_path (f := f) (g := g)
    haR.tgt hbR.tgt path tp.second
  subst hzx
  clear_value bR
  generalize U.left.δ 0 l' = w' at bR hbR N tN path tp tz hzw hzp
  subst hzw
  obtain rfl : pathFibreProduct.vertexPath f g z = path := Edge.ext hzp
  exact ⟨z, bR, d, hz, hbR, hd, tz, aR, M, N, haR, hbR, tM, tN, tp⟩

/-- **The pushout carries a universal point with an edge to the point over the square.** -/
theorem IsSquarePoint.exists_universal_edge [Quasicategory B] (hX : leftFibrations X.hom)
    (hU : leftFibrations U.hom) (hV : leftFibrations V.hom) {P S A A' C R L : D} {ι : P ⟶ S}
    {φ : S ⟶ A'} {ε' : P ⟶ A'} {pr : A' ⟶ A} {ε : P ⟶ A} {γ : P ⟶ C} {σ : S ⟶ R} {j : C ⟶ R}
    {α : A' ⟶ L} {β : C ⟶ L} {ρ : R ⟶ L} {s : A ⟶ P} (hs : s ≫ ε = 𝟙 A) (hε' : ι ≫ φ = ε')
    (hεpr : ε' ≫ pr = ε) (hj : ι ≫ σ = γ ≫ j) (hα : ε' ≫ α = γ ≫ β) (hσρ : σ ≫ ρ = φ ≫ α)
    (hjρ : j ≫ ρ = β) (hφ : B.IsInvertibleEdge (Θ.app (op ⦋1⦌) (ComposableArrows.mk₁ φ)))
    (hφpr : B.IsInvertibleEdge (Θ.app (op ⦋1⦌) (ComposableArrows.mk₁ (φ ≫ pr))))
    (u : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ B)
    (hι : u.app _ (unitSquareTriangle 1 0).simplex =
      Θ.app (op ⦋2⦌) (ComposableArrows.mk₂ ι σ))
    (hγ : u.app _ (unitSquareTriangle 0 1).simplex =
      Θ.app (op ⦋2⦌) (ComposableArrows.mk₂ γ j))
    (hu : IsPushoutSquare ((unitSquareTriangle 0 1).map u) ((unitSquareTriangle 1 0).map u))
    {v : V.left _⦋0⦌} {x₀ x : X.left _⦋0⦌} {w : U.left _⦋0⦌} {e₀ : Edge v (f.left.app _ x₀)}
    (he₀ : IsOverArrow Θ V.hom ε e₀) (huniv : IsUniversalArrow f.left e₀)
    {y : (pathFibreProduct f g).left _⦋0⦌}
    {b : Edge w ((pathFibreProduct.snd f g).left.app _ y)}
    (hy : IsSquarePoint f g Θ ε' pr α γ β (x := x) (w := w) v
      (pathFibreProduct.vertexPath f g y) b) :
    ∃ (c : Edge v (g.left.app _ w)) (z : (pathFibreProduct f g).left _⦋0⦌)
      (bR : Edge w ((pathFibreProduct.snd f g).left.app _ z))
      (d : Edge (g.left.app _ w) (f.left.app _ ((pathFibreProduct.fst f g).left.app _ z)))
      (e : Edge z y) (η : Edge ((pathFibreProduct.snd f g).left.app _ z)
        ((pathFibreProduct.snd f g).left.app _ y)),
      IsOverArrow Θ V.hom γ c ∧
      (pathFibreProduct f g).hom.app _ z = Θ.app (op ⦋0⦌) (ComposableArrows.mk₀ R) ∧
      IsOverArrow Θ U.hom j bR ∧ IsUniversalArrow f.left d ∧
      IsOverComposite Θ V.hom j (𝟙 R) d (pathFibreProduct.vertexPath f g z) (mapEdge g bR) ∧
      IsOverArrow Θ (pathFibreProduct f g).hom ρ e ∧
      (pathFibreProduct.snd f g).left.app _ e.edge = η.edge ∧
      IsOverComposite Θ U.hom j ρ bR η b := by
  have := DerivedGeometry.quasicategory_of_leftFibrations hX
  have := DerivedGeometry.quasicategory_of_leftFibrations hV
  obtain ⟨x'', a, E, e, c, ha, hEe, hy⟩ := hy.exists_corner
  have he : IsOverArrow Θ V.hom ε e := hεpr ▸ hEe.long
  have huniv' : IsUniversalArrow f.left e := IsUniversalArrow.of_isOverArrow f Θ hX hV hs he₀ he huniv
  -- the cells come with an edge to the corner
  obtain ⟨l, hl, hlq⟩ := hX.exists_edge_to_of_invertible x''
    (Θ.app (op ⦋1⦌) (ComposableArrows.mk₁ φ))
    ((δ_app_nerve (t := ComposableArrows.mk₀ A') (ComposableArrows.ext₀ rfl)).trans ha.src.symm) hφ
  let aS : Edge (X.left.δ 1 l) x'' := Edge.mk l rfl hl
  have haS : IsOverArrow Θ X.hom φ aS := hlq
  have haSV : IsOverArrow Θ V.hom φ (mapEdge f aS) :=
    (congrArg (fun ψ : X.left ⟶ B => ψ.app _ l) (Over.w f)).trans hlq
  obtain ⟨ES, tS⟩ := hV.exists_overComposite_right hφ hε' haSV hEe.first
  -- it is universal
  obtain ⟨m, tm⟩ := hX.exists_overComposite_comp haS ha
  obtain ⟨t⟩ : Nonempty (Edge.CompStruct ES (mapEdge f m) e) :=
    let ⟨t, _⟩ := hV.overComposite_face₂ rfl hε' tS hEe (tm.map (Over.w f)); ⟨t⟩
  have hm : X.left.IsInvertibleEdge m.edge :=
    hX.isInvertibleEdge_of_map (tm.long.symm ▸ hφpr)
  obtain ⟨I₀⟩ := hm
  let I : m.InvStruct := I₀.ofEq rfl
  have hES : IsUniversalArrow f.left ES := by
    have h₁ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t⟩
    have h₂ := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨I.homInvId.map f.left⟩
    rw [Edge.map_id] at h₂
    replace h₂ := h₂.trans (Truncated.HomotopyCategory.homMk_id _)
    have hi : IsIso (Truncated.HomotopyCategory.homMk I.inv.toTruncated) :=
      ⟨Truncated.HomotopyCategory.homMk m.toTruncated,
        ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨I.invHomId⟩).trans
          (Truncated.HomotopyCategory.homMk_id _),
        ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨I.homInvId⟩).trans
          (Truncated.HomotopyCategory.homMk_id _)⟩
    refine huniv'.of_homMk_eq I.inv ?_
    rw [← h₁, Category.assoc, h₂, Category.comp_id]
  -- the point over the pushout
  obtain ⟨a', M', N', -, hb, -, ty, -⟩ := id hy
  obtain ⟨z, bR, d, hz, hbR, hd, tz, hzc⟩ :=
    pathFibreProduct.exists_universal_point hX hU hV u hι hγ hu tS.first hES hb.src ty.first
  obtain ⟨e', η, he', hη, tη⟩ :=
    IsCornerPoint.exists_edge hX hU hV hε' hj hα ρ hσρ hjρ aS haS tS hzc hy
  exact ⟨c, z, bR, d, e', η, ty.first, hz, hbR, hd, tz, he', hη, tη⟩

end InfinityCat
