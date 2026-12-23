import Canon.Lemmas.InfinityCat.StrictSquarePoints

/-!
# Edges between points over strict squares

Points of the fibre product by paths that come from strict squares out of one corner are joined
by an edge over every map of the squares.

## Main results

* `InfinityCat.IsCornerPoint`: the triangles of a point out of a given corner.
* `InfinityCat.pathFibreProduct.exists_edge_of_square`: edges of the fibre product by paths.
* `InfinityCat.IsCornerPoint.exists_edge`: the comparison.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet

namespace SSet

variable {Y : SSet.{u}}

/-- The segment of a point is invertible. -/
theorem snd_pointSegment : snd (Δ[0] : SSet.{u}) Δ[1] ≫ pointSegment = 𝟙 _ :=
  CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)

/-- The triangle of a point is invertible. -/
theorem snd_pointTriangle : snd (Δ[0] : SSet.{u}) Δ[2] ≫ pointTriangle = 𝟙 _ :=
  CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)

/-- Maps out of the segment of a point are determined on it. -/
theorem hom_ext_pointSegment {φ ψ : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ Y}
    (h : pointSegment ≫ φ = pointSegment ≫ ψ) : φ = ψ := by
  simpa only [← Category.assoc, snd_pointSegment, Category.id_comp] using
    congrArg (snd (Δ[0] : SSet.{u}) Δ[1] ≫ ·) h

/-- Maps out of the triangle of a point are determined on it. -/
theorem hom_ext_pointTriangle {φ ψ : (Δ[0] : SSet.{u}) ⊗ Δ[2] ⟶ Y}
    (h : pointTriangle ≫ φ = pointTriangle ≫ ψ) : φ = ψ := by
  simpa only [← Category.assoc, snd_pointTriangle, Category.id_comp] using
    congrArg (snd (Δ[0] : SSet.{u}) Δ[2] ≫ ·) h

/-- The start of the segment of a point. -/
theorem δ_one_pointSegment :
    stdSimplex.δ 1 ≫ pointSegment.{u} = (ι₀ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]) := by
  refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  simp [stdSimplex.δ_one_eq_const]

/-- The end of the segment of a point. -/
theorem δ_zero_pointSegment :
    stdSimplex.δ 0 ≫ pointSegment.{u} = (ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]) := by
  refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  simp [stdSimplex.δ_zero_eq_const]

end SSet

namespace InfinityCat

variable {D : Type u} [SmallCategory D] {B : SSet.{u}} {X U V : Over B} (f : X ⟶ V) (g : U ⟶ V)
  (Θ : nerve D ⟶ B)

namespace pathFibreProduct

/-- **A square of paths over an arrow is an edge of the fibre product by paths.** -/
theorem exists_edge_of_square {R L : D} {ρ : R ⟶ L} {z y : (pathFibreProduct f g).left _⦋0⦌}
    (ξ : Edge ((fst f g).left.app _ z) ((fst f g).left.app _ y))
    (η : Edge ((snd f g).left.app _ z) ((snd f g).left.app _ y))
    {d : Edge (f.left.app _ ((fst f g).left.app _ z)) (g.left.app _ ((snd f g).left.app _ y))}
    (hξ : IsOverArrow Θ X.hom ρ ξ) (hη : IsOverArrow Θ U.hom ρ η)
    (hl : IsOverComposite Θ V.hom ρ (𝟙 L) (mapEdge f ξ) (vertexPath f g y) d)
    (hu : IsOverComposite Θ V.hom (𝟙 R) ρ (vertexPath f g z) (mapEdge g η) d) :
    ∃ e : Edge z y, (pathFibreProduct f g).hom.app _ e.edge =
        Θ.app (op ⦋1⦌) (ComposableArrows.mk₁ ρ) ∧
      (fst f g).left.app _ e.edge = ξ.edge ∧ (snd f g).left.app _ e.edge = η.edge := by
  obtain ⟨tl, htl⟩ := hl
  obtain ⟨tu, htu⟩ := hu
  let b : (Δ[1] : SSet.{u}) ⟶ B := SSet.yonedaEquiv.symm (Θ.app (op ⦋1⦌) (ComposableArrows.mk₁ ρ))
  let T : ∀ (_ : V.left _⦋2⦌), (Δ[0] : SSet.{u}) ⊗ Δ[2] ⟶ V.left := fun t =>
    CartesianMonoidalCategory.snd _ _ ≫ SSet.yonedaEquiv.symm t
  have hT : ∀ t, pointTriangle ≫ T t = SSet.yonedaEquiv.symm t := fun t => by simp [T]
  obtain ⟨Q, hQl, hQu⟩ := InfinityCat.exists_square (T tl.simplex) (T tu.simplex) (by
    refine SSet.hom_ext_pointSegment ?_
    simp only [T, whiskerLeft_snd_assoc, lift_snd_assoc, Category.id_comp,
      stdSimplex.δ_comp_yonedaEquiv_symm, tl.d₁, tu.d₁])
  have side : ∀ (i : Fin 3) (t : V.left _⦋2⦌) (φ : (Δ[0] : SSet.{u}) ⊗ Δ[2] ⟶ _) (_ : φ ≫ Q = T t),
      stdSimplex.δ i ≫ pointTriangle ≫ φ ≫ Q = SSet.yonedaEquiv.symm (V.left.δ i t) := fun i t φ h => by
    rw [h, hT, stdSimplex.δ_comp_yonedaEquiv_symm]
  have hQ₀ : pointSegment ≫ ι₀ ≫ Q = SSet.yonedaEquiv.symm (mapEdge f ξ).edge := by
    rw [← tl.d₂, ← side 2 _ _ hQl, ← reassoc_of% δ_two_lowerTriangle]
  have hQ₁ : pointSegment ≫ ι₁ ≫ Q = SSet.yonedaEquiv.symm (mapEdge g η).edge := by
    rw [← tu.d₀, ← side 0 _ _ hQu, ← reassoc_of% δ_zero_upperTriangle]
  have hQz : pointSegment ≫ ι₀ ▷ Δ[1] ≫ Q = SSet.yonedaEquiv.symm (vertexPath f g z).edge := by
    rw [← tu.d₂, ← side 2 _ _ hQu, ← reassoc_of% δ_two_upperTriangle]
  have hQy : pointSegment ≫ ι₁ ▷ Δ[1] ≫ Q = SSet.yonedaEquiv.symm (vertexPath f g y).edge := by
    rw [← tl.d₀, ← side 0 _ _ hQl, ← reassoc_of% δ_zero_lowerTriangle]
  have hQb : Q ≫ V.hom =
      CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.snd _ _ ≫ b := by
    have deg := fun i : Fin 2 => SSet.yonedaEquiv_symm_naturality_left (X := B)
      (SimplexCategory.σ i) (Θ.app (op ⦋1⦌) (ComposableArrows.mk₁ ρ))
    refine InfinityCat.square_hom_ext ?_ ?_ <;> refine SSet.hom_ext_pointTriangle ?_
    · rw [reassoc_of% hQl, reassoc_of% hT, SSet.yonedaEquiv_symm_comp, htl,
        ← σ_app_nerve (σ₁_mk₁ ρ)]
      refine Eq.trans (Eq.symm (deg 1)) ?_
      simp [lowerTriangle, b]
    · rw [reassoc_of% hQu, reassoc_of% hT, SSet.yonedaEquiv_symm_comp, htu,
        ← σ_app_nerve (σ₀_mk₁ ρ)]
      refine Eq.trans (Eq.symm (deg 0)) ?_
      simp [upperTriangle, b]
  let H : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ V.left := pointSegment ▷ Δ[1] ≫ Q
  obtain ⟨e, he, he₁, he₂, hep⟩ := exists_lift_of_path f g (SSet.yonedaEquiv.symm ξ.edge)
    (SSet.yonedaEquiv.symm η.edge) (l := b)
    (by rw [SSet.yonedaEquiv_symm_comp, hξ]) (by rw [SSet.yonedaEquiv_symm_comp, hη]) H
    (by rw [ι₀_comp_assoc, hQ₀, SSet.yonedaEquiv_symm_comp]; rfl)
    (by rw [ι₁_comp_assoc, hQ₁, SSet.yonedaEquiv_symm_comp]; rfl)
    (by
      rw [Category.assoc, hQb, whiskerRight_fst_assoc]
      simp)
  have ends : ∀ (i : Fin 2) (p : (pathFibreProduct f g).left _⦋0⦌),
      X.left.δ i ξ.edge = (fst f g).left.app _ p → U.left.δ i η.edge = (snd f g).left.app _ p →
      pointSegment ≫ (stdSimplex.δ i ≫ pointSegment) ▷ Δ[1] ≫ Q =
        SSet.yonedaEquiv.symm (vertexPath f g p).edge →
      (pathFibreProduct f g).left.δ i (SSet.yonedaEquiv e) = p := fun i p h₁ h₂ h₃ => by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    refine (Equiv.eq_symm_apply _).1 (hom_ext ?_ ?_ ?_)
    · rw [Category.assoc, he₁, stdSimplex.δ_comp_yonedaEquiv_symm, h₁, SSet.yonedaEquiv_symm_comp]
    · rw [Category.assoc, he₂, stdSimplex.δ_comp_yonedaEquiv_symm, h₂, SSet.yonedaEquiv_symm_comp]
    · refine SSet.hom_ext_pointSegment ?_
      rw [comp_whiskerRight_assoc, hep]
      refine ((congrArg (pointSegment ≫ ·) (comp_whiskerRight_assoc _ _ _ Q).symm).trans h₃).trans ?_
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      simp only [vertexPath, componentEdge, homotopyEdge]
      refine congrArg ((homotopy f g).app (op ⦋1⦌)) (Prod.ext ?_ rfl)
      exact congrArg (fun ψ => (pathFibreProduct f g).left.map ψ p)
        (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
  refine ⟨Edge.mk (SSet.yonedaEquiv e)
    (ends 1 z ξ.src_eq η.src_eq (by rw [δ_one_pointSegment, hQz]))
    (ends 0 y ξ.tgt_eq η.tgt_eq (by rw [δ_zero_pointSegment, hQy])), ?_, ?_, ?_⟩
  · show (pathFibreProduct f g).hom.app _ (SSet.yonedaEquiv e) = _
    rw [← SSet.yonedaEquiv_comp, he, Equiv.apply_symm_apply]
  · show (fst f g).left.app _ (SSet.yonedaEquiv e) = _
    rw [← SSet.yonedaEquiv_comp, he₁, Equiv.apply_symm_apply]
  · show (snd f g).left.app _ (SSet.yonedaEquiv e) = _
    rw [← SSet.yonedaEquiv_comp, he₂, Equiv.apply_symm_apply]

end pathFibreProduct

/-- The triangles of a point over a square out of a corner given by an edge to the image of its
point of `X` and one to the image of its point of `U`. -/
def IsCornerPoint {P A' C L : D} (ε : P ⟶ A') (γ : P ⟶ C) (α : A' ⟶ L) (β : C ⟶ L)
    {x'' x' : X.left _⦋0⦌} {w w' : U.left _⦋0⦌} {v : V.left _⦋0⦌}
    (E : Edge v (f.left.app _ x'')) (c : Edge v (g.left.app _ w)) (b : Edge w w')
    (path : Edge (f.left.app _ x') (g.left.app _ w')) : Prop :=
  ∃ (a' : Edge x'' x') (M : Edge v (f.left.app _ x')) (N : Edge v (g.left.app _ w')),
    IsOverArrow Θ X.hom α a' ∧ IsOverArrow Θ U.hom β b ∧
    IsOverComposite Θ V.hom ε α E (mapEdge f a') M ∧
    IsOverComposite Θ V.hom γ β c (mapEdge g b) N ∧
    IsOverComposite Θ V.hom (γ ≫ β) (𝟙 L) M path N

variable {f g Θ}

/-- A point over a square comes out of a corner over an invertible arrow to its point of `X`. -/
theorem IsSquarePoint.exists_corner {P A' A C L : D} {ε : P ⟶ A'} {pr : A' ⟶ A} {α : A' ⟶ L}
    {γ : P ⟶ C} {β : C ⟶ L} {x x' : X.left _⦋0⦌} {w w' : U.left _⦋0⦌} {v : V.left _⦋0⦌}
    {path : Edge (f.left.app _ x') (g.left.app _ w')} {b : Edge w w'}
    (h : IsSquarePoint f g Θ ε pr α γ β (x := x) (w := w) v path b) :
    ∃ (x'' : X.left _⦋0⦌) (a : Edge x'' x) (E : Edge v (f.left.app _ x''))
      (e : Edge v (f.left.app _ x)) (c : Edge v (g.left.app _ w)),
      IsOverArrow Θ X.hom pr a ∧ IsOverComposite Θ V.hom ε pr E (mapEdge f a) e ∧
        IsCornerPoint f g Θ ε γ α β E c b path := by
  obtain ⟨x'', a, a', E, e, M, c, N, ha, ha', hb, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨x'', a, E, e, c, ha, h₁, a', M, N, ha', hb, h₂, h₃, h₄⟩

/-- **Points out of a corner are joined over every map of their squares.** -/
theorem IsCornerPoint.exists_edge (hX : leftFibrations X.hom) (hU : leftFibrations U.hom)
    (hV : leftFibrations V.hom) {P S A' C R L : D} {ι : P ⟶ S} {φ : S ⟶ A'} {ε : P ⟶ A'}
    {σ : S ⟶ R} {j : C ⟶ R} {γ : P ⟶ C} {α : A' ⟶ L} {β : C ⟶ L} (hε : ι ≫ φ = ε)
    (hj : ι ≫ σ = γ ≫ j) (hα : ε ≫ α = γ ≫ β) (ρ : R ⟶ L) (hσρ : σ ≫ ρ = φ ≫ α)
    (hjρ : j ≫ ρ = β) {xS x'' : X.left _⦋0⦌} {w : U.left _⦋0⦌} {v : V.left _⦋0⦌}
    {ES : Edge v (f.left.app _ xS)} {E : Edge v (f.left.app _ x'')} {c : Edge v (g.left.app _ w)}
    (aS : Edge xS x'') (haS : IsOverArrow Θ X.hom φ aS)
    (hS : IsOverComposite Θ V.hom ι φ ES (mapEdge f aS) E)
    {z y : (pathFibreProduct f g).left _⦋0⦌}
    {bR : Edge w ((pathFibreProduct.snd f g).left.app _ z)}
    {b : Edge w ((pathFibreProduct.snd f g).left.app _ y)}
    (hz : IsCornerPoint f g Θ ι γ σ j ES c bR (pathFibreProduct.vertexPath f g z))
    (hy : IsCornerPoint f g Θ ε γ α β E c b (pathFibreProduct.vertexPath f g y)) :
    ∃ (e : Edge z y) (η : Edge ((pathFibreProduct.snd f g).left.app _ z)
        ((pathFibreProduct.snd f g).left.app _ y)),
      (pathFibreProduct f g).hom.app _ e.edge = Θ.app (op ⦋1⦌) (ComposableArrows.mk₁ ρ) ∧
        (pathFibreProduct.snd f g).left.app _ e.edge = η.edge ∧
        IsOverComposite Θ U.hom j ρ bR η b := by
  obtain ⟨aR, MR, NR, haR, hbR, z₂, z₃, z₄⟩ := hz
  obtain ⟨a', M, N, ha', hb, y₂, y₃, y₄⟩ := hy
  have hφα : ι ≫ φ ≫ α = γ ≫ β := by rw [← Category.assoc, hε, hα]
  obtain ⟨m, tm⟩ := hX.exists_overComposite_comp haS ha'
  have tSy : IsOverComposite Θ V.hom ι (φ ≫ α) ES (mapEdge f m) M :=
    hV.overComposite_face₂ rfl hε hS y₂ (tm.map (Over.w f))
  obtain ⟨ξ, tξ⟩ := hX.exists_overComposite_left hσρ haR tm.long
  obtain ⟨η, tη⟩ := hU.exists_overComposite_left hjρ hbR hb
  have tξV : IsOverComposite Θ V.hom (γ ≫ j) ρ MR (mapEdge f ξ) M :=
    hV.overComposite_face₁ hσρ hj z₂ tSy (tξ.map (Over.w f))
  have tηV : IsOverComposite Θ V.hom (γ ≫ j) ρ NR (mapEdge g η) N :=
    hV.overComposite_face₁ hjρ rfl z₃ y₃ (tη.map (Over.w g))
  obtain ⟨d, td⟩ := hV.exists_overComposite_comp (tξ.map (Over.w f)).second y₄.second
  have hfg : (γ ≫ j) ≫ ρ = γ ≫ β := by rw [Category.assoc, hjρ]
  have tD : IsOverComposite Θ V.hom (γ ≫ j) ρ MR d N :=
    hV.overComposite_face₂ (Category.comp_id ρ) hfg tξV y₄ td
  have tu : IsOverComposite Θ V.hom (𝟙 R) ρ (pathFibreProduct.vertexPath f g z) (mapEdge g η) d :=
    hV.overComposite_face₀ (Category.id_comp ρ) (Category.comp_id _) z₄ tD tηV
  obtain ⟨e, he, -, he₂⟩ :=
    pathFibreProduct.exists_edge_of_square f g Θ ξ η tξ.second tη.second td tu
  exact ⟨e, η, he, he₂, tη⟩

end InfinityCat
