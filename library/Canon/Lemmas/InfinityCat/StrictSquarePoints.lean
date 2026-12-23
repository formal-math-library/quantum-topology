import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.NervePrism
import Canon.Lemmas.InfinityCat.PathFibreProductComparison
import Canon.Lemmas.InfinityCat.StrictTransport
import Canon.Lemmas.InfinityCat.StrictTriangles
import Canon.Lemmas.InfinityCat.TriangleLift

/-!
# Points of a fibre product by paths over strictly commutative squares

Over a strictly commutative square `ε' ≫ α = γ ≫ β` from `P` to `L`, whose corner `A'` carries an
invertible arrow `pr` to `A` with a section `s`, points of `X`, `V` and `U` over `A`, `P` and `C`
that agree in `V` give a point over `L` of the fibre product by paths of `f : X ⟶ V` and
`g : U ⟶ V`.  Its path is the one that the square gives: at each object of the index four
triangles of `V` over strict composites determine it.

## Main results

* `InfinityCat.IsSquarePoint`: the triangles.
* `InfinityCat.exists_squarePoints`: the natural family of points.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet

namespace SSet

variable {K Y B : SSet.{u}} {q : Y ⟶ B}

/-- A transport has a lift with exact ends. -/
theorem TransportsTo.exists_lift (hq : leftFibrations q) {η : K ⊗ Δ[1] ⟶ B} {z z' : K ⟶ Y}
    (h : TransportsTo q η z z') :
    ∃ H : K ⊗ Δ[1] ⟶ Y, ι₀ ≫ H = z ∧ ι₁ ≫ H = z' ∧ H ≫ q = η := by
  obtain ⟨H, h₀, hH, W, hW₀, hW₁, hW⟩ := h
  have e₁ : (K ◁ stdSimplex.δ 1) ≫ (K ◁ stdSimplex.σ 1) ≫ η = η := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, stdSimplex.δ_comp_σ_self' (by decide),
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have e₂ : (K ◁ stdSimplex.δ 2) ≫ (K ◁ stdSimplex.σ 1) ≫ η = η := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, stdSimplex.δ_comp_σ_succ' (by decide),
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have e₀ : (K ◁ stdSimplex.δ 0) ≫ (K ◁ stdSimplex.σ 1) ≫ η = fst _ _ ≫ ι₁ ≫ η := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← Category.assoc (fst _ _)]
    congr 1
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    rw [whiskerLeft_snd, Category.assoc, ι₁_snd, comp_const]
    apply congrArg (snd K _ ≫ ·) (SSet.yonedaEquiv.injective ?_) |>.trans (comp_const _ _)
    apply stdSimplex.objEquiv.injective
    ext i
    fin_cases i <;> rfl
  obtain ⟨L, hL, hL₂, hL₀⟩ := hq.exists_triangle_lift_one ((K ◁ stdSimplex.σ 1) ≫ η) H W
    (by rw [hH, e₂]) (by rw [hW, e₀]) hW₀.symm
  refine ⟨(K ◁ stdSimplex.δ 1) ≫ L, ?_, ?_, by rw [Category.assoc, hL, e₁]⟩
  · rw [← h₀, ← hL₂, ι₀_whiskerLeft_δ_triangleVertex_assoc,
      ι₀_whiskerLeft_δ_triangleVertex_assoc]
    rfl
  · rw [← hW₁, ← hL₀, ι₁_whiskerLeft_δ_triangleVertex_assoc,
      ι₁_whiskerLeft_δ_triangleVertex_assoc]
    rfl

/-- The simplices of a component of a face. -/
theorem δ_component (i : Fin 3) (L : K ⊗ Δ[2] ⟶ Y) (k : K _⦋0⦌) :
    Y.δ i (yonedaEquiv (lift (const k) (𝟙 Δ[2]) ≫ L)) =
      yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ (K ◁ stdSimplex.δ i) ≫ L) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, comp_lift, comp_const, Category.comp_id,
    ← Category.assoc (lift _ _), lift_whiskerLeft, Category.id_comp]

end SSet

namespace InfinityCat

variable {J D : Type u} [SmallCategory J] [SmallCategory D]

set_option backward.isDefEq.respectTransparency false in
/-- The component of a prism is a pair of components. -/
theorem component_nervePrism {F G H : J ⥤ D} (α : F ⟶ G) (β : G ⟶ H) (j : J) :
    yonedaEquiv (lift (const (nerveEquiv.symm j)) (𝟙 Δ[2]) ≫ nervePrism α β) =
      ComposableArrows.mk₂ (α.app j) (β.app j) := by
  refine ComposableArrows.ext₂ rfl rfl rfl ?_ ?_
  · change (prismFunctor α β).map (X := ((0 : Fin 3), j)) (Y := ((1 : Fin 3), j))
      (homOfLE (show (0 : Fin 3) ≤ 1 by decide), 𝟙 j) = 𝟙 _ ≫ α.app j ≫ 𝟙 _
    simp [prismFunctor]
  · change (prismFunctor α β).map (X := ((1 : Fin 3), j)) (Y := ((2 : Fin 3), j))
      (homOfLE (show (1 : Fin 3) ≤ 2 by decide), 𝟙 j) = 𝟙 _ ≫ β.app j ≫ 𝟙 _
    simp [prismFunctor, ComposableArrows.Precomp.map]

variable {B : SSet.{u}}

/-- An edge of the components of a family over a transformation is over its component. -/
theorem isOverArrow_componentEdge {Y : SSet.{u}} {q : Y ⟶ B} (Θ : nerve D ⟶ B) {F G : J ⥤ D}
    {α : F ⟶ G} {H : nerve J ⊗ Δ[1] ⟶ Y} {a b : nerve J ⟶ Y} (ha : ι₀ ≫ H = a)
    (hb : ι₁ ≫ H = b) (hH : H ≫ q = nerveHomotopy α ≫ Θ) (j : J) :
    IsOverArrow Θ q (α.app j) (componentEdge H ha hb (nerveEquiv.symm j)) := by
  show q.app _ (yonedaEquiv (lift (const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫ H)) = _
  rw [← yonedaEquiv_comp, Category.assoc, hH, ← Category.assoc, yonedaEquiv_comp,
    component_nerveHomotopy]

/-- Components of a family of triangles over a prism are over the composite of components. -/
theorem isOverComposite_component {Y : SSet.{u}} {q : Y ⟶ B} (Θ : nerve D ⟶ B) {F G G' : J ⥤ D}
    {α : F ⟶ G} {β : G ⟶ G'} {L : nerve J ⊗ Δ[2] ⟶ Y} {a b c : nerve J ⟶ Y}
    {H₂ H₀ H₁ : nerve J ⊗ Δ[1] ⟶ Y} (hL : L ≫ q = nervePrism α β ≫ Θ)
    (h₂ : (nerve J ◁ stdSimplex.δ 2) ≫ L = H₂) (h₀ : (nerve J ◁ stdSimplex.δ 0) ≫ L = H₀)
    (h₁ : (nerve J ◁ stdSimplex.δ 1) ≫ L = H₁) {ha₂ : ι₀ ≫ H₂ = a} {hb₂ : ι₁ ≫ H₂ = b}
    {hb₀ : ι₀ ≫ H₀ = b} {hc₀ : ι₁ ≫ H₀ = c} {ha₁ : ι₀ ≫ H₁ = a} {hc₁ : ι₁ ≫ H₁ = c} (j : J) :
    IsOverComposite Θ q (α.app j) (β.app j) (componentEdge H₂ ha₂ hb₂ (nerveEquiv.symm j))
      (componentEdge H₀ hb₀ hc₀ (nerveEquiv.symm j))
      (componentEdge H₁ ha₁ hc₁ (nerveEquiv.symm j)) := by
  refine ⟨Edge.CompStruct.mk (yonedaEquiv (lift (const (nerveEquiv.symm j)) (𝟙 Δ[2]) ≫ L))
    ((δ_component 2 L _).trans (by rw [h₂]; rfl)) ((δ_component 0 L _).trans (by rw [h₀]; rfl))
    ((δ_component 1 L _).trans (by rw [h₁]; rfl)), ?_⟩
  refine (yonedaEquiv_comp _ _).symm.trans ?_
  rw [Category.assoc, hL, ← Category.assoc, yonedaEquiv_comp, component_nervePrism]

/-- The image of a component is the component of the image. -/
theorem componentEdge_map {K Y Y' : SSet.{u}} {H : K ⊗ Δ[1] ⟶ Y} {a b : K ⟶ Y} (ha : ι₀ ≫ H = a)
    (hb : ι₁ ≫ H = b) (r : Y ⟶ Y') (k : K _⦋0⦌) :
    (componentEdge H ha hb k).map r = componentEdge (H ≫ r) (q₀ := a ≫ r) (q₁ := b ≫ r)
      (by rw [← Category.assoc, ha]) (by rw [← Category.assoc, hb]) k :=
  Edge.ext <| by
    simp [componentEdge, homotopyEdge]
    rfl

variable {X U V : Over B} (f : X ⟶ V) (g : U ⟶ V) (Θ : nerve D ⟶ B)

/-- The image of an edge in the target of a map over the base. -/
abbrev mapEdge {x y : X.left _⦋0⦌} (a : Edge x y) : Edge (f.left.app _ x) (f.left.app _ y) :=
  a.map f.left

/-- The data of a point of the fibre product by paths over a strictly commutative square: an
edge from the point of `V` and triangles over the two sides and over the path, along a given
edge to the point of `U`. -/
def IsSquarePoint {P A' A C L : D} (ε : P ⟶ A') (pr : A' ⟶ A) (α : A' ⟶ L) (γ : P ⟶ C)
    (β : C ⟶ L) {x x' : X.left _⦋0⦌} {w w' : U.left _⦋0⦌} (v : V.left _⦋0⦌)
    (path : Edge (f.left.app _ x') (g.left.app _ w')) (b : Edge w w') : Prop :=
  ∃ (x'' : X.left _⦋0⦌) (a : Edge x'' x) (a' : Edge x'' x')
    (E : Edge v (f.left.app _ x'')) (e : Edge v (f.left.app _ x)) (M : Edge v (f.left.app _ x'))
    (c : Edge v (g.left.app _ w)) (N : Edge v (g.left.app _ w')),
    IsOverArrow Θ X.hom pr a ∧ IsOverArrow Θ X.hom α a' ∧ IsOverArrow Θ U.hom β b ∧
    IsOverComposite Θ V.hom ε pr E (mapEdge f a) e ∧
    IsOverComposite Θ V.hom ε α E (mapEdge f a') M ∧
    IsOverComposite Θ V.hom γ β c (mapEdge g b) N ∧
    IsOverComposite Θ V.hom (γ ≫ β) (𝟙 L) M path N

/-- The path of a point of the fibre product by paths. -/
noncomputable def pathFibreProduct.vertexPath (y : (pathFibreProduct f g).left _⦋0⦌) :
    Edge (f.left.app _ ((pathFibreProduct.fst f g).left.app _ y))
      (g.left.app _ ((pathFibreProduct.snd f g).left.app _ y)) :=
  componentEdge (pathFibreProduct.homotopy f g)
    (q₀ := (pathFibreProduct.fst f g).left ≫ f.left)
    (q₁ := (pathFibreProduct.snd f g).left ≫ g.left)
    (pathFibreProduct.ι₀_homotopy f g) (pathFibreProduct.ι₁_homotopy f g) y

omit [SmallCategory J] [SmallCategory D] in
/-- The path of a member of a family is the component of the path of the family. -/
theorem pathFibreProduct.vertexPath_app {K : SSet.{u}} (y : K ⟶ (pathFibreProduct f g).left)
    (k : K _⦋0⦌) :
    pathFibreProduct.vertexPath f g (y.app _ k) =
      componentEdge (y ▷ Δ[1] ≫ pathFibreProduct.homotopy f g)
        (q₀ := y ≫ (pathFibreProduct.fst f g).left ≫ f.left)
        (q₁ := y ≫ (pathFibreProduct.snd f g).left ≫ g.left)
        (by rw [ι₀_comp_assoc, pathFibreProduct.ι₀_homotopy])
        (by rw [ι₁_comp_assoc, pathFibreProduct.ι₁_homotopy]) k :=
  Edge.ext <| by
    simp [pathFibreProduct.vertexPath, componentEdge, homotopyEdge]
    exact congrArg (fun z => (pathFibreProduct.homotopy f g).app (op ⦋1⦌) z)
      (Prod.ext (σ_naturality_apply y 0 k).symm rfl)

omit [SmallCategory J] [SmallCategory D] in
/-- A path over the constant homotopy between the images of two families of points makes them a
family of points of the fibre product by paths with that path. -/
theorem pathFibreProduct.exists_lift_of_path {K : SSet.{u}} {l : K ⟶ B} (x : K ⟶ X.left)
    (w : K ⟶ U.left) (hx : x ≫ X.hom = l) (hw : w ≫ U.hom = l) (H : K ⊗ Δ[1] ⟶ V.left)
    (h₀ : ι₀ ≫ H = x ≫ f.left) (h₁ : ι₁ ≫ H = w ≫ g.left) (hH : H ≫ V.hom = CartesianMonoidalCategory.fst _ _ ≫ l) :
    ∃ y : K ⟶ (pathFibreProduct f g).left, y ≫ (pathFibreProduct f g).hom = l ∧
      y ≫ (pathFibreProduct.fst f g).left = x ∧ y ≫ (pathFibreProduct.snd f g).left = w ∧
      y ▷ Δ[1] ≫ pathFibreProduct.homotopy f g = H := by
  let γ := VerticalPath.curry V.hom H hH
  have hγ₀ : γ ≫ VerticalPath.source V.hom = x ≫ f.left := by
    rw [VerticalPath.comp_source, VerticalPath.whiskerRight_curry_ev, h₀]
  have hγ₁ : γ ≫ VerticalPath.target V.hom = w ≫ g.left := by
    rw [VerticalPath.comp_target, VerticalPath.whiskerRight_curry_ev, h₁]
  refine ⟨pullback.lift (pullback.lift x w (hx.trans hw.symm)) γ ?_, ?_, ?_, ?_, ?_⟩
  · apply pullback.hom_ext
    · simp only [imagesOfPair, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        VerticalPath.ends_fst, hγ₀]
    · simp only [imagesOfPair, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
        VerticalPath.ends_snd, hγ₁]
  · change _ ≫ pullback.fst _ _ ≫ pullback.fst X.hom U.hom ≫ X.hom = l
    rw [pullback.lift_fst_assoc, pullback.lift_fst_assoc, hx]
  · change _ ≫ pullback.fst _ _ ≫ pullback.fst X.hom U.hom = x
    rw [pullback.lift_fst_assoc, pullback.lift_fst]
  · change _ ≫ pullback.fst _ _ ≫ pullback.snd X.hom U.hom = w
    rw [pullback.lift_fst_assoc, pullback.lift_snd]
  · change _ ▷ Δ[1] ≫ pullback.snd _ _ ▷ Δ[1] ≫ VerticalPath.ev V.hom = H
    rw [← comp_whiskerRight_assoc, pullback.lift_snd, VerticalPath.whiskerRight_curry_ev]

/-- **Points over strictly commutative squares give points of the fibre product by paths**, with
the triangles that determine their paths. -/
theorem exists_squarePoints [Quasicategory B] (hX : leftFibrations X.hom)
    (hU : leftFibrations U.hom) (hV : leftFibrations V.hom) {P A' A C L : J ⥤ D} (ε : P ⟶ A')
    (pr : A' ⟶ A) (s : A ⟶ A') (hs : s ≫ pr = 𝟙 A) (α : A' ⟶ L) (γ : P ⟶ C) (β : C ⟶ L)
    (h : ε ≫ α = γ ≫ β) (hpr : IsInvertibleTransformation (nerveHomotopy pr ≫ Θ))
    (x : nerve J ⟶ X.left) (hx : x ≫ X.hom = nerveMap A ≫ Θ)
    (v : nerve J ⟶ V.left) (hv : v ≫ V.hom = nerveMap P ≫ Θ)
    (w : nerve J ⟶ U.left) (hw : w ≫ U.hom = nerveMap C ≫ Θ)
    (hvx : TransportsTo V.hom (nerveHomotopy (ε ≫ pr) ≫ Θ) v (x ≫ f.left))
    (hvw : TransportsTo V.hom (nerveHomotopy γ ≫ Θ) v (w ≫ g.left)) :
    ∃ y : nerve J ⟶ (pathFibreProduct f g).left,
      y ≫ (pathFibreProduct f g).hom = nerveMap L ≫ Θ ∧
      TransportsTo X.hom (nerveHomotopy (s ≫ α) ≫ Θ) x (y ≫ (pathFibreProduct.fst f g).left) ∧
      ∃ (Hb : nerve J ⊗ Δ[1] ⟶ U.left) (h₀ : ι₀ ≫ Hb = w)
        (h₁ : ι₁ ≫ Hb = y ≫ (pathFibreProduct.snd f g).left),
        Hb ≫ U.hom = nerveHomotopy β ≫ Θ ∧
        ∀ j, IsSquarePoint f g Θ (ε.app j) (pr.app j) (α.app j) (γ.app j) (β.app j)
          (x := x.app _ (nerveEquiv.symm j)) (w := w.app _ (nerveEquiv.symm j))
          (v.app _ (nerveEquiv.symm j))
          (pathFibreProduct.vertexPath f g (y.app _ (nerveEquiv.symm j)))
          (componentEdge Hb h₀ h₁ (nerveEquiv.symm j)) := by
  -- the corner
  obtain ⟨Hs, hs₀, hHs⟩ := hX.exists_lift_from_zero (nerveHomotopy s ≫ Θ) x
    (by rw [hx, ι₀_nerveHomotopy_assoc])
  have hxid : (fst _ _ ≫ x) ≫ X.hom = nerveHomotopy (s ≫ pr) ≫ Θ := by
    rw [hs, nerveHomotopy_id, Category.assoc, hx, Category.assoc]
  obtain ⟨Ha, ha₀, ha₁, hHa⟩ := hX.exists_third_lift (nervePrism s pr ≫ Θ) Hs (fst _ _ ≫ x)
    (by rw [hHs, ← δ_two_nervePrism s pr, Category.assoc])
    (by rw [hxid, ← δ_one_nervePrism s pr, Category.assoc])
    (by rw [hs₀, ι₀_fst_assoc])
  rw [ι₁_fst_assoc] at ha₁
  rw [← Category.assoc, δ_zero_nervePrism] at hHa
  have hx'' : (ι₁ ≫ Hs) ≫ X.hom = nerveMap A' ≫ Θ := by
    rw [Category.assoc, hHs, ι₁_nerveHomotopy_assoc]
  obtain ⟨Ha', ha'₀, hHa'⟩ := hX.exists_lift_from_zero (nerveHomotopy α ≫ Θ) (ι₁ ≫ Hs)
    (by rw [hx'', ι₀_nerveHomotopy_assoc])
  obtain ⟨Hb, hb₀, hHb⟩ := hU.exists_lift_from_zero (nerveHomotopy β ≫ Θ) w
    (by rw [hw, ι₀_nerveHomotopy_assoc])
  have hf : ∀ {H : nerve J ⊗ Δ[1] ⟶ X.left} {η}, H ≫ X.hom = η → (H ≫ f.left) ≫ V.hom = η :=
    fun hH => by rw [Category.assoc, Over.w f, hH]
  have hg : ∀ {H : nerve J ⊗ Δ[1] ⟶ U.left} {η}, H ≫ U.hom = η → (H ≫ g.left) ≫ V.hom = η :=
    fun hH => by rw [Category.assoc, Over.w g, hH]
  -- the edge from the point of `V` to the image of the corner
  obtain ⟨He, he₀, he₁, hHe⟩ := hvx.exists_lift hV
  obtain ⟨Hc, hc₀, hc₁, hHc⟩ := hvw.exists_lift hV
  obtain ⟨H₀, h₀₀, hH₀⟩ := hV.exists_lift_from_zero (nerveHomotopy ε ≫ Θ) v
    (by rw [hv, ι₀_nerveHomotopy_assoc])
  obtain ⟨b₀, hb₀₀, hb₀₁, hb₀q⟩ := hV.exists_third_lift (nervePrism ε pr ≫ Θ) H₀ He
    (by rw [hH₀, ← δ_two_nervePrism ε pr, Category.assoc])
    (by rw [hHe, ← δ_one_nervePrism ε pr, Category.assoc])
    (by rw [h₀₀, he₀])
  rw [← Category.assoc, δ_zero_nervePrism] at hb₀q
  obtain ⟨W, hW₀, hW₁⟩ := hV.exists_verticalPath_of_end b₀ (Ha ≫ f.left)
    (by rw [hb₀q, hf hHa])
    (by rw [hb₀₁, he₁, ← Category.assoc, ha₁])
    (hb₀q ▸ hpr)
  rw [hb₀₀, VerticalPath.comp_source] at hW₀
  rw [← Category.assoc ι₀, ha₀, VerticalPath.comp_target] at hW₁
  have hWt : TransportsTo V.hom (nerveHomotopy ε ≫ Θ) v ((ι₁ ≫ Hs) ≫ f.left) := by
    refine ⟨H₀, h₀₀, hH₀, W ▷ Δ[1] ≫ VerticalPath.ev V.hom, hW₀, hW₁, ?_⟩
    rw [Category.assoc, VerticalPath.ev_comp, whiskerRight_fst_assoc, ← VerticalPath.source_comp,
      ← Category.assoc W, VerticalPath.comp_source, hW₀, Category.assoc, hH₀]
  obtain ⟨HE, hE₀, hE₁, hHE⟩ := hWt.exists_lift hV
  -- the triangles
  obtain ⟨T₁, hT₁, hT₁₂, hT₁₀⟩ := hV.exists_triangle_lift_one (nervePrism ε pr ≫ Θ) HE
    (Ha ≫ f.left) (by rw [hHE, ← δ_two_nervePrism ε pr, Category.assoc])
    (by rw [hf hHa, ← δ_zero_nervePrism ε pr, Category.assoc])
    (by rw [hE₁, ← Category.assoc, ha₀])
  obtain ⟨T₂, hT₂, hT₂₂, hT₂₀⟩ := hV.exists_triangle_lift_one (nervePrism ε α ≫ Θ) HE
    (Ha' ≫ f.left) (by rw [hHE, ← δ_two_nervePrism ε α, Category.assoc])
    (by rw [hf hHa', ← δ_zero_nervePrism ε α, Category.assoc])
    (by rw [hE₁, ← Category.assoc ι₀, ha'₀])
  obtain ⟨T₃, hT₃, hT₃₂, hT₃₀⟩ := hV.exists_triangle_lift_one (nervePrism γ β ≫ Θ) Hc
    (Hb ≫ g.left) (by rw [hHc, ← δ_two_nervePrism γ β, Category.assoc])
    (by rw [hg hHb, ← δ_zero_nervePrism γ β, Category.assoc])
    (by rw [hc₁, ← Category.assoc, hb₀])
  have ends : ∀ {T : nerve J ⊗ Δ[2] ⟶ V.left} {H₂ H₀ : nerve J ⊗ Δ[1] ⟶ V.left},
      (nerve J ◁ stdSimplex.δ 2) ≫ T = H₂ → (nerve J ◁ stdSimplex.δ 0) ≫ T = H₀ →
        ι₀ ≫ (nerve J ◁ stdSimplex.δ 1) ≫ T = ι₀ ≫ H₂ ∧
        ι₁ ≫ (nerve J ◁ stdSimplex.δ 1) ≫ T = ι₁ ≫ H₀ := fun h₂ h₀ => by
    subst h₂ h₀
    exact ⟨by rw [ι₀_whiskerLeft_δ_triangleVertex_assoc, ι₀_whiskerLeft_δ_triangleVertex_assoc];
              rfl,
      by rw [ι₁_whiskerLeft_δ_triangleVertex_assoc, ι₁_whiskerLeft_δ_triangleVertex_assoc]; rfl⟩
  -- the path
  obtain ⟨T₄, hT₄, hT₄₂, hT₄₁⟩ := hV.exists_triangle_lift₀ (nervePrism (γ ≫ β) (𝟙 L) ≫ Θ)
    ((nerve J ◁ stdSimplex.δ 1) ≫ T₂) ((nerve J ◁ stdSimplex.δ 1) ≫ T₃)
    (by rw [Category.assoc, hT₂, ← Category.assoc, δ_one_nervePrism, h, ← δ_two_nervePrism
      (γ ≫ β) (𝟙 L), Category.assoc])
    (by
      rw [Category.assoc, hT₃, ← Category.assoc, δ_one_nervePrism, ← Category.assoc _ _ Θ,
        δ_one_nervePrism, Category.comp_id])
    (by rw [(ends hT₂₂ hT₂₀).1, (ends hT₃₂ hT₃₀).1, hE₀, hc₀])
  let Hp := (nerve J ◁ stdSimplex.δ 0) ≫ T₄
  have hp₀ : ι₀ ≫ Hp = (ι₁ ≫ Ha') ≫ f.left := by
    rw [Category.assoc, ← (ends hT₂₂ hT₂₀).2, ← hT₄₂, ι₀_whiskerLeft_δ_triangleVertex_assoc,
      ι₁_whiskerLeft_δ_triangleVertex_assoc]
    rfl
  have hp₁ : ι₁ ≫ Hp = (ι₁ ≫ Hb) ≫ g.left := by
    rw [Category.assoc, ← (ends hT₃₂ hT₃₀).2, ← hT₄₁, ι₁_whiskerLeft_δ_triangleVertex_assoc,
      ι₁_whiskerLeft_δ_triangleVertex_assoc]
    rfl
  have hHp : Hp ≫ V.hom = fst _ _ ≫ nerveMap L ≫ Θ := by
    rw [Category.assoc, hT₄, ← Category.assoc, δ_zero_nervePrism, nerveHomotopy_id, Category.assoc]
  obtain ⟨y, hy, hy₁, hy₂, hyp⟩ := pathFibreProduct.exists_lift_of_path f g (ι₁ ≫ Ha') (ι₁ ≫ Hb)
    (by rw [Category.assoc, hHa', ι₁_nerveHomotopy_assoc])
    (by rw [Category.assoc, hHb, ι₁_nerveHomotopy_assoc]) Hp hp₀ hp₁ hHp
  refine ⟨y, hy, ?_, Hb, hb₀, hy₂.symm, hHb, fun j => ?_⟩
  · rw [hy₁]
    exact TransportsTo.nerve_comp hX Θ s α (z₁ := ι₁ ≫ Hs)
      (hs₀ ▸ TransportsTo.of_lift Hs hHs) (ha'₀ ▸ TransportsTo.of_lift Ha' hHa')
  · have e₁ : ι₁ ≫ Ha' = y ≫ (pathFibreProduct.fst f g).left := hy₁.symm
    have e₂ : ι₁ ≫ Hb = y ≫ (pathFibreProduct.snd f g).left := hy₂.symm
    refine ⟨_, componentEdge Ha ha₀ ha₁ _,
      componentEdge Ha' ha'₀ e₁ _,
      componentEdge HE hE₀ hE₁ _,
      componentEdge ((nerve J ◁ stdSimplex.δ 1) ≫ T₁) ((ends hT₁₂ hT₁₀).1.trans hE₀)
        (((ends hT₁₂ hT₁₀).2).trans (by rw [← Category.assoc, ha₁])) _,
      componentEdge ((nerve J ◁ stdSimplex.δ 1) ≫ T₂) ((ends hT₂₂ hT₂₀).1.trans hE₀)
        ((ends hT₂₂ hT₂₀).2.trans (by rw [← Category.assoc, e₁])) _,
      componentEdge Hc hc₀ hc₁ _,
      componentEdge ((nerve J ◁ stdSimplex.δ 1) ≫ T₃) ((ends hT₃₂ hT₃₀).1.trans hc₀)
        ((ends hT₃₂ hT₃₀).2.trans (by rw [← Category.assoc, e₂])) _,
      isOverArrow_componentEdge Θ ha₀ ha₁ hHa j, isOverArrow_componentEdge Θ ha'₀ e₁ hHa' j,
      isOverArrow_componentEdge Θ hb₀ e₂ hHb j, ?_, ?_, ?_, ?_⟩
    · refine (congrArg (IsOverComposite Θ V.hom _ _ _ · _) (componentEdge_map _ _ _ _)).mpr ?_
      exact isOverComposite_component Θ hT₁ hT₁₂ hT₁₀ rfl j
    · refine (congrArg (IsOverComposite Θ V.hom _ _ _ · _) (componentEdge_map _ _ _ _)).mpr ?_
      exact isOverComposite_component Θ hT₂ hT₂₂ hT₂₀ rfl j
    · refine (congrArg (IsOverComposite Θ V.hom _ _ _ · _) (componentEdge_map _ _ _ _)).mpr ?_
      exact isOverComposite_component Θ hT₃ hT₃₂ hT₃₀ rfl j
    · refine (congrArg (IsOverComposite Θ V.hom _ _ _ · _)
        (pathFibreProduct.vertexPath_app f g y _)).mpr ?_
      exact isOverComposite_component Θ hT₄ hT₄₂ hyp.symm hT₄₁ j

end InfinityCat
