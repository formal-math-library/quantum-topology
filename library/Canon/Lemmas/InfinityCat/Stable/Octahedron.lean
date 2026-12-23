import Canon.Lemmas.InfinityCat.Stable.OctahedronClasses
import Canon.Lemmas.InfinityCat.Stable.OctahedronCriterion

/-!
# The octahedral axiom for cofibre triangles

Two composable morphisms of the homotopy category of a stable ∞-category are represented by a
`2`-simplex, hence by a map of arrows with invertible start.  The cofibre diagrams of this map,
read on the prism, give the octahedron (compare Lurie, *Higher algebra*, Theorem 1.1.2.14): the
square from the second arrow to the map of cofibres is a pushout, so that the cofibre of the
second arrow is the cofibre of the map of cofibres.

## Main results

* `InfinityCat.exists_octahedron_of_map`: the octahedron of a map of arrows.
* `InfinityCat.isTriangulated_of_isCofiberTriangle`: the octahedral axiom.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open CategoryTheory.Pretriangulated Triangulated
open InfinityFoundations
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

/-- A map and the inverse of it compose to the identity on second objects. -/
theorem hom₂_map_comp_map_inv {P D : Type*} [Category P] [Category D] [HasShift D ℤ]
    (T : P ⥤ Triangle D) {x y : P} (k : x ⟶ y) [IsIso k] :
    (T.map k).hom₂ ≫ (T.map (inv k)).hom₂ = 𝟙 _ := by
  rw [← comp_hom₂, ← T.map_comp, IsIso.hom_inv_id, T.map_id]
  rfl

/-- An identification is one on second objects. -/
theorem hom₂_map_eqToHom {P D : Type*} [Category P] [Category D] [HasShift D ℤ]
    (T : P ⥤ Triangle D) {x y : P} (e : x = y) :
    (T.map (eqToHom e)).hom₂ = eqToHom (congrArg (fun x => (T.obj x).obj₂) e) := by
  subst e
  simp

/-- The inverse of an identification of functors, on an object. -/
private theorem inv_app_of_eq_eqToIso {P D : Type*} [Category P] [Category D] {F G : P ⥤ D}
    {i : F ≅ G} {h : F = G} (hi : i = eqToIso h) (x : P) :
    (i.app x).inv = eqToHom (Functor.congr_obj h.symm x) := by
  subst h hi
  rfl

/-- The composite arrow of the prism. -/
abbrev diagonalArrow : Fin 2 →o Fin 3 × Fin 2 × Fin 2 :=
  prismPair (0, 0, 0) (1, 0, 1) ⟨Fin.zero_le _, le_rfl, Fin.zero_le _⟩

/-- The second arrow of the prism. -/
abbrev secondArrow : Fin 2 →o Fin 3 × Fin 2 × Fin 2 :=
  prismPair (1, 0, 0) (1, 0, 1) ⟨le_rfl, le_rfl, Fin.zero_le _⟩

/-- The arrow between the cofibres. -/
abbrev cofibresArrow : Fin 2 →o Fin 3 × Fin 2 × Fin 2 :=
  prismPair (1, 1, 0) (1, 1, 1) ⟨le_rfl, le_rfl, Fin.zero_le _⟩

/-- The arrow below the composite one. -/
abbrev lowerDiagonal : Fin 2 →o Fin 3 × Fin 2 × Fin 2 :=
  prismPair (0, 1, 0) (1, 1, 1) ⟨Fin.zero_le _, le_rfl, Fin.zero_le _⟩

variable {C : SSet.{u}} [Quasicategory C] [HasShift (hoFunctor.obj C) ℤ]
  (φ : SuspensionIso C (shiftFunctor (hoFunctor.obj C) (1 : ℤ)))
  {s : (ihom (Δ[1] : SSet.{u})).obj C ⟶ (cofibreDiagrams C : SSet.{u})}

/-- The cofibre triangles of arrows along a section. -/
abbrev sectionTriangle (s : (ihom (Δ[1] : SSet.{u})).obj C ⟶ (cofibreDiagrams C : SSet.{u})) :
    hoFunctor.obj ((ihom (Δ[1] : SSet.{u})).obj C) ⥤ Triangle (hoFunctor.obj C) :=
  (hoFunctor.map s).toFunctor ⋙ cofibreTriangleFunctor φ

/-- The map on first objects of a map of arrows of the prism is its class. -/
theorem isPrismClass_hom₁ (hs : s ≫ firstArrow C = 𝟙 _) (H : rectanglePrism.{u} ⟶ C)
    {v w : Fin 2 →o Fin 3 × Fin 2 × Fin 2} (h₀ : v 0 ≤ w 0) (h₁ : v 1 ≤ w 1) :
    IsPrismClass H (prismPoint (v 0)) (prismPoint (w 0))
      ((sectionTriangle φ s).map (arrowsMap H h₀ h₁)).hom₁ :=
  isPrismClass_map_arrowsMap H (section_corner_zero hs) h₀ h₁

/-- The map on second objects of a map of arrows of the prism is its class. -/
theorem isPrismClass_hom₂ (hs : s ≫ firstArrow C = 𝟙 _) (H : rectanglePrism.{u} ⟶ C)
    {v w : Fin 2 →o Fin 3 × Fin 2 × Fin 2} (h₀ : v 0 ≤ w 0) (h₁ : v 1 ≤ w 1) :
    IsPrismClass H (prismPoint (v 1)) (prismPoint (w 1))
      ((sectionTriangle φ s).map (arrowsMap H h₀ h₁)).hom₂ :=
  isPrismClass_map_arrowsMap H (section_corner_one hs) h₀ h₁

omit [Quasicategory C] [HasShift (hoFunctor.obj C) ℤ] in
/-- The square between the second arrow and the map of cofibres. -/
theorem prismSquare_connecting
    (h₀ : secondArrow 0 ≤ cofibresArrow 0)
    (h₁ : secondArrow 1 ≤ cofibresArrow 1) :
    prismSquare.{u} h₀ h₁ = connectingSquare := by
  refine rectanglePrism_hom_ext fun (⟨p, q⟩ : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌) => ?_
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective p
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective q
  fin_cases i <;> fin_cases j <;>
    exact Prod.ext (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl)

/-- The map between the starts of the two first arrows is invertible. -/
theorem isIso_hom₁_topArrow (hs : s ≫ firstArrow C = 𝟙 _)
    {m : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hm : C.IsInvertibleEdge ((arrowEnd C 0).app _ (SSet.yonedaEquiv m)))
    (h₀ : topArrow 0 0 ≤ topArrow 1 0) (h₁ : topArrow 0 1 ≤ topArrow 1 1) :
    IsIso ((sectionTriangle φ s).map (arrowsMap (arrowRectangles s m) h₀ h₁)).hom₁ := by
  have h : IsIso (HomotopyCategory.homMk
      ((arrowsEdge (arrowRectangles s m) h₀ h₁).map (arrowEnd C 0)).toTruncated) :=
    (isInvertibleEdge_iff_isIso_homMk _).1 (by
      rw [Edge.map_edge, arrowsEdge_topArrow hs]; exact hm)
  exact (isPrismClass_hom₁ φ hs (arrowRectangles s m) h₀ h₁).isIso_of_isIso
    (isPrismClass_map_arrowsMap (arrowRectangles s m) rfl h₀ h₁) h

include φ in
/-- The map from the composite arrow to the second first arrow is invertible. -/
theorem isIso_arrowsMap_diagonal (hs : s ≫ firstArrow C = 𝟙 _)
    {m : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hm : C.IsInvertibleEdge ((arrowEnd C 0).app _ (SSet.yonedaEquiv m)))
    (h₀ : diagonalArrow 0 ≤ topArrow 1 0)
    (h₁ : diagonalArrow 1 ≤ topArrow 1 1) :
    IsIso (arrowsMap (arrowRectangles s m) h₀ h₁) := by
  refine isIso_of_isIso_ends _ ?_ ?_
  · exact (isPrismClass_map_arrowsMap (arrowRectangles s m) rfl h₀ h₁).isIso_of_isIso
      (isPrismClass_hom₁ φ hs (arrowRectangles s m) (v := topArrow 0) (w := topArrow 1) (by decide)
        (by decide)) (isIso_hom₁_topArrow φ hs hm _ _)
  · exact (isPrismClass_map_arrowsMap (arrowRectangles s m) (i := 1) rfl h₀ h₁).isIso

omit [HasShift (hoFunctor.obj C) ℤ] in
/-- The map from the diagonal lower arrow to the second one is invertible. -/
theorem isIso_arrowsMap_lower {m : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (h₀ : lowerDiagonal 0 ≤ lowerArrow 1 0)
    (h₁ : lowerDiagonal 1 ≤ lowerArrow 1 1) :
    IsIso (arrowsMap (arrowRectangles s m) h₀ h₁) := by
  have hz : ∀ t : Fin 2,
      IsZero (hoObj ((arrowRectangles s m).app _ (prismPoint (0, 1, t)))) := fun t => by
    refine isZero_hoObj (Eq.mpr (congrArg (IsZeroVertex C) ?_)
      (isCofiberDiagram_uncurry (m ≫ s) t).isZero_lower)
    rw [Category.assoc]
    exact congrArg ((arrowRectangles s m).app _) (Prod.ext rfl
      (const_app_vertex (stdSimplex.obj₀Equiv.symm t) (cofiberShapeVertex.{u} 0 1)).symm)
  refine isIso_of_isIso_ends _ ?_
    (isPrismClass_map_arrowsMap (arrowRectangles s m) (i := 1) rfl h₀ h₁).isIso
  have h := isPrismClass_map_arrowsMap (arrowRectangles s m) (R := arrowEnd C 0) (i := 0) rfl h₀ h₁
  exact isIso_of_isZero_ends _ (Eq.mpr (congrArg IsZero h.1) (hz 0))
    (Eq.mp (congrArg IsZero h.2.1) (hz 1))

/-- The square from the second arrow to the map of cofibres is invertible on cofibres. -/
theorem isIso_hom₃_connecting (hs : s ≫ firstArrow C = 𝟙 _)
    {m : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hm : C.IsInvertibleEdge ((arrowEnd C 0).app _ (SSet.yonedaEquiv m)))
    (h₀ : secondArrow 0 ≤ cofibresArrow 0)
    (h₁ : secondArrow 1 ≤ cofibresArrow 1) :
    IsIso ((sectionTriangle φ s).map (arrowsMap (arrowRectangles s m) h₀ h₁)).hom₃ := by
  refine (isInvertibleEdge_iff_isIso_homMk
    (((arrowsEdge (arrowRectangles s m) h₀ h₁).map s).map (rectangleCorner C 1 1))).1 ?_
  rw [Edge.map_edge, Edge.map_edge, arrowsEdge_edge, prismSquare_connecting,
    ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, rectangleCorner, ← Category.assoc _
      (cofibreDiagrams C).ι, comp_evalAt]
  refine isInvertibleEdge_cofibre_of_isPushout _ ?_
  rw [← uncurry_comp_pre, Category.assoc, Category.assoc,
    show s ≫ (cofibreDiagrams C).ι ≫ (MonoidalClosed.pre topLeftEdge).app C = 𝟙 _ from hs,
    Category.comp_id, MonoidalClosed.uncurry_curry]
  refine isPushoutDiagram_connectingSquare (m ≫ s) ?_
  rw [← comp_evalAt, Category.assoc, Category.assoc,
    show s ≫ (cofibreDiagrams C).ι ≫ SSet.evalAt C (cofiberShapeVertex 0 0) = arrowEnd C 0
      from section_corner_zero hs, SSet.yonedaEquiv_comp]
  exact hm

variable [Preadditive (hoFunctor.obj C)]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive] [HasZeroObject (hoFunctor.obj C)]
  [Pretriangulated (hoFunctor.obj C)]

/-- **The octahedron of a map of arrows with invertible start.** -/
theorem exists_octahedron_of_map
    (hdist : ∀ T, T ∈ distTriang (hoFunctor.obj C) ↔ IsCofiberTriangle φ T)
    (hs : s ≫ firstArrow C = 𝟙 _) (m : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (hm : C.IsInvertibleEdge ((arrowEnd C 0).app _ (SSet.yonedaEquiv m)))
    {X₁ X₂ X₃ : hoFunctor.obj C} (u : X₁ ⟶ X₂) (v : X₂ ⟶ X₃)
    (hu : IsPrismClass (arrowRectangles s m) (prismPoint (0, 0, 0)) (prismPoint (1, 0, 0)) u)
    (hv : IsPrismClass (arrowRectangles s m) (prismPoint (1, 0, 0)) (prismPoint (1, 0, 1)) v) :
    ∃ (Y₁ Y₂ Y₃ Z₁₂ Z₂₃ Z₁₃ : hoFunctor.obj C) (u' : Y₁ ⟶ Y₂) (v' : Y₂ ⟶ Y₃) (e₁ : X₁ ≅ Y₁)
      (e₂ : X₂ ≅ Y₂) (e₃ : X₃ ≅ Y₃) (_ : u ≫ e₂.hom = e₁.hom ≫ u')
      (_ : v ≫ e₃.hom = e₂.hom ≫ v')
      (v₁₂ : Y₂ ⟶ Z₁₂) (w₁₂ : Z₁₂ ⟶ Y₁⟦(1 : ℤ)⟧)
      (h₁₂ : Triangle.mk u' v₁₂ w₁₂ ∈ distTriang (hoFunctor.obj C))
      (v₂₃ : Y₃ ⟶ Z₂₃) (w₂₃ : Z₂₃ ⟶ Y₂⟦(1 : ℤ)⟧)
      (h₂₃ : Triangle.mk v' v₂₃ w₂₃ ∈ distTriang (hoFunctor.obj C))
      (v₁₃ : Y₃ ⟶ Z₁₃) (w₁₃ : Z₁₃ ⟶ Y₁⟦(1 : ℤ)⟧)
      (h₁₃ : Triangle.mk (u' ≫ v') v₁₃ w₁₃ ∈ distTriang (hoFunctor.obj C)),
      Nonempty (Octahedron rfl h₁₂ h₂₃ h₁₃) := by
  have hm₁ := isIso_hom₁_topArrow φ hs hm (by decide) (by decide)
  have hκ := isIso_arrowsMap_diagonal φ hs hm (by decide) (by decide)
  have hη := isIso_arrowsMap_lower (s := s) (m := m) (by decide) (by decide)
  have hq := isIso_hom₃_connecting φ hs hm (by decide) (by decide)
  obtain ⟨eβ, hρh⟩ := exists_arrowShiftNat_arrowsObj (m := m) hs
    (h₀ := (by decide : topArrow 1 0 ≤ lowerArrow 1 0))
    (h₁ := (by decide : topArrow 1 1 ≤ lowerArrow 1 1))
  have hp : arrowsMap (arrowRectangles s m) (v := topArrow 0) (w := topArrow 1) (by decide)
      (by decide) ≫ inv (arrowsMap (arrowRectangles s m) (v := diagonalArrow)
        (w := topArrow 1) _ _) ≫
        arrowsMap (arrowRectangles s m) (v := diagonalArrow)
          (w := secondArrow) (by decide) (by decide) =
      arrowsMap (arrowRectangles s m) (v := topArrow 0) (w := secondArrow)
        (by decide) (by decide) := by
    rw [← arrowsMap_comp (arrowRectangles s m) (by decide : topArrow 0 0 ≤ diagonalArrow 0)
      (by decide : topArrow 0 1 ≤ diagonalArrow 1) (by decide : diagonalArrow 0 ≤ topArrow 1 0)
      (by decide : diagonalArrow 1 ≤ topArrow 1 1), Category.assoc, IsIso.hom_inv_id_assoc,
      arrowsMap_comp]
  let T := sectionTriangle φ s
  have hrel : (inv (arrowsMap (arrowRectangles s m) (v := diagonalArrow) (w := topArrow 1)
      _ _) ≫ arrowsMap (arrowRectangles s m) (v := diagonalArrow)
        (w := secondArrow) (by decide) (by decide)) ≫
      arrowsMap (arrowRectangles s m) (v := secondArrow) (w := cofibresArrow)
        (by decide) (by decide) =
      (arrowShiftNat hs).app (hoObj (arrowsObj (arrowRectangles s m) (topArrow 1))) ≫ eqToHom eβ ≫
        inv (arrowsMap (arrowRectangles s m) (v := lowerDiagonal) (w := lowerArrow 1)
          _ _) ≫
        arrowsMap (arrowRectangles s m) (v := lowerDiagonal) (w := cofibresArrow)
          (by decide) (by decide) := by
    rw [reassoc_of% hρh, Category.assoc, IsIso.inv_comp_eq, arrowsMap_comp, ← Category.assoc,
      arrowsMap_comp, ← arrowsMap_comp (arrowRectangles s m)
        (by decide : diagonalArrow 0 ≤ lowerDiagonal 0)
        (by decide : diagonalArrow 1 ≤ lowerDiagonal 1)
        (by decide : lowerDiagonal 0 ≤ lowerArrow 1 0)
        (by decide : lowerDiagonal 1 ≤ lowerArrow 1 1),
      Category.assoc, IsIso.hom_inv_id_assoc, arrowsMap_comp]
  have c₁p := isPrismClass_hom₁ φ hs (arrowRectangles s m) (v := topArrow 0) (w := secondArrow)
    (by decide) (by decide)
  have c₂p := isPrismClass_hom₂ φ hs (arrowRectangles s m) (v := topArrow 0) (w := secondArrow)
    (by decide) (by decide)
  have c₁q := isPrismClass_hom₁ φ hs (arrowRectangles s m) (v := secondArrow) (w := cofibresArrow)
    (by decide) (by decide)
  have c₂κ := isPrismClass_hom₂ φ hs (arrowRectangles s m) (v := diagonalArrow) (w := topArrow 1)
    (by decide) (by decide)
  have c₂g := isPrismClass_hom₂ φ hs (arrowRectangles s m) (v := diagonalArrow) (w := secondArrow)
    (by decide) (by decide)
  have c₂η := isPrismClass_hom₂ φ hs (arrowRectangles s m) (v := lowerDiagonal) (w := lowerArrow 1)
    (by decide) (by decide)
  have c₂a := isPrismClass_hom₂ φ hs (arrowRectangles s m) (v := lowerDiagonal) (w := cofibresArrow)
    (by decide) (by decide)
  have c₃p := isPrismClass_hom₃ (m := m) hs (by decide) (by decide)
  have cf := isPrismClass_mor₁ (H := arrowRectangles s m) hs (topArrow 0)
  have cg := isPrismClass_mor₁ (H := arrowRectangles s m) hs secondArrow
  have ca := isPrismClass_mor₁ (H := arrowRectangles s m) hs cofibresArrow
  have cf₂ := isPrismClass_mor₂ (m := m) hs 0
  have cp₃ := (c₂κ.of_comp_eq_id (hom₂_map_comp_map_inv T _)).comp c₂g
  have ct := (isPrismClass_eqToHom (congrArg (fun x => (T.obj x).obj₂) eβ)
    ((congrArg (fun x => (T.obj x).obj₂) eβ).trans c₂η.2.1.symm)).comp
      ((c₂η.of_comp_eq_id (hom₂_map_comp_map_inv T _)).comp c₂a)
  rw [← comp_hom₂, ← T.map_comp] at cp₃
  rw [← hom₂_map_eqToHom T eβ, ← comp_hom₂, ← comp_hom₂, ← T.map_comp, ← T.map_comp] at ct
  have cψ : IsPrismClass (arrowRectangles s m) (prismPoint (1, 1, 1)) (prismPoint (1, 1, 1))
      ((thirdCornerIso hs).app (hoObj (arrowsObj (arrowRectangles s m) (topArrow 1)))).inv := by
    rw [inv_app_of_eq_eqToIso (i := thirdCornerIso hs) rfl]
    exact isPrismClass_eqToHom _ c₃p.2.1.symm
  let φ' : (T.obj (hoObj (arrowsObj (arrowRectangles s m) (topArrow 0)))).obj₂ ≅
      (T.obj (hoObj (arrowsObj (arrowRectangles s m) secondArrow))).obj₁ :=
    eqToIso (cf.2.1.symm.trans cg.1.symm)
  let μ : (T.obj (hoObj (arrowsObj (arrowRectangles s m) (topArrow 0)))).obj₃ ≅
      (T.obj (hoObj (arrowsObj (arrowRectangles s m) cofibresArrow))).obj₁ :=
    eqToIso (cf₂.2.1.symm.trans ca.1.symm)
  have cφ : IsPrismClass (arrowRectangles s m) (prismPoint (1, 0, 0)) (prismPoint (1, 0, 0))
      φ'.hom :=
    isPrismClass_eqToHom (cf.2.1.symm.trans cg.1.symm) cf.2.1.symm
  have cμ : IsPrismClass (arrowRectangles s m) (prismPoint (1, 1, 0)) (prismPoint (1, 1, 0))
      μ.hom :=
    isPrismClass_eqToHom (cf₂.2.1.symm.trans ca.1.symm) cf₂.2.1.symm
  obtain ⟨Z₁₂, Z₂₃, Z₁₃, v₁₂, w₁₂, h₁₂, v₂₃, w₂₃, h₂₃, v₁₃, w₁₃, h₁₃, hO⟩ :=
    exists_octahedron_of_functorial T
      (fun x => (hdist _).2 ((isCofiberTriangle_iff φ _).2 ⟨_, ⟨Iso.refl _⟩⟩))
      (hoFunctor.map (bottomArrow s)).toFunctor (arrowShiftNat hs)
      (fun x => (thirdCornerIso hs).app x) (fun k => (thirdCornerIso hs).hom.naturality k)
      (fun x => cornerHom_eq_map_arrowShiftNat hs x) (isIso_map_arrowShiftNat hs)
      (fun x => by
        obtain ⟨x, rfl⟩ : ∃ w, x = hoObj w := ⟨x.as.as, rfl⟩
        change IsZero (hoObj ((bottomArrow s ≫ s ≫ rectangleCorner C 0 0).app _ x))
        rw [section_corner_zero hs, bottomArrow_start, NatTrans.comp_app_apply,
          rectangleCorner_app]
        exact isZero_hoObj (isCofiberDiagram_of_mem _).isZero_lower)
      _ _ _ _ φ' μ hm₁ cp₃.isIso ct.isIso hq
      (by
        rw [← comp_hom₁, ← T.map_comp, hp]
        exact c₁p.unique (cf.comp cφ))
      (by
        rw [← comp_hom₂, ← T.map_comp, hp]
        exact c₂p.unique (cφ.comp cg))
      ((cφ.comp c₁q).unique (cf₂.comp cμ))
      ((cμ.comp ca).unique (c₃p.comp (cψ.comp ct)))
      hrel
  have E₁ := hu.1.trans cf.1.symm
  have E₂ := hu.2.1.symm.trans cf.2.1
  have E₃ := hv.2.1.symm.trans cg.2.1
  exact ⟨_, _, _, _, _, _, _, _, eqToIso E₁, eqToIso E₂, eqToIso E₃,
    (hu.comp (isPrismClass_eqToHom E₂ hu.2.1.symm)).unique
      ((isPrismClass_eqToHom E₁ hu.1).comp cf),
    (hv.comp (isPrismClass_eqToHom E₃ hv.2.1.symm)).unique
      ((isPrismClass_eqToHom E₂ hu.2.1.symm).comp (cφ.comp cg)),
    v₁₂, w₁₂, h₁₂, v₂₃, w₂₃, h₂₃, v₁₃, w₁₃, h₁₃, hO⟩

/-- The map of the square to the triangle that degenerates the starts. -/
abbrev triangleCollapse : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (Δ[2] : SSet.{u}) :=
  mapOfPair ⟨fun p => ![![0, 0], ![1, 2]] p.1 p.2, fun a b h => by
    revert a b
    decide⟩

omit [Quasicategory C] [HasShift (hoFunctor.obj C) ℤ] [Preadditive (hoFunctor.obj C)]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive] [HasZeroObject (hoFunctor.obj C)]
  [Pretriangulated (hoFunctor.obj C)] in
/-- The first two sides of a triangle in the family of its map of arrows. -/
theorem arrowRectangles_triangle_app (hs : s ≫ firstArrow C = 𝟙 _) (σ : (Δ[2] : SSet.{u}) ⟶ C)
    (e : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋1⦌) (k : (Δ[2] : SSet.{u}) _⦋1⦌)
    {P Q : Fin 3 × Fin 2 × Fin 2} (h : P ≤ Q)
    (he : (topLeftEdge ▷ Δ[1]).app _ e = (prismEdge.{u} h).edge)
    (hk : triangleCollapse.app _ e = k) :
    (arrowRectangles s (MonoidalClosed.curry (triangleCollapse ≫ σ))).app _ (prismEdge h).edge =
      σ.app _ k := by
  rw [← he, ← hk, ← NatTrans.comp_app_apply, topLeftEdge_arrowRectangles hs,
    MonoidalClosed.uncurry_curry, NatTrans.comp_app_apply]

/-- **Cofibre triangles satisfy the octahedral axiom.** -/
theorem isTriangulated_of_isCofiberTriangle (hC : IsStableCategory C)
    (hdist : ∀ T, T ∈ distTriang (hoFunctor.obj C) ↔ IsCofiberTriangle φ T) :
    IsTriangulated (hoFunctor.obj C) := by
  obtain ⟨s, -, hs, -⟩ :=
    exists_section_homotopy_over (firstArrow C) (hasLiftingProperty_firstArrow hC)
  refine IsTriangulated.mk' fun X Y Z f g => ?_
  obtain ⟨x, rfl⟩ : ∃ w, X = hoObj w := ⟨X.as.as, rfl⟩
  obtain ⟨y, rfl⟩ : ∃ w, Y = hoObj w := ⟨Y.as.as, rfl⟩
  obtain ⟨z, rfl⟩ : ∃ w, Z = hoObj w := ⟨Z.as.as, rfl⟩
  obtain ⟨a, rfl⟩ := TwoCells.exists_homMk_eq f
  obtain ⟨b, rfl⟩ := TwoCells.exists_homMk_eq g
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk b.toTruncated)
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff a b c).2 hc.symm
  let σ : (Δ[2] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm t.simplex
  refine exists_octahedron_of_map φ hdist hs (MonoidalClosed.curry (triangleCollapse ≫ σ)) ?_ _ _
    (isPrismClass_of_edge a (prismEdge (P := (0, 0, 0)) (Q := (1, 0, 0)) (by decide)) ?_)
    (isPrismClass_of_edge b (prismEdge (P := (1, 0, 0)) (Q := (1, 0, 1)) (by decide)) ?_)
  · change C.IsInvertibleEdge ((SSet.evalAt C (stdSimplex.obj₀Equiv.symm 0)).app _ _)
    rw [evalAt_app_yonedaEquiv_curry, ← Category.assoc,
      show lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫
          triangleCollapse = SSet.const (stdSimplex.obj₀Equiv.symm 0) from
        stdSimplex_hom_ext_vertices fun v => by
          obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
          fin_cases i <;> exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl,
      const_comp]
    exact isInvertibleEdge_const _
  · rw [arrowRectangles_triangle_app hs σ (stdSimplex.edge 1 0 1 (by decide),
      stdSimplex.edge 1 0 0 le_rfl) (stdSimplex.edge 2 0 1 (by decide)) _
      (Prod.ext (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)]
    refine t.d₂.symm.trans ?_
    refine congrArg (fun k : ⦋1⦌ ⟶ ⦋2⦌ => C.map k.op t.simplex)
      (?_ : SimplexCategory.δ 2 = stdSimplex.objEquiv (stdSimplex.edge.{u} 2 0 1 (by decide)))
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => by fin_cases l <;> rfl))
  · rw [arrowRectangles_triangle_app hs σ (stdSimplex.edge 1 1 1 le_rfl,
      stdSimplex.edge 1 0 1 (by decide)) (stdSimplex.edge 2 1 2 (by decide)) _
      (Prod.ext (Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
        (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl))
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)]
    refine t.d₀.symm.trans ?_
    refine congrArg (fun k : ⦋1⦌ ⟶ ⦋2⦌ => C.map k.op t.simplex)
      (?_ : SimplexCategory.δ 0 = stdSimplex.objEquiv (stdSimplex.edge.{u} 2 1 2 (by decide)))
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => by fin_cases l <;> rfl))

end InfinityCat
