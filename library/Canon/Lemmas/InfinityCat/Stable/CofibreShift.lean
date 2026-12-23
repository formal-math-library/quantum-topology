import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.InfinityCat.Stable.CofibreArrows

/-!
# The shift of arrows to the arrows below them in their cofibre diagrams

For a section `s` of the restriction of cofibre diagrams to their first arrows, the comparison of
an arrow with the one below it is a natural map in the homotopy category of arrows.  On second
objects of triangles it gives the second maps, and the arrow below it is sent to an isomorphism.

## Main definitions and results

* `InfinityCat.arrowShiftNat`: the natural map.
* `InfinityCat.thirdCornerIso`: the second object of the arrow below is the third of the arrow.
* `InfinityCat.isIso_map_arrowShiftNat`: the shifted comparison is invertible.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityFoundations
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}}
  {s : (ihom (Δ[1] : SSet.{u})).obj C ⟶ (cofibreDiagrams C : SSet.{u})}

/-- An end of the comparison is the homotopy along a side of the left square. -/
theorem arrowShift_arrowEnd (i : Fin 2) :
    arrowShift s ≫ arrowEnd C i = (s ≫ (cofibreDiagrams C).ι) ▷ Δ[1] ≫ evalHomotopy C
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ leftSquareIncl) := by
  rw [arrowShift, show arrowEnd C i = SSet.evalAt C (stdSimplex.obj₀Equiv.symm i) from rfl,
    comp_evalAt, MonoidalClosed.uncurry_curry, evalHomotopy,
    comp_lift_assoc, comp_lift_assoc]
  refine congrArg (fun p => p ≫ (ihom.ev _).app C) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp only [lift_fst]
    exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl
  · simp only [lift_snd]
    exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl

/-- The comparison at an arrow is the left square of its cofibre diagram. -/
theorem uncurry_lift_arrowShift (x : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    MonoidalClosed.uncurry (lift (SSet.const x) (𝟙 _) ≫ arrowShift s) =
      leftSquareIncl ≫ homOfVertex (s.app _ x).1 := by
  rw [arrowShift, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    show homOfVertex (s.app _ x).1 = lift (𝟙 _) (SSet.const (s.app _ x).1) ≫ (ihom.ev _).app C from
      homVertexEquiv_symm_eq_lift_ev _]
  simp only [← Category.assoc]
  refine congrArg (fun p => p ≫ (ihom.ev _).app C) ?_
  refine CartesianMonoidalCategory.hom_ext _ _
    (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl) ?_
  simp only [Category.assoc, lift_snd, whiskerLeft_snd_assoc, lift_fst_assoc, const_comp,
    comp_const]
  rfl

variable [Quasicategory C]

/-- The comparison as a natural map on the homotopy category of arrows. -/
def arrowShiftNat (hs : s ≫ firstArrow C = 𝟙 _) :
    𝟭 (hoFunctor.obj ((ihom (Δ[1] : SSet.{u})).obj C)) ⟶
      (hoFunctor.map (bottomArrow s)).toFunctor :=
  eqToHom (by rw [hoFunctor.map_id]; rfl) ≫
    hoNatTrans (arrowShift s) (ι₀_arrowShift hs) ι₁_arrowShift

/-- The value of the comparison at an arrow. -/
theorem arrowShiftNat_app (hs : s ≫ firstArrow C = 𝟙 _)
    (x : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    (arrowShiftNat hs).app (hoObj x) = HomotopyCategory.homMk
      (MapEdge.component (arrowShift s) (ι₀_arrowShift hs) ι₁_arrowShift x).toTruncated := by
  rw [arrowShiftNat, NatTrans.comp_app, eqToHom_app]
  exact (Category.id_comp _)

omit [Quasicategory C] in
/-- The second corner of the arrow below is the third corner of the arrow. -/
theorem bottomArrow_section_corner (hs : s ≫ firstArrow C = 𝟙 _) :
    bottomArrow s ≫ s ≫ rectangleCorner C 1 0 = s ≫ rectangleCorner C 1 1 := by
  rw [section_corner_one hs, bottomArrow_end]

/-- The second object of the triangle below is the third object of the triangle. -/
def thirdCornerIso (hs : s ≫ firstArrow C = 𝟙 _) :
    (hoFunctor.map (bottomArrow s)).toFunctor ⋙ (hoFunctor.map s).toFunctor ⋙
        cornerFunctor C 1 0 ≅
      (hoFunctor.map s).toFunctor ⋙ cornerFunctor C 1 1 :=
  eqToIso (by
    have h := congrArg (fun f => (hoFunctor.map f).toFunctor) (bottomArrow_section_corner hs)
    simp only [hoFunctor.map_comp] at h
    exact h)

/-- The second map of a triangle is the comparison on second corners. -/
theorem cornerHom_eq_map_arrowShiftNat (hs : s ≫ firstArrow C = 𝟙 _)
    (x : hoFunctor.obj ((ihom (Δ[1] : SSet.{u})).obj C)) :
    (cornerHom C 1 0 1 1).app ((hoFunctor.map s).toFunctor.obj x) =
      (cornerFunctor C 1 0).map ((hoFunctor.map s).toFunctor.map ((arrowShiftNat hs).app x)) ≫
        (thirdCornerIso hs).hom.app x := by
  obtain ⟨x, rfl⟩ : ∃ w, x = hoObj w := ⟨x.as.as, rfl⟩
  have happ : ∀ {F G : hoFunctor.obj ((ihom (Δ[1] : SSet.{u})).obj C) ⥤ hoFunctor.obj C}
      {i : F ≅ G} {h : F = G}, i = eqToIso h → i.hom.app (hoObj x) =
        eqToHom (Functor.congr_obj h _) := by
    rintro F _ _ rfl rfl
    rfl
  rw [arrowShiftNat_app, happ (i := thirdCornerIso hs) rfl]
  refine (homMk_eq_conj_of_edge_eq _
    (((MapEdge.component (arrowShift s) (ι₀_arrowShift hs) ι₁_arrowShift x).map s).map
      (rectangleCorner C 1 0)) ?_ rfl
    (congrArg (fun f => f.app _ x) (bottomArrow_section_corner hs)).symm).trans ?_
  · refine Eq.trans ?_ (congrArg (fun f => f.app (op ⦋1⦌)
      (MapEdge.component (arrowShift s) (ι₀_arrowShift hs) ι₁_arrowShift x).edge)
        (section_corner_one hs)).symm
    refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _)
    refine congrArg SSet.yonedaEquiv ?_
    rw [Category.assoc, arrowShift_arrowEnd, lift_whiskerRight_assoc, lift_whiskerRight_assoc]
    refine congrArg₂ (fun a e => lift a (𝟙 _) ≫ evalHomotopy C e)
      ((const_comp _ _).trans (const_comp x (s ≫ (cofibreDiagrams C).ι)).symm) ?_
    refine SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
    exact Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
  · exact Category.id_comp _

/-- The image of a vertex under two maps in succession is its image under their composite. -/
theorem hoFunctor_map_obj_hoObj {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (w : X _⦋0⦌) :
    (hoFunctor.map g).toFunctor.obj ((hoFunctor.map f).toFunctor.obj (hoObj w)) =
      hoObj ((f ≫ g).app _ w) :=
  rfl

/-- A map between zero objects is invertible. -/
theorem isIso_of_isZero_ends {A : Type*} [Category A] {X Y : A} (f : X ⟶ Y) (hX : IsZero X)
    (hY : IsZero Y) : IsIso f :=
  ⟨hY.to_ X, hX.eq_of_src _ _, hY.eq_of_src _ _⟩

/-- **The arrow below sends the comparison to an isomorphism.** -/
theorem isIso_map_arrowShiftNat (hs : s ≫ firstArrow C = 𝟙 _)
    (x : hoFunctor.obj ((ihom (Δ[1] : SSet.{u})).obj C)) :
    IsIso ((hoFunctor.map (bottomArrow s)).toFunctor.map ((arrowShiftNat hs).app x)) := by
  obtain ⟨x, rfl⟩ : ∃ w, x = hoObj w := ⟨x.as.as, rfl⟩
  rw [arrowShiftNat_app]
  let e := MapEdge.component (arrowShift s) (ι₀_arrowShift hs) ι₁_arrowShift x
  have hz : ∀ w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌,
      IsZero (hoObj ((bottomArrow s ≫ arrowEnd C 0).app _ w)) := fun w => by
    rw [bottomArrow_start, NatTrans.comp_app_apply, rectangleCorner_app]
    exact isZero_hoObj (isCofiberDiagram_of_mem _).isZero_lower
  refine isIso_of_isIso_ends _ (isIso_of_isZero_ends _
    ((hoFunctor_map_obj_hoObj (bottomArrow s) (arrowEnd C 0) x).symm ▸ hz x)
    ((hoFunctor_map_obj_hoObj (bottomArrow s) (arrowEnd C 0) ((bottomArrow s).app _ x)).symm ▸
      hz _)) ?_
  change IsIso (HomotopyCategory.homMk ((e.map (bottomArrow s)).map (arrowEnd C 1)).toTruncated)
  rw [← isInvertibleEdge_iff_isIso_homMk, Edge.map_edge, Edge.map_edge,
    ← NatTrans.comp_app_apply, bottomArrow_end]
  let g := SSet.yonedaEquiv.symm e.edge ≫ s
  have hS : IsPushoutDiagram
      (topLeftEdge ▷ Δ[1] ≫ MonoidalClosed.uncurry (g ≫ (cofibreDiagrams C).ι)) := by
    have h : topLeftEdge ▷ Δ[1] ≫ MonoidalClosed.uncurry (g ≫ (cofibreDiagrams C).ι) =
        cofiberShapeSquare (homOfVertex (s.app _ x).1) 2 := by
      rw [← uncurry_comp_pre, Category.assoc, Category.assoc,
        show s ≫ (cofibreDiagrams C).ι ≫ (MonoidalClosed.pre topLeftEdge).app C = 𝟙 _ from hs,
        Category.comp_id]
      exact (congrArg MonoidalClosed.uncurry (Equiv.symm_apply_apply _ _)).trans
        (uncurry_lift_arrowShift x)
    rw [h]
    exact (isCofiberDiagram_of_mem _).isPushout_left
  have h := isInvertibleEdge_cofibre_of_isPushout g hS
  rw [← comp_evalAt, Category.assoc] at h
  refine Eq.mp (congrArg C.IsInvertibleEdge ?_) h
  change SSet.yonedaEquiv ((SSet.yonedaEquiv.symm e.edge ≫ s) ≫ rectangleCorner C 1 1) = _
  rw [Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

end InfinityCat
