/-
Graph functors on the surfaces without marked points.
-/
import Canon.Bordism.ExtendedTQFT
import Canon.DGGPR.GraphFunctor
import Canon.Lemmas.CGP.CylinderMap
import Canon.Lemmas.CGP.VoidGluing
import Canon.Lemmas.DGGPR.MappingCylinder
import Canon.Lemmas.DGGPR.PlainCobordism
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Graph functors on the surfaces without marked points

A symmetric monoidal functor on decorated cobordisms to complex vector spaces, read on surfaces
without marked points and on bordisms without ribbons, is a theory on extended surfaces.

## Main results

* `FurtherTheory.GraphTheory.exists_extendedTheory`: that theory, with its maps and its unit.
-/

open scoped Manifold ContDiff TensorProduct
open BordismB CategoryTheory MonoidalCategory Set DGGPR
open DGGPR.DecoratedSurface (ofExtended)
open DGGPR.DecoratedCobordism (plain)

noncomputable section

universe v u

namespace FurtherTheory.GraphTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B D A' B' : DecoratedSurface C}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of the empty figure is empty. -/
theorem map_empty_figure {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] (j : X → Y) {F : BordismFigure C X}
    (hF : F = (∅, ∅)) : F.map j = (∅, ∅) := by
  subst hF
  exact Prod.ext (image_empty _) (image_empty _)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The empty figure is the union of the images of two empty figures. -/
theorem empty_figure_eq_union {X Y Z : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] [TopologicalSpace Z]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Z] (f : X → Z) (g : Y → Z)
    {F : BordismFigure C Z} {G : BordismFigure C X} {G' : BordismFigure C Y}
    (hF : F = (∅, ∅)) (hG : G = (∅, ∅)) (hG' : G' = (∅, ∅)) :
    F.1 = (G.map f).1 ∪ (G'.map g).1 ∧ F.2 = (G.map f).2 ∪ (G'.map g).2 := by
  rw [map_empty_figure f hG, map_empty_figure g hG', hF]
  exact ⟨(union_empty _).symm, (union_empty _).symm⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A disjoint union of surfaces without marked points has no marked point. -/
theorem marks_sum (hA : A.marks = ∅) (hB : B.marks = ∅) : (A.sum B).marks = ∅ := by
  show MarkedPoint.inl '' A.marks ∪ MarkedPoint.inr '' B.marks = ∅
  simp [hA, hB]

/-- Cobordisms without ribbons compose as their extended bordisms are glued. -/
theorem isGluing_plain (hA : A.marks = ∅) (hB : B.marks = ∅) (hD : D.marks = ∅)
    {W₁ : ExtendedBordismB A.toExtendedSurface B.toExtendedSurface}
    {W₂ : ExtendedBordismB B.toExtendedSurface D.toExtendedSurface}
    {X : ExtendedBordismB A.toExtendedSurface D.toExtendedSurface}
    {j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier} (h : W₁.IsGluing W₂ X j₁ j₂) :
    (plain hA hB W₁.toBordismB W₁.weight).IsGluing (plain hB hD W₂.toBordismB W₂.weight)
      (plain hA hD X.toBordismB X.weight) := by
  obtain ⟨hg, β, hβ, hw⟩ := h
  have hX := CobordismGraph.figure_withoutRibbons (C := C) hA hD X.toBordismB
  obtain ⟨h1, h2⟩ := empty_figure_eq_union j₁ j₂ hX
    (CobordismGraph.figure_withoutRibbons (C := C) hA hB W₁.toBordismB)
    (CobordismGraph.figure_withoutRibbons (C := C) hB hD W₂.toBordismB)
  refine ⟨j₁, j₂, hg, ?_, Eq.trans ?_ h1, h2, β, hβ, hw⟩
  · exact (CobordismGraph.support_withoutRibbons hA hD _).trans
      ((union_empty _).symm.trans (congrArg₂ (· ∪ ·)
        ((congrArg (image j₁) (CobordismGraph.support_withoutRibbons hA hB _)).trans
          (image_empty _)).symm
        ((congrArg (image j₂) (CobordismGraph.support_withoutRibbons hB hD _)).trans
          (image_empty _)).symm))
  · ext z
    refine ⟨fun h => h.1, fun h => ?_⟩
    exact absurd ((congrArg Prod.fst hX).subset h) (notMem_empty z)

/-- Cobordisms without ribbons are tensored as their extended bordisms are. -/
theorem isDisjointUnion_plain (hA : A.marks = ∅) (hB : B.marks = ∅) (hA' : A'.marks = ∅)
    (hB' : B'.marks = ∅) (W : ExtendedBordismB A.toExtendedSurface B.toExtendedSurface)
    (W' : ExtendedBordismB A'.toExtendedSurface B'.toExtendedSurface) :
    (plain hA hB W.toBordismB W.weight).IsDisjointUnion (plain hA' hB' W'.toBordismB W'.weight)
      (plain (marks_sum hA hA') (marks_sum hB hB') (W.sum W').toBordismB (W.sum W').weight) := by
  obtain ⟨h1, h2⟩ := empty_figure_eq_union (Z := (W.toBordismB.sum W'.toBordismB).carrier)
    (⇑(Diffeomorph.refl (𝓡∂ (2 + 1)) (W.toBordismB.sum W'.toBordismB).carrier ∞) ∘ Sum.inl)
    (⇑(Diffeomorph.refl (𝓡∂ (2 + 1)) (W.toBordismB.sum W'.toBordismB).carrier ∞) ∘ Sum.inr)
    (CobordismGraph.figure_withoutRibbons (C := C) (marks_sum hA hA') (marks_sum hB hB') _)
    (CobordismGraph.figure_withoutRibbons (C := C) hA hB W.toBordismB)
    (CobordismGraph.figure_withoutRibbons (C := C) hA' hB' W'.toBordismB)
  exact ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _, h1, h2, rfl⟩

/-- A diffeomorphism of bordisms is one of the cobordisms without ribbons on them. -/
theorem isDiffeomorphic_plain (hA : A.marks = ∅) (hB : B.marks = ∅)
    {W W' : BordismB A.surface B.surface} {n n' : ℤ}
    (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.carrier) (hψ : CGP.IsBordismEquiv W W' ψ)
    (hn : n = n') : (plain hA hB W n).IsDiffeomorphic (plain hA hB W' n') := by
  exact ⟨ψ, hψ, (map_empty_figure ψ (CobordismGraph.figure_withoutRibbons hA hB W)).trans
    (CobordismGraph.figure_withoutRibbons hA hB W').symm, hn⟩

/-- The cylinder over a surface without marked points is an identity cylinder. -/
theorem isMappingCylinder_plain_cylinder (hA : A.marks = ∅) :
    (plain hA hA (BordismB.cylinder A.surface) 0).IsMappingCylinder
      (Diffeomorph.refl _ A.surface.carrier _) := by
  refine ⟨cylinderDiffeomorph A.surface, CGP.isCylinderMap_cylinder A.surface, ?_, rfl⟩
  simp only [plain, CobordismGraph.figure_withoutRibbons]
  refine Prod.ext ?_ rfl
  ext z
  simp only [verticalFigure, hA]
  exact ⟨fun h => h.elim, fun ⟨p, hp, _⟩ => hp.elim⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A surface without marked points is that of its extended surface. -/
theorem eq_ofExtended (hA : A.marks = ∅) : A = ofExtended A.toExtendedSurface := by
  obtain ⟨E, m, hm, hi⟩ := A
  obtain rfl : m = (∅ : Set (MarkedPoint C E.surface)) := hA
  rfl

section

variable (obj : DecoratedSurface C → ModuleCat.{0} ℂ)

/-- The space of a surface without marked points, read on its extended surface. -/
abbrev readIso (hA : A.marks = ∅) : obj A ≅ obj (ofExtended A.toExtendedSurface) :=
  eqToIso (congrArg obj (eq_ofExtended hA))

end

variable {obj : DecoratedSurface C → ModuleCat.{0} ℂ}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}

/-- Reading on extended surfaces commutes with the maps of cobordisms without ribbons. -/
theorem map_plain_readIso (hA : A.marks = ∅) (hB : B.marks = ∅)
    (W : BordismB A.surface B.surface) (n : ℤ) :
    map (plain hA hB W n) ≫ (readIso obj hB).hom = (readIso obj hA).hom ≫
      map (plain (S := ofExtended A.toExtendedSurface) (S' := ofExtended B.toExtendedSurface)
        rfl rfl W n) := by
  obtain ⟨E, m, hm, hi⟩ := A
  obtain ⟨E', m', hm', hi'⟩ := B
  obtain rfl : m = (∅ : Set (MarkedPoint C E.surface)) := hA
  obtain rfl : m' = (∅ : Set (MarkedPoint C E'.surface)) := hB
  exact (Category.comp_id _).trans (Category.id_comp _).symm

variable {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{0} ℂ) ≅ obj DecoratedSurface.empty}

variable (μ) in
/-- The monoidal isomorphism, read on extended surfaces. -/
abbrev readTensor (E E' : ExtendedSurface) :
    obj (ofExtended E) ⊗ obj (ofExtended E') ≅ obj (ofExtended (E.sum E')) :=
  μ (ofExtended E) (ofExtended E') ≪≫
    readIso obj (A := (ofExtended E).sum (ofExtended E')) (marks_sum rfl rfl)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Reading commutes with the monoidal isomorphism in the first factor. -/
theorem readTensor_left (hA : A.marks = ∅) (E : ExtendedSurface) :
    ((readIso obj hA).hom ▷ obj (ofExtended E)) ≫ (readTensor μ A.toExtendedSurface E).hom =
      (μ A (ofExtended E)).hom ≫ (readIso obj (marks_sum hA rfl)).hom := by
  obtain ⟨E', m, hm, hi⟩ := A
  obtain rfl : m = (∅ : Set (MarkedPoint C E'.surface)) := hA
  show ((𝟙 (obj _)) ▷ _) ≫ _ = _
  rw [id_whiskerRight, Category.id_comp]
  rfl

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Reading commutes with the monoidal isomorphism in the second factor. -/
theorem readTensor_right (hB : B.marks = ∅) (E : ExtendedSurface) :
    (obj (ofExtended E) ◁ (readIso obj hB).hom) ≫ (readTensor μ E B.toExtendedSurface).hom =
      (μ (ofExtended E) B).hom ≫
        (readIso obj (A := (ofExtended E).sum B) (marks_sum rfl hB)).hom := by
  obtain ⟨E', m, hm, hi⟩ := B
  obtain rfl : m = (∅ : Set (MarkedPoint C E'.surface)) := hB
  show (_ ◁ (𝟙 (obj _))) ≫ _ = _
  rw [whiskerLeft_id, Category.id_comp]
  rfl

/-- **The theory on extended surfaces** of a symmetric monoidal functor on decorated cobordisms:
its maps are those of the bordisms without ribbons, and `1` of the empty surface is the same. -/
theorem exists_extendedTheory (h : IsGraphFunctor obj map μ u) :
    ∃ Z : ExtendedTQFTB fun S => obj (ofExtended S),
      Z.unit.symm 1 = u.hom.hom (1 : ℂ) ∧
        ∀ (S S' : ExtendedSurface) (X : ExtendedBordismB S S'),
          Z.map X = (map (plain (S := ofExtended S) (S' := ofExtended S') rfl rfl
            X.toBordismB X.weight)).hom := by
  let P : ∀ {S S' : ExtendedSurface}, ExtendedBordismB S S' →
      (obj (ofExtended S) ⟶ obj (ofExtended S')) :=
    fun X => map (plain (S := ofExtended _) (S' := ofExtended _) rfl rfl X.toBordismB X.weight)
  have hnat : ∀ {S S' T T' : ExtendedSurface} (W : ExtendedBordismB S T)
      (W' : ExtendedBordismB S' T'),
      (readTensor μ S S').hom ≫ P (W.sum W') = (P W ⊗ₘ P W') ≫ (readTensor μ T T').hom := by
    intro S S' T T' W W'
    have h1 := h.μ_natural _ _ _ (isDisjointUnion_plain (A := ofExtended (C := C) S)
      (B := ofExtended T) (A' := ofExtended S') (B' := ofExtended T') rfl rfl rfl rfl W W')
    have h2 := map_plain_readIso (map := map) (A := (ofExtended (C := C) S).sum (ofExtended S'))
      (B := (ofExtended T).sum (ofExtended T')) (marks_sum rfl rfl) (marks_sum rfl rfl)
      (W.sum W').toBordismB (W.sum W').weight
    show ((μ (ofExtended S) (ofExtended S')).hom ≫ (readIso obj
        (A := (ofExtended (C := C) S).sum (ofExtended S')) (marks_sum rfl rfl)).hom) ≫
        map (plain (S := ofExtended (S.sum S')) (S' := ofExtended (T.sum T')) rfl rfl
          (W.sum W').toBordismB (W.sum W').weight) =
      (P W ⊗ₘ P W') ≫ (μ (ofExtended T) (ofExtended T')).hom ≫ (readIso obj
        (A := (ofExtended (C := C) T).sum (ofExtended T')) (marks_sum rfl rfl)).hom
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun f => (μ _ _).hom ≫ f) h2.symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (eq_whisker h1.symm _).trans (Category.assoc _ _ _)
  refine ⟨{
    map := fun X => (P X).hom
    tensor := fun S S' => (readTensor μ S S').toLinearEquiv
    unit := u.toLinearEquiv.symm
    map_congr := ?_
    map_gluing := ?_
    map_cylinder := ?_
    map_sum := ?_
    map_associator := ?_
    map_leftUnitor := ?_
    map_rightUnitor := ?_
    map_braiding := ?_ }, rfl, fun S S' X => rfl⟩
  · intro S S' W W' ψ ho hi hout hn
    exact congrArg ModuleCat.Hom.hom (h.map_congr _ _
      (isDiffeomorphic_plain (A := ofExtended (C := C) S) (B := ofExtended S') rfl rfl ψ
        ⟨ho, hi, hout⟩ hn))
  · intro S S' S'' W₁ W₂ X j₁ j₂ hg
    exact congrArg ModuleCat.Hom.hom (h.map_comp _ _ _ (isGluing_plain (A := ofExtended (C := C) S)
      (B := ofExtended S') (D := ofExtended S'') rfl rfl rfl hg))
  · intro S
    exact congrArg ModuleCat.Hom.hom (h.map_id (ofExtended S) _
      (isMappingCylinder_plain_cylinder (A := ofExtended (C := C) S) rfl))
  · intro S S' T T' W W' x y
    exact congrArg (fun f : MonoidalCategory.tensorObj (obj (ofExtended S)) (obj (ofExtended S')) ⟶
      obj (ofExtended (T.sum T')) => f.hom (x ⊗ₜ[ℂ] y)) (hnat W W')
  · intro S S' S'' x y z
    have hX : (((ofExtended (C := C) S).sum (ofExtended S')).sum (ofExtended S'')).marks = ∅ :=
      marks_sum (marks_sum rfl rfl) rfl
    have hY : ((ofExtended (C := C) S).sum ((ofExtended S').sum (ofExtended S''))).marks = ∅ :=
      marks_sum rfl (marks_sum rfl rfl)
    have hf := ClosedOrientedManifold.preserves_sumAssoc S.surface S'.surface S''.surface
    have hass := h.associativity (ofExtended S) (ofExtended S') (ofExtended S'') _
      (DecoratedCobordism.isMappingCylinder_plainRelabel hX hY
        (ClosedOrientedManifold.sumAssoc S.surface S'.surface S''.surface) hf)
    have hl := readTensor_left (μ := μ) (A := (ofExtended (C := C) S).sum (ofExtended S'))
      (marks_sum rfl rfl) S''
    have hr := readTensor_right (μ := μ) (B := (ofExtended (C := C) S').sum (ofExtended S''))
      (marks_sum rfl rfl) S
    have hm := map_plain_readIso (map := map) hX hY
      ((BordismB.cylinder _).relabelIn
        (ClosedOrientedManifold.sumAssoc S.surface S'.surface S''.surface) hf) 0
    refine (congrArg (fun v => (P _).hom v)
      (congrArg (fun f : MonoidalCategory.tensorObj (obj ((ofExtended S).sum (ofExtended S')))
        (obj (ofExtended S'')) ⟶ _ =>
        f.hom ((μ _ _).hom.hom (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) hl)).trans ?_
    refine Eq.trans ?_ (congrArg (fun f : MonoidalCategory.tensorObj (obj (ofExtended S))
        (obj ((ofExtended S').sum (ofExtended S''))) ⟶ _ =>
      f.hom (x ⊗ₜ[ℂ] (μ _ _).hom.hom (y ⊗ₜ[ℂ] z))) hr).symm
    refine (congrArg (fun f : obj (((ofExtended S).sum (ofExtended S')).sum (ofExtended S'')) ⟶ _ =>
      f.hom ((μ _ _).hom.hom ((μ _ _).hom.hom (x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z))) hm).symm.trans ?_
    exact congrArg (readIso obj hY).hom.hom
      (congrArg (fun f : MonoidalCategory.tensorObj
          (MonoidalCategory.tensorObj (obj (ofExtended S)) (obj (ofExtended S')))
          (obj (ofExtended S'')) ⟶ _ =>
        f.hom ((x ⊗ₜ[ℂ] y) ⊗ₜ[ℂ] z)) hass)
  · intro S v x
    have hX : ((DecoratedSurface.empty (C := C)).sum (ofExtended S)).marks = ∅ :=
      marks_sum rfl rfl
    have hv : u.hom.hom (u.toLinearEquiv.symm v) = v := u.toLinearEquiv.apply_symm_apply v
    have hf := ClosedOrientedManifold.preserves_emptySum S.surface
    have hu := h.left_unitality (ofExtended S) _
      (DecoratedCobordism.isMappingCylinder_plainRelabel hX (S' := ofExtended S) rfl
        (ClosedOrientedManifold.emptySum S.surface) hf)
    have hm := map_plain_readIso (map := map) hX (B := ofExtended (C := C) S) rfl
      ((BordismB.cylinder _).relabelIn (ClosedOrientedManifold.emptySum S.surface) hf) 0
    refine Eq.trans ?_ (congrArg (fun f : MonoidalCategory.tensorObj (𝟙_ (ModuleCat.{0} ℂ))
        (obj (ofExtended S)) ⟶ _ =>
      f.hom ((u.toLinearEquiv.symm v) ⊗ₜ[ℂ] x)) hu).symm
    refine Eq.trans (congrArg (fun f : obj ((DecoratedSurface.empty (C := C)).sum (ofExtended S)) ⟶
      _ => f.hom ((μ DecoratedSurface.empty (ofExtended S)).hom.hom (v ⊗ₜ[ℂ] x))) hm).symm ?_
    exact congrArg (fun t => (map _).hom ((μ DecoratedSurface.empty (ofExtended S)).hom.hom
      (t ⊗ₜ[ℂ] x))) hv.symm
  · intro S x v
    have hX : ((ofExtended (C := C) S).sum DecoratedSurface.empty).marks = ∅ :=
      marks_sum rfl rfl
    have hv : u.hom.hom (u.toLinearEquiv.symm v) = v := u.toLinearEquiv.apply_symm_apply v
    have hf := ClosedOrientedManifold.preserves_sumEmpty S.surface
    have hu := h.right_unitality (ofExtended S) _
      (DecoratedCobordism.isMappingCylinder_plainRelabel hX (S' := ofExtended S) rfl
        (ClosedOrientedManifold.sumEmpty S.surface) hf)
    have hm := map_plain_readIso (map := map) hX (B := ofExtended (C := C) S) rfl
      ((BordismB.cylinder _).relabelIn (ClosedOrientedManifold.sumEmpty S.surface) hf) 0
    refine Eq.trans ?_ (congrArg (fun f : MonoidalCategory.tensorObj (obj (ofExtended S))
        (𝟙_ (ModuleCat.{0} ℂ)) ⟶ _ =>
      f.hom (x ⊗ₜ[ℂ] (u.toLinearEquiv.symm v))) hu).symm
    refine Eq.trans (congrArg (fun f : obj ((ofExtended S).sum (DecoratedSurface.empty (C := C))) ⟶
      _ => f.hom ((μ (ofExtended S) DecoratedSurface.empty).hom.hom (x ⊗ₜ[ℂ] v))) hm).symm ?_
    exact congrArg (fun t => (map _).hom ((μ (ofExtended S) DecoratedSurface.empty).hom.hom
      (x ⊗ₜ[ℂ] t))) hv.symm
  · intro S S' x y
    have hX : ((ofExtended (C := C) S).sum (ofExtended S')).marks = ∅ := marks_sum rfl rfl
    have hY : ((ofExtended (C := C) S').sum (ofExtended S)).marks = ∅ := marks_sum rfl rfl
    have hf := ClosedOrientedManifold.preserves_sumComm S.surface S'.surface
    have hb := h.braided (ofExtended S) (ofExtended S') _
      (DecoratedCobordism.isMappingCylinder_plainRelabel hX hY
        (ClosedOrientedManifold.sumComm S.surface S'.surface) hf)
    have hm := map_plain_readIso (map := map) hX hY
      ((BordismB.cylinder _).relabelIn (ClosedOrientedManifold.sumComm S.surface S'.surface) hf) 0
    refine (congrArg (fun f : obj ((ofExtended S).sum (ofExtended S')) ⟶ _ =>
      f.hom ((μ _ _).hom.hom (x ⊗ₜ[ℂ] y))) hm).symm.trans ?_
    exact congrArg (readIso obj hY).hom.hom
      (congrArg (fun f : MonoidalCategory.tensorObj (obj (ofExtended S)) (obj (ofExtended S')) ⟶ _ => f.hom (x ⊗ₜ[ℂ] y)) hb)

end FurtherTheory.GraphTheory

end
