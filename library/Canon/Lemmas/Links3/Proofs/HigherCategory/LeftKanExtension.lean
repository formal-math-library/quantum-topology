import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.PointwiseCones
import Canon.Bridge.Proofs.InfinityCat.CommaSlice.Iso
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.PointwiseUnit

/-!
# Maps out of a nerve that are left Kan extensions

`Canon.NerveSection.IsLeftExtendedMap j G` asks that a map `G` from the nerve of a category `B` to
a quasicategory is, at each object of `B`, the colimit of its values on `A` along `j : A ⥤ B`.  It
is the official `InfinityFoundations.IsPointwiseLeftKanExtension` for the nerve of `j`, the
restriction of `G` to the nerve of `A`, and the identity transformation.

## Main results

* `Published3.Links.isPointwiseLeftKanExtension_iff_isLeftExtendedMap`: the two conditions agree.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits SSet
open CartesianMonoidalCategory (fst)
open InfinityCat (isColimitCocone_iff_isColimitCylinder)
open InfinityFoundations (sliceOverCone IsPointwiseLeftKanExtension)

namespace Published3.Links

universe u

namespace LeftKan

/-- The first degeneracy of the interval after its first or second face is the identity. -/
theorem whiskerLeft_δ_σ_zero (K : SSet.{u}) {i : Fin 3}
    (h : ∀ r, (0 : Fin 2).predAbove (i.succAbove r) = r) :
    K ◁ stdSimplex.δ i ≫ K ◁ stdSimplex.σ (0 : Fin 2) = 𝟙 (K ⊗ Δ[1]) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  exact Prod.ext rfl (SSet.stdSimplex.ext _ _ fun r ↦ h (SSet.stdSimplex.asOrderHom z.2 r))

/-- The first degeneracy of the interval after its last face is constant at the start. -/
theorem whiskerLeft_δ_two_σ_zero (K : SSet.{u}) :
    K ◁ stdSimplex.δ (2 : Fin 3) ≫ K ◁ stdSimplex.σ (0 : Fin 2) = fst K Δ[1] ≫ ι₀ := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  refine Prod.ext rfl (SSet.stdSimplex.ext _ _ fun r ↦ ?_)
  have h : ∀ r : Fin 2, (0 : Fin 2).predAbove ((2 : Fin 3).succAbove r) = 0 := by decide
  exact h (SSet.stdSimplex.asOrderHom z.2 r)

variable {C D E : SSet.{u}} [Quasicategory D] [Quasicategory E] (f : C ⟶ D) (G : D ⟶ E)

/-- The identity exhibits `G` as a left Kan extension of its restriction exactly when the value of
`G` at each object `d` is the colimit of its values over `d`. -/
theorem isPointwiseLeftKanExtension_fst_iff :
    IsPointwiseLeftKanExtension f (f ≫ G) G (fst C Δ[1] ≫ f ≫ G) ↔
      ∀ d : D _⦋0⦌, InfinityCat.IsColimitCocone
        (pullback.snd f (Export.sliceOverVertexForget d) ▷ Δ[1] ≫ sliceOverCone d ≫ G)
        (G.app _ d) := by
  have hc₀ : ∀ d : D _⦋0⦌, ι₀ ≫ pullback.snd f (Export.sliceOverVertexForget d) ▷ Δ[1] ≫
      sliceOverCone d ≫ G = pullback.fst f _ ≫ f ≫ G := fun d ↦ by
    rw [ι₀_comp_assoc, ← Category.assoc ι₀, InfinityCat.KanExtensions.ι₀_sliceOverCone,
      ← pullback.condition_assoc]
  have hc₁ : ∀ d : D _⦋0⦌, ι₁ ≫ pullback.snd f (Export.sliceOverVertexForget d) ▷ Δ[1] ≫
      sliceOverCone d ≫ G = SSet.const (G.app _ d) := fun d ↦ by
    rw [ι₁_comp_assoc, ← Category.assoc ι₁, InfinityCat.KanExtensions.ι₁_sliceOverCone,
      const_comp, comp_const]
  refine ⟨fun h d ↦ ?_, fun h ↦ ⟨?_, ?_, fun d ↦ ?_⟩⟩
  · obtain ⟨σ, h₂, h₀, hk⟩ := h.2.2 d
    let P : SSet.{u} := pullback f (Export.sliceOverVertexForget d)
    let k : P ⊗ Δ[1] ⟶ E := P ◁ stdSimplex.δ 1 ≫ σ
    let p : P ⟶ E := pullback.fst f (Export.sliceOverVertexForget d) ≫ f ≫ G
    have h₂' : P ◁ stdSimplex.δ 2 ≫ σ = fst P Δ[1] ≫ p := h₂.trans (by simp [P, p])
    have hk₀ : ι₀ ≫ k = p := by
      rw [InfinityCat.KanExtensions.ι₀_δ_one, h₂', ι₀_fst_assoc]
    have e := (InfinityCat.MapEdge.cls_comp_cls_iff (fst P Δ[1] ≫ p) _ k (ι₀_fst_assoc _ _)
      (ι₁_fst_assoc _ _) (hc₀ d) (hc₁ d) hk₀ hk.1).2 ⟨σ, h₂', h₀, rfl⟩
    rw [InfinityCat.MapEdge.cls_fst, Category.id_comp] at e
    refine InfinityCat.KanExtensions.isColimitCocone_of_cls_comp hk hk₀ hk.1 (hc₀ d) (hc₁ d)
      (Edge.id _) (InfinityCat.isInvertibleEdge_id _) ?_
    rw [InfinityCat.constCls_id, Category.comp_id, e]
  · simp
  · simp
  · refine ⟨_ ◁ stdSimplex.σ 0 ≫ pullback.snd f (Export.sliceOverVertexForget d) ▷ Δ[1] ≫
      sliceOverCone d ≫ G, ?_, ?_, ?_⟩
    · rw [← Category.assoc, whiskerLeft_δ_two_σ_zero, Category.assoc, hc₀]
      simp
    · rw [← Category.assoc, whiskerLeft_δ_σ_zero _ (by decide), Category.id_comp]
    · rw [← Category.assoc, whiskerLeft_δ_σ_zero _ (by decide), Category.id_comp]
      exact h d

section Comma

open Canon.RelativeExtension

variable {A B : Type} [SmallCategory A] [SmallCategory B] (j : A ⥤ B) (b : B)

/-- Arrows over `b` with equal ends and equal sources are equal. -/
theorem costructuredArrow_hom_heq_of_left {x y x' y' : CostructuredArrow j b} (hx : x = x')
    (hy : y = y') (f : x ⟶ y) (g : x' ⟶ y') (h : HEq f.left g.left) : HEq f g := by
  subst hx hy
  exact heq_of_eq (CostructuredArrow.hom_ext _ _ (eq_of_heq h))

/-- The vertex of the nerve of `B` at an object. -/
abbrev vertex : (uliftFunctor.{u, 0}.obj (nerve B)) _⦋0⦌ :=
  ⟨ComposableArrows.mk₀ b⟩

/-- A chain of the comma category over `b`, continued by `b`, in the slice over `b`. -/
noncomputable def toOver : uliftFunctor.{u, 0}.obj (nerve (CostructuredArrow j b)) ⟶
    overVertex (vertex.{u} b) where
  app _ := ↾fun x ↦ ⟨⟨commaChain j b x.down⟩, ULift.ext _ _ (ComposableArrows.ext₀
    (commaChain_obj_last j b x.down))⟩
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun x ↦
    Subtype.ext (ULift.ext _ _ (commaChain_whiskerLeft j b g.unop x.down))

/-- The nerve of the comma category over `b` is the fibre product of the slice over `b`. -/
theorem isPullback_toOver :
    IsPullback (toOver.{u} j b) (uliftFunctor.{u, 0}.map (nerveMap (CostructuredArrow.proj j b)))
      (overVertex.forget _) (uliftFunctor.{u, 0}.map (nerveMap j)) := by
  refine .of_forall_isPullback_app fun m ↦ (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun ⟨x⟩ ↦ ULift.ext _ _ ?_
    exact (congrArg (· ⋙ WithTerminal.map x ⋙ commaCone j b)
      (initialFace_topPositions m.unop)).trans (incl_map_commaCone j b x)
  · rintro ⟨x⟩ ⟨x'⟩ ⟨h, h'⟩
    replace h : commaChain j b x = commaChain j b x' := congrArg (fun z ↦ z.1.down) h
    replace h' : x ⋙ CostructuredArrow.proj j b = x' ⋙ CostructuredArrow.proj j b :=
      congrArg ULift.down h'
    have hobj : ∀ i, x.obj i = x'.obj i := fun i ↦
      costructuredArrow_ext j b (Functor.congr_obj h' i)
        ((commaChain_map_last j b x i).symm.trans
          ((map_heq_of_eq h _).trans (commaChain_map_last j b x' i)))
    exact ULift.ext _ _ (CategoryTheory.Functor.hext hobj fun i k f ↦
      costructuredArrow_hom_heq_of_left j b (hobj i) (hobj k) _ _ (map_heq_of_eq h' f))
  · rintro ⟨⟨σ₀⟩, hσ⟩ ⟨y₀⟩ h
    obtain ⟨σ, rfl⟩ : ∃ σ : ComposableArrows B (m.unop.len + 1), σ = σ₀ := ⟨σ₀, rfl⟩
    obtain ⟨y, rfl⟩ : ∃ y : ComposableArrows A m.unop.len, y = y₀ := ⟨y₀, rfl⟩
    have hy : y ⋙ j = (overVertex.initialFace m.unop).toOrderHom.monotone.functor ⋙ σ :=
      (congrArg ULift.down h).symm
    have hk : ∀ i : Fin (m.unop.len + 1), j.obj (y.obj i) = σ.obj i.castSucc :=
      fun i ↦ Functor.congr_obj hy i
    have hd : σ.obj (Fin.last _) = b :=
      (congrArg (fun v ↦ (ULift.down v : ComposableArrows B 0).obj 0) hσ :)
    let hom : ∀ i, j.obj (y.obj i) ⟶ b := fun i ↦
      eqToHom (hk i) ≫ σ.map (homOfLE (Fin.le_last i.castSucc)) ≫ eqToHom hd
    have w : ∀ {i k : Fin (m.unop.len + 1)} (f : i ⟶ k), j.map (y.map f) ≫ hom k = hom i := by
      intro i k f
      have e : σ.map (homOfLE (Fin.castSucc_le_castSucc_iff.2 (leOfHom f))) ≫
          σ.map (homOfLE (Fin.le_last k.castSucc)) = σ.map (homOfLE (Fin.le_last i.castSucc)) :=
        (σ.map_comp _ _).symm
      refine (congrArg (· ≫ hom k) (Functor.congr_hom hy f)).trans ?_
      simp only [hom, Category.assoc, eqToHom_trans_assoc]
      exact congrArg (eqToHom (hk i) ≫ ·) ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ eqToHom hd) e)))
    let x : ComposableArrows (CostructuredArrow j b) m.unop.len :=
      { obj := fun i ↦ CostructuredArrow.mk (hom i)
        map := fun f ↦ CostructuredArrow.homMk (y.map f) (w f)
        map_id := fun i ↦ CostructuredArrow.hom_ext _ _ (y.map_id i)
        map_comp := fun f g ↦ CostructuredArrow.hom_ext _ _ (y.map_comp f g) }
    refine ⟨⟨x⟩, Subtype.ext (ULift.ext _ _ ?_), rfl⟩
    show commaChain j b x = σ
    have hobj : ∀ i, (commaChain j b x).obj i = σ.obj i := fun i ↦ by
      induction i using Fin.lastCases with
      | last => exact (commaChain_obj_last j b x).trans hd.symm
      | cast i => exact (commaChain_obj_castSucc j b x i).trans (hk i)
    refine CategoryTheory.Functor.hext hobj fun i k f ↦ ?_
    induction k using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last =>
        rw [show f = 𝟙 _ from Subsingleton.elim _ _, CategoryTheory.Functor.map_id,
          CategoryTheory.Functor.map_id, hobj]
      | cast i =>
        rw [show f = homOfLE (Fin.le_last i.castSucc) from Subsingleton.elim _ _]
        refine (commaChain_map_last j b x i).trans ?_
        show HEq (hom i) _
        simp [hom]
    | cast k =>
      induction i using Fin.lastCases with
      | last => exact absurd (leOfHom f) (not_le.2 (Fin.castSucc_lt_last k))
      | cast i =>
        refine (commaChain_map_castSucc j b x
          (homOfLE (Fin.castSucc_le_castSucc_iff.1 (leOfHom f)))).trans ?_
        exact map_heq_of_eq hy _

/-- The two descriptions of the prism over the comma category agree. -/
theorem commaCylinder_eq_commaProj : commaCylinder j b = Canon.NerveSection.commaProj j b := by
  refine CategoryTheory.Functor.hext (fun ⟨i, x⟩ ↦ match i with
    | 0 => rfl
    | 1 => rfl) ?_
  rintro ⟨i, x⟩ ⟨i', x'⟩ ⟨h, g⟩
  match i, i' with
  | 0, 0 =>
    refine heq_of_eq ?_
    show j.map (𝟙 x ≫ g).left = 𝟙 (j.obj x.left) ≫ j.map g.left
    simp
  | 0, 1 =>
    refine heq_of_eq ?_
    show x.hom = x.hom ≫ 𝟙 b
    simp
  | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
  | 1, 1 =>
    refine heq_of_eq ?_
    show 𝟙 b = 𝟙 b ≫ 𝟙 b
    simp

/-- The tautological cone of the slice over `b` on the comma category is the prism over it. -/
theorem toOver_toConst :
    toOver.{u} j b ▷ Δ[1] ≫ (overVertex.toConst _).h = Canon.nerveCylinder _ ≫
      uliftFunctor.{u, 0}.map (nerveMap (Canon.NerveSection.commaProj j b)) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x⟩, t⟩ ↦ ULift.ext _ _ ?_
  rw [← commaCylinder_eq_commaProj]
  exact congrArg (· ⋙ commaCone j b) (collapse_topPositions_map (stdSimplex.objEquiv t) x)

/-- The fibre product of the official definition is the nerve of the comma category over `b`, and
its cone is the prism over it. -/
theorem exists_isIso_sliceOverCone :
    ∃ e : uliftFunctor.{u, 0}.obj (nerve (CostructuredArrow j b)) ⟶
        pullback (uliftFunctor.{u, 0}.map (nerveMap j)) (Export.sliceOverVertexForget (vertex b)),
      IsIso e ∧ e ▷ Δ[1] ≫ pullback.snd _ _ ▷ Δ[1] ≫ sliceOverCone _ = Canon.nerveCylinder _ ≫
        uliftFunctor.{u, 0}.map (nerveMap (Canon.NerveSection.commaProj j b)) := by
  have hP : IsPullback (uliftFunctor.{u, 0}.map (nerveMap (CostructuredArrow.proj j b)))
      (toOver.{u} j b ≫ (Export.SliceOverVertexBridge.iso (vertex b)).inv)
      (uliftFunctor.{u, 0}.map (nerveMap j)) (Export.sliceOverVertexForget (vertex b)) :=
    (isPullback_toOver j b).flip.of_iso (Iso.refl _) (Iso.refl _)
      (Export.SliceOverVertexBridge.iso (vertex b)).symm (Iso.refl _)
      (by simp) (by simp) (by simp) (by
        rw [InfinityCat.sliceOverVertexForget_eq]
        simp)
  refine ⟨hP.isoPullback.hom, inferInstance, ?_⟩
  rw [← comp_whiskerRight_assoc, hP.isoPullback_hom_snd, InfinityCat.KanExtensions.sliceOverCone_eq,
    comp_whiskerRight_assoc, ← toOver_toConst, ← comp_whiskerRight_assoc (Iso.inv _)]
  simp

end Comma

end LeftKan

open LeftKan in
/-- **Left extended maps.**  Let `j : A ⥤ B` be a functor of small categories and `G` a map from
the nerve of `B` to a quasicategory.  The identity exhibits `G` as a pointwise left Kan extension
of its restriction to `A` exactly when `G` is left extended along `j`. -/
theorem isPointwiseLeftKanExtension_iff_isLeftExtendedMap {A B : Type} [SmallCategory A]
    [SmallCategory B] (j : A ⥤ B) {E : SSet.{u}} [Quasicategory E]
    (G : uliftFunctor.{u, 0}.obj (nerve B) ⟶ E) :
    IsPointwiseLeftKanExtension (uliftFunctor.{u, 0}.map (nerveMap j))
        (uliftFunctor.{u, 0}.map (nerveMap j) ≫ G) G
        (fst _ _ ≫ uliftFunctor.{u, 0}.map (nerveMap j) ≫ G) ↔
      Canon.NerveSection.IsLeftExtendedMap j G := by
  have key : ∀ b : B, InfinityCat.IsColimitCocone
      (pullback.snd (uliftFunctor.{u, 0}.map (nerveMap j))
        (Export.sliceOverVertexForget (vertex b)) ▷ Δ[1] ≫ sliceOverCone _ ≫ G)
        (G.app _ (vertex b)) ↔
      IsColimitCylinder (Canon.nerveCylinder _ ≫
        uliftFunctor.{u, 0}.map (nerveMap (Canon.NerveSection.commaProj j b)) ≫ G)
        (G.app _ (vertex b)) := by
    intro b
    obtain ⟨e, he, h⟩ := exists_isIso_sliceOverCone.{u} j b
    rw [isColimitCocone_iff_isColimitCylinder, ← reassoc_of% h]
    refine ⟨fun hk ↦ Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso e hk, fun hk ↦ ?_⟩
    have := Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso (inv e) hk
    rwa [← comp_whiskerRight_assoc, IsIso.inv_hom_id, id_whiskerRight, Category.id_comp] at this
  rw [isPointwiseLeftKanExtension_fst_iff]
  refine ⟨fun h b ↦ (key b).1 (h _), fun h d ↦ ?_⟩
  obtain ⟨b, rfl⟩ : ∃ b : B, d = vertex b :=
    ⟨(d.down : ComposableArrows B 0).obj 0, ULift.ext _ _ (ComposableArrows.ext₀ rfl)⟩
  exact (key b).2 (h b)

end Published3.Links
