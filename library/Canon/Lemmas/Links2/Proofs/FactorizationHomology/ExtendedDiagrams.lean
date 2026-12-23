import Canon.Bridge.Proofs.FactorizationHomology.SurfaceExcision.Gaps.Diagrams
import Canon.Bridge.Proofs.InfinityCat.CommaSlice.Iso
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.PointwiseUnit
import Canon.Lemmas.SSet.UliftUniverse

/-!
# Diagrams extended along a functor are pointwise left Kan extensions

`FactorizationHomology.Bridge.IsExtendedAlong` asks that the value of a diagram on the nerve of a
small category at every object be the colimit of its values at the objects of a second category
over that object, through the nerve of the comma category.  It agrees with the pointwise left Kan
extension of `InfinityFoundations`, which uses fibre products with the slices of the nerve: for an
arbitrary functor the nerve of the comma category is that fibre product.

## Main results

* `Published2.Links.FactorizationHomology.isPointwiseLeftKanExtension_self_iff`: a functor extends
  its own restriction exactly when its values are the colimits over the slices.
* `Published2.Links.FactorizationHomology.isExtendedAlong_iff`: the two notions agree.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits SSet
open CartesianMonoidalCategory (fst snd lift)
open Canon.RelativeExtension (commaChain commaChain_obj_last commaChain_obj_castSucc
  commaChain_map_last commaChain_map_castSucc map_heq_of_eq)
open InfinityCat.KanExtensions (comma commaCone)
open InfinityFoundations (IsPointwiseLeftKanExtension sliceOverCone)

universe u

namespace Published2.Links.FactorizationHomology

section Constant

variable {C D E : SSet.{u}} [D.Quasicategory] [E.Quasicategory] (f : C ⟶ D) (G : D ⟶ E)

open InfinityCat InfinityCat.MapEdge InfinityCat.KanExtensions in
/-- A functor is the pointwise left Kan extension of its own restriction along `f`, by the
constant transformation, exactly when its value at every object is the colimit of its values on
the slice over that object. -/
theorem isPointwiseLeftKanExtension_self_iff :
    IsPointwiseLeftKanExtension f (f ≫ G) G (fst C Δ[1] ≫ f ≫ G) ↔
      ∀ d : D _⦋0⦌, IsColimitCocone
        (pullback.snd f (Export.sliceOverVertexForget d) ▷ Δ[1] ≫ sliceOverCone d ≫ G)
        (G.app _ d) := by
  have h₀ : ι₀ ≫ fst C Δ[1] ≫ f ≫ G = f ≫ G := by simp
  have h₁ : ι₁ ≫ fst C Δ[1] ≫ f ≫ G = f ≫ G := by simp
  refine (and_iff_right h₀).trans ((and_iff_right h₁).trans (forall_congr' fun d ↦ ?_))
  let P : SSet.{u} := pullback f (Export.sliceOverVertexForget d)
  let p : P ⟶ C := pullback.fst f _
  let c : P ⊗ Δ[1] ⟶ E :=
    pullback.snd f (Export.sliceOverVertexForget d) ▷ Δ[1] ≫ sliceOverCone d ≫ G
  have c₀ : ι₀ ≫ c = p ≫ f ≫ G := by
    rw [ι₀_comp_assoc, ← Category.assoc ι₀, ι₀_sliceOverCone, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ G) pullback.condition.symm
  have c₁ : ι₁ ≫ c = SSet.const (G.app _ d) := by
    rw [ι₁_comp_assoc, ← Category.assoc ι₁, ι₁_sliceOverCone, const_comp, comp_const]
  have e : p ▷ Δ[1] ≫ fst C Δ[1] ≫ f ≫ G = fst P Δ[1] ≫ p ≫ f ≫ G := by simp
  have a₀ : ι₀ ≫ fst P Δ[1] ≫ p ≫ f ≫ G = p ≫ f ≫ G := by simp
  have a₁ : ι₁ ≫ fst P Δ[1] ≫ p ≫ f ≫ G = p ≫ f ≫ G := by simp
  constructor
  · rintro ⟨σ, hσ₂, hσ₀, hσ⟩
    have k₀ : ι₀ ≫ P ◁ stdSimplex.δ 1 ≫ σ = p ≫ f ≫ G := by
      rw [ι₀_δ_one, hσ₂, e, a₀]
    have hk := (cls_comp_cls_iff _ c (P ◁ stdSimplex.δ 1 ≫ σ) a₀ a₁ c₀ c₁ k₀ hσ.1).2
      ⟨σ, hσ₂.trans e, hσ₀, rfl⟩
    rw [cls_fst, Category.id_comp] at hk
    exact isColimitCocone_of_cls_comp hσ k₀ hσ.1 c₀ c₁ (Edge.id _) (isInvertibleEdge_id _)
      (by rw [constCls_id, Category.comp_id, hk])
  · intro h
    obtain ⟨σ, hσ₂, hσ₀, hσ₁⟩ := (cls_comp_cls_iff _ c c a₀ a₁ c₀ c₁ c₀ c₁).1
      (by rw [cls_fst, Category.id_comp])
    exact ⟨σ, hσ₂.trans e.symm, hσ₀, hσ₁.symm ▸ h⟩

open InfinityCat.KanExtensions in
omit [D.Quasicategory] in
/-- The fibre product with the slice, with its tautological cone, in its two constructions. -/
private theorem exists_iso_pullback (d : D _⦋0⦌) :
    ∃ e : (comma f d : SSet.{u}) ≅ pullback f (Export.sliceOverVertexForget d),
      e.hom ▷ Δ[1] ≫ pullback.snd f (Export.sliceOverVertexForget d) ▷ Δ[1] ≫ sliceOverCone d =
        commaCone f d := by
  have hP : IsPullback (pullback.fst f (Export.sliceOverVertexForget d))
      (pullback.snd f _ ≫ (Export.SliceOverVertexBridge.iso d).hom) f (overVertex.forget d) :=
    (IsPullback.of_hasPullback f (Export.sliceOverVertexForget d)).of_iso
      (Iso.refl _) (Iso.refl _) (Export.SliceOverVertexBridge.iso d) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp [InfinityCat.sliceOverVertexForget_eq])
  refine ⟨(baseChange.isPullback f (overVertex.forget d)).isoIsPullback _ _ hP, ?_⟩
  rw [sliceOverCone_eq, commaCone, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
    Category.assoc, IsPullback.isoIsPullback_hom_snd]

end Constant

noncomputable section

variable {K L : Type} [SmallCategory K] [SmallCategory L] (j : K ⥤ L) (d : L)

/-- The nerve of a small category in a larger universe. -/
private abbrev bigNerve (K : Type) [SmallCategory K] : SSet.{u} :=
  SSet.uliftFunctor.{u, 0}.obj (nerve K)

/-- The map of nerves of a functor, in a larger universe. -/
private abbrev bigNerveMap : bigNerve.{u} K ⟶ bigNerve.{u} L :=
  SSet.uliftFunctor.{u, 0}.map (nerveMap j)

/-- The vertex of the nerve at an object. -/
private abbrev vertexAt : (bigNerve.{u} L) _⦋0⦌ := ⟨ComposableArrows.mk₀ d⟩

/-- A continued chain before its end is the chain of sources. -/
private theorem initialFace_commaChain {m : ℕ}
    (x : ComposableArrows (CostructuredArrow j d) m) :
    (SSet.overVertex.initialFace ⦋m⦌).toOrderHom.monotone.functor ⋙ commaChain j d x =
      (x ⋙ CostructuredArrow.proj j d) ⋙ j :=
  (congrArg (· ⋙ WithTerminal.map x ⋙ Canon.RelativeExtension.commaCone j d)
    (Canon.RelativeExtension.initialFace_topPositions ⦋m⦌)).trans
      (Canon.RelativeExtension.incl_map_commaCone j d x)

/-- A chain of arrows to `d`, as a chain of the slice with its chain of sources. -/
private def toComma : bigNerve.{u} (CostructuredArrow j d) ⟶
    (comma (bigNerveMap.{u} j) (vertexAt.{u} d) : SSet.{u}) where
  app m := ↾fun x ↦ ⟨(⟨⟨commaChain j d x.down⟩, congrArg ULift.up (ComposableArrows.ext₀
      (commaChain_obj_last j d x.down))⟩, ⟨x.down ⋙ CostructuredArrow.proj j d⟩),
        congrArg ULift.up (initialFace_commaChain j d x.down)⟩
  naturality m m' g := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    refine Prod.ext ?_ rfl
    refine Subtype.ext ?_
    exact congrArg ULift.up (Canon.RelativeExtension.commaChain_whiskerLeft j d g.unop x.down)

/-- Arrows over `d` between equal objects with the same arrow of sources are equal. -/
private theorem costructuredArrow_hom_heq {x y x' y' : CostructuredArrow j d} (hx : x = x')
    (hy : y = y') (f : x ⟶ y) (g : x' ⟶ y') (h : HEq f.left g.left) : HEq f g := by
  subst hx hy
  exact heq_of_eq (CostructuredArrow.hom_ext _ _ (eq_of_heq h))

/-- A chain of arrows to `d` is determined by its continued chain and its chain of sources. -/
private theorem comma_chain_ext {m : ℕ} {x x' : ComposableArrows (CostructuredArrow j d) m}
    (h₁ : commaChain j d x = commaChain j d x')
    (h₂ : x ⋙ CostructuredArrow.proj j d = x' ⋙ CostructuredArrow.proj j d) : x = x' := by
  have hobj : ∀ i, x.obj i = x'.obj i := fun i ↦
    Canon.RelativeExtension.costructuredArrow_ext j d (Functor.congr_obj h₂ i)
      ((commaChain_map_last j d x i).symm.trans
        ((map_heq_of_eq h₁ _).trans (commaChain_map_last j d x' i)))
  exact CategoryTheory.Functor.hext hobj fun i i' f ↦
    costructuredArrow_hom_heq j d (hobj i) (hobj i') _ _ (map_heq_of_eq h₂ f)

/-- A chain that ends at `d` and comes from a chain `τ` before its end is the continued chain of
a chain of arrows to `d` with sources `τ`. -/
private theorem exists_comma_chain {m : ℕ} (σ : ComposableArrows L (m + 1))
    (τ : ComposableArrows K m) (hσ : σ.obj (Fin.last _) = d)
    (h : τ ⋙ j = (SSet.overVertex.initialFace ⦋m⦌).toOrderHom.monotone.functor ⋙ σ) :
    ∃ x : ComposableArrows (CostructuredArrow j d) m, commaChain j d x = σ ∧
      x ⋙ CostructuredArrow.proj j d = τ := by
  have hk : ∀ i : Fin (m + 1), σ.obj i.castSucc = j.obj (τ.obj i) := fun i ↦
    (Functor.congr_obj h i).symm
  let hom : ∀ i, j.obj (τ.obj i) ⟶ d := fun i ↦
    eqToHom (hk i).symm ≫ σ.map (homOfLE (Fin.le_last i.castSucc)) ≫ eqToHom hσ
  have hmap : ∀ {i i' : Fin (m + 1)} (f : i ⟶ i'), j.map (τ.map f) = eqToHom (hk i).symm ≫
      σ.map (homOfLE (Fin.castSucc_le_castSucc_iff.2 (leOfHom f))) ≫ eqToHom (hk i') :=
    fun f ↦ Functor.congr_hom h f
  let x : ComposableArrows (CostructuredArrow j d) m :=
    { obj := fun i ↦ CostructuredArrow.mk (hom i)
      map := fun {i i'} f ↦ CostructuredArrow.homMk (τ.map f) (by
        show j.map _ ≫ hom i' = hom i
        rw [hmap]
        simp only [hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [← σ.map_comp_assoc]
        rfl)
      map_id := fun i ↦ CostructuredArrow.hom_ext _ _ (τ.map_id i)
      map_comp := fun f g ↦ CostructuredArrow.hom_ext _ _ (τ.map_comp f g) }
  refine ⟨x, ?_, rfl⟩
  have hobj : ∀ i, (commaChain j d x).obj i = σ.obj i := fun i ↦ by
    induction i using Fin.lastCases with
    | last => exact (commaChain_obj_last j d x).trans hσ.symm
    | cast i => exact (commaChain_obj_castSucc j d x i).trans (hk i).symm
  refine CategoryTheory.Functor.hext hobj fun i i' f ↦ ?_
  induction i' using Fin.lastCases with
  | last =>
    induction i using Fin.lastCases with
    | last =>
      rw [show f = 𝟙 _ from Subsingleton.elim _ _, CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id, hobj]
    | cast i =>
      rw [show f = homOfLE (Fin.le_last i.castSucc) from Subsingleton.elim _ _]
      refine (commaChain_map_last j d x i).trans ?_
      show HEq (hom i) _
      simp [hom]
  | cast i' =>
    induction i using Fin.lastCases with
    | last => exact absurd (leOfHom f) (not_le.2 (Fin.castSucc_lt_last i'))
    | cast i =>
      rw [show f = (homOfLE (leOfHom f) : i.castSucc ⟶ i'.castSucc) from rfl]
      refine (commaChain_map_castSucc j d x
        (homOfLE (Fin.castSucc_le_castSucc_iff.1 (leOfHom f)))).trans ?_
      show HEq (j.map (τ.map _)) _
      rw [hmap]
      simp

/-- The nerve of the comma category is the fibre product with the slice of the nerve. -/
private theorem isIso_toComma : IsIso (toComma.{u} j d) := by
  have : ∀ m, IsIso ((toComma.{u} j d).app m) := fun m ↦ (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · exact NatIso.isIso_of_isIso_app _
  · rintro ⟨x⟩ ⟨x'⟩ h
    exact congrArg ULift.up (comma_chain_ext j d (congrArg (fun z ↦ z.1.1.1.down) h)
      (congrArg (fun z ↦ z.1.2.down) h))
  · rintro ⟨⟨⟨⟨σ⟩, hσ⟩, ⟨τ⟩⟩, hmem⟩
    obtain ⟨x, rfl, rfl⟩ := exists_comma_chain j d σ τ
      (congrArg (fun v : ULift (ComposableArrows L 0) ↦ v.down.obj 0) hσ)
      (congrArg ULift.down (Eq.symm hmem))
    exact ⟨⟨x⟩, rfl⟩

/-- The two cylinders on the arrows to `d` agree. -/
private theorem commaCylinder_eq :
    Canon.RelativeExtension.commaCylinder j d = Canon.NerveSection.commaProj j d := by
  refine CategoryTheory.Functor.hext (fun ⟨i, a⟩ ↦ match i with
    | 0 => rfl
    | 1 => rfl) ?_
  rintro ⟨i, a⟩ ⟨i', a'⟩ ⟨h, g⟩
  match i, i' with
  | 0, 0 =>
    refine heq_of_eq ?_
    show j.map (𝟙 a ≫ g).left = 𝟙 (j.obj a.left) ≫ j.map g.left
    simp
  | 0, 1 => exact heq_of_eq (Category.comp_id a.hom).symm
  | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
  | 1, 1 => exact heq_of_eq (Category.comp_id (𝟙 d)).symm

/-- The tautological cone of the slice, on chains of arrows to `d`. -/
private theorem toComma_commaCone :
    toComma.{u} j d ▷ Δ[1] ≫ commaCone (bigNerveMap.{u} j) (vertexAt.{u} d) =
      Canon.nerveCylinder _ ≫ bigNerveMap.{u} (Canon.NerveSection.commaProj j d) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨⟨x⟩, t⟩ ↦ ?_
  refine congrArg ULift.up ?_
  have e := congrArg (· ⋙ Canon.RelativeExtension.commaCone j d)
    (Canon.RelativeExtension.collapse_topPositions_map (SSet.stdSimplex.objEquiv t) x)
  refine Eq.trans e ?_
  rw [← commaCylinder_eq]
  rfl

/-- The two notions of a diagram extended along a functor of small categories agree: a diagram on
the nerve of `L` is extended from `K` along `j` exactly when it is, by the constant
transformation, the pointwise left Kan extension of its restriction to `K`. -/
theorem isExtendedAlong_iff {X : SSet.{u}} [SSet.Quasicategory X]
    (F : SSet.uliftFunctor.{u, 0}.obj (nerve L) ⟶ X) :
    _root_.FactorizationHomology.Bridge.IsExtendedAlong j F ↔
      IsPointwiseLeftKanExtension (SSet.uliftFunctor.{u, 0}.map (nerveMap j))
        (SSet.uliftFunctor.{u, 0}.map (nerveMap j) ≫ F) F
        (fst _ Δ[1] ≫ SSet.uliftFunctor.{u, 0}.map (nerveMap j) ≫ F) := by
  rw [isPointwiseLeftKanExtension_self_iff]
  have key : ∀ d : L, SSet.IsColimitCylinder
      (Canon.nerveCylinder _ ≫ bigNerveMap.{u} (Canon.NerveSection.commaProj j d) ≫ F)
        (F.app (op ⦋0⦌) (vertexAt.{u} d)) ↔
      InfinityCat.IsColimitCocone
        (pullback.snd (bigNerveMap.{u} j) (Export.sliceOverVertexForget (vertexAt.{u} d)) ▷ Δ[1] ≫
          sliceOverCone (vertexAt.{u} d) ≫ F) (F.app _ (vertexAt.{u} d)) := fun d ↦ by
    obtain ⟨e, he⟩ := exists_iso_pullback (bigNerveMap.{u} j) (vertexAt.{u} d)
    have := isIso_toComma.{u} j d
    let q := toComma.{u} j d ≫ e.hom
    rw [InfinityCat.isColimitCocone_iff_isColimitCylinder,
      ← Category.assoc (Canon.nerveCylinder _), ← toComma_commaCone, ← he,
      ← comp_whiskerRight_assoc, Category.assoc, Category.assoc]
    refine ⟨fun h ↦ ?_, Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso q⟩
    have h' := Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso (inv q) h
    rwa [← comp_whiskerRight_assoc, IsIso.inv_hom_id, id_whiskerRight, Category.id_comp] at h'
  refine ⟨fun h d ↦ ?_, fun h d ↦ (key d).2 (h _)⟩
  obtain ⟨x, rfl⟩ : ∃ x : L, vertexAt.{u} x = d :=
    ⟨d.down.obj 0, congrArg ULift.up (ComposableArrows.ext₀ rfl)⟩
  exact (key x).1 (h x)

end

end Published2.Links.FactorizationHomology
