import Canon.Lemmas.InfinityCat.LinearAdjoint.ActionSections
import Canon.Lemmas.InfinityCat.LinearAdjoint.PairCells

/-!
# Mates as components of a transformation

Let `F` be a linear functor whose underlying functor has a right adjoint `G` and fix an object `n`.
The maps `a ⊗ G n ⟶ G (a ⊗ n)` are the components of a transformation between the values at `G n`
of an action functor and the images under `G` of those at `n`, so invertibility of the mates at the
words of the objects of `A` can be tested on objects that generate under colimits.  Dually for
left adjoints.

## Main results

* `InfinityCat.IsLinearFunctor.exists_rightMateTransformation`: right adjoints.
* `InfinityCat.IsLinearFunctor.exists_leftMateTransformation`: left adjoints.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)
open InfinityCat.MapEdge (component)
open InfinityCat.HomotopyAction CategoryTheory.SegalAction

namespace InfinityCat

open TwoCells

attribute [local instance] TwoCells.homCategoryQCat

variable {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {r' : N ⟶ A} {F : M ⟶ N}

/-- The value of a constant map at a vertex. -/
theorem HomotopyAction.const_obj {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (toBaseHo (SSet.const y : X ⟶ Y)).obj (HomotopyCategory.mk x) = HomotopyCategory.mk y := by
  refine congrArg (HomotopyCategory.mk (V := (truncation 2).obj Y)) ?_
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]

/-- A map over the base and its restrictions to fibres agree on homotopy categories. -/
theorem HomotopyAction.toBaseHo_map_fibreMap {X Y S : SSet.{u}} {q : X ⟶ S} {q' : Y ⟶ S}
    (f : X ⟶ Y) (hf : f ≫ q' = q) (v : S _⦋0⦌)
    {b c : ((truncation 2).obj (fibre q v : SSet.{u})).HomotopyCategory} (g : b ⟶ c)
    [Quasicategory (fibre q v : SSet.{u})] :
    (toBaseHo f).map ((toBaseHo (fibre q v).ι).map g) =
      (toBaseHo (fibre q' v).ι).map ((toBaseHo (fibreMap f hf v)).map g) := by
  obtain ⟨b, rfl⟩ := HomotopyCategory.mk_surjective b
  obtain ⟨c, rfl⟩ := HomotopyCategory.mk_surjective c
  obtain ⟨d, rfl⟩ := exists_homMk_eq g
  rfl

variable [InnerFibration p] [InnerFibration (r ≫ p)] [InnerFibration (r' ≫ p)]

/-- The components of the 2-cell of a homotopy, as classes of edges. -/
theorem HomotopyAction.toHo_twoCell_app_component {C D : SSet.QCat.{u}} {f g : C ⟶ D}
    (h : C.obj ⊗ Δ[1] ⟶ D.obj) (h₀ : ι₀ ≫ h = f.hom) (h₁ : ι₁ ≫ h = g.hom) (k : C.obj _⦋0⦌) :
    (toHo.map (twoCell h h₀ h₁)).app (HomotopyCategory.mk k) =
      HomotopyCategory.homMk (component h h₀ h₁ k).toTruncated :=
  (toHo_twoCell_app h h₀ h₁ k).trans
    (congrArg (fun d : Edge _ _ => HomotopyCategory.homMk d.toTruncated) (Edge.ext rfl))

omit [InnerFibration p] [InnerFibration (r' ≫ p)] in
/-- The edges of a transport commute with the arrows of the fibres. -/
theorem HomotopyAction.map_comp_component [Quasicategory M]
    {L : fibreQCatAt (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋1⦌) ⟶
      fibreQCatAt (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋0⦌)}
    (K : (fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋1⦌) : SSet.{u}) ⊗ Δ[1] ⟶ M)
    (K₀ : ι₀ ≫ K = (fibre (r ≫ p) _).ι) (K₁ : ι₁ ≫ K = L.hom ≫ (fibre (r ≫ p) _).ι)
    {b c : (fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋1⦌) : SSet.{u}) _⦋0⦌}
    (g : HomotopyCategory.mk b ⟶ HomotopyCategory.mk c) :
    (toBaseHo (fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋1⦌)).ι).map g ≫
        (show (toBaseHo (fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋1⦌)).ι).obj
            (HomotopyCategory.mk c) ⟶ (toBaseHo (fibre (r ≫ p) _).ι).obj
              ((HoCat.functor L).obj (HomotopyCategory.mk c)) from
          HomotopyCategory.homMk (component K K₀ K₁ c).toTruncated) =
      (show (toBaseHo (fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋1⦌)).ι).obj
            (HomotopyCategory.mk b) ⟶ (toBaseHo (fibre (r ≫ p) _).ι).obj
              ((HoCat.functor L).obj (HomotopyCategory.mk b)) from
          HomotopyCategory.homMk (component K K₀ K₁ b).toTruncated) ≫
        (toBaseHo (fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋0⦌)).ι).map
          ((HoCat.functor L).map g) := by
  obtain ⟨d, rfl⟩ := exists_homMk_eq g
  exact (homMk_component_square K K₀ K₁ d).symm

omit [InnerFibration p] [InnerFibration (r' ≫ p)] [InnerFibration (r ≫ p)] in
/-- The edges of a transport along a vertex are strongly cocartesian over it. -/
theorem HomotopyAction.isStronglyCocartesian_component [Quasicategory M]
    {L : (fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋1⦌) : SSet.{u}) ⟶
      fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋0⦌)}
    (K : (fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋1⦌) : SSet.{u}) ⊗ Δ[1] ⟶ M)
    (K₀ : ι₀ ≫ K = (fibre (r ≫ p) _).ι) (K₁ : ι₁ ≫ K = L ≫ (fibre (r ≫ p) _).ι)
    (k l : Fin 2) (hkl : SimplexCategory.δ (n := 0) k = SimplexCategory.const ⦋0⦌ ⦋1⦌ l)
    (hK : IsCoCartesianTransformation (r ≫ p) (NDelta.edgeOf.{u} (SimplexCategory.δ k)).edge K)
    (a : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌)
    (b : (fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋1⦌) : SSet.{u}) _⦋0⦌) :
    (toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian
      (eqToHom (baseFunctor_obj_deltaUnderlying a) ≫ vertexHom 1 l)
      (HomotopyCategory.homMk (component K K₀ K₁ b).toTruncated) :=
  IsActionSpan.isStronglyCocartesian_homMk (component K K₀ K₁ b) k l hkl
    ((SSet.yonedaEquiv_comp _ _).symm.trans
      (by rw [Category.assoc, hK.1]; exact component_snd_yonedaEquiv_symm _ b)) (hK.2 b) _

omit [InnerFibration p] [InnerFibration (r ≫ p)] [InnerFibration (r' ≫ p)] in
/-- Arrows of the fibre of `A` over `[1]` lie over the identity of a word. -/
theorem HomotopyAction.isHomLift_word
    {b c : ((truncation 2).obj
      (fibre p (NDelta.pt fun _ : Fin 1 => ⦋1⦌) : SSet.{u})).HomotopyCategory}
    (g : b ⟶ c) (a : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌) :
    (baseFunctor p).IsHomLift (𝟙 ((baseFunctor p).obj (objectWord p a).obj))
      ((toBaseHo (fibre p (NDelta.pt fun _ : Fin 1 => ⦋1⦌)).ι).map g) := by
  rw [show (baseFunctor p).obj (objectWord p a).obj = ordinal 1 from
    baseFunctor_obj_deltaUnderlying a]
  exact ((baseFibreHo p 1).map g).2

omit [InnerFibration p] [InnerFibration (r' ≫ p)] in
/-- An edge of the transport along the last vertex, followed by an isomorphism of the fibre over
`[0]`, is strongly cocartesian over the marked vertex of the word. -/
theorem HomotopyAction.isStronglyCocartesian_component_comp [Quasicategory M]
    {L : fibreQCatAt (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋1⦌) ⟶
      fibreQCatAt (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋0⦌)}
    (K : (fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋1⦌) : SSet.{u}) ⊗ Δ[1] ⟶ M)
    (K₀ : ι₀ ≫ K = (fibre (r ≫ p) _).ι) (K₁ : ι₁ ≫ K = L.hom ≫ (fibre (r ≫ p) _).ι)
    (hK : IsCoCartesianTransformation (r ≫ p)
      (NDelta.edgeOf.{u} (SimplexCategory.δ (0 : Fin 2))).edge K)
    (a : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌)
    (b : (fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋1⦌) : SSet.{u}) _⦋0⦌)
    {c : ((truncation 2).obj (fibre (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋0⦌) :
      SSet.{u})).HomotopyCategory}
    (j : (HoCat.functor L).obj (HomotopyCategory.mk b) ⟶ c) (hj : IsIso j) :
    (toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian (objectWord p a).t
      ((show HomotopyCategory.mk b.1 ⟶ (toBaseHo (fibre (r ≫ p) _).ι).obj
          ((HoCat.functor L).obj (HomotopyCategory.mk b)) from
        HomotopyCategory.homMk (component K K₀ K₁ b).toTruncated) ≫
          (toBaseHo (fibre (r ≫ p) _).ι).map j) := by
  have hl : (toBaseHo r ⋙ baseFunctor p).IsHomLift (𝟙 (ordinal 0))
      ((toBaseHo (fibre (r ≫ p) _).ι).map j) := ((fibreHo p r 0).map j).2
  have := Functor.IsStronglyCocartesian.of_isIso (toBaseHo r ⋙ baseFunctor p) (𝟙 (ordinal 0))
    ((toBaseHo (fibre (r ≫ p) _).ι).map j)
  rw [← Category.comp_id (objectWord p a).t]
  exact @Functor.IsStronglyCocartesian.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (isStronglyCocartesian_component K K₀ K₁ 0 (Fin.last 1) (by decide) hK a b) this

variable [Quasicategory M] [Quasicategory N]

omit [InnerFibration p] [InnerFibration (r ≫ p)] [InnerFibration (r' ≫ p)] [Quasicategory M]
  [Quasicategory N] in
/-- An isomorphism over the identity of a word out of the image of an object transports an
identification with the word back to that object. -/
theorem IsLinearFunctor.exists_wordIsos
    (hF : IsLinearFunctor p r r' F) (hM : IsLeftTensored p r) (hN : IsLeftTensored p r')
    (a : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌)
    {x : ((truncation 2).obj M).HomotopyCategory}
    (hx : (toBaseHo r ⋙ baseFunctor p).obj x = ordinal 1)
    {b : ((truncation 2).obj A).HomotopyCategory}
    (e : (toBaseHo r').obj ((hF.homotopyLinearHom hM hN).toFunctor.obj x) ≅ b)
    (he : (baseFunctor p).IsHomLift (𝟙 ((baseFunctor p).obj (objectWord p a).obj)) e.hom)
    (gA' : b ≅ (objectWord p a).obj)
    (hgA' : (baseFunctor p).IsHomLift (𝟙 ((baseFunctor p).obj (objectWord p a).obj)) gA'.hom) :
    ∃ gA : (toBaseHo r).obj x ≅ (objectWord p a).obj,
      (baseFunctor p).IsHomLift (𝟙 ((baseFunctor p).obj (objectWord p a).obj)) gA.hom ∧
      e.hom ≫ gA'.hom = (hF.homotopyLinearHom hM hN).overIso.hom.app x ≫ gA.hom := by
  have h₁ : (baseFunctor p).IsHomLift (𝟙 ((baseFunctor p).obj (objectWord p a).obj))
      ((hF.homotopyLinearHom hM hN).overIso.app x).hom :=
    (hF.homotopyLinearHom hM hN).isHomLift_app _
      (hx.trans (baseFunctor_obj_deltaUnderlying a).symm)
  refine ⟨((hF.homotopyLinearHom hM hN).overIso.app x).symm ≪≫ e ≪≫ gA',
    ?_, (((hF.homotopyLinearHom hM hN).overIso.app x).hom_inv_id_assoc _).symm⟩
  change (baseFunctor p).IsHomLift _
    (((hF.homotopyLinearHom hM hN).overIso.app x).inv ≫ e.hom ≫ gA'.hom)
  infer_instance

/-- The mates at the words of the objects of the underlying infinity-category of `A` and at a
fixed object are the components of a transformation from the values of an action functor to the
images under the right adjoint of those of an action functor. -/
theorem IsLinearFunctor.exists_rightMateTransformation
    (hF : IsLinearFunctor p r r' F) (hM : IsLeftTensored p r) (hN : IsLeftTensored p r')
    {G : fibreQCatAt (r' ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋0⦌) ⟶
      fibreQCatAt (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋0⦌)}
    (adj : InfinityCat.Adjunction (hF.fibreFunctor 0) G)
    {G₀ : (toBaseHo r' ⋙ baseFunctor p).Fiber (ordinal 0) ⥤
      (toBaseHo r ⋙ baseFunctor p).Fiber (ordinal 0)}
    (adj₀ : (hF.homotopyLinearHom hM hN).fibreFunctor ⊣ G₀)
    (n : (tensoredUnderlying p r' : SSet.{u}) _⦋0⦌) :
    ∃ (H : (deltaUnderlying 1 p : SSet.{u}) ⊗ Δ[1] ⟶ (tensoredUnderlying p r : SSet.{u}))
      (S : _) (S' : _), IsActionFunctor p r S ∧ IsActionFunctor p r' S' ∧
        ι₀ ≫ H = lift (𝟙 _) (SSet.const (G.hom.app _ n)) ≫ S ∧
        ι₁ ≫ H = (lift (𝟙 _) (SSet.const n) ≫ S') ≫ G.hom ∧
        ∀ a, IsInvertibleEdge
            (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ H))) ↔
          IsIso (adj₀.homEquiv
            ((act hM.isTensored_homotopy (objectWord p a)).obj
              (G₀.obj ((fibreHo p r' 0).obj (HomotopyCategory.mk n))))
            ((act hN.isTensored_homotopy (objectWord p a)).obj
              ((fibreHo p r' 0).obj (HomotopyCategory.mk n)))
            (((hF.homotopyLinearHom hM hN).compIso hM.isTensored_homotopy hN.isTensored_homotopy
                (objectWord p a)).hom.app
              (G₀.obj ((fibreHo p r' 0).obj (HomotopyCategory.mk n))) ≫
              (act hN.isTensored_homotopy (objectWord p a)).map
                (adj₀.counit.app ((fibreHo p r' 0).obj (HomotopyCategory.mk n))))) := by
  obtain ⟨T, D, Ht, Hd, hTe, ⟨hHt, Ht₀, Ht₁⟩, hHd, Hd₀, Hd₁⟩ := hM.exists_transports
  obtain ⟨T', D', Ht', Hd', hTe', ⟨hHt', Ht₀', Ht₁'⟩, hHd', Hd₀', Hd₁'⟩ := hN.exists_transports
  obtain ⟨σ, i, j, S, hS, hσ⟩ := exists_actionSection hTe
    ⟨Ht, hHt, Ht₀, Ht₁⟩ ⟨Hd, hHd, Hd₀, Hd₁⟩ (G.hom.app _ n)
  obtain ⟨σ', i', j', S', hS', hσ'⟩ := exists_actionSection hTe'
    ⟨Ht', hHt', Ht₀', Ht₁'⟩ ⟨Hd', hHd', Hd₀', Hd₁'⟩ n
  have hFp : F ≫ r' ≫ p = r ≫ p := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) hF.1)
  obtain ⟨mt, mt₀, mt₁, hmt, hmtrel⟩ := hN.isCoCartesianFibration.exists_fibreMap_comparison
    (D := (DeltaN.{u} 1)ᵒᵖ) F hFp hF.2 (NDelta.edgeOf.{u} (SimplexCategory.δ (0 : Fin 2)))
    (G := T.hom) hHt Ht₀ Ht₁ (G' := T'.hom) hHt' Ht₀' Ht₁'
  obtain ⟨md, md₀, md₁, hmd, hmdrel⟩ := hN.isCoCartesianFibration.exists_fibreMap_comparison
    (D := (DeltaN.{u} 1)ᵒᵖ) F hFp hF.2 (NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 2)))
    (G := D.hom) hHd Hd₀ Hd₁ (G' := D'.hom) hHd' Hd₀' Hd₁'
  let μt : hF.fibreFunctor 1 ≫ T' ⟶ T ≫ hF.fibreFunctor 0 := twoCell mt mt₀ mt₁
  obtain ⟨μd, hμd⟩ := TwoCells.exists_iso_twoCell (f := hF.fibreFunctor 1 ≫ D')
    (g := D ≫ hF.fibreFunctor 0) md md₀ md₁ hmd
  let ρ' : fibreQCatAt (r' ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋1⦌) ⟶
      fibreQCatAt p (NDelta.pt fun _ : Fin 1 => ⦋1⦌) :=
    ObjectProperty.homMk (fibreMap r' rfl _)
  have hρ : hF.fibreFunctor 1 ≫ ρ' = ObjectProperty.homMk (fibreMap r rfl _) :=
    ObjectProperty.hom_ext _ (by
      rw [← cancel_mono (fibre p (NDelta.pt fun _ : Fin 1 => ⦋1⦌)).ι]
      change (fibreMap F hFp _ ≫ fibreMap r' rfl _) ≫ _ = fibreMap r rfl _ ≫ _
      simp only [Category.assoc, fibreMap, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, hF.1])
  obtain ⟨γ, hγ⟩ := TwoCells.exists_pairCell hρ hTe' μt adj n i i' j.hom j'
  obtain ⟨H, H₀, H₁, hH⟩ := TwoCells.exists_transposeCell μd adj γ
  refine ⟨H, S, S', hS, hS', H₀.trans hσ, H₁.trans (congrArg (· ≫ G.hom) hσ'), fun a => ?_⟩
  obtain ⟨hiso, hT⟩ := hγ a
  let γa := (toHo.map γ).app (HomotopyCategory.mk a)
  let ιA := toBaseHo (fibre p (NDelta.pt fun _ : Fin 1 => ⦋1⦌)).ι
  let V : (hF.homotopyLinearHom hM hN).toFunctor.obj (HomotopyCategory.mk (σ.hom.app _ a).1) ⟶
      HomotopyCategory.mk (σ'.hom.app _ a).1 :=
    (toBaseHo (fibre (r' ≫ p) _).ι).map γa
  have hVmap : (toBaseHo r').map V = ιA.map ((HoCat.functor ρ').map γa) :=
    toBaseHo_map_fibreMap r' rfl _ γa
  let gA' : (toBaseHo r').obj (HomotopyCategory.mk (σ'.hom.app _ a).1) ≅ (objectWord p a).obj :=
    ιA.mapIso ((toHo.mapIso i').app (HomotopyCategory.mk a))
  have hgA' : (baseFunctor p).IsHomLift (𝟙 ((baseFunctor p).obj (objectWord p a).obj)) gA'.hom := by
    simp only [gA', Functor.mapIso_hom]
    exact isHomLift_word _ a
  have hVi : IsIso ((toBaseHo r').map V) := hVmap ▸ (ιA.mapIso (@asIso _ _ _ _ _ hiso)).isIso_hom
  have hVl : (baseFunctor p).IsHomLift (𝟙 ((baseFunctor p).obj (objectWord p a).obj))
      ((toBaseHo r').map V) := hVmap ▸ isHomLift_word _ a
  obtain ⟨gA, hgA, hV⟩ := hF.exists_wordIsos hM hN a
    ((fibreHo p r 1).obj (HomotopyCategory.mk (σ.hom.app _ a))).2 (@asIso _ _ _ _ _ hVi)
    hVl gA' hgA'
  let ja := (toHo.mapIso j).app (HomotopyCategory.mk a) ≪≫
    eqToIso (const_obj (G.hom.app _ n) a)
  let ja' := (toHo.mapIso j').app (HomotopyCategory.mk a) ≪≫ eqToIso (const_obj n a)
  let π₀ : HomotopyCategory.mk (σ.hom.app _ a).1 ⟶ Functor.Fiber.fiberInclusion.obj
      ((fibreHo p r 0).obj ((HoCat.functor G).obj (HomotopyCategory.mk n))) :=
    HomotopyCategory.homMk (component Ht Ht₀ Ht₁ (σ.hom.app _ a)).toTruncated ≫
      (toBaseHo (fibre (r ≫ p) _).ι).map ja.hom
  let c₀ : HomotopyCategory.mk (σ.hom.app _ a).1 ⟶ Functor.Fiber.fiberInclusion.obj
      ((fibreHo p r 0).obj (HomotopyCategory.mk (D.hom.app _ (σ.hom.app _ a)))) :=
    HomotopyCategory.homMk (component Hd Hd₀ Hd₁ (σ.hom.app _ a)).toTruncated
  let π₀' : HomotopyCategory.mk (σ'.hom.app _ a).1 ⟶ Functor.Fiber.fiberInclusion.obj
      ((fibreHo p r' 0).obj (HomotopyCategory.mk n)) :=
    HomotopyCategory.homMk (component Ht' Ht₀' Ht₁' (σ'.hom.app _ a)).toTruncated ≫
      (toBaseHo (fibre (r' ≫ p) _).ι).map ja'.hom
  let c₀' : HomotopyCategory.mk (σ'.hom.app _ a).1 ⟶ Functor.Fiber.fiberInclusion.obj
      ((fibreHo p r' 0).obj (HomotopyCategory.mk (D'.hom.app _ (σ'.hom.app _ a)))) :=
    HomotopyCategory.homMk (component Hd' Hd₀' Hd₁' (σ'.hom.app _ a)).toTruncated
  have hc₀ : (toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian (objectWord p a).s c₀ :=
    isStronglyCocartesian_component Hd Hd₀ Hd₁ 1 0 (by decide) hHd a _
  have hc₀' : (toBaseHo r' ⋙ baseFunctor p).IsStronglyCocartesian (objectWord p a).s c₀' :=
    isStronglyCocartesian_component Hd' Hd₀' Hd₁' 1 0 (by decide) hHd' a _
  have hπ₀ : (toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian (objectWord p a).t π₀ :=
    isStronglyCocartesian_component_comp Ht Ht₀ Ht₁ hHt a _ ja.hom ja.isIso_hom
  have hπ₀' : (toBaseHo r' ⋙ baseFunctor p).IsStronglyCocartesian (objectWord p a).t π₀' :=
    isStronglyCocartesian_component_comp Ht' Ht₀' Ht₁' hHt' a _ ja'.hom ja'.isIso_hom
  let ce := TwoCells.componentEdge (f := σ ≫ D) (g := (σ' ≫ D') ≫ G) H H₀ H₁ a
  have hce : IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ H))) ↔
      IsInvertibleEdge ce :=
    ⟨fun h => isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl h,
      fun h => isInvertibleEdge_of_edge_eq (f := ce) rfl h⟩
  refine hce.trans (((isInvertibleEdge_iff_edge ce).trans
    (SSet.isInvertibleEdge_iff_isIso_homMk ce)).trans ?_)
  refine @IsLinearFunctor.isIso_iff_mate_right A M N p r r' F _ _ _ _ hF hM hN _ adj
    (objectWord p a) (HomotopyCategory.mk n) _ _ _ _ gA hgA gA' hgA' π₀ hπ₀ c₀ hc₀ π₀'
    hπ₀' c₀' hc₀' V hV _ ?_ ?_
    (HoCat.component H H₀ H₁ a) rfl _ adj₀
  · -- along the last vertex
    refine (congrArg (· ≫ _) ((Functor.map_comp _ _ _).trans
      (congrArg₂ (· ≫ ·) (hmtrel _).symm (toBaseHo_map_fibreMap F hFp _ ja.hom)))).trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ _) (map_comp_component Ht' Ht₀' Ht₁' γa).symm)
    refine ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).trans
      (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
    let ι' := toBaseHo (fibre (r' ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋0⦌)).ι
    have h := (ι'.map_comp _ _).symm.trans ((congrArg ι'.map
      (hT (const_obj (G.hom.app _ n) a) (const_obj n a))).trans
        ((ι'.map_comp _ _).trans (congrArg₂ (· ≫ ·) rfl (ι'.map_comp _ _))))
    refine Eq.trans ?_ h.symm
    refine congrArg₂ (· ≫ ·) ?_ (congrArg₂ (· ≫ ·) ?_ ?_)
    · exact congrArg ι'.map (toHo_twoCell_app_component (f := hF.fibreFunctor 1 ≫ T')
        (g := T ≫ hF.fibreFunctor 0) mt mt₀ mt₁ (σ.hom.app _ a)).symm
    · refine congrArg ι'.map ?_
      exact congrArg (toBaseHo (fibreMap F hFp _)).map (Iso.trans_hom _ _)
    · rfl
  · refine (congrArg (· ≫ _) (hmdrel _).symm).trans ((Category.assoc _ _ _).trans ?_)
    refine Eq.trans (congrArg (_ ≫ ·) ?_) (map_comp_component Hd' Hd₀' Hd₁' γa).symm
    let ι' := toBaseHo (fibre (r' ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋0⦌)).ι
    have h := (ι'.map_comp _ _).symm.trans (congrArg ι'.map (hH a))
    refine Eq.trans (congrArg₂ (· ≫ ·) (congrArg ι'.map ?_) rfl) h
    exact ((congrArg (fun m => (toHo.map m).app _) hμd).trans
      (toHo_twoCell_app_component (f := hF.fibreFunctor 1 ≫ D') (g := D ≫ hF.fibreFunctor 0)
        md md₀ md₁ (σ.hom.app _ a))).symm

/-- For a left adjoint, the mates at the words of the objects of the underlying infinity-category
of `A` and at a fixed object are the components of a transformation from the images under the left
adjoint of the values of an action functor to the values of an action functor. -/
theorem IsLinearFunctor.exists_leftMateTransformation
    (hF : IsLinearFunctor p r r' F) (hM : IsLeftTensored p r) (hN : IsLeftTensored p r')
    {L : fibreQCatAt (r' ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋0⦌) ⟶
      fibreQCatAt (r ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋0⦌)}
    (adj : InfinityCat.Adjunction L (hF.fibreFunctor 0))
    {L₀ : (toBaseHo r' ⋙ baseFunctor p).Fiber (ordinal 0) ⥤
      (toBaseHo r ⋙ baseFunctor p).Fiber (ordinal 0)}
    (adj₀ : L₀ ⊣ (hF.homotopyLinearHom hM hN).fibreFunctor)
    (n : (tensoredUnderlying p r' : SSet.{u}) _⦋0⦌) :
    ∃ (H : (deltaUnderlying 1 p : SSet.{u}) ⊗ Δ[1] ⟶ (tensoredUnderlying p r : SSet.{u}))
      (S : _) (S' : _), IsActionFunctor p r S ∧ IsActionFunctor p r' S' ∧
        ι₀ ≫ H = (lift (𝟙 _) (SSet.const n) ≫ S') ≫ L.hom ∧
        ι₁ ≫ H = lift (𝟙 _) (SSet.const (L.hom.app _ n)) ≫ S ∧
        ∀ a, IsInvertibleEdge
            (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ H))) ↔
          IsIso ((adj₀.homEquiv
            ((act hN.isTensored_homotopy (objectWord p a)).obj
              ((fibreHo p r' 0).obj (HomotopyCategory.mk n)))
            ((act hM.isTensored_homotopy (objectWord p a)).obj
              (L₀.obj ((fibreHo p r' 0).obj (HomotopyCategory.mk n))))).symm
            ((act hN.isTensored_homotopy (objectWord p a)).map
                (adj₀.unit.app ((fibreHo p r' 0).obj (HomotopyCategory.mk n))) ≫
              ((hF.homotopyLinearHom hM hN).compIso hM.isTensored_homotopy hN.isTensored_homotopy
                (objectWord p a)).inv.app
                (L₀.obj ((fibreHo p r' 0).obj (HomotopyCategory.mk n))))) := by
  obtain ⟨T, D, Ht, Hd, hTe, ⟨hHt, Ht₀, Ht₁⟩, hHd, Hd₀, Hd₁⟩ := hM.exists_transports
  obtain ⟨T', D', Ht', Hd', hTe', ⟨hHt', Ht₀', Ht₁'⟩, hHd', Hd₀', Hd₁'⟩ := hN.exists_transports
  obtain ⟨σ, i, j, S, hS, hσ⟩ := exists_actionSection hTe
    ⟨Ht, hHt, Ht₀, Ht₁⟩ ⟨Hd, hHd, Hd₀, Hd₁⟩ (L.hom.app _ n)
  obtain ⟨σ', i', j', S', hS', hσ'⟩ := exists_actionSection hTe'
    ⟨Ht', hHt', Ht₀', Ht₁'⟩ ⟨Hd', hHd', Hd₀', Hd₁'⟩ n
  have hFp : F ≫ r' ≫ p = r ≫ p := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) hF.1)
  obtain ⟨mt, mt₀, mt₁, hmt, hmtrel⟩ := hN.isCoCartesianFibration.exists_fibreMap_comparison
    (D := (DeltaN.{u} 1)ᵒᵖ) F hFp hF.2 (NDelta.edgeOf.{u} (SimplexCategory.δ (0 : Fin 2)))
    (G := T.hom) hHt Ht₀ Ht₁ (G' := T'.hom) hHt' Ht₀' Ht₁'
  obtain ⟨md, md₀, md₁, hmd, hmdrel⟩ := hN.isCoCartesianFibration.exists_fibreMap_comparison
    (D := (DeltaN.{u} 1)ᵒᵖ) F hFp hF.2 (NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 2)))
    (G := D.hom) hHd Hd₀ Hd₁ (G' := D'.hom) hHd' Hd₀' Hd₁'
  obtain ⟨μt, hμt⟩ := TwoCells.exists_iso_twoCell (f := hF.fibreFunctor 1 ≫ T')
    (g := T ≫ hF.fibreFunctor 0) mt mt₀ mt₁ hmt
  obtain ⟨μd, hμd⟩ := TwoCells.exists_iso_twoCell (f := hF.fibreFunctor 1 ≫ D')
    (g := D ≫ hF.fibreFunctor 0) md md₀ md₁ hmd
  let ρ' : fibreQCatAt (r' ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋1⦌) ⟶
      fibreQCatAt p (NDelta.pt fun _ : Fin 1 => ⦋1⦌) :=
    ObjectProperty.homMk (fibreMap r' rfl _)
  have hρ : hF.fibreFunctor 1 ≫ ρ' = ObjectProperty.homMk (fibreMap r rfl _) :=
    ObjectProperty.hom_ext _ (by
      rw [← cancel_mono (fibre p (NDelta.pt fun _ : Fin 1 => ⦋1⦌)).ι]
      change (fibreMap F hFp _ ≫ fibreMap r' rfl _) ≫ _ = fibreMap r rfl _ ≫ _
      simp only [Category.assoc, fibreMap, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, hF.1])
  obtain ⟨γ, hγ⟩ := TwoCells.exists_copairCell hρ hTe' μt adj n i i' j j'.hom
  obtain ⟨H, H₀, H₁, hH⟩ := TwoCells.exists_cotransposeCell μd adj γ
  refine ⟨H, S, S', hS, hS', H₀.trans (congrArg (· ≫ L.hom) hσ'), H₁.trans hσ, fun a => ?_⟩
  obtain ⟨hiso, hT⟩ := hγ a
  let γa := (toHo.map γ).app (HomotopyCategory.mk a)
  let ιA := toBaseHo (fibre p (NDelta.pt fun _ : Fin 1 => ⦋1⦌)).ι
  let V : HomotopyCategory.mk (σ'.hom.app _ a).1 ⟶
      (hF.homotopyLinearHom hM hN).toFunctor.obj (HomotopyCategory.mk (σ.hom.app _ a).1) :=
    (toBaseHo (fibre (r' ≫ p) _).ι).map γa
  have hVmap : (toBaseHo r').map V = ιA.map ((HoCat.functor ρ').map γa) :=
    toBaseHo_map_fibreMap r' rfl _ γa
  let gA' : (toBaseHo r').obj (HomotopyCategory.mk (σ'.hom.app _ a).1) ≅ (objectWord p a).obj :=
    ιA.mapIso ((toHo.mapIso i').app (HomotopyCategory.mk a))
  have hgA' : (baseFunctor p).IsHomLift (𝟙 ((baseFunctor p).obj (objectWord p a).obj)) gA'.hom := by
    simp only [gA', Functor.mapIso_hom]
    exact isHomLift_word _ a
  have hVi : IsIso ((toBaseHo r').map V) := hVmap ▸ (ιA.mapIso (@asIso _ _ _ _ _ hiso)).isIso_hom
  have hVl : (baseFunctor p).IsHomLift (𝟙 ((baseFunctor p).obj (objectWord p a).obj))
      ((toBaseHo r').map V) := hVmap ▸ isHomLift_word _ a
  have hVi' : (baseFunctor p).IsHomLift (𝟙 ((baseFunctor p).obj (objectWord p a).obj))
      (@asIso _ _ _ _ _ hVi).symm.hom :=
    @IsHomLift.lift_id_inv _ _ _ _ (baseFunctor p) _ _ _ (@asIso _ _ _ _ _ hVi) hVl
  obtain ⟨gA, hgA, hV⟩ := hF.exists_wordIsos hM hN a
    ((fibreHo p r 1).obj (HomotopyCategory.mk (σ.hom.app _ a))).2 (@asIso _ _ _ _ _ hVi).symm
    hVi' gA' hgA'
  let ja := (toHo.mapIso j).app (HomotopyCategory.mk a) ≪≫
    eqToIso (const_obj (L.hom.app _ n) a)
  let ja' := (toHo.mapIso j').app (HomotopyCategory.mk a) ≪≫ eqToIso (const_obj n a)
  let π₀ : HomotopyCategory.mk (σ.hom.app _ a).1 ⟶ Functor.Fiber.fiberInclusion.obj
      ((fibreHo p r 0).obj ((HoCat.functor L).obj (HomotopyCategory.mk n))) :=
    HomotopyCategory.homMk (component Ht Ht₀ Ht₁ (σ.hom.app _ a)).toTruncated ≫
      (toBaseHo (fibre (r ≫ p) _).ι).map ja.hom
  let c₀ : HomotopyCategory.mk (σ.hom.app _ a).1 ⟶ Functor.Fiber.fiberInclusion.obj
      ((fibreHo p r 0).obj (HomotopyCategory.mk (D.hom.app _ (σ.hom.app _ a)))) :=
    HomotopyCategory.homMk (component Hd Hd₀ Hd₁ (σ.hom.app _ a)).toTruncated
  let π₀' : HomotopyCategory.mk (σ'.hom.app _ a).1 ⟶ Functor.Fiber.fiberInclusion.obj
      ((fibreHo p r' 0).obj (HomotopyCategory.mk n)) :=
    HomotopyCategory.homMk (component Ht' Ht₀' Ht₁' (σ'.hom.app _ a)).toTruncated ≫
      (toBaseHo (fibre (r' ≫ p) _).ι).map ja'.hom
  let c₀' : HomotopyCategory.mk (σ'.hom.app _ a).1 ⟶ Functor.Fiber.fiberInclusion.obj
      ((fibreHo p r' 0).obj (HomotopyCategory.mk (D'.hom.app _ (σ'.hom.app _ a)))) :=
    HomotopyCategory.homMk (component Hd' Hd₀' Hd₁' (σ'.hom.app _ a)).toTruncated
  have hc₀ : (toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian (objectWord p a).s c₀ :=
    isStronglyCocartesian_component Hd Hd₀ Hd₁ 1 0 (by decide) hHd a _
  have hc₀' : (toBaseHo r' ⋙ baseFunctor p).IsStronglyCocartesian (objectWord p a).s c₀' :=
    isStronglyCocartesian_component Hd' Hd₀' Hd₁' 1 0 (by decide) hHd' a _
  have hπ₀ : (toBaseHo r ⋙ baseFunctor p).IsStronglyCocartesian (objectWord p a).t π₀ :=
    isStronglyCocartesian_component_comp Ht Ht₀ Ht₁ hHt a _ ja.hom ja.isIso_hom
  have hπ₀' : (toBaseHo r' ⋙ baseFunctor p).IsStronglyCocartesian (objectWord p a).t π₀' :=
    isStronglyCocartesian_component_comp Ht' Ht₀' Ht₁' hHt' a _ ja'.hom ja'.isIso_hom
  let ce := TwoCells.componentEdge (f := (σ' ≫ D') ≫ L) (g := σ ≫ D) H H₀ H₁ a
  have hce : IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ H))) ↔
      IsInvertibleEdge ce :=
    ⟨fun h => isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl h,
      fun h => isInvertibleEdge_of_edge_eq (f := ce) rfl h⟩
  refine hce.trans (((isInvertibleEdge_iff_edge ce).trans
    (SSet.isInvertibleEdge_iff_isIso_homMk ce)).trans ?_)
  refine @IsLinearFunctor.isIso_iff_mate_left A M N p r r' F _ _ _ _ hF hM hN _ adj
    (objectWord p a) (HomotopyCategory.mk n) _ _ _ _ gA hgA gA' hgA' π₀ hπ₀ c₀ hc₀ π₀'
    hπ₀' c₀' hc₀' V ?_ _ ?_ ?_
    (HoCat.component H H₀ H₁ a) rfl _ adj₀
  · exact (congrArg (_ ≫ ·) hV.symm).trans ((@asIso _ _ _ _ _ hVi).hom_inv_id_assoc _)
  · -- along the last vertex
    refine Eq.symm ((congrArg (V ≫ ·) ((Functor.map_comp _ _ _).trans
      (congrArg₂ (· ≫ ·) (hmtrel _).symm (toBaseHo_map_fibreMap F hFp _ ja.hom)))).trans ?_)
    refine ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm).trans ?_
    refine (congrArg (· ≫ _) (map_comp_component Ht' Ht₀' Ht₁' γa)).trans ?_
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
    let ι' := toBaseHo (fibre (r' ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋0⦌)).ι
    have h := ((congrArg (_ ≫ ·) (ι'.map_comp _ _).symm).trans (ι'.map_comp _ _).symm).trans
      ((congrArg ι'.map (hT (const_obj (L.hom.app _ n) a) (const_obj n a))).trans (ι'.map_comp _ _))
    refine Eq.trans (congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) ?_ ?_)) h
    · exact congrArg ι'.map (((congrArg (fun m => (toHo.map m).app _) hμt).trans
        (toHo_twoCell_app_component (f := hF.fibreFunctor 1 ≫ T')
          (g := T ≫ hF.fibreFunctor 0) mt mt₀ mt₁ (σ.hom.app _ a))).symm)
    · refine congrArg ι'.map ?_
      exact congrArg (toBaseHo (fibreMap F hFp _)).map (Iso.trans_hom _ _)
  · -- along the first vertex
    refine Eq.symm ((congrArg (V ≫ ·) (hmdrel _).symm).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (map_comp_component Hd' Hd₀' Hd₁' γa))).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    let ι' := toBaseHo (fibre (r' ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋0⦌)).ι
    refine Eq.trans (congrArg₂ (· ≫ ·) rfl ?_) ((ι'.map_comp _ _).symm.trans
      (congrArg ι'.map (hH a).symm))
    exact congrArg ι'.map (((congrArg (fun m => (toHo.map m).app _) hμd).trans
      (toHo_twoCell_app_component (f := hF.fibreFunctor 1 ≫ D') (g := D ≫ hF.fibreFunctor 0)
        md md₀ md₁ (σ.hom.app _ a))).symm)

end InfinityCat
