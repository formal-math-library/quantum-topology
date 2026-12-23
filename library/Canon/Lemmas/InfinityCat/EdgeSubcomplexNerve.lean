import Canon.Lemmas.InfinityCat.EdgeSubcomplexMapSpace
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Widesubcategory

/-!
# Subcategories of an infinity-category from subcategories of its homotopy category

A subcategory `C'` of the homotopy category of a simplicial set `X` is given by a set `S` of objects
and a set `W` of morphisms between them that contains the identities and is closed under
composition.  The simplices of `X` all of whose edges have their classes in `C'` are the fibre
product of `X` and the nerve of `C'` over the nerve of the homotopy category.  If `X` is a
quasicategory, the objects of this simplicial set are those of `C'`, and its mapping spaces are the
fibre products of those of `X` and the sets of morphisms of `C'`.

See more: Lurie, *Higher topos theory*, 1.2.11; Gaitsgory and Rozenblyum, *A study in derived
algebraic geometry*, Volume I, Chapter 1, 1.2.6.

## Main definitions

* `InfinityCat.morphismsOf W`: the morphisms of a category that belong to a subcategory.

## Main results

* `InfinityCat.exists_isPullback_edgeSubcomplex_nerve`: the fibre product with the nerve.
* `InfinityCat.mem_edgeSubcomplex_morphismsOf_iff`: the objects.
* `InfinityCat.exists_isPullback_mapSpaceMap_wideSubcategory`: the mapping spaces.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- The map to the nerve of the homotopy category, in dimensions up to two. -/
theorem truncation_map_nerveAdjunction_unit (X : SSet.{u}) :
    (truncation 2).map (nerveAdjunction.unit.app X) =
      Truncated.nerve₂Adj.unit.app ((truncation 2).obj X) := by
  have h₁ : nerveAdjunction.unit.app X = ((coskAdj 2).unit.app X ≫
      (Truncated.cosk 2).map (Truncated.nerve₂Adj.unit.app ((truncation 2).obj X))) ≫
        Nerve.cosk₂Iso.inv.app (hoFunctor.obj X) :=
    ((Adjunction.homEquiv_id _ _).symm.trans (Adjunction.homEquiv_ofNatIsoRight_apply
      ((SSet.coskAdj 2).comp Truncated.nerve₂Adj) Nerve.cosk₂Iso.symm (𝟙 (hoFunctor.obj X)))).trans
      (congrArg (· ≫ _) ((Adjunction.homEquiv_id _ _).trans (Adjunction.comp_unit_app _ _ X)))
  have h : nerveAdjunction.unit.app X ≫ (coskAdj 2).unit.app (nerve (hoFunctor.obj X)) =
      (coskAdj 2).unit.app X ≫
        (Truncated.cosk 2).map (Truncated.nerve₂Adj.unit.app ((truncation 2).obj X)) :=
    (congrArg (· ≫ (coskAdj 2).unit.app (nerve (hoFunctor.obj X))) h₁).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (Nerve.cosk₂Iso.inv_hom_id_app (hoFunctor.obj X))).trans (Category.comp_id _)))
  exact ((coskAdj 2).homEquiv X _).injective (((coskAdj 2).homEquiv_unit _ _ _).trans
    (((coskAdj 2).unit.naturality (nerveAdjunction.unit.app X)).symm.trans
      (h.trans ((coskAdj 2).homEquiv_unit _ _ _).symm)))

/-- The map to the nerve of the homotopy category takes an edge to its class. -/
theorem nerveAdjunction_unit_app_edge {X : SSet.{u}} {x y : X _⦋0⦌} (e : X.Edge x y) :
    (nerveAdjunction.unit.app X).app _ e.edge = ComposableArrows.mk₁ (edgeClass e) := by
  have h : Truncated.nerve₂Adj.unit.app ((truncation 2).obj X) =
      Truncated.HomotopyCategory.homToNerveMk (𝟭 _) :=
    (Adjunction.homEquiv_id _ _).symm
  exact (congrArg (fun f => f.app (op ⟨⦋1⦌, by simp⟩) e.edge)
    ((truncation_map_nerveAdjunction_unit X).trans h)).trans
      (Truncated.HomotopyCategory.homToNerveMk_app_edge _ e.toTruncated)

section Subcategory

variable {D : Type u} [Category.{u} D] {S : ObjectProperty D}
  (W : MorphismProperty S.FullSubcategory) [W.IsMultiplicative]

omit [W.IsMultiplicative] in
/-- The morphisms of a category that belong to its subcategory with objects in `S` and morphisms in
`W`. -/
def morphismsOf : MorphismProperty D := fun x y f =>
  ∃ (hx : S x) (hy : S y), W (ObjectProperty.homMk f : (⟨x, hx⟩ : S.FullSubcategory) ⟶ ⟨y, hy⟩)

/-- The identities among them are those of the objects in `S`. -/
theorem morphismsOf_id_iff (x : D) : morphismsOf W (𝟙 x) ↔ S x :=
  ⟨fun h => h.1, fun h => ⟨h, h, W.id_mem _⟩⟩

/-- They are closed under composition. -/
theorem isStableUnderComposition_morphismsOf : (morphismsOf W).IsStableUnderComposition :=
  ⟨fun _ _ ⟨hx, _, hf⟩ ⟨_, hz, hg⟩ => ⟨hx, hz, W.comp_mem _ _ hf hg⟩⟩

/-- The arrow of an edge in the nerve of a subcategory belongs to the subcategory. -/
theorem morphismsOf_of_comp_wideSubcategoryInclusion_eq
    (f : ComposableArrows (WideSubcategory W) 1) (a : ComposableArrows D 1)
    (h : f ⋙ wideSubcategoryInclusion W ⋙ S.ι = a) : morphismsOf W (a.map' 0 1) := by
  subst h
  exact ⟨(f.obj 0).obj.property, (f.obj 1).obj.property, (f.map' 0 1).property⟩

/-- A chain of arrows of a category lies in a subcategory when its edges do. -/
theorem exists_nerveMap_wideSubcategoryInclusion_eq {n : ℕ} (σ : ComposableArrows D n)
    (h : ∀ e : ⦋1⦌ ⟶ ⦋n⦌, ∃ f : (nerve (WideSubcategory W)) _⦋1⦌,
      (nerveMap (wideSubcategoryInclusion W ⋙ S.ι)).app _ f = (nerve D).map e.op σ) :
    ∃ τ : (nerve (WideSubcategory W)) _⦋n⦌,
      (nerveMap (wideSubcategoryInclusion W ⋙ S.ι)).app _ τ = σ := by
  have h' : ∀ {i j : Fin (n + 1)} (p : i ⟶ j), morphismsOf W (σ.map p) := fun {i j} p =>
    let ⟨f, hf⟩ := h (SimplexCategory.mkOfLe i j (leOfHom p))
    morphismsOf_of_comp_wideSubcategoryInclusion_eq W f _ hf
  let τ : Fin (n + 1) ⥤ WideSubcategory W :=
    { obj := fun i => ⟨⟨σ.obj i, (h' (𝟙 i)).1⟩⟩
      map := fun p => ⟨ObjectProperty.homMk (σ.map p), (h' p).2.2⟩ }
  exact ⟨τ, rfl⟩

/-- The nerve of a subcategory is a simplicial subset of the nerve. -/
theorem mono_nerveMap_wideSubcategoryInclusion :
    Mono (nerveMap (wideSubcategoryInclusion W ⋙ S.ι)) := by
  have : ∀ Δ, Mono ((nerveMap (wideSubcategoryInclusion W ⋙ S.ι)).app Δ) := fun Δ =>
    (mono_iff_injective _).2 fun a b h =>
      CategoryTheory.Functor.ext (fun i => WideSubcategory.ext (ObjectProperty.FullSubcategory.ext
        (congrArg (fun F : ComposableArrows D Δ.unop.len => F.obj i) h))) fun i j f =>
          (wideSubcategoryInclusion W ⋙ S.ι).map_injective ((Functor.congr_hom h f).trans (by
            rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
            rfl))
  exact NatTrans.mono_of_mono_app _

end Subcategory

/-- The preimage of the range of a monomorphism is a fibre product. -/
theorem exists_isPullback_preimage_range {A B Y : SSet.{u}} (m : B ⟶ Y) [Mono m] (f : A ⟶ Y) :
    ∃ t : ((Subcomplex.range m).preimage f : SSet.{u}) ⟶ B,
      IsPullback ((Subcomplex.range m).preimage f).ι t f m := by
  have hr : Subcomplex.range (((Subcomplex.range m).preimage f).ι ≫ f) ≤ Subcomplex.range m := by
    rintro n _ ⟨x, rfl⟩
    exact x.2
  have hm : inv (Subcomplex.toRange m) ≫ m = (Subcomplex.range m).ι :=
    (IsIso.inv_comp_eq _).2 (Subcomplex.toRange_ι m).symm
  refine ⟨Subcomplex.lift _ hr ≫ inv (Subcomplex.toRange m), IsPullback.mk' ?_
    (fun T a b h _ => (cancel_mono _).1 h) fun T a b h => ?_⟩
  · rw [Category.assoc, hm, Subcomplex.lift_ι]
  · have ha : Subcomplex.range a ≤ (Subcomplex.range m).preimage f := by
      rintro n _ ⟨x, rfl⟩
      exact ⟨b.app _ x, (congrArg (fun g : T ⟶ Y => g.app _ x) h).symm⟩
    refine ⟨Subcomplex.lift a ha, Subcomplex.lift_ι _ _, ?_⟩
    rw [← cancel_mono m, ← h, Category.assoc, Category.assoc, hm]
    rfl

variable {X : SSet.{u}} {S : ObjectProperty (hoFunctor.obj X)}
  (W : MorphismProperty S.FullSubcategory) [W.IsMultiplicative]

/-- Let `C'` be the subcategory of the homotopy category of `X` with the objects in `S` and the
morphisms in `W`.  The simplices of `X` all of whose edges have their classes in `C'` are the fibre
product of `X` and the nerve of `C'` over the nerve of the homotopy category. -/
theorem exists_isPullback_edgeSubcomplex_nerve :
    ∃ t : (edgeSubcomplex X (edgesIn (morphismsOf W)) : SSet.{u}) ⟶ nerve (WideSubcategory W),
      IsPullback (edgeSubcomplex X (edgesIn (morphismsOf W))).ι t (nerveAdjunction.unit.app X)
        (nerveMap (wideSubcategoryInclusion W ⋙ S.ι)) := by
  have hm := mono_nerveMap_wideSubcategoryInclusion W
  have hP : ∀ w : X _⦋1⦌, w ∈ edgesIn (morphismsOf W) ↔ ∃ f : (nerve (WideSubcategory W)) _⦋1⦌,
      (nerveMap (wideSubcategoryInclusion W ⋙ S.ι)).app _ f =
        (nerveAdjunction.unit.app X).app _ w := by
    refine fun w => ⟨fun ⟨hx, hy, h⟩ => ?_, fun ⟨f, hf⟩ => ?_⟩
    · exact ⟨ComposableArrows.mk₁ (X₀ := (⟨⟨_, hx⟩⟩ : WideSubcategory W)) (X₁ := ⟨⟨_, hy⟩⟩) ⟨_, h⟩,
        (nerveMap_app_mk₁ _ _).trans (nerveAdjunction_unit_app_edge (Edge.mk' w)).symm⟩
    · exact morphismsOf_of_comp_wideSubcategoryInclusion_eq W f _
        (hf.trans (nerveAdjunction_unit_app_edge (Edge.mk' w)))
  have h : edgeSubcomplex X (edgesIn (morphismsOf W)) = (Subcomplex.range
      (nerveMap (wideSubcategoryInclusion W ⋙ S.ι))).preimage (nerveAdjunction.unit.app X) := by
    ext ⟨⟨n⟩⟩ x
    refine ⟨fun hx => exists_nerveMap_wideSubcategoryInclusion_eq W _ fun e => ?_,
      fun ⟨τ, hτ⟩ e => (hP _).2 ⟨(nerve (WideSubcategory W)).map e.op τ, ?_⟩⟩
    · obtain ⟨f, hf⟩ := (hP _).1 (hx e)
      exact ⟨f, hf.trans (NatTrans.naturality_apply _ _ _)⟩
    · exact (NatTrans.naturality_apply (nerveMap _) e.op τ).trans ((congrArg _ hτ).trans
        (NatTrans.naturality_apply (nerveAdjunction.unit.app X) e.op x).symm)
  rw [h]
  exact exists_isPullback_preimage_range _ _

/-- The objects of the subcategory of `X` are those of `C'`. -/
theorem mem_edgeSubcomplex_morphismsOf_iff (x : X _⦋0⦌) :
    x ∈ (edgeSubcomplex X (edgesIn (morphismsOf W))).obj (op ⦋0⦌) ↔ S (hoObj x) :=
  (mem_edgeSubcomplex_edgesIn_iff x).trans (morphismsOf_id_iff W _)

/-- **Mapping spaces of a subcategory.**  Let `C'` be the subcategory of the homotopy category of a
quasicategory `X` with the objects in `S` and the morphisms in `W`.  The mapping space from `x` to
`y` of the simplices of `X` all of whose edges have their classes in `C'` is the fibre product
`X(x, y) ×_{Hom(x, y)} C'(x, y)`. -/
theorem exists_isPullback_mapSpaceMap_wideSubcategory [Quasicategory X]
    (x y : (edgeSubcomplex X (edgesIn (morphismsOf W)) : SSet.{u}) _⦋0⦌)
    (hx : S (hoObj x.1)) (hy : S (hoObj y.1)) :
    ∃ p : (edgeSubcomplex X (edgesIn (morphismsOf W)) : SSet.{u}).mapSpace x y ⟶
        (Functor.const _).obj ((⟨⟨hoObj x.1, hx⟩⟩ : WideSubcategory W) ⟶ ⟨⟨hoObj y.1, hy⟩⟩),
      IsPullback (mapSpaceMap (edgeSubcomplex X (edgesIn (morphismsOf W))).ι x y) p
        (mapSpaceClass x.1 y.1) ((Functor.const _).map (↾ fun f => f.hom.hom)) := by
  have : MorphismProperty.IsStableUnderComposition (C := ((truncation 2).obj X).HomotopyCategory)
    (morphismsOf W) := isStableUnderComposition_morphismsOf W
  obtain ⟨p, hp⟩ := exists_isPullback_mapSpaceMap (W := morphismsOf W) x y
  let e : {f : hoObj x.1 ⟶ hoObj y.1 // morphismsOf W f} ≃
      ((⟨⟨hoObj x.1, hx⟩⟩ : WideSubcategory W) ⟶ ⟨⟨hoObj y.1, hy⟩⟩) :=
    { toFun f := ⟨ObjectProperty.homMk f.1, f.2.2.2⟩
      invFun f := ⟨f.hom.hom, hx, hy, f.property⟩ }
  exact ⟨p ≫ (Functor.const _).map e.toIso.hom, hp.of_iso (Iso.refl _) (Iso.refl _)
    ((Functor.const _).mapIso e.toIso) (Iso.refl _) ((Category.comp_id _).trans
      (Category.id_comp _).symm) (Category.id_comp _).symm ((Category.comp_id _).trans
        (Category.id_comp _).symm) (Category.comp_id _)⟩

end InfinityCat
