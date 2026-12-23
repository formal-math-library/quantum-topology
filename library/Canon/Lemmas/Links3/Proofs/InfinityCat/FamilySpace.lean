import Canon.Bridge.Proofs.HigherCat.Morita.RelativeNerveSpace
import Canon.Lemmas.HigherCat.DeltaPowerTruthValues
import Canon.Lemmas.Links3.InfinityCat.SectionFamily
import Canon.Lemmas.Links3.Proofs.InfinityCat.NerveSections
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.FamilyKan
import Canon.Published3.InfinityCat.SectionCore

/-!
# Spaces of families of sections

For a diagram `F` of quasicategories on `I` and a map `p : X ⟶ nerve I`, the proofs study sections
of the relative nerve of `F` over `p` in families.  A family with the parameters `B` is a section
over `X × B`, which has a given property at each vertex of `B` and whose edges at the vertices of
`X` are equivalences.  The sections over `p` are those of the official relative nerve pulled back
along `p`.  A family is the same as a map from `B` to the official space `Published3.sectionCore` of
the sections with the property, and the space of families over simplices is isomorphic to it.

## Main definitions

* `Published3.Links.NerveFamily.pulledNerve`: the official relative nerve pulled back along `p`.
* `Published3.Links.NerveFamily.familyMap`: a section over `X × B` as a map from `B` to the
  simplicial set of sections.

## Main results

* `Published3.Links.NerveFamily.isFamily_iff`: the families.
* `Published3.Links.NerveFamily.exists_iso`: the space of families.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite Simplicial Limits
open CartesianMonoidalCategory (fst snd lift)
open InfinityCat (sectionSpace homVertexEquiv)

namespace Published3.Links.NerveFamily

open Published3.Links.NerveSection
open Canon.NerveSection (familySpace IsFamily)

variable {I : Type} [SmallCategory I] {X B B' : SSet.{0}} (p : X ⟶ nerve I) (F : I ⥤ SSet.{u})

/-- A simplicial set in the universe of the values. -/
abbrev up (X : SSet.{0}) : SSet.{u} := SSet.uliftFunctor.{u, 0}.obj X

/-- A simplex in the universe of the values. -/
def raise {n : SimplexCategoryᵒᵖ} (x : X.obj n) : (up.{u} X).obj n := ⟨x⟩

/-- The official relative nerve pulled back along `p`. -/
abbrev pulledNerve :
    pullback (Export.relativeNerve.proj (smallDiagram F)) (liftedChains p) ⟶ up.{u} X :=
  pullback.snd _ _

/-- A product in the universe of the values. -/
def prodUp (X B : SSet.{0}) : up.{u} X ⊗ up.{u} B ≅ up.{u} (X ⊗ B) where
  hom := { app := fun _ ↦ ↾fun x ↦ ⟨(x.1.down, x.2.down)⟩ }
  inv := { app := fun _ ↦ ↾fun x ↦ (⟨x.down.1⟩, ⟨x.down.2⟩) }

variable {p F}

/-- The map over `X` of a section over a product. -/
def productMap (t : Canon.NerveSection (fst X B ≫ p) F) : up.{u} X ⊗ up.{u} B ⟶
    pullback (Export.relativeNerve.proj (smallDiagram F)) (liftedChains p) :=
  pullback.lift ((prodUp X B).hom ≫ (mapEquiv t).1) (fst _ _) (by
    rw [Category.assoc, (mapEquiv t).2]
    rfl)

/-- It lies over `X`. -/
theorem productMap_snd (t : Canon.NerveSection (fst X B ≫ p) F) :
    productMap t ≫ pulledNerve p F = fst _ _ :=
  pullback.lift_snd _ _ _

/-- A restricted section is the composite map. -/
theorem mapEquiv_pullback {X' : SSet.{0}} (s : Canon.NerveSection p F) (φ : X' ⟶ X) :
    (mapEquiv (s.pullback φ)).1 = SSet.uliftFunctor.{u, 0}.map φ ≫ (mapEquiv s).1 :=
  (congrArg (· ≫ (smallIso F ≪≫ Export.RelativeNerve.comparison (smallDiagram F)).hom)
    (Canon.RelativeNerve.uliftMap_sectionEquiv s φ)).symm.trans (Category.assoc _ _ _)

/-- Restricting the parameters restricts the map. -/
theorem productMap_along (t : Canon.NerveSection (fst X B ≫ p) F) (ψ : B' ⟶ B) :
    productMap (t.along ψ) = up.{u} X ◁ SSet.uliftFunctor.{u, 0}.map ψ ≫ productMap t := by
  refine pullback.hom_ext ?_ ?_
  · rw [productMap, productMap, Category.assoc, pullback.lift_fst, pullback.lift_fst]
    exact congrArg ((prodUp X B').hom ≫ ·) (mapEquiv_pullback t (X ◁ ψ))
  · rw [productMap_snd, Category.assoc, productMap_snd]
    rfl

/-- A section over a product as a family of sections of the relative nerve. -/
def familyMap (t : Canon.NerveSection (fst X B ≫ p) F) :
    up.{u} B ⟶ (sectionSpace (pulledNerve p F) : SSet.{u}) :=
  sectionFamily (productMap t) (productMap_snd t)

/-- Restricting the parameters restricts the family. -/
theorem familyMap_along (t : Canon.NerveSection (fst X B ≫ p) F) (ψ : B' ⟶ B) :
    familyMap (t.along ψ) = SSet.uliftFunctor.{u, 0}.map ψ ≫ familyMap t := by
  rw [← cancel_mono (sectionSpace (pulledNerve p F)).ι, familyMap, familyMap, sectionFamily,
    sectionFamily, Category.assoc, SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι, productMap_along,
    MonoidalClosed.curry_natural_left]

/-- Every family of sections comes from a section over the product. -/
theorem bijective_familyMap :
    Function.Bijective (familyMap (X := X) (B := B) (p := p) (F := F)) := by
  constructor
  · intro t t' h
    have h₁ : productMap t = productMap t' := MonoidalClosed.curry_injective <| by
      have := congrArg (· ≫ (sectionSpace (pulledNerve p F)).ι) h
      simpa only [familyMap, sectionFamily, SSet.Subcomplex.lift_ι] using this
    have h₂ := congrArg (· ≫ pullback.fst _ _) h₁
    simp only [productMap, pullback.lift_fst, cancel_epi] at h₂
    exact mapEquiv.injective (Subtype.ext h₂)
  · intro f
    let H : up.{u} X ⊗ up.{u} B ⟶ _ :=
      MonoidalClosed.uncurry (f ≫ (sectionSpace (pulledNerve p F)).ι)
    have hH : H ≫ pulledNerve p F = fst _ _ := by
      rw [← MonoidalClosed.uncurry_natural_right, Category.assoc,
        InfinityCat.CatTransfer.sectionSpace_ι_comp, ← MonoidalClosed.curry_natural_left,
        MonoidalClosed.uncurry_curry]
      rfl
    refine ⟨mapEquiv.symm ⟨(prodUp X B).inv ≫ H ≫ pullback.fst _ _, ?_⟩, ?_⟩
    · rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hH]
      rfl
    · rw [← cancel_mono (sectionSpace (pulledNerve p F)).ι, familyMap, sectionFamily,
        SSet.Subcomplex.lift_ι, MonoidalClosed.curry_eq_iff]
      refine pullback.hom_ext ?_ ((productMap_snd _).trans hH.symm)
      rw [productMap, pullback.lift_fst, Equiv.apply_symm_apply, Iso.hom_inv_id_assoc]

/-- The value of a family at a simplex of the parameters. -/
theorem familyMap_app (t : Canon.NerveSection (fst X B ≫ p) F) {n : SimplexCategoryᵒᵖ}
    (b : B.obj n) : (familyMap t).app n (raise b) =
      (familyMap (t.along (SSet.yonedaEquiv.symm b))).app n
        (raise (SSet.stdSimplex.objEquiv.symm (𝟙 n.unop))) := by
  rw [familyMap_along]
  refine congrArg (fun b ↦ (familyMap t).app n (raise b)) ?_
  exact (SSet.yonedaEquiv.apply_symm_apply b).symm

/-- The simplices of a space of families, as simplices of the space of sections. -/
def simplexMap (P : Canon.NerveSection p F → Prop) :
    familySpace p F P ⟶ (sectionSpace (pulledNerve p F) : SSet.{u}) where
  app n := ↾fun t ↦ (familyMap t.1).app n (raise (SSet.stdSimplex.objEquiv.symm (𝟙 n.unop)))
  naturality n m θ := ConcreteCategory.hom_ext _ _ fun t ↦ by
    refine (congrArg (fun f ↦ f.app m (raise (SSet.stdSimplex.objEquiv.symm (𝟙 m.unop))))
      (familyMap_along t.1 (SSet.stdSimplex.map θ.unop))).trans
      (Eq.trans ?_ (NatTrans.naturality_apply (familyMap t.1) θ _))
    refine congrArg (fun x ↦ (familyMap t.1).app m (raise x))
      (SSet.stdSimplex.objEquiv.injective ?_)
    exact (Category.id_comp θ.unop).trans (Category.comp_id θ.unop).symm

/-- The sections of the pulled back relative nerve that come from sections with the property. -/
def sectionsWith (P : Canon.NerveSection p F → Prop) : Set (up.{u} X ⟶
    pullback (Export.relativeNerve.proj (smallDiagram F)) (liftedChains p)) :=
  {σ | σ ≫ pulledNerve p F = 𝟙 _ ∧ ∃ s, P s ∧ σ ≫ pullback.fst _ _ = (mapEquiv s).1}

variable {P : Canon.NerveSection p F → Prop}

/-- The section at a vertex of the parameters. -/
theorem familyMap_vertex (t : Canon.NerveSection (fst X B ≫ p) F) (b : B _⦋0⦌) :
    (homVertexEquiv _ _).symm ((familyMap t).app _ (raise b)).1 ≫ pulledNerve p F = 𝟙 _ ∧
      (homVertexEquiv _ _).symm ((familyMap t).app _ (raise b)).1 ≫ pullback.fst _ _ =
        (mapEquiv (t.atParam b)).1 := by
  have h := InfinityCat.homVertexEquiv_symm_app_eq_lift_comp_uncurry
    (MonoidalClosed.curry (productMap t)) (raise b)
  rw [MonoidalClosed.uncurry_curry] at h
  refine ⟨(congrArg (· ≫ pulledNerve p F) h).trans ?_,
    (congrArg (· ≫ pullback.fst _ _) h).trans ?_⟩
  · rw [Category.assoc, productMap_snd, CartesianMonoidalCategory.lift_fst]
  · rw [Category.assoc, productMap, pullback.lift_fst]
    exact (mapEquiv_pullback t (lift (𝟙 X) (SSet.const b))).symm

/-- It has the property exactly when the vertex of the family does. -/
theorem mem_sectionsWith_iff (t : Canon.NerveSection (fst X B ≫ p) F) (b : B _⦋0⦌) :
    (homVertexEquiv _ _).symm ((familyMap t).app _ (raise b)).1 ∈ sectionsWith P ↔
      P (t.atParam b) := by
  have hv := familyMap_vertex t b
  refine ⟨fun ⟨_, s, hs, e⟩ ↦ ?_, fun h ↦ ⟨hv.1, _, h, hv.2⟩⟩
  obtain rfl := mapEquiv.injective (Subtype.ext (hv.2.symm.trans e))
  exact hs

/-- The values of the sections at a vertex of `X`, in the relative nerve. -/
def valuesAt (a : X _⦋0⦌) :
    (sectionSpace (pulledNerve p F) : SSet.{u}) ⟶ Canon.relativeNerve F :=
  sectionSpace.eval (pulledNerve p F) (raise a) ≫ pullback.fst _ _ ≫
    (smallIso F ≪≫ Export.RelativeNerve.comparison (smallDiagram F)).inv

/-- The values lie over the object under the vertex. -/
theorem base_valuesAt (a : X _⦋0⦌) (m : SimplexCategoryᵒᵖ)
    (x : (sectionSpace (pulledNerve p F) : SSet.{u}).obj m) :
    (show Canon.RelativeNerve.Simplex F m.unop.len from (valuesAt a).app m x).base =
      (Functor.const _).obj ((Canon.NerveSection.chain p a).obj 0) := by
  have h : valuesAt (F := F) a ≫
      (smallIso F ≪≫ Export.RelativeNerve.comparison (smallDiagram F)).hom ≫
        Export.relativeNerve.proj (smallDiagram F) =
        sectionSpace.eval (pulledNerve p F) (raise a) ≫ pulledNerve p F ≫ liftedChains p := by
    rw [valuesAt, ← pullback.condition]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have h₁ : sectionSpace.eval (pulledNerve p F) (raise a) ≫ pulledNerve p F =
      SSet.const (raise a) := by
    rw [sectionSpace.eval, Category.assoc, ← MonoidalClosed.uncurry_natural_right,
      InfinityCat.CatTransfer.sectionSpace_ι_comp, MonoidalClosed.uncurry_curry,
      CartesianMonoidalCategory.lift_fst]
  rw [reassoc_of% h₁] at h
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app h m) x
  refine (congrArg (fun c : ComposableArrows (AsSmall.{u} I) m.unop.len ↦ c ⋙ AsSmall.down)
    h₂).trans ((NatTrans.naturality_apply p (SimplexCategory.const m.unop ⦋0⦌ 0).op a).trans ?_)
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ f ↦ ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.id_comp _)).symm
  exact (Canon.NerveSection.chain p a).map_id 0

/-- The value of a family at a vertex of `X`. -/
theorem valuesAt_familyMap (t : Canon.NerveSection (fst X B ≫ p) F) (a : X _⦋0⦌)
    {m : SimplexCategoryᵒᵖ} (b : B.obj m) :
    (valuesAt a).app m ((familyMap t).app m (raise b)) =
      (Canon.RelativeNerve.sectionEquiv t).1.app m
        (raise ((X.map (SimplexCategory.const m.unop ⦋0⦌ 0).op a, b) : (X ⊗ B).obj m)) := by
  have h₁ : (mapEquiv t).1 = (Canon.RelativeNerve.sectionEquiv t).1 ≫
      (smallIso F ≪≫ Export.RelativeNerve.comparison (smallDiagram F)).hom := rfl
  have h : familyMap t ≫ valuesAt a = (lift (SSet.const (raise a)) (𝟙 _) ≫
      (prodUp X B).hom) ≫ (Canon.RelativeNerve.sectionEquiv t).1 := by
    rw [valuesAt, familyMap, ← Category.assoc, sectionFamily_eval, Category.assoc, productMap,
      pullback.lift_fst_assoc, h₁]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app h m) (raise b)
  rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply] at h₂
  exact h₂.trans (congrArg ((Canon.RelativeNerve.sectionEquiv t).1.app m) rfl)

/-- The edge of a family at a vertex of `X` is an equivalence when the edge of sections is
invertible. -/
theorem isEquivalenceEdge_app (hF : ∀ i, SSet.Quasicategory (F.obj i))
    (t : Canon.NerveSection (fst X B ≫ p) F) (a : X _⦋0⦌) (b : B _⦋1⦌)
    (hb : (familyMap t).app _ (raise b) ∈ (InfinityCat.core _).obj (op ⦋1⦌)) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app (m := op ⦋1⦌)
      ((X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a, b) : (X ⊗ B) _⦋1⦌))) := by
  have := hF ((Canon.NerveSection.chain p a).obj 0)
  let φ := Canon.RelativeNerve.valueMap (valuesAt (p := p) (F := F) a) _ (base_valuesAt a)
  have hx := ((InfinityCat.coreMap φ).app _ ⟨_, hb⟩).2 (𝟙 ⦋1⦌)
  rw [op_id, Functor.map_id_apply, InfinityCat.isInvertibleEdge_iff_isEquivalenceEdge] at hx
  have he := (valuesAt_familyMap t a b).symm
  let e : (X ⊗ B) _⦋1⦌ := (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op a, b)
  have hv : t.app (m := op ⦋1⦌) e = Canon.RelativeNerve.lastValue (F := F)
      ((Canon.RelativeNerve.sectionEquiv t).1.app _ (raise e))
      (Functor.congr_obj ((Canon.RelativeNerve.sectionEquiv t).2 _ (raise e)) _) :=
    (congrArg (fun s : Canon.NerveSection _ F ↦ s.app (m := op ⦋1⦌) e)
      (Canon.RelativeNerve.sectionEquiv.symm_apply_apply t)).symm
  rw [hv, Canon.RelativeNerve.lastValue_congr he _
    ((congrArg (fun y : Canon.RelativeNerve.Simplex F 1 ↦ y.base.obj (Fin.last 1)) he).symm.trans
      (Functor.congr_obj ((Canon.RelativeNerve.sectionEquiv t).2 _ (raise e)) _))]
  exact Canon.RelativeNerve.isEquivalenceEdge_lastValue _ _ _ hx

/-- **Families of sections** with the property `P` are the maps from the parameters to the official
space of the sections with this property. -/
theorem isFamily_iff (hF : ∀ i, SSet.Quasicategory (F.obj i))
    (t : Canon.NerveSection (fst X B ≫ p) F) : IsFamily P t ↔
      SSet.Subcomplex.range (familyMap t) ≤ sectionCore (pulledNerve p F) (sectionsWith P) := by
  constructor
  · rintro ht n _ ⟨⟨b⟩, rfl⟩
    have := Canon.NerveSection.kanComplex_familySpace (p := p) (P := fun _ ↦ True) hF
      fun _ _ _ _ _ ↦ trivial
    refine ⟨?_, fun v ↦ ?_⟩
    · exact Set.mem_of_eq_of_mem (familyMap_app t b)
        (InfinityCat.range_le_core_of_kanComplex (simplexMap fun _ ↦ True) n
          ⟨⟨_, Canon.NerveSection.IsFamily.along (P := fun _ ↦ True) ⟨fun _ ↦ trivial, ht.2⟩ _⟩,
            rfl⟩)
    · exact Set.mem_of_eq_of_mem (NatTrans.naturality_apply (familyMap t) v.op (raise b)).symm
        ((mem_sectionsWith_iff t (B.map v.op b)).2 (ht.1 _))
  · refine fun h ↦ ⟨fun b ↦ (mem_sectionsWith_iff t b).1 ?_, fun ⟨_, b⟩ ⟨a, ha⟩ ↦ ?_⟩
    · have := (h _ ⟨⟨b⟩, rfl⟩).2 (𝟙 _)
      rwa [op_id, Functor.map_id_apply] at this
    · obtain rfl := ha
      exact isEquivalenceEdge_app hF t a b (h _ ⟨⟨b⟩, rfl⟩).1

/-- A standard simplex in the universe of the values. -/
def simplexUp (n : SimplexCategory) :
    SSet.stdSimplex.{u}.obj n ≅ up.{u} (SSet.stdSimplex.{0}.obj n) where
  hom :=
    { app := fun _ ↦ ↾fun x ↦
        raise (SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x)) }
  inv :=
    { app := fun _ ↦ ↾fun x ↦
        SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv x.down) }

/-- A map out of it is a simplex. -/
theorem exists_app_eq {S : SSet.{u}} {n : SimplexCategoryᵒᵖ} (z : S.obj n) :
    ∃ f : up.{u} (SSet.stdSimplex.{0}.obj n.unop) ⟶ S,
      f.app n (raise (SSet.stdSimplex.objEquiv.symm (𝟙 n.unop))) = z :=
  ⟨(simplexUp n.unop).inv ≫ SSet.yonedaEquiv.symm z, SSet.yonedaEquiv.apply_symm_apply z⟩

/-- Such a map is determined by the simplex. -/
theorem hom_ext_app {S : SSet.{u}} {n : SimplexCategoryᵒᵖ}
    {f g : up.{u} (SSet.stdSimplex.{0}.obj n.unop) ⟶ S}
    (h : f.app n (raise (SSet.stdSimplex.objEquiv.symm (𝟙 n.unop))) =
      g.app n (raise (SSet.stdSimplex.objEquiv.symm (𝟙 n.unop)))) : f = g :=
  (cancel_epi (simplexUp n.unop).hom).1 (SSet.yonedaEquiv.injective h)

/-- All its values lie in a subcomplex when the simplex does. -/
theorem range_le_of_app_mem {S : SSet.{u}} {A : S.Subcomplex} {n : SimplexCategoryᵒᵖ}
    {f : up.{u} (SSet.stdSimplex.{0}.obj n.unop) ⟶ S}
    (h : f.app n (raise (SSet.stdSimplex.objEquiv.symm (𝟙 n.unop))) ∈ A.obj n) :
    SSet.Subcomplex.range f ≤ A := by
  rintro m _ ⟨⟨x⟩, rfl⟩
  have e : raise x = (up.{u} (SSet.stdSimplex.{0}.obj n.unop)).map (SSet.stdSimplex.objEquiv x).op
      (raise (SSet.stdSimplex.objEquiv.symm (𝟙 n.unop))) :=
    congrArg raise (SSet.stdSimplex.objEquiv.injective (Category.comp_id _).symm)
  exact Set.mem_of_eq_of_mem ((congrArg (f.app m) e).trans (NatTrans.naturality_apply f _ _))
    (A.map _ h)

/-- **The space of families** is the official space of the sections with the property. -/
theorem exists_iso (hF : ∀ i, SSet.Quasicategory (F.obj i)) (P : Canon.NerveSection p F → Prop) :
    ∃ e : familySpace p F P ≅ (sectionCore (pulledNerve p F) (sectionsWith P) : SSet.{u}),
      e.hom ≫ (sectionCore _ _).ι = simplexMap P := by
  have h : SSet.Subcomplex.range (simplexMap P) ≤
      sectionCore (pulledNerve p F) (sectionsWith P) := by
    rintro n _ ⟨t, rfl⟩
    exact (isFamily_iff hF t.1).1 t.2 _ ⟨_, rfl⟩
  have : IsIso (SSet.Subcomplex.lift (simplexMap P) h) := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun n ↦ (isIso_iff_bijective _).2 ⟨fun t t' e ↦ ?_,
      fun ⟨z, hz⟩ ↦ ?_⟩
    · exact Subtype.ext (bijective_familyMap.1 (hom_ext_app (congrArg Subtype.val e)))
    · obtain ⟨f, hf⟩ := exists_app_eq z
      obtain ⟨t, rfl⟩ := bijective_familyMap.2 f
      exact ⟨⟨t, (isFamily_iff hF t).2 (range_le_of_app_mem (hf ▸ hz))⟩, Subtype.ext hf⟩
  exact ⟨asIso (SSet.Subcomplex.lift (simplexMap P) h), SSet.Subcomplex.lift_ι (simplexMap P) h⟩

end Published3.Links.NerveFamily
