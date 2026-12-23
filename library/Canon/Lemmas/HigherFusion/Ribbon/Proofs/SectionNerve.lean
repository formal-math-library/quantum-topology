import Canon.Bridge.Proofs.InfinityCat.TheoremA
import Canon.Lemmas.FoundationalLemmas.Cofinal.WeakEquivalence
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.Lemmas.HigherFusion.Ribbon.Proofs.BraidedComplete
import Canon.Lemmas.HigherFusion.Ribbon.Proofs.SimplexSections
import Canon.Lemmas.InfinityCat.Proofs.FirstVertexEquivalence
import Canon.Lemmas.TangleGeneral.Fibration.Trivial

/-!
# `Brd` through the sections of families of calculi

The simplices of `Brd` are families of graphical calculi, and the sections of such a family are a
calculus.  So the simplices of `Brd` have a functor to the category of calculi and their
equivalences.  Its comma categories consist of the families with a map from a constant family, and
these form a contractible space, since the source of an equivalence of families is a trivial
fibration.  So the functor is a weak equivalence on nerves, by Quillen's Theorem A.

## Main definition

* `Supplements.mapsFrom G`: the families with a map from the constant family at a calculus `G`.

## Main results

* `Supplements.rlp_monomorphisms_source`
* `Supplements.isWeakEquivalence_nerveMap_simplexSections`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherFusion HomotopicalAlgebra
open CartesianMonoidalCategory
open scoped SSet.modelCategoryQuillen

noncomputable section

/-- A functor to structured arrows is an equivalence if it is so on arrows and objects. -/
theorem CategoryTheory.Functor.isEquivalence_toStructuredArrow {A B C : Type*} [Category* A]
    [Category* B] [Category* C] {P : A ⥤ B} [P.Faithful] {S : B ⥤ C} {G : C}
    {u : ∀ a, G ⟶ S.obj (P.obj a)} (h : ∀ {a b} (f : a ⟶ b), u a ≫ S.map (P.map f) = u b)
    (hf : ∀ {a b} (g : P.obj a ⟶ P.obj b), u a ≫ S.map g = u b → ∃ f, P.map f = g)
    (he : ∀ b (v : G ⟶ S.obj b), ∃ a, ∃ e : P.obj a ≅ b, u a ≫ S.map e.hom = v) :
    (P.toStructuredArrow G S u h).IsEquivalence where
  faithful := ⟨fun e => P.map_injective (congrArg CommaMorphism.right e)⟩
  full := ⟨fun g => (hf g.right (StructuredArrow.w g)).imp fun _ e => StructuredArrow.hom_ext _ _ e⟩
  essSurj := ⟨fun v => (he v.right v.hom).imp fun _ ⟨e, w⟩ => ⟨StructuredArrow.isoMk e w⟩⟩

namespace Supplements

/-- **The source of an equivalence of families of calculi is a trivial fibration.** -/
theorem rlp_monomorphisms_source : (MorphismProperty.monomorphisms SSet.{1}).rlp
    (calculusNerves.flip.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) := by
  obtain ⟨j, _, hj⟩ := exists_isIso_invSpace_braidedSpace isSegalSpace_braidedSpace.1
  have : Fibration (calculusNerves.flip.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) := by
    have := fibration_invSpace_ι_of_kanComplex isSegalSpace_braidedSpace.1
    have := fibration_source_braidedSpace
    have h := equivalenceStrings.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
    have h' : calculusNerves.flip.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = j ≫
        (invSpace braidedSpace).ι ≫ braidedSpace.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op ≫
          inv (equivalenceStrings.app (op ⦋0⦌)) := by
      rw [← Category.assoc, hj, ← Category.assoc, ← h, Category.assoc, IsIso.hom_inv_id]
      exact (Category.comp_id _).symm
    rw [h']
    infer_instance
  refine TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence
    (isWeakEquivalence_σ_calculusNerves.of_comp_left ?_)
  rw [← SimplexCategory.δ_one_eq_const]
  exact (congrArg IsWeakEquivalence (SimplicialObject.δ_comp_σ_succ calculusNerves.flip)).mpr
    (isWeakEquivalence_id _)

variable (G : CalculusFamilies ⦋0⦌)

/-- The families of calculi over simplices with a map from the constant family at `G`. -/
def mapsFrom : SSet.{1} where
  obj n := Σ F : Brd.obj n, ((constantCalculi n.unop).obj G ⟶ toFamily ⟨n, F⟩)
  map θ := ↾fun s => ⟨Brd.map θ s.1, (CalculusFamilies.restrict θ.unop).map s.2⟩

variable {G}

/-- The simplices of `Brd` of these families. -/
def mapsFrom.family : (mapsFrom G).Elements ⥤ Brd.Elements where
  obj x := ⟨x.1, x.2.1⟩
  map f := ⟨f.1, congrArg Sigma.fst f.2⟩

/-- The map from the constant family to a family. -/
def mapsFrom.hom (x : (mapsFrom G).Elements) :
    (constantCalculi x.1.unop).obj G ⟶ toFamily (family.obj x) :=
  x.2.2

/-- The map from the constant family restricts to faces. -/
theorem mapsFrom.mapFace_hom {x y : (mapsFrom G).Elements} (f : x ⟶ y) :
    mapFace (family.map f) (hom x) = hom y := by
  have key {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (s : (mapsFrom G).obj m)
      (t : (mapsFrom G).obj n) (h : (mapsFrom G).map θ s = t) :
      mapFace (x := ⟨m, s.1⟩) (y := ⟨n, t.1⟩) ⟨θ, congrArg Sigma.fst h⟩ s.2 = t.2 := by
    subst h
    exact Category.comp_id _
  exact key f.1 x.2 y.2 f.2

/-- The maps to the sections are natural. -/
theorem mapsFrom.sectionsEquiv_hom {x y : (mapsFrom G).Elements} (f : x ⟶ y) :
    sectionsEquiv G _ (hom x) ≫ simplexSections.map (family.map f) = sectionsEquiv G _ (hom y) :=
  (sectionsEquiv_naturality (family.map f) (hom x)).trans
    (congrArg (sectionsEquiv G _) (mapFace_hom f))

variable (G) in
/-- They are the maps to the sections of the families. -/
def mapsFrom.toArrows : (mapsFrom G).Elements ⥤ StructuredArrow G simplexSections :=
  family.toStructuredArrow G simplexSections (fun x => sectionsEquiv G (family.obj x) (hom x))
    sectionsEquiv_hom

/-- A face that respects the maps from the constant family. -/
theorem mapsFrom.exists_family_map_eq {x y : (mapsFrom G).Elements}
    (g : family.obj x ⟶ family.obj y) (h : mapFace g (hom x) = hom y) :
    ∃ f : x ⟶ y, family.map f = g := by
  have key {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (s : (mapsFrom G).obj m) (t₁ : Brd.obj n)
      (t₂ : (constantCalculi n.unop).obj G ⟶ toFamily ⟨n, t₁⟩) (h₁ : Brd.map θ s.1 = t₁)
      (h₂ : mapFace (x := ⟨m, s.1⟩) (y := ⟨n, t₁⟩) ⟨θ, h₁⟩ s.2 = t₂) :
      (mapsFrom G).map θ s = ⟨t₁, t₂⟩ := by
    subst h₁
    exact congrArg (Sigma.mk _) ((Category.comp_id _).symm.trans h₂)
  exact ⟨⟨g.1, key g.1 x.2 y.2.1 y.2.2 g.2 h⟩, rfl⟩

/-- The faces are those of the simplices of `Brd`. -/
instance mapsFrom.faithful_family : (family (G := G)).Faithful :=
  ⟨fun h => Subtype.ext (congrArg Subtype.val h :)⟩

/-- The maps from constant families are all maps to the sections. -/
instance mapsFrom.isEquivalence_toArrows : (toArrows G).IsEquivalence :=
  Functor.isEquivalence_toStructuredArrow sectionsEquiv_hom
    (fun g h => exists_family_map_eq g ((sectionsEquiv G _).injective
      ((sectionsEquiv_naturality _ _).symm.trans h)))
    fun y v => ⟨⟨y.1, y.2, (sectionsEquiv G y).symm v⟩, Iso.refl y,
      (congrArg (_ ≫ ·) (simplexSections.map_id y)).trans ((Category.comp_id _).trans
        ((sectionsEquiv G y).apply_symm_apply v))⟩

/-- The string of one equivalence that a map from a constant family gives. -/
def mapsFrom.string : mapsFrom G ⟶ calculusNerves.flip _⦋1⦌ where
  app _ := ↾fun s => ComposableArrows.mk₁ s.2
  naturality m n θ := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    exact ComposableArrows.ext₁ (C := CalculusFamilies n.unop) rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The map from a constant family that a string of one equivalence is. -/
def mapsFrom.ofString {n : SimplexCategory} (t : (nerve (CalculusFamilies n)) _⦋1⦌)
    (h : ComposableArrows.left t = (constantCalculi n).obj G) : (mapsFrom G).obj (op n) :=
  ⟨⟨(ComposableArrows.right t).diagram, (ComposableArrows.right t).property⟩,
    eqToHom h.symm ≫ ComposableArrows.hom t⟩

/-- It is the map of the string. -/
theorem mapsFrom.ofString_string {n : SimplexCategory} (s : (mapsFrom G).obj (op n)) :
    ofString (string.app (op n) s) rfl = s :=
  congrArg (Sigma.mk s.1) (Category.id_comp s.2)

/-- It gives the string back. -/
theorem mapsFrom.string_ofString {n : SimplexCategory} (t : (nerve (CalculusFamilies n)) _⦋1⦌)
    (h : ComposableArrows.left t = (constantCalculi n).obj G) :
    string.app (op n) (ofString t h) = t := by
  obtain ⟨A, B, f, rfl⟩ := ComposableArrows.mk₁_surjective t
  obtain rfl : A = _ := h
  exact congrArg (ComposableArrows.mk₁ (C := CalculusFamilies n)) (Category.id_comp f)

/-- The strings determine the maps. -/
instance mapsFrom.mono_string : Mono (string (G := G)) := by
  have (n : SimplexCategoryᵒᵖ) : Mono ((string (G := G)).app n) := (mono_iff_injective _).2 <| by
    intro s s' e
    have key {t t' : (nerve (CalculusFamilies n.unop)) _⦋1⦌} (e : t = t') (h h') :
        ofString (G := G) t h = ofString t' h' := by
      subst e
      rfl
    exact (ofString_string s).symm.trans ((key e _ _).trans (ofString_string s'))
  exact NatTrans.mono_of_mono_app _

variable (G) in
/-- **The maps from the constant families at a calculus form a contractible space.** -/
theorem isWeakEquivalence_toUnit_mapsFrom : IsWeakEquivalence (toUnit (mapsFrom G)) := by
  refine isWeakEquivalence_of_rlp_monomorphisms ?_
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {f g} sq => ?_⟩
  have := rlp_monomorphisms_source (∂Δ[n] : (Δ[n] : SSet.{1}).Subcomplex).ι inferInstance
  let v : (calculusNerves.flip _⦋0⦌) _⦋0⦌ := (nerveEquiv (C := CalculusFamilies ⦋0⦌)).symm G
  have sq' : CommSq (f ≫ mapsFrom.string) (∂Δ[n] : (Δ[n] : SSet.{1}).Subcomplex).ι
      (calculusNerves.flip.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (SSet.const v) :=
    ⟨SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun _ =>
      ComposableArrows.ext₀ (C := CalculusFamilies m.unop) rfl⟩
  let t := SSet.yonedaEquiv sq'.lift
  have ht : ComposableArrows.left (C := CalculusFamilies ⦋n⦌) (n := 1) t =
      (constantCalculi ⦋n⦌).obj G :=
    congrArg (fun h => ComposableArrows.left (C := CalculusFamilies ⦋n⦌) (n := 0)
      (h.app (op ⦋n⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 _)))) sq'.fac_right
  refine ⟨⟨⟨SSet.yonedaEquiv.symm (mapsFrom.ofString t ht), ?_, toUnit_unique _ _⟩⟩⟩
  refine (cancel_mono mapsFrom.string).1 ((Category.assoc _ _ _).trans ?_)
  refine Eq.trans (congrArg (_ ≫ ·) ?_) sq'.fac_left
  exact (SSet.yonedaEquiv_symm_comp _ _).trans ((congrArg SSet.yonedaEquiv.symm
    (mapsFrom.string_ofString t ht)).trans (SSet.yonedaEquiv.symm_apply_apply _))

/-- **The sections of the families of calculi over simplices are a weak equivalence** from the
simplices of `Brd` to the calculi. -/
theorem isWeakEquivalence_nerveMap_simplexSections :
    IsWeakEquivalence (nerveMap simplexSections) := by
  refine FoundationalLemmas.Cofinal.isWeakEquivalence_of_isCofinal
    (InfinityCat.isCofinal_nerveMap_of_isContractible simplexSections fun G => ?_)
  refine SSet.isContractible_iff_isWeakEquivalence_toUnit.2 ((isWeakEquivalence_toUnit_iff
    (isWeakEquivalence_nerveMap_of_isEquivalence (mapsFrom.toArrows G))).1 ?_)
  exact (isWeakEquivalence_toUnit_iff
    (CobordismGeneral.FirstVertex.isWeakEquivalence_firstVertex (mapsFrom G))).2
      (isWeakEquivalence_toUnit_mapsFrom G)

end Supplements

end
