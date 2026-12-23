import Canon.Bridge.Proofs.InfinityCat.LinearTransform.GeneratedEquivalence
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.LinearFunctorEdges
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.TransformationAction
import Canon.Lemmas.InfinityCat.LinearAdjoint.Underlying
import Canon.Lemmas.InfinityCat.LinearConservative
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.LinearAdjoint

/-!
# Restriction of linear functors along an affine map is conservative

Let `f : A ⟶ B`, `g : A ⟶ C` and `h : B ⟶ E` be symmetric monoidal functors with right adjoints of
`g` and `h`, such that the value at the unit of the right adjoint of `h` is the image of that of the
right adjoint of `g`, and `h` satisfies the projection formula.  Then a transformation of functors
from `B` to `C`, linear over `A`, is invertible if it is after the right adjoint `E ⟶ B`: an object
`b` of `B` is, after a linear functor `B ⟶ C`, a retract of the object over `E` that it gives.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.3.

## Main results

* `FurtherTheorems.PerfectTransforms.isConservative_linearRestriction`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace FurtherTheorems.PerfectTransforms

open InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open InfinityCat.leftModuleOfFunctor InfinityCat.HomotopyAction

section Category

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D]

/-- The tensor product with an object of which the unit is a retract reflects isomorphisms. -/
theorem isIso_of_isIso_whiskerLeft {T : C} {u : 𝟙_ C ⟶ T} {w : T ⟶ 𝟙_ C} (h : u ≫ w = 𝟙 _)
    {P Q : C} (a : P ⟶ Q) [IsIso (T ◁ a)] : IsIso a := by
  refine ⟨(λ_ Q).inv ≫ u ▷ Q ≫ inv (T ◁ a) ≫ w ▷ P ≫ (λ_ P).hom, ?_, ?_⟩
  · rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, IsIso.hom_inv_id_assoc,
      ← comp_whiskerRight_assoc, h]
    simp
  · simp only [Category.assoc]
    rw [← leftUnitor_naturality, ← whisker_exchange_assoc, IsIso.inv_hom_id_assoc,
      ← comp_whiskerRight_assoc, h]
    simp

/-- A map is invertible if its action on an object of which the unit is a retract is. -/
theorem isIso_of_isIso_action {T T' : C} (h : T = T') {u : 𝟙_ C ⟶ T'} {w : T' ⟶ 𝟙_ C}
    (huw : u ≫ w = 𝟙 _) {P Q X Y : C} {a : P ⟶ Q} {c : X ⟶ Y} (hc : IsIso c) {i : X ≅ T ⊗ P}
    {j : Y ≅ T' ⊗ Q} (hac : c ≫ j.hom = i.hom ≫ (eqToHom h ⊗ₘ a)) : IsIso a := by
  subst h
  rw [eqToHom_refl, MonoidalCategory.id_tensorHom, ← Iso.inv_comp_eq] at hac
  have : IsIso (T ◁ a) := hac ▸ inferInstance
  exact isIso_of_isIso_whiskerLeft huw a

/-- The unit is a retract of the image of its value under a right adjoint of a monoidal functor. -/
theorem exists_unit_retraction {F : C ⥤ D} [F.Monoidal] {G : D ⥤ C} (adj : F ⊣ G) :
    ∃ (u : 𝟙_ D ⟶ F.obj (G.obj (𝟙_ D))) (w : F.obj (G.obj (𝟙_ D)) ⟶ 𝟙_ D), u ≫ w = 𝟙 _ := by
  refine ⟨Functor.LaxMonoidal.ε F ≫ F.map (adj.unit.app (𝟙_ C) ≫ G.map (Functor.OplaxMonoidal.η F)),
    adj.counit.app _, ?_⟩
  simp

end Category

/-- A transformation of linear functors is invertible at an object if it is at an isomorphic one. -/
theorem isInvertibleEdge_evalAt_of_edge {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}
    {s : N ⟶ A} {P : (M ⟶ N) → Prop} [Quasicategory (tensoredUnderlying p r : SSet.{u})]
    [Quasicategory (tensoredUnderlying p s : SSet.{u})]
    {x z : (linearFunctorsOn p r s P : SSet.{u}) _⦋0⦌} (e : Edge x z)
    {m y : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌} (k : Edge m y) (hk : IsInvertibleEdge k)
    (hy : IsInvertibleEdge (e.map (linearFunctorsUnderlying p r s P ≫ SSet.evalAt _ y))) :
    IsInvertibleEdge (e.map (linearFunctorsUnderlying p r s P ≫ SSet.evalAt _ m)) := by
  obtain ⟨θ, hθ, h₀, h₁, hv⟩ := exists_transformation_linearFunctorsOn e
  have hx := (linearFunctorsOn_vertex x).1
  have hz := (linearFunctorsOn_vertex z).1
  have hP : (homVertexEquiv _ _).symm x.1 ≫ s ≫ p = r ≫ p := by rw [← Category.assoc, hx.1]
  have hQ : (homVertexEquiv _ _).symm z.1 ≫ s ≫ p = r ≫ p := by rw [← Category.assoc, hz.1]
  have hθ' : θ ≫ s ≫ p = fst _ _ ≫ r ≫ p := by rw [reassoc_of% hθ]
  obtain ⟨a₀, ha₀⟩ := exists_componentEdge hP hQ h₀ h₁ hθ' m
  obtain ⟨a₁, ha₁⟩ := exists_componentEdge hP hQ h₀ h₁ hθ' y
  have hnat := componentEdge_natural hP hQ h₀ h₁ hθ' k a₀ ha₀ a₁ ha₁
  have h₁' : IsIso (HomotopyCategory.homMk a₁.toTruncated) :=
    (isInvertibleEdge_iff_isIso_class a₁).1
      (isInvertibleEdge_of_edge_eq (Subtype.ext ((hv y).trans ha₁.symm)) hy)
  have h₂ := (isInvertibleEdge_iff_isIso_class _).1 (hk.map (fibreMap _ hP _))
  have h₃ := (isInvertibleEdge_iff_isIso_class _).1 (hk.map (fibreMap _ hQ _))
  refine isInvertibleEdge_of_edge_eq (f := a₀) (Subtype.ext (ha₀.trans (hv m).symm))
    ((isInvertibleEdge_iff_isIso_class a₀).2 ?_)
  exact IsIso.of_isIso_fac_right hnat.symm

variable {A C : SymmetricMonoidalInfinityCategory.{u}} {M : SSet.{u}} [Quasicategory M]
  {r : M ⟶ associativeMonoidalTotal A.proj}
  {g : associativeMonoidalTotal A.proj ⟶ associativeMonoidalTotal C.proj}
  (hg : IsMonoidalFunctor (associativeMonoidal A.proj) (associativeMonoidal C.proj) g)
  {P : (M ⟶ leftModuleOfFunctor (associativeMonoidal C.proj) g) → Prop}
  {x z : (linearFunctorsOn (associativeMonoidal A.proj) r
    (toAlgebra (associativeMonoidal C.proj) g) P : SSet.{u}) _⦋0⦌} (e : Edge x z)
  {a : (deltaUnderlying 1 (associativeMonoidal A.proj) : SSet.{u}) _⦋0⦌}
  {m y : (tensoredUnderlying (associativeMonoidal A.proj) r : SSet.{u}) _⦋0⦌}

include hg in
/-- A transformation of linear functors that is invertible at `a ⊗ m` is so at `m` if the unit is a
retract of the image of `a`. -/
theorem isInvertibleEdge_evalAt_of_isActionSpan {w : M _⦋0⦌} {π : Edge w m.1} {c : Edge w y.1}
    (hs : IsActionSpan (associativeMonoidal A.proj) r a m y π c)
    {u : 𝟙_ _ ⟶ (entryColours hg.1).obj (HomotopyCategory.mk a)} {v} (huv : u ≫ v = 𝟙 _)
    (hy : IsInvertibleEdge (e.map (linearFunctorsUnderlying (associativeMonoidal A.proj) r
      (toAlgebra (associativeMonoidal C.proj) g) P ≫ SSet.evalAt _ y))) :
    IsInvertibleEdge (e.map (linearFunctorsUnderlying (associativeMonoidal A.proj) r
      (toAlgebra (associativeMonoidal C.proj) g) P ≫ SSet.evalAt _ m)) := by
  have := A.isSymmetricMonoidal
  have := C.isSymmetricMonoidal
  have hp := isDeltaMonoidal_associativeMonoidal A.proj
  have hqC := isDeltaMonoidal_associativeMonoidal C.proj
  have := quasicategory_nDelta_one.{u}
  have := (hg.isCoCartesianFibration_module hp.isCoCartesianFibration hqC.isCoCartesianFibration).1
  have : Quasicategory (tensoredUnderlying (associativeMonoidal A.proj)
      (toAlgebra (associativeMonoidal C.proj) g) : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨θ, hθ, h₀, h₁, hv⟩ := exists_transformation_linearFunctorsOn e
  have hx := (linearFunctorsOn_vertex x).1
  have hz := (linearFunctorsOn_vertex z).1
  have hP : (homVertexEquiv _ _).symm x.1 ≫ toAlgebra (associativeMonoidal C.proj) g ≫
      associativeMonoidal A.proj = r ≫ associativeMonoidal A.proj := by
    rw [← Category.assoc, hx.1]
  have hQ : (homVertexEquiv _ _).symm z.1 ≫ toAlgebra (associativeMonoidal C.proj) g ≫
      associativeMonoidal A.proj = r ≫ associativeMonoidal A.proj := by
    rw [← Category.assoc, hz.1]
  have hθ' : θ ≫ toAlgebra (associativeMonoidal C.proj) g ≫ associativeMonoidal A.proj =
      fst _ _ ≫ r ≫ associativeMonoidal A.proj := by rw [reassoc_of% hθ]
  obtain ⟨a₀, ha₀⟩ := exists_componentEdge hP hQ h₀ h₁ hθ' m
  obtain ⟨a₁, ha₁⟩ := exists_componentEdge hP hQ h₀ h₁ hθ' y
  obtain ⟨h, hact⟩ := actionIso_transformation hp.isCoCartesianFibration hg hP hQ hx.2 hz.2 h₀ h₁
    hθ (facePair hs) a₀ ha₀ a₁ ha₁
  have : (markedColours hg.1).IsEquivalence := isEquivalence_markedColours hg
  have : IsIso (HomotopyCategory.homMk a₁.toTruncated) := (isInvertibleEdge_iff_isIso_class a₁).1
    (isInvertibleEdge_of_edge_eq (Subtype.ext ((hv y).trans ha₁.symm)) hy)
  refine isInvertibleEdge_of_edge_eq (f := a₀) (Subtype.ext (ha₀.trans (hv m).symm))
    ((isInvertibleEdge_iff_isIso_class a₀).2 ?_)
  have hT : ∀ b, b = a → ∃ (u : 𝟙_ _ ⟶ (entryColours hg.1).obj (HomotopyCategory.mk b)) (v : _),
      u ≫ v = 𝟙 _ := by
    rintro _ rfl
    exact ⟨u, v, huv⟩
  obtain ⟨u', v', huv'⟩ := hT (entry.app _ ((fibreMap _ hQ _).app _
    ⟨w, mem_fibre_of_isActionSpan hs⟩)) (Subtype.ext ((congrArg (fun φ : M ⟶ _ => φ.app _ w)
      hz.1).trans hs.1))
  have := isIso_of_isIso_action h huv' (Functor.map_isIso (markedColours hg.1) _) hact
  exact isIso_of_reflects_iso _ (markedColours hg.1)

variable {B E : SymmetricMonoidalInfinityCategory.{u}}
  {f : associativeMonoidalTotal A.proj ⟶ associativeMonoidalTotal B.proj}
  {h : associativeMonoidalTotal B.proj ⟶ associativeMonoidalTotal E.proj}
  {af : A.total ⟶ B.total} {ag : A.total ⟶ C.total} {ah : B.total ⟶ E.total}

/-- **Restriction of linear functors along the right adjoint is conservative.** -/
theorem isConservative_linearRestriction (haf : IsSymmetricMonoidalFunctor A B af)
    (hag : IsSymmetricMonoidalFunctor A C ag) (hah : IsSymmetricMonoidalFunctor B E ah)
    (hfc : f ≫ pullback.fst B.proj (NDelta.cut 1) = pullback.fst A.proj (NDelta.cut 1) ≫ af)
    (hgc : g ≫ pullback.fst C.proj (NDelta.cut 1) = pullback.fst A.proj (NDelta.cut 1) ≫ ag)
    (hhc : h ≫ pullback.fst E.proj (NDelta.cut 1) = pullback.fst B.proj (NDelta.cut 1) ≫ ah)
    (hf : IsMonoidalFunctor (associativeMonoidal A.proj) (associativeMonoidal B.proj) f)
    (hg : IsMonoidalFunctor (associativeMonoidal A.proj) (associativeMonoidal C.proj) g)
    (hh : IsMonoidalFunctor (associativeMonoidal B.proj) (associativeMonoidal E.proj) h)
    {φ : leftModuleOfFunctor (associativeMonoidal B.proj) f ⟶
      leftModuleOfFunctor (associativeMonoidal E.proj) (f ≫ h)}
    (hφ : φ ≫ arrow (associativeMonoidal E.proj) (f ≫ h) =
      arrow (associativeMonoidal B.proj) f ≫ (ihom (Δ[1] : SSet.{u})).map h)
    {hM : Quasicategory (leftModuleOfFunctor (associativeMonoidal B.proj) f)}
    {hN : Quasicategory (leftModuleOfFunctor (associativeMonoidal E.proj) (f ≫ h))}
    {R : leftModuleOfFunctor (associativeMonoidal E.proj) (f ≫ h) ⟶
      leftModuleOfFunctor (associativeMonoidal B.proj) f}
    {adj : InfinityCat.Adjunction (C := ⟨_, hM⟩) (D := ⟨_, hN⟩) (ObjectProperty.homMk φ)
      (ObjectProperty.homMk R)}
    (hr : IsLinearAdjunction (associativeMonoidal A.proj) (M := ⟨_, hM⟩) (N := ⟨_, hN⟩)
      (toAlgebra (associativeMonoidal B.proj) f)
      (toAlgebra (associativeMonoidal E.proj) (f ≫ h)) adj)
    {Γg : Colours (isOperatorCategory_homotopyIndex C) ⥤
      Colours (isOperatorCategory_homotopyIndex A)} (adjg : colourMap hag ⊣ Γg)
    {Γh : Colours (isOperatorCategory_homotopyIndex E) ⥤
      Colours (isOperatorCategory_homotopyIndex B)} (adjh : colourMap hah ⊣ Γh)
    (hpf : ∀ b x, IsIso (adjh.projectionMap b x))
    (i : (colourMap haf).obj (Γg.obj (𝟙_ _)) ≅ Γh.obj (𝟙_ _))
    {P : (leftModuleOfFunctor (associativeMonoidal B.proj) f ⟶
      leftModuleOfFunctor (associativeMonoidal C.proj) g) → Prop}
    {Q : (leftModuleOfFunctor (associativeMonoidal E.proj) (f ≫ h) ⟶
      leftModuleOfFunctor (associativeMonoidal C.proj) g) → Prop}
    (hPQ : ∀ G, IsLinearFunctor (associativeMonoidal A.proj)
      (toAlgebra (associativeMonoidal B.proj) f) (toAlgebra (associativeMonoidal C.proj) g) G →
        P G → Q (R ≫ G)) :
    IsConservative (linearRestriction (s := toAlgebra (associativeMonoidal C.proj) g) hr.2.1
      hPQ) := by
  have := A.isSymmetricMonoidal
  have := B.isSymmetricMonoidal
  have := C.isSymmetricMonoidal
  have := E.isSymmetricMonoidal
  have hp := isDeltaMonoidal_associativeMonoidal A.proj
  have hqB := isDeltaMonoidal_associativeMonoidal B.proj
  have hqC := isDeltaMonoidal_associativeMonoidal C.proj
  have hqE := isDeltaMonoidal_associativeMonoidal E.proj
  have hfh : IsMonoidalFunctor (associativeMonoidal A.proj) (associativeMonoidal E.proj) (f ≫ h) :=
    ⟨hf.comp_proj hh, fun e he => hh.2 _ (hf.2 e he)⟩
  have := quasicategory_nDelta_one.{u}
  have hM' := hf.isLeftTensored_module hp hqB
  have hC' := hg.isLeftTensored_module hp hqC
  have hE' := hfh.isLeftTensored_module hp hqE
  have := hM'.isCoCartesianFibration.1
  have := hC'.isCoCartesianFibration.1
  have := hE'.isCoCartesianFibration.1
  have := hC'.innerFibration
  have hM₀ : Quasicategory (tensoredUnderlying (associativeMonoidal A.proj)
      (toAlgebra (associativeMonoidal B.proj) f) : SSet.{u}) := quasicategory_fibre _ _
  have hC₀ : Quasicategory (tensoredUnderlying (associativeMonoidal A.proj)
      (toAlgebra (associativeMonoidal C.proj) g) : SSet.{u}) := quasicategory_fibre _ _
  have hN₀ : Quasicategory (tensoredUnderlying (associativeMonoidal A.proj)
      (toAlgebra (associativeMonoidal E.proj) (f ≫ h)) : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨adj₀⟩ := hr.nonempty_underlyingAdjunction
  let ah₀ := adj₀.homotopyCategoryAdjunction
  let U := markedColours hf.1
  let U' := markedColours hfh.1
  have : U.IsEquivalence := isEquivalence_markedColours hf
  have : U'.IsEquivalence := isEquivalence_markedColours hfh
  have hU : U ⋙ colourMap hah = HoCat.functor (ObjectProperty.homMk hr.1.underlying :
      (⟨_, hM₀⟩ : SSet.QCat.{u}) ⟶ ⟨_, hN₀⟩) ⋙ U' :=
    markedColours_comp_colourMap hah hhc hr.1.1 hφ hf.1 hfh.1
  let α := eqToIso hU
  -- an object of the acting infinity-category
  let K := entryColours (g := 𝟙 (associativeMonoidalTotal A.proj))
    (IsMonoidalFunctor.id (associativeMonoidal A.proj)).1
  have : K.IsEquivalence := isEquivalence_entryColours_id
  obtain ⟨a, ha⟩ := HomotopyCategory.mk_surjective (K.objPreimage (Γg.obj (𝟙_ _)))
  let j : K.obj (HomotopyCategory.mk a) ≅ Γg.obj (𝟙_ _) :=
    eqToIso (congrArg K.obj ha) ≪≫ K.objObjPreimageIso _
  have hKf : K ⋙ colourMap haf = entryColours hf.1 :=
    entryColours_comp_colourFunctor haf hf.1 hfc _ hf.1 (Category.id_comp f)
  have hKg : K ⋙ colourMap hag = entryColours hg.1 :=
    entryColours_comp_colourFunctor hag hg.1 hgc _ hg.1 (Category.id_comp g)
  obtain ⟨u, v, huv⟩ := exists_unit_retraction adjg
  let ja : (entryColours hg.1).obj (HomotopyCategory.mk a) ≅
      (colourMap hag).obj (Γg.obj (𝟙_ _)) :=
    eqToIso (congrArg (fun F => F.obj (HomotopyCategory.mk a)) hKg.symm) ≪≫
      (colourMap hag).mapIso j
  let jf : (entryColours hf.1).obj (HomotopyCategory.mk a) ≅ Γh.obj (𝟙_ _) :=
    eqToIso (congrArg (fun F => F.obj (HomotopyCategory.mk a)) hKf.symm) ≪≫
      (colourMap haf).mapIso j ≪≫ i
  intro x z e he
  refine isInvertibleEdge_linearFunctorsOn_of_underlying hC' hM'.isCoCartesianFibration e
    fun m => ?_
  obtain ⟨w, y, π, c, hs⟩ := hM'.exists_isActionSpan a m
  -- the object `a ⊗ m` is the image of `m`
  let n := hr.1.underlying.app _ m
  obtain ⟨φ₁, -⟩ := exists_iso_of_universal_counit adjh _
    (bijective_transport_counit ah₀ α (HomotopyCategory.mk n))
  have hent : entry.app _ ⟨w, mem_fibre_of_isActionSpan hs⟩ = a := Subtype.ext hs.1
  let k₁ : U.obj (HomotopyCategory.mk y) ≅
      U.obj (HomotopyCategory.mk (hr.2.1.underlying.app _ n)) :=
    actionIso hf hp.isCoCartesianFibration (facePair hs) ≪≫ whiskerRightIso
      (eqToIso (congrArg (fun b => (entryColours hf.1).obj (HomotopyCategory.mk b)) hent) ≪≫ jf)
        _ ≪≫ β_ _ _ ≪≫ asIso (adjh.projectionMap _ _) ≪≫
      Γh.mapIso (ρ_ _ ≪≫ α.app (HomotopyCategory.mk m)) ≪≫ φ₁.symm
  let k₂ := U.preimageIso k₁
  obtain ⟨k, hk⟩ := TwoCells.exists_homMk_eq k₂.hom
  have hki : IsInvertibleEdge k := (isInvertibleEdge_iff_isIso_class k).2
    (hk.symm ▸ (inferInstance : IsIso k₂.hom))
  have hm := isInvertibleEdge_evalAt_of_isActionSpan hg e hs (u := u ≫ ja.inv) (v := ja.hom ≫ v)
    (by simpa using huv) (isInvertibleEdge_evalAt_of_edge e k hki ?_)
  · refine isInvertibleEdge_of_edge_eq ?_ (hm.map (tensoredUnderlying _ _).ι)
    refine (congrArg (fun φ : (linearFunctorsOn _ _ _ P : SSet.{u}) ⟶ _ => φ.app _ e.edge)
      (restrictToFibre_evalAt (hZ := uncurry_linearFunctorsOn_comp (P := P)) m)).trans ?_
    rw [MonoidalClosed.uncurry_natural_left, lift_whiskerLeft_assoc]
    conv_lhs => rw [← SSet.yonedaEquiv.apply_symm_apply e.edge]
    rw [← SSet.yonedaEquiv_comp]
    congr 1
  · refine isInvertibleEdge_of_edge_eq ?_ (he.map (linearFunctorsUnderlying _ _ _ Q ≫
      SSet.evalAt _ n))
    exact congrArg (fun φ => φ.app _ e.edge) (linearRestriction_evalAt hr.2.1 hPQ n)

end FurtherTheorems.PerfectTransforms
