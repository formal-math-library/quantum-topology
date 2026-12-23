import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.TensorFunctor
import Canon.Lemmas.Links2.Proofs.HigherCat.HomotopyBicategory
import Canon.Lemmas.Links2.Proofs.HigherCat.SimplexMaps
import Canon.Published2.GammaTensor.Associator

/-!
# Tensor products in a symmetric monoidal 2-fold Segal space

The proofs form the tensor product of 1-morphisms in the homotopy bicategories made from the
bisimplicial spaces of 1- and 2-morphisms, and only for the images of the objects of `C⟨2⟩`.
Officially it is formed in the homotopy 2-categories, and for all objects isomorphic to these
images. The comparison of the two bicategories and the isomorphisms carry one tensor product to the
other.

## Main definitions and statements

* `Published2.Links.GammaTensor.mapHom_comp_cellHom`: the comparison commutes with the functors
  of a map.
* `Published2.Links.GammaTensor.tensorObjEquiv`: the tensor products of objects agree.
* `Published2.Links.GammaTensor.nonempty_tensorHom_iso`: the tensor products of 1-morphisms agree.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLurie StatementNotions CobordismLow.DimensionTwo.DualPart Published2.GammaTensor

namespace Published2.Links.GammaTensor

/-- Let the pairs of objects of two categories be equivalent to the objects of `H`. A functor `T` of
two variables is then known from its values on `H`, and if comparisons carry these to the values of
a functor `S`, they carry `S` to `T`. -/
theorem nonempty_iso_of_comparison {H H' X₁ X₂ X₁' X₂' Y₁ Y₂ Z Z' D : Type*} [Category H]
    [Category H'] [Category X₁] [Category X₂] [Category X₁'] [Category X₂'] [Category Y₁]
    [Category Y₂] [Category Z] [Category Z'] [Category D] {F₁ : H ⥤ X₁} {F₂ : H ⥤ X₂}
    (hF : (F₁.prod' F₂).IsEquivalence) {P₁ : X₁ ⥤ Y₁} {P₂ : X₂ ⥤ Y₂} {T : Y₁ × Y₂ ⥤ D} {G : H ⥤ Z}
    {Q : Z ⥤ D} {K₀ : H ⥤ H'} {K₁ : X₁ ⥤ X₁'} {K₂ : X₂ ⥤ X₂'} {K : Z ⥤ Z'} [K.IsEquivalence]
    {E₁ : H' ⥤ X₁'} {E₂ : H' ⥤ X₂'} {G' : H' ⥤ Z'} {S : X₁' × X₂' ⥤ Z'}
    (α : (F₁ ⋙ P₁).prod' (F₂ ⋙ P₂) ⋙ T ≅ G ⋙ Q) (h₁ : F₁ ⋙ K₁ = K₀ ⋙ E₁)
    (h₂ : F₂ ⋙ K₂ = K₀ ⋙ E₂) (hG : G ⋙ K = K₀ ⋙ G') (β : E₁.prod' E₂ ⋙ S ≅ G') :
    Nonempty (P₁.prod P₂ ⋙ T ≅ K₁.prod K₂ ⋙ S ⋙ K.inv ⋙ Q) :=
  ⟨((Functor.whiskeringLeft _ _ _).obj (F₁.prod' F₂)).preimageIso <| α ≪≫
    Functor.isoWhiskerLeft G (Functor.isoWhiskerRight K.asEquivalence.unitIso Q) ≪≫
    Functor.isoWhiskerRight (eqToIso hG ≪≫ Functor.isoWhiskerLeft K₀ β.symm) (K.inv ⋙ Q) ≪≫
    Functor.isoWhiskerRight (eqToIso (congrArg₂ Functor.prod' h₁.symm h₂.symm)) (S ⋙ K.inv ⋙ Q)⟩

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} (hC : IsSymmetricMonoidalComplete C)
  {k k' : SegalGamma}

/-- An object of `C⟨k⟩`, as an object of the homotopy bicategory that the proofs use. -/
noncomputable abbrev labelObj (x : (C.obj k).Obj) : LabelBicat hC k :=
  ⟨cellMark (C.obj k) x⟩

/-- The two homotopy bicategories have the same objects. -/
theorem labelObj_bijective : Function.Bijective (labelObj hC (k := k)) := by
  refine ⟨fun x y e => (HomotopyBicategory.cellMark_bijective (n := 0) (C.obj k)).1
    (congrArg MarkedBicat.mark e), fun m => ?_⟩
  obtain ⟨x, e⟩ := (HomotopyBicategory.cellMark_bijective (n := 0) (C.obj k)).2 m.mark
  exact ⟨x, congrArg MarkedBicat.mk e⟩

/-- A map of `Γ` acts in the same way on the objects of the two. -/
theorem labelMap_obj_labelObj (g : k ⟶ k') (x : (C.obj k).Obj) :
    (labelMap hC g).obj (labelObj hC x) = labelObj hC (objMap (C.map g) x) :=
  congrArg MarkedBicat.mk (HigherCat.mapPoint_cellMark (n := 0) (C.map g) x)

/-- The comparison of the two homotopy bicategories, on the category of 1-morphisms from `x` to
`x'`. -/
noncomputable def cellHom (x x' : (C.obj k).Obj) :
    ((⟨x⟩ : HomotopyBicategory (C.obj k) (hC.1.1 k)) ⟶ ⟨x'⟩) ⥤
      (labelObj hC x ⟶ labelObj hC x') :=
  (HigherCat.levelComparison (n := 0) (hC.1.1 k)).mapFunctor ⟨x⟩ ⟨x'⟩

instance isEquivalence_cellHom (x x' : (C.obj k).Obj) : (cellHom hC x x').IsEquivalence :=
  HigherCat.isEquivalence_mapFunctor_levelComparison (n := 0) (hC.1.1 k) ⟨x⟩ ⟨x'⟩

/-- **The comparison of the homotopy bicategories is natural.** It carries the functors that a map
of `Γ` gives on the 1-morphisms of the homotopy 2-categories to those that the proofs use. -/
theorem mapHom_comp_cellHom (g : k ⟶ k') (x x' : (C.obj k).Obj) :
    mapHom hC.1 g x x' ⋙ cellHom hC _ _ =
      cellHom hC x x' ⋙ labelHom hC g (labelMap_obj_labelObj hC g x)
        (labelMap_obj_labelObj hC g x') := by
  have key := FirstHoCat.map_comp_toHoPoint
    (h := isSegalSpace_simplexSpace (n := 0) (hC.1.1 k) ![x, x'])
    (h' := isSegalSpace_simplexSpace (n := 0) (hC.1.1 k') ![objMap (C.map g) x,
      objMap (C.map g) x'])
    (hZ := (isMarked_label hC k).isPinned.segal 1)
    (hZ' := (isMarked_label hC k').isPinned.segal 1) _ _ _ _
    (HigherCat.simplexSpaceMap_comp_simplexToPinned (n := 0) (C.map g)
      (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  have hobj : ∀ f, (mapHom hC.1 g x x' ⋙ cellHom hC _ _).obj f =
      (cellHom hC x x' ⋙ labelHom hC g (labelMap_obj_labelObj hC g x)
        (labelMap_obj_labelObj hC g x')).obj f := fun f => MarkedArr.ext' <| by
    rw [Functor.comp_obj, Functor.comp_obj, edge_labelHom]
    exact congrArg (fun K => (K.obj f).point) key
  refine Functor.hext hobj fun f f' η => heq_of_cellArrowOf_eq hC _ _ (hobj f) (hobj f') ?_
  rw [Functor.comp_map, Functor.comp_map, cellArrowOf_labelHom]
  exact congrArg (fun K => HoPoint.arrow (K.map η)) key

/-- An object of `C⟨2⟩` gives a tensor product of its images in the sense of the proofs. -/
noncomputable abbrev tensorObj (p : (C.obj (2 : ℕ)).Obj) :
    TensorObj hC (labelObj hC (objMap (C.map (SegalGamma.segalMorphism 2 0)) p))
      (labelObj hC (objMap (C.map (SegalGamma.segalMorphism 2 1)) p))
      (labelObj hC (objMap (C.map (SegalGamma.ofFun ![1, 1])) p)) :=
  ⟨labelObj hC p, labelMap_obj_labelObj hC _ p, labelMap_obj_labelObj hC _ p,
    labelMap_obj_labelObj hC _ p⟩

variable {a b c a' b' c' : (C.obj (1 : ℕ)).Obj}

/-- **The tensor products of objects agree.** The ways in which `c` is a tensor product of `a` and
`b` are those in which an object isomorphic to `c` is, in the sense of the proofs, a tensor product
of objects isomorphic to `a` and `b`. -/
noncomputable def tensorObjEquiv : TensorWitness hC.1 a b c ≃
    Σ a₀ b₀ c₀ : FirstHoCat (C.obj (1 : ℕ)) (isSegalSpace_zeroSlice (hC.1.1 _)),
      TensorObj hC (labelObj hC a₀.obj) (labelObj hC b₀.obj) (labelObj hC c₀.obj) ×
        (a₀ ≅ ⟨a⟩) × (b₀ ≅ ⟨b⟩) × (c₀ ≅ ⟨c⟩) :=
  Equiv.ofBijective (fun t => ⟨_, _, _, tensorObj hC t.pair, t.fst, t.snd, t.fold⟩) <| by
    refine ⟨fun t t' e => ?_, fun ⟨⟨a₀⟩, ⟨b₀⟩, ⟨c₀⟩, w, u, v, z⟩ => ?_⟩
    · obtain ⟨p, u, v, z⟩ := t
      obtain ⟨p', u', v', z'⟩ := t'
      obtain rfl : p = p' := (labelObj_bijective hC).1 (congrArg (fun s => s.2.2.2.1.pair) e)
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      rfl
    · obtain ⟨p, h₁, h₂, h₃⟩ := w
      obtain ⟨p, rfl⟩ := (labelObj_bijective hC).2 p
      have h : ∀ (g : twoLabel ⟶ oneLabel) {z}, (labelMap hC g).obj (labelObj hC p) =
          labelObj hC z → objMap (C.map g) p = z := fun g z e =>
        (labelObj_bijective hC).1 ((labelMap_obj_labelObj hC g p).symm.trans e)
      obtain rfl := h _ h₁
      obtain rfl := h _ h₂
      obtain rfl := h _ h₃
      exact ⟨⟨p, u, v, z⟩, rfl⟩

/-- Composition with equivalences that represent isomorphisms `i` and `i'`, for the 1-morphisms of
the homotopy 2-category of `C⟨1⟩`. It is an equivalence of categories, by
`Published2.GammaTensor.isEquivalence_precomp_comp_postcomp`. -/
noncomputable abbrev conj {g : k ⟶ (1 : ℕ)} {p p' : (C.obj k).Obj} (i : ImageIso hC.1 g p a)
    (i' : ImageIso hC.1 g p' a') :
    ((⟨objMap (C.map g) p⟩ : HomotopyBicategory (C.obj (1 : ℕ)) (hC.1.1 _)) ⟶
        ⟨objMap (C.map g) p'⟩) ⥤
      ((⟨a⟩ : HomotopyBicategory (C.obj (1 : ℕ)) (hC.1.1 _)) ⟶ ⟨a'⟩) :=
  Bicategory.precomp _ (i.equivalence (n := 0) hC.1).1.inv ⋙
    Bicategory.postcomp _ (i'.equivalence (n := 0) hC.1).1.hom

/-- **The tensor products of 1-morphisms agree.** The official tensor product of 1-morphisms is that
of the proofs for the objects of `C⟨2⟩`, carried over by the comparison of the homotopy
bicategories and by the isomorphisms with the images of these objects. -/
theorem nonempty_tensorHom_iso (t : TensorWitness hC.1 a b c) (t' : TensorWitness hC.1 a' b' c') :
    Nonempty ((conj hC t.fst t'.fst).prod (conj hC t.snd t'.snd) ⋙ t.tensorHom (n := 0) t' ≅
      (cellHom hC _ _).prod (cellHom hC _ _) ⋙ (tensorObj hC t.pair).tensor (tensorObj hC t'.pair) ⋙
        (cellHom hC _ _).inv ⋙ conj hC t.fold t'.fold) :=
  nonempty_iso_of_comparison
    (isEquivalence_prod' _ (isEquivalence_pi'_mapHom (n := 0) hC.1 2 t.pair t'.pair))
    (t.foldIso (n := 0) t') (mapHom_comp_cellHom hC _ t.pair t'.pair)
    (mapHom_comp_cellHom hC _ t.pair t'.pair) (mapHom_comp_cellHom hC _ t.pair t'.pair)
    ((tensorObj hC t.pair).pairIso (tensorObj hC t'.pair))

end Published2.Links.GammaTensor
