import Canon.Lemmas.InfinityCat.ColimitAdjunction
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.SectionsAdjunction
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.Presentable.FullInclusionAdjoint

/-!
# Colimits of families of values

Let `F ⊣ G` be an adjunction between an infinity-category `W` and the diagrams of shape `K` in an
infinity-category `E` with colimits of that shape.  The composite of `F` with the colimit is left
adjoint to `G` on constant diagrams; if the latter is fully faithful, the counit of `F ⊣ G` at
every constant diagram is a colimit cocone (compare Lurie, *Higher topos theory*, Corollary
3.3.3.2 and Proposition 5.2.7.4, where `W` is the infinity-category of sections of a family, `G`
takes graphs and the constant diagrams go to Cartesian sections).

## Main results

* `InfinityCat.exists_adjunction_restrictSource`: restriction of an adjunction to a full
  subcategory of the source.
* `InfinityCat.IsColimitCocone.iff_isInvertibleEdge_of_homMk_comp`: colimit cocones read in the
  homotopy category of diagrams.
* `InfinityCat.Adjunction.isColimitCocone_counit`: the counit gives colimit cocones.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

/-- An adjunction restricts to a full subcategory of the source in which the right adjoint takes
its values. -/
theorem exists_adjunction_restrictSource {C D : SSet.QCat.{u}} {P : Set (C.obj _⦋0⦌)} {F : C ⟶ D}
    {G : D ⟶ C} (adj : Adjunction F G) (hG : ∀ y, G.hom.app _ y ∈ P) :
    ∃ G' : D ⟶ fullQCat C P, G'.hom ≫ (fullSubcomplex C.obj P).ι = G.hom ∧
      Nonempty (Adjunction (fullQCatι C P ≫ F) G') := by
  let U := fullSubcomplex D.obj Set.univ
  have hle : Subcomplex.range (𝟙 D.obj) ≤ U := by
    rintro Δ x - v
    exact trivial
  let i : D ⟶ fullQCat D Set.univ := ObjectProperty.homMk
    (Subcomplex.lift (𝟙 D.obj) hle)
  have hi : i.hom ≫ U.ι = 𝟙 _ := Subcomplex.lift_ι (𝟙 D.obj) hle
  have hi' : U.ι ≫ i.hom = 𝟙 _ :=
    (cancel_mono U.ι).1 ((Category.assoc _ _ _).trans ((congrArg (U.ι ≫ ·) hi).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)))
  refine ⟨i ≫ fullQCatMap G fun y _ => hG y, ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (i.hom ≫ ·) (fullQCatMap_ι G _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G.hom) hi).trans (Category.id_comp _))))
  · obtain ⟨a⟩ := Adjunction.nonempty_comp (adj.restrict (P := P) (Q := Set.univ)
      (fun _ _ => trivial) fun y _ => hG y) (Adjunction.ofIso (fullQCatι D Set.univ) i hi' hi)
    have e : fullQCatMap (Q := Set.univ) F (fun x (_ : x ∈ P) => trivial) ≫ fullQCatι D Set.univ =
        fullQCatι C P ≫ F := InducedCategory.hom_ext (fullQCatMap_ι F _)
    exact ⟨e ▸ a⟩

section Bridge

variable {K : SSet.{u}} {E : SSet.QCat.{u}}

/-- **Colimit cocones in the homotopy category of diagrams.**  An arrow to a constant diagram that
factors through a colimit cocone is a colimit cocone exactly when the factor is invertible. -/
theorem IsColimitCocone.iff_isInvertibleEdge_of_homMk_comp {m : (funQCat K E).obj _⦋0⦌}
    {x z : E.obj _⦋0⦌} (e₁ : Edge m ((constFunctor K E.obj).app _ x))
    (e₂ : Edge m ((constFunctor K E.obj).app _ z)) (u : Edge x z)
    (h : Truncated.HomotopyCategory.homMk e₁.toTruncated ≫
        Truncated.HomotopyCategory.homMk (u.map (constFunctor K E.obj)).toTruncated =
      Truncated.HomotopyCategory.homMk e₂.toTruncated)
    (hh : IsColimitCocone (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e₁.edge)) x) :
    IsColimitCocone (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e₂.edge)) z ↔
      IsInvertibleEdge u := by
  have := E.property
  have := (funQCat K E).property
  have hend : ∀ {y : (funQCat K E).obj _⦋0⦌} (e : Edge m y),
      (ι₀ ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e.edge) =
          (homVertexEquiv K E.obj).symm m) ∧
        ι₁ ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e.edge) =
          (homVertexEquiv K E.obj).symm y := fun e =>
    ⟨((congrArg (homVertexEquiv K E.obj).symm
      ((SSet.yonedaEquiv_symm_app_vertex_zero e.edge).trans e.src_eq)).symm.trans
        (homVertexEquiv_symm_app_eq_lift_comp_uncurry _ _)).symm,
    ((congrArg (homVertexEquiv K E.obj).symm
      ((SSet.yonedaEquiv_symm_app_vertex_one e.edge).trans e.tgt_eq)).symm.trans
        (homVertexEquiv_symm_app_eq_lift_comp_uncurry _ _)).symm⟩
  have hz : ∀ y : E.obj _⦋0⦌,
      (homVertexEquiv K E.obj).symm ((constFunctor K E.obj).app _ y) = SSet.const y := fun y =>
    (congrArg (homVertexEquiv K E.obj).symm (constFunctor_app y)).trans
      ((homVertexEquiv K E.obj).symm_apply_apply _)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff e₁ (u.map (constFunctor K E.obj)) e₂).2 h
  let σ : K ⊗ Δ[2] ⟶ E.obj := MonoidalClosed.uncurry (SSet.yonedaEquiv.symm s.simplex)
  have face : ∀ (i : Fin 3) (d : (funQCat K E).obj _⦋1⦌),
      (funQCat K E).obj.δ i s.simplex = d →
      (K ◁ stdSimplex.δ i) ≫ σ = MonoidalClosed.uncurry (SSet.yonedaEquiv.symm d) := fun i d hd =>
    (MonoidalClosed.uncurry_natural_left _ _).symm.trans
      (congrArg MonoidalClosed.uncurry ((δ_comp_yonedaEquiv_symm i s.simplex).trans
        (congrArg SSet.yonedaEquiv.symm hd)))
  have hu : MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (u.map (constFunctor K E.obj)).edge) =
      constEdge K u :=
    (congrArg (fun d => MonoidalClosed.uncurry (SSet.yonedaEquiv.symm d))
      (constFunctor_app_edge K u.edge)).trans (uncurry_yonedaEquiv_symm_funSimplex _)
  have c₁ := (hend e₂).2.trans (hz z)
  have h₁ := (hend e₁).2.trans (hz x)
  have c₀ := (hend e₂).1.trans (hend e₁).1.symm
  have hcls := (MapEdge.cls_comp_cls_iff (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e₁.edge))
    (constEdge K u) (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e₂.edge)) rfl h₁
    (ι₀_constEdge u) (ι₁_constEdge u) c₀ c₁).2
    ⟨σ, face 2 _ s.d₂, (face 0 _ s.d₀).trans hu, face 1 _ s.d₁⟩
  obtain ⟨v, hv⟩ := altSlice.exists_edge_of_cls_comp_constCls_eq rfl h₁ c₀ c₁ u hcls
  rw [hh.iff_isInvertibleEdge h₁ c₀ c₁ (Edge.mk v.edge v.src_eq v.tgt_eq)]
  exact ⟨fun hi => isInvertibleEdge_of_edge_eq
    (f := (Edge.mk v.edge v.src_eq v.tgt_eq).map (altSlice.forget _)) (f' := u) hv hi, fun hi =>
    isInvertibleEdge_of_edge_eq (f := u) hv.symm hi⟩

/-- The arrow from a diagram to the constant diagram at its colimit is a colimit cocone. -/
theorem Adjunction.isColimitCocone_unitEdge {colim : InfinityCat.funQCat K E ⟶ E}
    (adj : Adjunction colim (constQCatMap K E)) (m : (InfinityCat.funQCat K E).obj _⦋0⦌) :
    IsColimitCocone (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
      (TwoCells.componentEdge (f := 𝟙 (InfinityCat.funQCat K E)) (g := colim ≫ constQCatMap K E)
        adj.unit adj.ι₀_unit adj.ι₁_unit m).edge)) (colim.hom.app _ m) := by
  obtain ⟨p, rfl⟩ : ∃ p, MapEdge.mapVertex p = m :=
    ⟨(homVertexEquiv K E.obj).symm m, (homVertexEquiv K E.obj).apply_symm_apply m⟩
  refine (congrArg (fun a => IsColimitCocone (MonoidalClosed.uncurry a) _) ?_).mp
    (adj.isColimitCocone_unit_constFunctor p)
  exact (SSet.yonedaEquiv.symm_apply_apply _).symm

/-- **Counit cocones.**  If a right adjoint is fully faithful on constant diagrams, its counit at
every constant diagram is a colimit cocone. -/
theorem Adjunction.isColimitCocone_counit {W : SSet.QCat.{u}} {F : W ⟶ InfinityCat.funQCat K E}
    {G : InfinityCat.funQCat K E ⟶ W} (adj : Adjunction F G) (hE : HasColimitsOfShape K E.obj)
    (hff : (HoCat.functor (constQCatMap K E ≫ G)).FullyFaithful) (x : E.obj _⦋0⦌) :
    IsColimitCocone (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm
      (TwoCells.componentEdge (f := G ≫ F) (g := 𝟙 (InfinityCat.funQCat K E)) adj.counit
        adj.ι₀_counit adj.ι₁_counit ((constFunctor K E.obj).app _ x)).edge)) x := by
  have := E.property
  obtain ⟨colim, ⟨b⟩⟩ := exists_adjunction_constFunctor hE
  let a' := adj.homotopyCategoryAdjunction
  let b' := b.homotopyCategoryAdjunction
  let c := a'.comp b'
  have hG : (HoCat.functor (constQCatMap K E) ⋙ HoCat.functor G).FullyFaithful :=
    hff.ofIso (eqToIso (congrArg Cat.Hom.toFunctor
      (SSet.hoFunctor.map_comp (constFunctor K E.obj) G.hom)))
  have := hG.full
  have := hG.faithful
  have : IsIso c.counit := inferInstance
  let y := (constFunctor K E.obj).app _ x
  let X := Truncated.HomotopyCategory.mk (V := (truncation 2).obj E.obj) x
  obtain ⟨u, hu⟩ := TwoCells.exists_homMk_eq (E := E.obj) (x := colim.hom.app _ ((G ≫ F).hom.app _ y))
    (y := x) (c.counit.app X)
  have hinv : IsInvertibleEdge u :=
    (isInvertibleEdge_iff_isIso_class u).2 (hu ▸ inferInstanceAs (IsIso (c.counit.app X)))
  refine (IsColimitCocone.iff_isInvertibleEdge_of_homMk_comp _ _ u ?_
    (b.isColimitCocone_unitEdge _)).2 hinv
  have key : b'.unit.app _ ≫ (HoCat.functor (constQCatMap K E)).map (c.counit.app X) =
      a'.counit.app ((HoCat.functor (constQCatMap K E)).obj X) := by
    simp [c, CategoryTheory.Adjunction.comp_counit_app]
  exact Eq.trans (congrArg (fun w => _ ≫ (HoCat.functor (constQCatMap K E)).map w) hu) key

end Bridge

section Family

open TwoCells (timesQCat)

variable {S R E : SSet.QCat.{u}} {p : R.obj ⟶ S.obj} [InnerFibration p]

/-- Evaluation of the constant graphs is the identity. -/
theorem uncurry_constFunctor_graphFunctor (S E : SSet.{u}) :
    MonoidalClosed.uncurry (constFunctor S E ≫ graphFunctor S E) = 𝟙 (S ⊗ E) := by
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, comp_lift,
    whiskerLeft_fst, ← MonoidalClosed.uncurry_id_eq_ev, ← MonoidalClosed.uncurry_natural_left,
    Category.comp_id, MonoidalClosed.uncurry_curry, lift_fst_snd]

/-- A map applied to the constant graphs is the map. -/
theorem uncurry_constFunctor_graphFunctor_map {S E Y : SSet.{u}} (g : S ⊗ E ⟶ Y) :
    MonoidalClosed.uncurry (constFunctor S E ≫ graphFunctor S E ≫ (ihom S).map g) = g := by
  rw [← Category.assoc, MonoidalClosed.uncurry_natural_right, uncurry_constFunctor_graphFunctor,
    Category.id_comp]

/-- A transformation of maps out of a product at a constant graph is its restriction. -/
theorem uncurry_lift_const_graphFunctor_postcomp {S E Y : SSet.{u}}
    (h : (S ⊗ E) ⊗ Δ[1] ⟶ Y) (x : E _⦋0⦌) :
    MonoidalClosed.uncurry (lift (SSet.const ((constFunctor S E).app _ x)) (𝟙 Δ[1]) ≫
        (graphFunctor S E ▷ Δ[1]) ≫ postcompTransformation S h) =
      lift (𝟙 S) (SSet.const x) ▷ Δ[1] ≫ h := by
  have e : lift (SSet.const ((constFunctor S E).app _ x)) (𝟙 Δ[1]) ≫ (graphFunctor S E ▷ Δ[1]) =
      lift (SSet.const x) (𝟙 Δ[1]) ≫ ((constFunctor S E ≫ graphFunctor S E) ▷ Δ[1]) := by
    rw [lift_whiskerRight, lift_whiskerRight, const_comp, const_comp]
    rfl
  rw [← Category.assoc, e, Category.assoc, MonoidalClosed.uncurry_natural_left,
    postcompTransformation, ← MonoidalClosed.curry_natural_left, MonoidalClosed.uncurry_curry,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    ← MonoidalClosed.uncurry_eq, uncurry_constFunctor_graphFunctor]
  ext d ⟨k, t⟩
  rfl

/-- A right adjoint over the base, applied to constant diagrams. -/
theorem uncurry_constFunctor_sectionsRightAdjoint {G : timesQCat S E ⟶ R}
    {G' : funQCat S.obj E ⟶ allSectionsQCat p}
    (hG' : G'.hom ≫ (sectionsWith p (𝟙 S.obj) fun _ => True).ι =
      graphFunctor S.obj E.obj ≫ (ihom S.obj).map G.hom) :
    MonoidalClosed.uncurry (constFunctor S.obj E.obj ≫ G'.hom ≫
      (sectionsWith p (𝟙 S.obj) fun _ => True).ι) = G.hom := by
  exact (congrArg (fun a => MonoidalClosed.uncurry (constFunctor S.obj E.obj ≫ a)) hG').trans
    (uncurry_constFunctor_graphFunctor_map (S := S.obj) (E := E.obj) G.hom)

/-- **Extension of a cocone to Cartesian sections.**  If `(p, F)` has a right adjoint `G` over
the base whose value at every object is a Cartesian section, there is a left adjoint out of the
Cartesian sections whose right adjoint evaluates to `G`. -/
theorem exists_leftAdjoint_extension
    (hS : ∀ ⦃Z : SSet.{u}⦄ ⦃f g : Z ⟶ S.obj⦄, (∀ z : Z _⦋1⦌, f.app _ z = g.app _ z) → f = g)
    (hE : HasColimitsOfShape S.obj E.obj) (F : R ⟶ E) {G : timesQCat S E ⟶ R}
    (adj : Adjunction (ObjectProperty.homMk (lift p F.hom) : R ⟶ timesQCat S E) G)
    (hG : G.hom ≫ p = fst S.obj E.obj) (hu : adj.unit ≫ p = fst R.obj Δ[1] ≫ p)
    (hc : adj.counit ≫ fst S.obj E.obj = fst (timesQCat S E).obj Δ[1] ≫ fst S.obj E.obj)
    (hcart : ∀ (y : E.obj _⦋0⦌) (e : S.obj _⦋1⦌),
      SSet.IsCartesianEdge p ((lift (𝟙 S.obj) (SSet.const y) ≫ G.hom).app _ e)) :
    ∃ (L : cartesianSectionsQCat p ⟶ E) (Gc : E ⟶ cartesianSectionsQCat p)
      (_ : Adjunction L Gc), (S.obj ◁ Gc.hom) ≫ MonoidalClosed.uncurry
        ((cartesianSections p).ι ≫ (sectionsWith p (𝟙 S.obj) fun _ => True).ι) = G.hom := by
  obtain ⟨F', G', adj', -, hG', -, -⟩ := exists_adjunction_allSections hS F adj hG hu hc
  obtain ⟨colim, ⟨b⟩⟩ := exists_adjunction_constFunctor hE
  obtain ⟨a⟩ := Adjunction.nonempty_comp adj' b
  have key := uncurry_constFunctor_sectionsRightAdjoint hG'
  obtain ⟨Gc, hGc, ⟨c⟩⟩ := exists_adjunction_restrictSource
    (P := {x | IsCartesianSection p x}) a fun y e => by
    have h := homVertexEquiv_symm_app_eq_lift_comp_uncurry
      (constFunctor S.obj E.obj ≫ G'.hom ≫ (sectionsWith p (𝟙 S.obj) fun _ => True).ι) y
    rw [key] at h
    exact (congrArg (fun f : S.obj ⟶ R.obj => SSet.IsCartesianEdge p (f.app _ e)) h).mpr
      (hcart y e)
  refine ⟨_, Gc, c, ?_⟩
  rw [← MonoidalClosed.uncurry_natural_left]
  exact (congrArg (fun a => MonoidalClosed.uncurry a) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (sectionsWith p (𝟙 S.obj) fun _ => True).ι) hGc).trans
      (Category.assoc _ _ _)))).trans key

/-- **Cartesian sections are colimits of their values.**  If evaluation of Cartesian sections is
right adjoint to `(p, j)` over the base, the counit makes every Cartesian section the colimit of
the images of its values. -/
theorem isColimitCocone_counit_cartesianSections
    (hS : ∀ ⦃Z : SSet.{u}⦄ ⦃f g : Z ⟶ S.obj⦄, (∀ z : Z _⦋1⦌, f.app _ z = g.app _ z) → f = g)
    (hC : HasColimitsOfShape S.obj (cartesianSectionsQCat p).obj)
    (j : R ⟶ cartesianSectionsQCat p) {G : timesQCat S (cartesianSectionsQCat p) ⟶ R}
    (adj : Adjunction
      (ObjectProperty.homMk (lift p j.hom) : R ⟶ timesQCat S (cartesianSectionsQCat p)) G)
    (hG : G.hom = MonoidalClosed.uncurry
      ((cartesianSections p).ι ≫ (sectionsWith p (𝟙 S.obj) fun _ => True).ι))
    (hGp : G.hom ≫ p = fst S.obj _) (hu : adj.unit ≫ p = fst R.obj Δ[1] ≫ p)
    (hc : adj.counit ≫ fst S.obj (cartesianSectionsQCat p).obj =
      fst (timesQCat S (cartesianSectionsQCat p)).obj Δ[1] ≫ fst S.obj _)
    (x : (cartesianSectionsQCat p).obj _⦋0⦌) :
    IsColimitCocone (lift (𝟙 S.obj) (SSet.const x) ▷ Δ[1] ≫
      adj.counit ≫ snd S.obj (cartesianSectionsQCat p).obj) x := by
  let C := cartesianSectionsQCat p
  obtain ⟨F', G', adj', -, hG', hc', -⟩ := exists_adjunction_allSections hS j adj hGp hu hc
  have key := uncurry_constFunctor_sectionsRightAdjoint hG'
  have hid : constQCatMap S.obj C ≫ G' = fullQCatι (allSectionsQCat p) _ := by
    refine InducedCategory.hom_ext ((cancel_mono (sectionsWith p (𝟙 S.obj) fun _ => True).ι).1 ?_)
    refine (Category.assoc _ _ _).trans (MonoidalClosed.uncurry_injective (key.trans hG))
  obtain ⟨ff⟩ := fullyFaithful_functor_fullQCatι (C := allSectionsQCat p)
    (P := {x | IsCartesianSection p x})
  have h := adj'.isColimitCocone_counit hC (hid ▸ ff) x
  refine (congrArg (fun a => IsColimitCocone a x) ?_).mp h
  refine (congrArg MonoidalClosed.uncurry ((SSet.yonedaEquiv.symm_apply_apply _).trans
    (congrArg (fun a => lift (SSet.const ((constFunctor S.obj C.obj).app _ x)) (𝟙 Δ[1]) ≫ a)
      hc'))).trans ?_
  exact uncurry_lift_const_graphFunctor_postcomp _ x

end Family

end InfinityCat
