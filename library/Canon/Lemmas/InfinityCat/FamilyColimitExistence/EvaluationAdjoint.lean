import Canon.Lemmas.HigherCat.DeltaPowerTruthValues
import Canon.Lemmas.InfinityCat.AdjunctionOp
import Canon.Lemmas.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.CartesianLifts
import Canon.Lemmas.InfinityCat.FamilyColimitExistence.CartesianSections
import Canon.Lemmas.InfinityCat.FamilyTransport
import Canon.Lemmas.InfinityCat.LocalizationExistence
import Canon.Lemmas.InfinityCat.RelativeAdjoint.RightPreservesCartesian
import Canon.Lemmas.InfinityCat.RelativeNerveConeAdjoint
import Canon.Lemmas.InfinityCat.RelativeNerveOpFibre
import Canon.Lemmas.IntegralTransform.BaseChange.Product

/-!
# Evaluation of Cartesian sections is a right adjoint over the base

Let `p : R ⟶ S` be a coCartesian fibration whose transports have right adjoints, so that it is
also a Cartesian fibration, and suppose that every evaluation of its Cartesian sections at a
vertex has a left adjoint.  Evaluation `S × Γ ⟶ R` of the Cartesian sections `Γ` is then right
adjoint over `S` to a map `(p, j)`, where `j` inverts coCartesian edges and is the left adjoint
of evaluation on every fibre: in the opposites, evaluation is a map of coCartesian fibrations
with right adjoints on the fibres (Lurie, *Higher algebra*, Proposition 7.3.2.6).

In the same way a map out of `R` that inverts coCartesian edges and has right adjoints on the
fibres has a right adjoint over `S`, which carries the edges of `S` to Cartesian edges.

## Main results

* `InfinityCat.exists_rightAdjoint_over_of_fibres`: the right adjoint of a map out of a family.
* `InfinityCat.exists_leftAdjoint_cartesianSectionsEval`: the left adjoint of evaluation.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

open TwoCells (timesQCat)

/-! ### Constant families -/

/-- A constant family of a quasicategory is a coCartesian fibration. -/
theorem isCoCartesianFibration_fst_of_quasicategory (S K : SSet.{u}) [Quasicategory K] :
    IsCoCartesianFibration (fst S K) :=
  ⟨innerFibration_fst S K, fun x f hf => ⟨(f, K.σ 0 x.2),
    Prod.ext hf (δ_comp_σ_succ_apply (i := 0) x.2), rfl,
    isCoCartesianEdge_fst_of_invertible ⟨(Edge.InvStruct.invStructId x.2).ofEq rfl⟩⟩⟩

/-- The coCartesian edges of a constant family have invertible second component. -/
theorem isInvertibleEdge_snd_of_isCoCartesianEdge {S K : SSet.{u}} [Quasicategory K]
    {e : (S ⊗ K : SSet.{u}) _⦋1⦌} (he : IsCoCartesianEdge (fst S K) e) :
    K.IsInvertibleEdge e.2 :=
  isInvertibleEdge_fst_of_isCoCartesianEdge (e := (e.2, e.1))
    (IsCoCartesianEdge.of_isPullback (p := fst S K) (p' := snd K S) (t := (β_ K S).hom) (g := 𝟙 S)
      (IsPullback.of_horiz_isIso ⟨by simp⟩) he)

/-- The opposite of a constant family is a coCartesian fibration. -/
theorem isCoCartesianFibration_op_fst (S K : SSet.{u}) [Quasicategory K] :
    IsCoCartesianFibration (opFunctor.map (fst S K)) :=
  have : Quasicategory K.op := SSet.JoyalHorn.quasicategory_op
  IsCoCartesianFibration.of_isPullback (t := inv (opTensor S K)) (g := 𝟙 S.op)
    (IsPullback.of_horiz_isIso ⟨((IsIso.inv_comp_eq _).2 rfl).trans (Category.comp_id _).symm⟩)
    (isCoCartesianFibration_fst_of_quasicategory S.op K.op)

/-- A pair with invertible second component has coCartesian opposite for the first projection. -/
theorem isCoCartesianEdge_op_fst_of_invertible {S K : SSet.{u}} [Quasicategory K]
    {e : (S ⊗ K : SSet.{u}) _⦋1⦌} (he : K.IsInvertibleEdge e.2) :
    IsCoCartesianEdge (opFunctor.map (fst S K)) (opObjEquiv.symm e) := by
  have : Quasicategory K.op := SSet.JoyalHorn.quasicategory_op
  refine IsCoCartesianEdge.of_isPullback (t := inv (opTensor S K)) (g := 𝟙 S.op)
    (IsPullback.of_horiz_isIso ⟨((IsIso.inv_comp_eq _).2 rfl).trans (Category.comp_id _).symm⟩) ?_
  have h : (inv (opTensor S K)).app _ (opObjEquiv.symm e) =
      ((opObjEquiv.symm e.1, opObjEquiv.symm e.2) : (S.op ⊗ K.op : SSet.{u}) _⦋1⦌) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id (opTensor S K)) _) _
  rw [h]
  refine isCoCartesianEdge_fst_of_invertible ?_
  exact (isInvertibleEdge_iff_edge (opEdge (Edge.mk' e.2))).1
    ((isInvertibleEdge_iff_edge (Edge.mk' e.2)).2 he).opEdge

/-- An edge of a product with coCartesian opposite has invertible second component. -/
theorem isInvertibleEdge_snd_of_isCoCartesianEdge_op {S K : SSet.{u}} [Quasicategory K]
    {e : (S ⊗ K : SSet.{u}) _⦋1⦌}
    (he : IsCoCartesianEdge (opFunctor.map (fst S K)) (opObjEquiv.symm e)) :
    K.IsInvertibleEdge e.2 := by
  have : Quasicategory K.op := SSet.JoyalHorn.quasicategory_op
  have h := isInvertibleEdge_snd_of_isCoCartesianEdge
    (e := ((opObjEquiv.symm e.1, opObjEquiv.symm e.2) : (S.op ⊗ K.op : SSet.{u}) _⦋1⦌))
    (IsCoCartesianEdge.of_isPullback (t := opTensor S K) (g := 𝟙 S.op)
      (IsPullback.of_horiz_isIso ⟨(Category.comp_id _).symm⟩) he)
  exact (isInvertibleEdge_iff_edge (Edge.mk' e.2)).1
    ((isInvertibleEdge_opEdge_iff _).1
      ((isInvertibleEdge_iff_edge (opEdge (Edge.mk' e.2))).2 h))

/-- An edge is coCartesian when its double opposite is. -/
theorem isCoCartesianEdge_of_op_op {X S : SSet.{u}} {q : X ⟶ S} {e : X _⦋1⦌}
    (he : IsCoCartesianEdge (opFunctor.map (opFunctor.map q))
      (opObjEquiv.symm (opObjEquiv.symm e))) : IsCoCartesianEdge q e :=
  IsCoCartesianEdge.of_isPullback (t := opFunctorCompOpFunctorIso.inv.app X)
    (g := opFunctorCompOpFunctorIso.inv.app S)
    (IsPullback.of_horiz_isIso ⟨(opFunctorCompOpFunctorIso.inv.naturality q).symm⟩) he

/-- The identification of a fibre of a constant family, followed by the inclusion. -/
theorem fibreFstIso_hom_comp {S : SSet.{u}} (K : SSet.{u}) (s : S _⦋0⦌) :
    (fibreFstIso S K s).hom ≫ lift (SSet.const s) (𝟙 K) = (fibre (fst S K) s).ι := by
  rw [← Iso.eq_inv_comp]
  exact (Subcomplex.lift_ι (lift (SSet.const s) (𝟙 K))
    (range_le_fibre _ s _ (lift_fst _ _))).symm

/-- In the opposites, the identification of a fibre of a constant family, followed by the
restriction of a map. -/
theorem fibreOpFst_hom_comp {S K Y : SSet.{u}} (g : S ⊗ K ⟶ Y) (s : S _⦋0⦌) :
    ((fibreOpIso (fst S K) s).symm ≪≫ opFunctor.mapIso (fibreFstIso S K s)).hom ≫
        opFunctor.map (lift (SSet.const s) (𝟙 K) ≫ g) =
      (fibre (opFunctor.map (fst S K)) (opObjEquiv.symm s)).ι ≫ opFunctor.map g := by
  rw [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, ← Functor.map_comp, ← Category.assoc
    (fibreFstIso S K s).hom, fibreFstIso_hom_comp, Functor.map_comp]
  rfl

/-- An adjunction between isomorphic quasicategories. -/
theorem Adjunction.nonempty_iso_comp {A A' B B' : SSet.QCat.{u}} (a : A'.obj ≅ A.obj)
    (b : B.obj ≅ B'.obj) {F : A ⟶ B} {G : B ⟶ A} (adj : InfinityCat.Adjunction F G)
    {F' : A' ⟶ B'} {G' : B' ⟶ A'} (hF : F'.hom = a.hom ≫ F.hom ≫ b.hom)
    (hG : G'.hom = b.inv ≫ G.hom ≫ a.inv) : Nonempty (InfinityCat.Adjunction F' G') := by
  obtain ⟨x⟩ := Adjunction.nonempty_comp (Adjunction.ofIso
    (ObjectProperty.homMk a.hom : A' ⟶ A) (ObjectProperty.homMk a.inv) a.hom_inv_id a.inv_hom_id)
    adj
  obtain ⟨y⟩ := Adjunction.nonempty_comp x (Adjunction.ofIso
    (ObjectProperty.homMk b.hom : B ⟶ B') (ObjectProperty.homMk b.inv) b.hom_inv_id b.inv_hom_id)
  rw [show F' = (ObjectProperty.homMk a.hom ≫ F) ≫ ObjectProperty.homMk b.hom from
      InducedCategory.hom_ext (hF.trans (Category.assoc _ _ _).symm),
    show G' = ObjectProperty.homMk b.inv ≫ G ≫ ObjectProperty.homMk a.inv from
      InducedCategory.hom_ext hG]
  exact ⟨y⟩

/-! ### Maps out of a family -/

variable {S R : SSet.QCat.{u}} {p : R.obj ⟶ S.obj}

/-- **A right adjoint over the base of a map out of a family** that inverts coCartesian edges
and has right adjoints on the fibres; it carries pairs of an edge and an invertible edge to
Cartesian edges. -/
theorem exists_rightAdjoint_over_of_fibres (hp : IsCoCartesianFibration p) {E : SSet.QCat.{u}}
    (F₀ : R ⟶ E) (hinv : ∀ e, IsCoCartesianEdge p e → E.obj.IsInvertibleEdge (F₀.hom.app _ e))
    (hfib : ∀ s, ∃ (hC : Quasicategory (fibre p s : SSet.{u}))
      (G : E ⟶ (⟨_, hC⟩ : SSet.QCat.{u})),
      Nonempty (Adjunction (C := ⟨_, hC⟩) (ObjectProperty.homMk ((fibre p s).ι ≫ F₀.hom)) G)) :
    ∃ (G : timesQCat S E ⟶ R)
      (adj : Adjunction (ObjectProperty.homMk (lift p F₀.hom) : R ⟶ timesQCat S E) G),
      G.hom ≫ p = fst S.obj E.obj ∧ adj.unit ≫ p = fst R.obj Δ[1] ≫ p ∧
      adj.counit ≫ fst S.obj E.obj = fst (timesQCat S E).obj Δ[1] ≫ fst S.obj E.obj ∧
      ∀ e : (S.obj ⊗ E.obj : SSet.{u}) _⦋1⦌, E.obj.IsInvertibleEdge e.2 →
        SSet.IsCartesianEdge p (G.hom.app _ e) := by
  have := S.property
  have : Quasicategory E.obj := E.property
  obtain ⟨G, hG, adj, hu, hc, hcart, -⟩ := exists_adjunction_preserving_cartesian
    (ObjectProperty.homMk (lift p F₀.hom) : R ⟶ timesQCat S E) (lift_fst p F₀.hom) hp
    (isCoCartesianFibration_fst_of_quasicategory S.obj E.obj)
    (fun e he => isCoCartesianEdge_fst_of_invertible (hinv e he)) fun s => by
      obtain ⟨hC, G, ⟨a⟩⟩ := hfib s
      have hD : Quasicategory (fibre (fst S.obj E.obj) s : SSet.{u}) :=
        quasicategory_of_iso (fibreFstIso S.obj E.obj s).symm
      refine ⟨hC, hD, ObjectProperty.homMk ((fibreFstIso S.obj E.obj s).hom ≫ G.hom), ?_⟩
      refine Adjunction.nonempty_iso_comp (A' := ⟨_, hC⟩) (B' := ⟨_, hD⟩) (Iso.refl _)
        (fibreFstIso S.obj E.obj s).symm a ?_ ?_
      · rw [← cancel_mono (fibre (fst S.obj E.obj) s).ι]
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · simp [fibreFstIso, fibreMap]
          exact (congrArg (· ≫ fst _ _) (Subcomplex.lift_ι _ _)).trans ((Category.assoc _ _ _).trans
            ((congrArg (_ ≫ ·) (lift_fst p F₀.hom)).trans (fibre_ι_comp p s)))
        · simp [fibreFstIso, fibreMap]
          exact (congrArg (· ≫ snd _ _) (Subcomplex.lift_ι _ _)).trans ((Category.assoc _ _ _).trans
            (congrArg (_ ≫ ·) (lift_snd p F₀.hom)))
      · simp
        rfl
  exact ⟨G, adj, hG, hu, hc, fun e he => hcart e
    (isCartesianEdge_of_isCoCartesianEdge_op (isCoCartesianEdge_op_fst_of_invertible he))⟩

/-! ### Evaluation of Cartesian sections -/

/-- The value at a vertex is evaluation with the vertex first. -/
theorem cartesianSectionsValue_ι_uncurry (s : S.obj _⦋0⦌) :
    cartesianSectionsValue p s ≫ (fibre p s).ι =
      lift (SSet.const s) (𝟙 _) ≫ MonoidalClosed.uncurry
        ((cartesianSections p).ι ≫ (sectionsWith p (𝟙 S.obj) fun _ => True).ι) := by
  rw [cartesianSectionsValue_ι, cartesianSectionsEval, comp_lift_assoc, lift_fst, lift_snd]

/-- Evaluation of Cartesian sections lies over the base. -/
theorem uncurry_cartesianSections_comp :
    MonoidalClosed.uncurry
      ((cartesianSections p).ι ≫ (sectionsWith p (𝟙 S.obj) fun _ => True).ι) ≫ p =
      fst S.obj (cartesianSections p : SSet.{u}) :=
  (uncurry_sections_comp ((cartesianSections p).ι ≫ Subcomplex.homOfLE
    (inf_le_left : (sectionsWith p (𝟙 S.obj) fun _ => True) ≤ sections p (𝟙 S.obj)))).trans
      (Category.comp_id _)

variable [InnerFibration p]

/-- Evaluation carries pairs of an edge and an invertible edge to edges with coCartesian
opposite. -/
theorem isCoCartesianEdge_op_cartesianSections_uncurry
    (e : (S.obj ⊗ (cartesianSections p : SSet.{u}) : SSet.{u}) _⦋1⦌)
    (he : (cartesianSections p : SSet.{u}).IsInvertibleEdge e.2) :
    IsCoCartesianEdge (opFunctor.map p) (opObjEquiv.symm
      ((MonoidalClosed.uncurry
        ((cartesianSections p).ι ≫ (sectionsWith p (𝟙 S.obj) fun _ => True).ι)).app _ e)) := by
  have : Quasicategory S.obj := S.property
  have : Quasicategory S.obj.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory (cartesianSections p : SSet.{u}) := (cartesianSectionsQCat p).property
  let ev := MonoidalClosed.uncurry
    ((cartesianSections p).ι ≫ (sectionsWith p (𝟙 S.obj) fun _ => True).ι)
  obtain ⟨f, a⟩ := e
  let C : SSet.{u} := cartesianSections p
  let t : (S.obj ⊗ C : SSet.{u}) _⦋2⦌ := (S.obj.σ 1 f, C.σ 0 a)
  have h := IsCoCartesianEdge.long_of_triangle
    (SSet.JoyalHorn.innerFibration_op (F := p)) (opObjEquiv.symm (ev.app _ t)) ?_ ?_
  · rw [op_δ, Equiv.apply_symm_apply, show (1 : Fin 3).rev = 1 from rfl] at h
    rw [show ((f, a) : (S.obj ⊗ C : SSet.{u}) _⦋1⦌) = (S.obj ⊗ C : SSet.{u}).δ 1 t from
      Prod.ext (δ_comp_σ_self_apply (i := 1) f).symm (δ_comp_σ_succ_apply (i := 0) a).symm,
      δ_naturality_apply]
    exact h
  · rw [op_δ, Equiv.apply_symm_apply, show (2 : Fin 3).rev = 0 from rfl, ← δ_naturality_apply]
    have e₀ : (S.obj ⊗ C : SSet.{u}).δ 0 t =
        (lift (SSet.const (S.obj.δ 0 f)) (𝟙 C) : C ⟶ S.obj ⊗ C).app _ a :=
      Prod.ext ((δ_comp_σ_of_le_apply (i := 0) (j := 0) le_rfl f).trans (const_app_one _ a).symm)
        (δ_comp_σ_self_apply (i := 0) a)
    rw [e₀]
    have : Quasicategory R.obj := R.property
    have : Quasicategory R.obj.op := SSet.JoyalHorn.quasicategory_op
    obtain ⟨J⟩ := LocalizationExistence.isInvertibleEdge_app
      (lift (SSet.const (S.obj.δ 0 f)) (𝟙 C) ≫ ev) he
    exact isCoCartesianEdge_of_isInvertibleEdge SSet.JoyalHorn.innerFibration_op
      (Edge.mk' _) ((isInvertibleEdge_iff_edge (opEdge (Edge.mk' _))).1
        ((isInvertibleEdge_iff_edge (Edge.mk' _)).2 ⟨J⟩).opEdge)
  · rw [op_δ, Equiv.apply_symm_apply, show (0 : Fin 3).rev = 2 from rfl, ← δ_naturality_apply]
    refine isCoCartesianEdge_op_of_isCartesianEdge ?_
    let x : C _⦋0⦌ := C.δ 1 a
    have hx : IsCartesianSection p ((cartesianSections p).ι.app _ x) :=
      (vertex_mem_fullSubcomplex_iff _).1 x.2
    have hv := homVertexEquiv_symm_app_eq_lift_comp_uncurry
      ((cartesianSections p).ι ≫ (sectionsWith p (𝟙 S.obj) fun _ => True).ι) x
    have key := hx f
    rw [show (((cartesianSections p).ι.app _ x).1 : ((ihom S.obj).obj R.obj) _⦋0⦌) =
      (((cartesianSections p).ι ≫ (sectionsWith p (𝟙 S.obj) fun _ => True).ι).app _ x) from rfl,
      hv, NatTrans.comp_app_apply] at key
    rwa [show (S.obj ⊗ C : SSet.{u}).δ 2 t =
      (lift (𝟙 S.obj) (SSet.const x) : S.obj ⟶ S.obj ⊗ C).app _ f from
      Prod.ext (δ_comp_σ_succ_apply (i := 1) f)
        ((δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) a).trans
          (const_app_one x f).symm)]

omit [InnerFibration p] in
/-- The fibres of the opposite of evaluation are the opposites of the values. -/
theorem fibreMap_op_eval_eq (s : S.obj _⦋0⦌)
    (h : opFunctor.map (MonoidalClosed.uncurry
        ((cartesianSections p).ι ≫ (sectionsWith p (𝟙 S.obj) fun _ => True).ι)) ≫
          opFunctor.map p = opFunctor.map (fst S.obj (cartesianSections p : SSet.{u}))) :
    fibreMap (opFunctor.map (MonoidalClosed.uncurry
        ((cartesianSections p).ι ≫ (sectionsWith p (𝟙 S.obj) fun _ => True).ι))) h
        (opObjEquiv.symm s) =
      ((fibreOpIso (fst S.obj (cartesianSections p : SSet.{u})) s).symm ≪≫
          opFunctor.mapIso (fibreFstIso S.obj (cartesianSections p : SSet.{u}) s)).hom ≫
        opFunctor.map (cartesianSectionsValue p s) ≫ (fibreOpIso p s).hom := by
  refine (cancel_mono (fibre (opFunctor.map p) (opObjEquiv.symm s)).ι).1 ?_
  refine (Subcomplex.lift_ι _ (range_fibre_le _ h _)).trans ?_
  rw [Category.assoc, Category.assoc, ← fibreOpFst_hom_comp]
  exact congrArg (_ ≫ ·) ((congrArg opFunctor.map (cartesianSectionsValue_ι_uncurry s)).symm.trans
    (Functor.map_comp _ _ _))

/-- The left adjoint of evaluation on a fibre, in the opposites: a right adjoint of the fibre of
the opposite of evaluation. -/
theorem exists_adjunction_fibreMap_op_eval (s : S.obj _⦋0⦌)
    [hC : Quasicategory (fibre p s : SSet.{u})]
    {L : (⟨_, hC⟩ : SSet.QCat.{u}) ⟶ cartesianSectionsQCat p}
    (adj : Adjunction L (ObjectProperty.homMk (cartesianSectionsValue p s))) :
    ∃ (hA : Quasicategory (fibre (opFunctor.map (fst S.obj (cartesianSections p : SSet.{u})))
        (opObjEquiv.symm s) : SSet.{u}))
      (hB : Quasicategory (fibre (opFunctor.map p) (opObjEquiv.symm s) : SSet.{u}))
      (G : (⟨_, hB⟩ : SSet.QCat.{u}) ⟶ ⟨_, hA⟩),
      Nonempty (Adjunction (C := ⟨_, hA⟩) (D := ⟨_, hB⟩) (ObjectProperty.homMk (fibreMap
        (opFunctor.map (MonoidalClosed.uncurry
          ((cartesianSections p).ι ≫ (sectionsWith p (𝟙 S.obj) fun _ => True).ι)))
        ((Functor.map_comp _ _ _).symm.trans
          (congrArg opFunctor.map uncurry_cartesianSections_comp))
        (opObjEquiv.symm s))) G) := by
  let C := cartesianSectionsQCat p
  let a := (fibreOpIso (fst S.obj C.obj) s).symm ≪≫
    opFunctor.mapIso (fibreFstIso S.obj C.obj s)
  let b := fibreOpIso p s
  have hA : Quasicategory (fibre (opFunctor.map (fst S.obj C.obj)) (opObjEquiv.symm s) : SSet.{u}) :=
    have := C.property
    have := SSet.JoyalHorn.quasicategory_op (S := C.obj)
    quasicategory_of_iso a.symm
  have hB : Quasicategory (fibre (opFunctor.map p) (opObjEquiv.symm s) : SSet.{u}) :=
    have := SSet.JoyalHorn.quasicategory_op (S := (fibre p s : SSet.{u}))
    quasicategory_of_iso b
  refine ⟨hA, hB, ObjectProperty.homMk (b.inv ≫ opFunctor.map L.hom ≫ a.inv),
    Adjunction.nonempty_iso_comp (A' := ⟨_, hA⟩) (B' := ⟨_, hB⟩) a b adj.op ?_ rfl⟩
  exact fibreMap_op_eval_eq s ((Functor.map_comp _ _ _).symm.trans
    (congrArg opFunctor.map uncurry_cartesianSections_comp))

/-- An adjunction on a fibre of the opposites gives one of `j` and the value. -/
theorem nonempty_adjunction_value_of_op {j : R.obj ⟶ (cartesianSections p : SSet.{u})} (s : S.obj _⦋0⦌)
    [hC : Quasicategory (fibre p s : SSet.{u})]
    {hA : Quasicategory (fibre (opFunctor.map (fst S.obj (cartesianSections p : SSet.{u})))
      (opObjEquiv.symm s) : SSet.{u})}
    {hB : Quasicategory (fibre (opFunctor.map p) (opObjEquiv.symm s) : SSet.{u})}
    {h : opFunctor.map (MonoidalClosed.uncurry
        ((cartesianSections p).ι ≫ (sectionsWith p (𝟙 S.obj) fun _ => True).ι)) ≫
          opFunctor.map p = opFunctor.map (fst S.obj (cartesianSections p : SSet.{u}))}
    {h' : opFunctor.map (lift p j) ≫
      opFunctor.map (fst S.obj (cartesianSections p : SSet.{u})) = opFunctor.map p}
    (adj : Adjunction (C := ⟨_, hA⟩) (D := ⟨_, hB⟩)
      (ObjectProperty.homMk (fibreMap _ h (opObjEquiv.symm s)))
      (ObjectProperty.homMk (fibreMap _ h' (opObjEquiv.symm s)))) :
    Nonempty (Adjunction (C := ⟨_, hC⟩) (D := cartesianSectionsQCat p)
      (ObjectProperty.homMk ((fibre p s).ι ≫ j))
      (ObjectProperty.homMk (cartesianSectionsValue p s))) := by
  let a := (fibreOpIso (fst S.obj (cartesianSections p : SSet.{u})) s).symm ≪≫
    opFunctor.mapIso (fibreFstIso S.obj (cartesianSections p : SSet.{u}) s)
  let b := fibreOpIso p s
  refine nonempty_adjunction_qcatOpMap_iff.1
    (Adjunction.nonempty_iso_comp (A := ⟨_, hA⟩) (B := ⟨_, hB⟩)
      (A' := qcatOp (cartesianSectionsQCat p)) (B' := qcatOp ⟨_, hC⟩) a.symm b.symm adj ?_ ?_)
  · change opFunctor.map (cartesianSectionsValue p s) = a.inv ≫ fibreMap _ h _ ≫ b.inv
    rw [fibreMap_op_eval_eq s h, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
    exact ((congrArg (_ ≫ ·) b.hom_inv_id).trans (Category.comp_id _)).symm
  · change opFunctor.map ((fibre p s).ι ≫ j) = b.hom ≫ fibreMap _ h' _ ≫ a.hom
    have ha : a.hom = (fibre (opFunctor.map (fst S.obj (cartesianSections p : SSet.{u})))
        (opObjEquiv.symm s)).ι ≫ opFunctor.map (snd S.obj (cartesianSections p : SSet.{u})) := by
      simp only [a, Iso.trans_hom, Functor.mapIso_hom, fibreFstIso, Functor.map_comp]
      rfl
    have hb : b.hom ≫ (fibre (opFunctor.map p) (opObjEquiv.symm s)).ι =
        opFunctor.map (fibre p s).ι := rfl
    rw [ha, fibreMap, Subcomplex.lift_ι_assoc, Category.assoc, reassoc_of% hb, ← Functor.map_comp,
      ← Functor.map_comp, lift_snd]

/-- **Evaluation of Cartesian sections is a right adjoint over the base.**  Its left adjoint
`(p, j)` inverts coCartesian edges in the second component, and `j` on each fibre is left adjoint
to the value. -/
theorem exists_leftAdjoint_cartesianSectionsEval (hp : IsCoCartesianFibration p)
    (hadj : HasRightAdjointTransport p)
    (hval : ∀ s, ∃ (hC : Quasicategory (fibre p s : SSet.{u}))
      (L : (⟨_, hC⟩ : SSet.QCat.{u}) ⟶ cartesianSectionsQCat p),
      Nonempty (Adjunction L (ObjectProperty.homMk (cartesianSectionsValue p s)))) :
    ∃ (j : R ⟶ cartesianSectionsQCat p)
      (adj : Adjunction
        (ObjectProperty.homMk (lift p j.hom) : R ⟶ timesQCat S (cartesianSectionsQCat p))
        (ObjectProperty.homMk (MonoidalClosed.uncurry
          ((cartesianSections p).ι ≫ (sectionsWith p (𝟙 S.obj) fun _ => True).ι)))),
      adj.unit ≫ p = fst R.obj Δ[1] ≫ p ∧
      adj.counit ≫ fst S.obj (cartesianSections p : SSet.{u}) =
        fst (timesQCat S (cartesianSectionsQCat p)).obj Δ[1] ≫
          fst S.obj (cartesianSections p : SSet.{u}) ∧
      (∀ e, IsCoCartesianEdge p e →
        (cartesianSectionsQCat p).obj.IsInvertibleEdge (j.hom.app _ e)) ∧
      ∀ s (hC : Quasicategory (fibre p s : SSet.{u})), Nonempty (Adjunction (C := ⟨_, hC⟩)
        (ObjectProperty.homMk ((fibre p s).ι ≫ j.hom))
        (ObjectProperty.homMk (cartesianSectionsValue p s))) := by
  let C := cartesianSectionsQCat p
  have : Quasicategory S.obj := S.property
  have : Quasicategory S.obj.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory (cartesianSections p : SSet.{u}) := C.property
  have : Quasicategory C.obj := C.property
  let ev : timesQCat S C ⟶ R := ObjectProperty.homMk (MonoidalClosed.uncurry
    ((cartesianSections p).ι ≫ (sectionsWith p (𝟙 S.obj) fun _ => True).ι))
  obtain ⟨G, hG, adj, hu, hc, hcart, hfibre⟩ := exists_adjunction_preserving_cartesian
    (qcatOpMap ev) (p := opFunctor.map (fst S.obj (cartesianSections p : SSet.{u})))
    (q := opFunctor.map p)
    ((Functor.map_comp _ _ _).symm.trans
      (congrArg opFunctor.map uncurry_cartesianSections_comp))
    (isCoCartesianFibration_op_fst S.obj _) (isCoCartesianFibration_op_of_adjunctions hp hadj)
    (fun e he => by
      obtain ⟨e, rfl⟩ := opObjEquiv.symm.surjective e
      exact isCoCartesianEdge_op_cartesianSections_uncurry e
        (isInvertibleEdge_snd_of_isCoCartesianEdge_op he))
    fun s => by
      obtain ⟨s, rfl⟩ := opObjEquiv.symm.surjective s
      obtain ⟨hC, L, ⟨a⟩⟩ := hval s
      exact exists_adjunction_fibreMap_op_eval s a
  obtain ⟨L, rfl⟩ : ∃ L : R ⟶ timesQCat S C, qcatOpMap L = G :=
    ⟨ObjectProperty.homMk (opEquivalence.fullyFaithfulFunctor.preimage G.hom),
      InducedCategory.hom_ext (opEquivalence.fullyFaithfulFunctor.map_preimage G.hom)⟩
  have hL : L.hom ≫ fst S.obj C.obj = p :=
    opEquivalence.fullyFaithfulFunctor.map_injective ((Functor.map_comp _ _ _).trans hG)
  obtain ⟨j, rfl⟩ : ∃ j : R ⟶ C, ObjectProperty.homMk (lift p j.hom) = L :=
    ⟨ObjectProperty.homMk (L.hom ≫ snd S.obj C.obj), InducedCategory.hom_ext
      (CartesianMonoidalCategory.hom_ext _ _ ((lift_fst _ _).trans hL.symm) (lift_snd _ _))⟩
  obtain ⟨adj', hη, hε⟩ := adj.exists_of_qcatOpMap
  refine ⟨j, adj', ?_, ?_, fun e he => ?_, fun s hC => ?_⟩
  · refine opStdFamily_comp_injective (n := 1) ?_
    exact (congrArg (_ ≫ ·) (Functor.map_comp _ _ _)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hη).trans (hc.trans ((congrArg (· ≫ _) (opStdFamily_fst _ _).symm).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Functor.map_comp _ _ _).symm))))))
  · refine opStdFamily_comp_injective (n := 1) ?_
    exact (congrArg (_ ≫ ·) (Functor.map_comp _ _ _)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hε).trans (hu.trans ((congrArg (· ≫ _) (opStdFamily_fst _ _).symm).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Functor.map_comp _ _ _).symm))))))
  · exact isInvertibleEdge_snd_of_isCoCartesianEdge (e := (lift p j.hom).app _ e)
      (isCoCartesianEdge_of_op_op (isCoCartesianEdge_op_of_isCartesianEdge
        (hcart _ (isCartesianEdge_op_of_isCoCartesianEdge he))))
  · have := SSet.JoyalHorn.quasicategory_op (S := C.obj)
    have := SSet.JoyalHorn.quasicategory_op (S := (fibre p s : SSet.{u}))
    obtain ⟨a⟩ := hfibre (opObjEquiv.symm s)
      (quasicategory_of_iso ((fibreOpIso (fst S.obj C.obj) s).symm ≪≫
        opFunctor.mapIso (fibreFstIso S.obj C.obj s)).symm)
      (quasicategory_of_iso (fibreOpIso p s))
    exact nonempty_adjunction_value_of_op (hC := hC) s a

end InfinityCat
