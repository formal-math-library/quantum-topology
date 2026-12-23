import Canon.InfinityCat.OppositeEdge
import Canon.Lemmas.InfinityCat.CommutativeModules.DiscreteCone
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.KanExtension.DualFamily
import Canon.Lemmas.InfinityCat.KanExtension.ReflectiveCone
import Canon.Lemmas.InfinityCat.KanExtension.Transitivity
import Canon.Lemmas.InfinityCat.SectionKan.EmptyCone
import Canon.Lemmas.InfinityCat.SectionKan.LowUnder

/-!
# The limit cones on the low objects

Let `p` be a coCartesian fibration over the nerve of `B` whose vertices over `z` are final over
the base and for which the functors associated to the cells of an object `b` are jointly an
equivalence.  A cone in the opposite on the low objects under `b` is a limit cone over `p` as
soon as its legs at the cells are coCartesian, and every diagram on them has such a cone: the
value at `b` is the product of the values at its cells (compare Lurie, *Higher algebra*,
Section 3.1.3).

## Main results

* `InfinityCat.SectionKan.IsCellFamily.isColimitOver_low`
* `InfinityCat.SectionKan.IsCellFamily.exists_lowCone`
-/

universe w u

open CategoryTheory SSet Simplicial Opposite Limits

noncomputable section

namespace InfinityCat.SectionKan

open KanExtension Reflective

variable {B : Type u} [Category.{0} B] {W : MorphismProperty B} [W.IsMultiplicative] {o z : B}
  {X : SSet.{u}} {p : X ⟶ nerve B}

variable (W o z) in
/-- The base of the cones on the low objects under `b`. -/
abbrev lowBase (b : (Pointed W o)ᵒᵖ) :
    nerve (Join (Below (IsLowOp W o z) b) (Fin 1)) ⟶ (nerve B).op :=
  nerveMap (outsideCone (IsLowOp W o z) b) ≫ dual (𝟭 _) (nerveMap (pointedProj W o))

/-- The base at a leg is the arrow under it. -/
theorem lowBase_edge (b : (Pointed W o)ᵒᵖ) (e : Below (IsLowOp W o z) b) :
    opObjEquiv ((lowBase W o z b).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (Join.edge e (0 : Fin 1)))) =
        ComposableArrows.mk₁ (underArrow e) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine congrArg (fun f ↦ (pointedProj W o).map f) ?_
  exact congrArg Quiver.Hom.unop
    (show (outsideCone (IsLowOp W o z) b).map (Join.edge e (0 : Fin 1)) = e.hom from
      Category.comp_id _)

/-- The base at a vertex is the object under it. -/
theorem lowBase_left (b : (Pointed W o)ᵒᵖ) (e : Below (IsLowOp W o z) b) :
    opObjEquiv ((lowBase W o z b).app (op ⦋0⦌) (nerveEquiv.symm (Join.left e))) =
      nerveEquiv.symm ((pointedProj W o).obj e.left.obj.unop) :=
  ComposableArrows.ext₀ rfl

/-- The functors associated to a family of arrows, reindexed along a bijection. -/
theorem exists_isEquivalence_reindex {β : B} {ι : Type w} {K : Type u} (r : K → ι)
    (hr : Function.Bijective r) {ρ : ι → (β ⟶ o)} {t : K → B} (f : ∀ c, β ⟶ t c)
    (hf : ∀ c, Arrow.mk (f c) = Arrow.mk (ρ (r c)))
    {G : ι → ((fibre p (nerveEquiv.symm β) : SSet.{u}) ⟶ fibre p (nerveEquiv.symm o))}
    [HasProduct fun _ : ι ↦ (fibre p (nerveEquiv.symm o) : SSet.{u})]
    (hG : ∀ i, IsAssociatedFunctor p (nerve.edgeMk (ρ i)) (G i))
    (hE : IsEquivalence (Pi.lift G)) :
    ∃ G' : ∀ c, (fibre p (nerveEquiv.symm β) : SSet.{u}) ⟶ fibre p (nerveEquiv.symm (t c)),
      (∀ c, IsAssociatedFunctor p (nerve.edgeMk (f c)) (G' c)) ∧ IsEquivalence (Pi.lift G') := by
  obtain rfl : t = fun _ ↦ o := funext fun c ↦ congrArg (fun a : Arrow B ↦ a.right) (hf c)
  obtain rfl : f = fun c ↦ ρ (r c) := funext fun c ↦ Arrow.mk_injective _ _ (hf c)
  refine ⟨fun c ↦ G (r c), fun c ↦ hG (r c), ?_⟩
  let e := Pi.whiskerEquiv (f := fun _ : K ↦ (fibre p (nerveEquiv.symm o) : SSet.{u}))
    (g := fun _ : ι ↦ (fibre p (nerveEquiv.symm o) : SSet.{u})) (Equiv.ofBijective r hr)
    fun _ ↦ Iso.refl _
  obtain ⟨hX, hY, -⟩ := id hE
  have := quasicategory_of_iso e.symm
  have h : Pi.lift (fun c ↦ G (r c)) = Pi.lift G ≫ e.inv := by
    rw [Iso.eq_comp_inv]
    refine Pi.hom_ext _ _ fun i ↦ ?_
    obtain ⟨c, rfl⟩ := hr.2 i
    simp [e, Pi.whiskerEquiv]
  rw [h]
  exact hE.comp (isEquivalence_of_isIso_map e.inv)

variable {b : (Pointed W o)ᵒᵖ} {ι : Type w} {ρ : ι → ((pointedProj W o).obj b.unop ⟶ o)}

/-- The cells among the pieces. -/
abbrev CellPiece (z : B) (ρ : ι → ((pointedProj W o).obj b.unop ⟶ o)) : Type u :=
  ObjectProperty.FullSubcategory fun e : (IsPiece z ρ).FullSubcategory ↦ IsCellUnder z ρ e.obj

/-- The cells in the cone of all the low objects. -/
abbrev cellCone (z : B) (ρ : ι → ((pointedProj W o).obj b.unop ⟶ o)) :
    Join (CellPiece z ρ) (Fin 1) ⥤ Join (Below (IsLowOp W o z) b) (Fin 1) :=
  JoinChains.part 0 (fun e : (IsPiece z ρ).FullSubcategory ↦ IsCellUnder z ρ e.obj) ⋙
    inclFull (IsPiece z ρ) 0

/-- The leg of a cell in the cone of all the low objects. -/
theorem cellCone_edge (c : CellPiece z ρ) :
    (nerveMap (cellCone z ρ)).app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge c (0 : Fin 1))) =
      ComposableArrows.mk₁ (Join.edge c.obj.obj (0 : Fin 1)) :=
  ComposableArrows.ext₁ rfl rfl (Subsingleton.elim (α := PUnit) _ _)

/-- The apex in the cone of all the low objects. -/
theorem cellCone_apex :
    (nerveMap (cellCone z ρ)).app (op ⦋0⦌) (nerveEquiv.symm (Join.right (0 : Fin 1))) =
      nerveEquiv.symm (Join.right (0 : Fin 1)) :=
  ComposableArrows.ext₀ rfl

variable (hP : IsPointedPair W o z) (hρ : IsCellFamily W o z ((pointedProj W o).obj b.unop) ρ)
  (hb : ¬ IsLowOp W o z b)

include hP hρ hb in
/-- The cells form a discrete category. -/
theorem isDiscrete_cellPiece : IsDiscrete (CellPiece z ρ) where
  subsingleton c c' := ⟨fun _ _ ↦ ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
    ((subsingleton_cellHom hP hρ hb c.2 c'.2).elim _ _))⟩
  eq_of_hom {c c'} k := ObjectProperty.FullSubcategory.ext
    (ObjectProperty.FullSubcategory.ext (eq_of_cellHom hP hρ hb c.2 c'.2 k.hom.hom))

variable {G : ι → ((fibre p (nerveEquiv.symm ((pointedProj W o).obj b.unop)) : SSet.{u}) ⟶
    fibre p (nerveEquiv.symm o))}
  [HasProduct fun _ : ι ↦ (fibre p (nerveEquiv.symm o) : SSet.{u})]

/-- The object of the base at a cell among the pieces. -/
def cellTarget (c : CellPiece z ρ) : B := (pointedProj W o).obj c.obj.obj.left.obj.unop

/-- The arrow of the base to a cell among the pieces. -/
def cellArrow (c : CellPiece z ρ) : (pointedProj W o).obj b.unop ⟶ cellTarget c :=
  underArrow c.obj.obj

/-- The cell of a piece. -/
def cellIndex (c : CellPiece z ρ) : ι := c.property.choose

theorem arrowMk_cellIndex (c : CellPiece z ρ) :
    Arrow.mk (cellArrow c) = Arrow.mk (ρ (cellIndex c)) :=
  c.property.choose_spec

include hρ hb in
/-- The cells correspond to the pieces that are cells. -/
theorem bijective_cellIndex : Function.Bijective (cellIndex (z := z) (ρ := ρ)) := by
  have key : ∀ (c : CellPiece z ρ) i, c.obj.obj = cellUnder hρ i → cellIndex c = i := by
    intro c i hci
    refine hρ.injective (Arrow.mk_injective _ _ ?_)
    rw [← arrowMk_cellIndex c]
    show Arrow.mk (underArrow c.obj.obj) = _
    rw [hci]
    rfl
  refine ⟨fun c c' h ↦ ?_, fun i ↦
    ⟨⟨⟨cellUnder hρ i, Or.inr (isCellUnder_cellUnder hρ i)⟩, isCellUnder_cellUnder hρ i⟩,
      key _ i rfl⟩⟩
  obtain ⟨i, hi⟩ := exists_eq_cellUnder hρ hb c.property
  obtain ⟨j, hj⟩ := exists_eq_cellUnder hρ hb c'.property
  rw [key c i hi, key c' j hj] at h
  exact ObjectProperty.FullSubcategory.ext (ObjectProperty.FullSubcategory.ext
    (hi.trans ((congrArg (cellUnder hρ) h).trans hj.symm)))

include hρ hb in
/-- The functors associated to the arrows under the cells are jointly an equivalence. -/
theorem exists_isEquivalence_cellPiece
    (hG : ∀ i, IsAssociatedFunctor p (nerve.edgeMk (ρ i)) (G i))
    (hE : IsEquivalence (Pi.lift G)) :
    ∃ G' : ∀ c : CellPiece z ρ, (fibre p (nerveEquiv.symm ((pointedProj W o).obj b.unop)) :
        SSet.{u}) ⟶ fibre p (nerveEquiv.symm (cellTarget c)),
      (∀ c, IsAssociatedFunctor p (nerve.edgeMk (cellArrow c)) (G' c)) ∧
        IsEquivalence (Pi.lift G') :=
  exists_isEquivalence_reindex (β := (pointedProj W o).obj b.unop) (cellIndex (z := z) (ρ := ρ))
    (bijective_cellIndex hρ hb)
    (t := cellTarget) cellArrow arrowMk_cellIndex hG hE

variable (hp : IsCoCartesianFibration p)
  (hfin : ∀ x : X _⦋0⦌, p.app _ x = nerveEquiv.symm z → IsFinalOver p x)

include hρ hb in
/-- Over an arrow to `z` nothing is given by the cells. -/
theorem isEmpty_below_zero {e : (IsPiece z ρ).FullSubcategory}
    (he : ¬ IsCellUnder z ρ e.obj) :
    IsEmpty (Below (fun e : (IsPiece z ρ).FullSubcategory ↦ IsCellUnder z ρ e.obj) e) :=
  ⟨fun a ↦ (isEmpty_cell_to_zero hρ hb a.left.property
    (e.property.resolve_right he)).false a.hom.hom⟩

omit [HasProduct fun _ : ι ↦ (fibre p (nerveEquiv.symm o) : SSet.{u})] in
include hρ hb hfin in
/-- The cones at the arrows to `z` are limit cones. -/
theorem isColimitOver_zero (D : nerve (Below (IsLowOp W o z) b) ⟶ X.op)
    (hD : D ≫ opFunctor.map p = nerveMap (Join.inclLeft _ (Fin 1)) ≫ lowBase W o z b)
    (e : (IsPiece z ρ).FullSubcategory) (he : ¬ IsCellUnder z ρ e.obj) :
    NerveCone.IsColimitOver (opFunctor.map p)
      (nerveMap (cone (fun e : (IsPiece z ρ).FullSubcategory ↦ IsCellUnder z ρ e.obj)
        (ComposableArrows.mk₀ e)) ≫ nerveMap (ObjectProperty.ι (IsPiece z ρ)) ≫ D) := by
  have : IsEmpty (Below (fun e : (IsPiece z ρ).FullSubcategory ↦ IsCellUnder z ρ e.obj)
      ((ComposableArrows.mk₀ e).obj 0)) := isEmpty_below_zero hρ hb he
  refine NerveCone.isColimitOver_opFunctor_map_of_isEmpty _ (hfin _ ?_)
  refine (congrArg opObjEquiv (congrArg (fun φ ↦ φ.app (op ⦋0⦌)
    ((nerveMap (ObjectProperty.ι (IsPiece z ρ))).app _ (nerveEquiv.symm e))) hD)).trans ?_
  refine (lowBase_left b e.obj).trans ?_
  exact congrArg nerveEquiv.symm (e.property.resolve_right he)

include hP hρ hb hp hfin in
/-- **A cone with coCartesian legs at the cells is a limit cone.** -/
theorem IsCellFamily.isColimitOver_low
    (hG : ∀ i, IsAssociatedFunctor p (nerve.edgeMk (ρ i)) (G i))
    (hE : IsEquivalence (Pi.lift G))
    (F : nerve (Join (Below (IsLowOp W o z) b) (Fin 1)) ⟶ X.op)
    (hF : F ≫ opFunctor.map p = lowBase W o z b)
    (hleg : ∀ e, IsCellUnder z ρ e → IsCoCartesianEdge p
      (opObjEquiv (F.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge e (0 : Fin 1)))))) :
    NerveCone.IsColimitOver (opFunctor.map p) F := by
  have := hp.1
  have := SSet.JoyalHorn.innerFibration_op (F := p)
  have := isDiscrete_cellPiece hP hρ hb
  obtain ⟨G', hG', hE'⟩ := exists_isEquivalence_cellPiece hρ hb hG hE
  refine isColimitOver_of_restrict (hρ.hasReflections_isPiece hP hb) ?_
  refine isColimitOver_of_restriction
    (P := fun e : (IsPiece z ρ).FullSubcategory ↦ IsCellUnder z ρ e.obj) _ (fun e he ↦ ?_) ?_
  · exact isColimitOver_zero hρ hb hfin (nerveMap (Join.inclLeft _ (Fin 1)) ≫ F)
      (by rw [Category.assoc, hF]) e he
  · refine NerveCone.isColimitOver_opFunctor_map_of_isEquivalence_pi_lift hp _
      (fun c ↦ nerve.edgeMk (cellArrow c)) G' hG' hE' ?_ (fun c ↦ ?_) fun c ↦ ?_
    · refine (congrArg (fun y ↦ p.app _ (opObjEquiv (F.app (op ⦋0⦌) y))) (cellCone_apex (z := z) (ρ := ρ))).trans ?_
      refine (congrArg (fun φ ↦ opObjEquiv (φ.app (op ⦋0⦌)
        (nerveEquiv.symm (Join.right (0 : Fin 1))))) hF).trans ?_
      exact ComposableArrows.ext₀ rfl
    · refine (congrArg (fun y ↦ p.app _ (opObjEquiv (F.app (op ⦋1⦌) y))) (cellCone_edge c)).trans ?_
      exact (congrArg (fun φ ↦ opObjEquiv (φ.app (op ⦋1⦌)
        (ComposableArrows.mk₁ (Join.edge c.obj.obj (0 : Fin 1))))) hF).trans (lowBase_edge b c.obj.obj)
    · exact (congrArg (fun y ↦ IsCoCartesianEdge p (opObjEquiv (F.app (op ⦋1⦌) y)))
        (cellCone_edge c)).mpr (hleg _ c.property)

include hP hρ hb hp hfin in
/-- **Every diagram on the low objects has a limit cone with coCartesian legs at the cells.** -/
theorem IsCellFamily.exists_lowCone
    (hG : ∀ i, IsAssociatedFunctor p (nerve.edgeMk (ρ i)) (G i))
    (hE : IsEquivalence (Pi.lift G))
    (D : nerve (Below (IsLowOp W o z) b) ⟶ X.op)
    (hD : D ≫ opFunctor.map p = nerveMap (Join.inclLeft _ (Fin 1)) ≫ lowBase W o z b) :
    ∃ F, nerveMap (Join.inclLeft _ (Fin 1)) ≫ F = D ∧ F ≫ opFunctor.map p = lowBase W o z b ∧
      NerveCone.IsColimitOver (opFunctor.map p) F ∧
      ∀ e, IsCellUnder z ρ e → IsCoCartesianEdge p
        (opObjEquiv (F.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge e (0 : Fin 1))))) := by
  have := hp.1
  have := SSet.JoyalHorn.innerFibration_op (F := p)
  have := isDiscrete_cellPiece hP hρ hb
  obtain ⟨G', hG', hE'⟩ := exists_isEquivalence_cellPiece hρ hb hG hE
  let y : CellPiece z ρ → X _⦋0⦌ := fun c ↦
    opObjEquiv (D.app (op ⦋0⦌) (nerveEquiv.symm c.obj.obj))
  have hy : ∀ c, p.app _ (y c) = nerveEquiv.symm (cellTarget c) := fun c ↦
    (congrArg (fun φ ↦ opObjEquiv (φ.app (op ⦋0⦌) (nerveEquiv.symm c.obj.obj))) hD).trans
      (lowBase_left b c.obj.obj)
  obtain ⟨x, hx, he⟩ := exists_coCartesian_edges_of_isEquivalence_pi_lift hp
    (fun c ↦ nerve.edgeMk (cellArrow c)) G' hG' hE' y hy
  choose e hec heq using he
  obtain ⟨F₀, hF₀x, hF₀e⟩ := NerveCone.exists_of_edges fun c ↦ opEdge (e c)
  have hF₀p : F₀ ≫ opFunctor.map p = nerveMap (cellCone z ρ) ≫ lowBase W o z b := by
    refine NerveCone.hom_ext_of_edges (opObjEquiv.injective ?_) fun c ↦ opObjEquiv.injective ?_
    · refine ((congrArg (fun a ↦ p.app (op ⦋0⦌) (opObjEquiv a)) hF₀x).trans hx).trans ?_
      refine Eq.trans ?_ (congrArg (fun a ↦ opObjEquiv ((lowBase W o z b).app (op ⦋0⦌) a))
        (cellCone_apex (z := z) (ρ := ρ))).symm
      exact ComposableArrows.ext₀ rfl
    · refine ((congrArg (fun a ↦ p.app (op ⦋1⦌) (opObjEquiv a)) (hF₀e c)).trans (heq c)).trans ?_
      refine Eq.trans ?_ (congrArg (fun a ↦ opObjEquiv ((lowBase W o z b).app (op ⦋1⦌) a))
        (cellCone_edge c)).symm
      exact (lowBase_edge b c.obj.obj).symm
  have hF₀D : nerveMap (Join.inclLeft (CellPiece z ρ) (Fin 1)) ≫ F₀ =
      nerveMap (ObjectProperty.ι _) ≫ nerveMap (ObjectProperty.ι _) ≫ D := by
    refine NerveCone.hom_ext_of_isDiscrete fun c ↦ ?_
    refine Eq.trans ?_ ((opEdge (e c)).src_eq.trans (opObjEquiv.symm_apply_apply _))
    refine Eq.trans ?_ (congrArg (X.op.δ 1) (hF₀e c))
    refine Eq.trans (congrArg (F₀.app (op ⦋0⦌)) ?_) (δ_naturality_apply F₀ 1 _)
    exact ComposableArrows.ext₀ rfl
  have hF₀c : ∀ c, IsCoCartesianEdge p
      (opObjEquiv (F₀.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge c (0 : Fin 1))))) := fun c ↦
    (congrArg (fun a ↦ IsCoCartesianEdge p (opObjEquiv a)) (hF₀e c)).mpr (hec c)
  have hF₀ : NerveCone.IsColimitOver (opFunctor.map p) F₀ :=
    NerveCone.isColimitOver_opFunctor_map_of_isEquivalence_pi_lift hp _
      (fun c ↦ nerve.edgeMk (cellArrow c)) G' hG' hE'
      ((congrArg (fun a ↦ p.app (op ⦋0⦌) (opObjEquiv a)) hF₀x).trans hx)
      (fun c ↦ (congrArg (fun a ↦ p.app (op ⦋1⦌) (opObjEquiv a)) (hF₀e c)).trans (heq c)) hF₀c
  obtain ⟨F₁, hF₁D, hF₁i, hF₁p, hF₁⟩ := KanExtension.exists_cone_extension
    (P := fun e : (IsPiece z ρ).FullSubcategory ↦ IsCellUnder z ρ e.obj) (q := opFunctor.map p)
    (nerveMap (ObjectProperty.ι (IsPiece z ρ)) ≫ D) F₀
    (nerveMap (inclFull (IsPiece z ρ) 0) ≫ lowBase W o z b) hF₀D
    (by rw [Category.assoc, hD]; rfl) hF₀p fun e he ↦ isColimitOver_zero hρ hb hfin D hD e he
  obtain ⟨F, hFi, hFD, hFp, hF⟩ := exists_isColimitOver_extension (p := opFunctor.map p)
    (hρ.hasReflections_isPiece hP hb) F₁ D (lowBase W o z b) hF₁p hD hF₁D.symm (hF₁ hF₀)
  refine ⟨F, hFD, hFp, hF, fun e he ↦ ?_⟩
  let c : CellPiece z ρ := ⟨⟨e, Or.inr he⟩, he⟩
  have hc : nerveMap (cellCone z ρ) ≫ F = F₀ := by
    rw [← hF₁i, ← hFi]
    rfl
  refine (congrArg (fun a ↦ IsCoCartesianEdge p (opObjEquiv (F.app (op ⦋1⦌) a)))
    (cellCone_edge c)).mp ?_
  exact (congrArg (fun φ ↦ IsCoCartesianEdge p (opObjEquiv
    (φ.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge c (0 : Fin 1)))))) hc).mpr (hF₀c c)

end InfinityCat.SectionKan
