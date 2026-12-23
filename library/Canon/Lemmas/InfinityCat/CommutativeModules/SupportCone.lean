import Canon.InfinityCat.OppositeEdge
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.CommutativeModules.DiscreteCone
import Canon.Lemmas.InfinityCat.CommutativeModules.PureExtension
import Canon.Lemmas.InfinityCat.CommutativeModules.RestrictionCone
import Canon.Lemmas.InfinityCat.CommutativeModules.SupportPieces

/-!
# The cones over the sparse semi-inert maps

Under a semi-inert map out of `{*, 1, …, n}` the cone of the points of its target consists of
inert arrows, so by the Segal condition an inert-preserving family has a limit cone on the sparse
maps under it, and every inert-preserving family on those extends to such a cone (compare Lurie,
*Higher algebra*, proof of Proposition 3.3.3.18).

## Main results

* `InfinityCat.SemiInertFrom.isColimitOver_outsideCone`
* `InfinityCat.SemiInertFrom.exists_cone`
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open InfinityCat.KanExtension InfinityCat.Reflective

namespace InfinityCat.SemiInertFrom

variable {n : ℕ} {C : SSet.{u}} {q : C ⟶ NFin.{u}}

/-- The targets, read on the nerve. -/
abbrev targets (n : ℕ) : nerve (SemiInertFrom.{u} n) ⟶ NFin.{u} :=
  SemiInertOver.target _

/-- A discrete cone of coCartesian legs over a partition of the points is a limit cone. -/
theorem isColimitOver_of_legs [IsSymmetricMonoidal q] {K : Type u} [Category.{0} K]
    [IsDiscrete K] (Φ : Join K (Fin 1) ⥤ (SemiInertFrom.{u} n)ᵒᵖ)
    (F : nerve (Join K (Fin 1)) ⟶ C.op)
    (hFq : F ≫ opFunctor.map q = nerveMap Φ ≫ dual (𝟭 _) (targets n))
    (hi : ∀ c, FinPtd.IsInert (Φ.map (Join.edge c (0 : Fin 1))).unop.hom.right)
    (hb : ∀ t, ∃! c, (Φ.map (Join.edge c (0 : Fin 1))).unop.hom.right t ≠ none)
    (hcart : ∀ c, IsCoCartesianEdge q
      (opObjEquiv (F.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge c (0 : Fin 1)))))) :
    NerveCone.IsColimitOver (opFunctor.map q) F := by
  refine NerveCone.isColimitOver_opFunctor_map_of_partition
    (m := (Φ.obj (.right 0)).unop.obj.right.card) (k := fun c ↦ (Φ.obj (.left c)).unop.obj.right.card)
    (α := fun c ↦ (Φ.map (Join.edge c (0 : Fin 1))).unop.hom.right) hi hb F ?_ (fun c ↦ ?_) hcart
  · refine (congrArg (fun φ ↦ opObjEquiv (φ.app (op ⦋0⦌)
      (nerveEquiv.symm (Join.right (0 : Fin 1) : Join K (Fin 1))))) hFq).trans ?_
    exact ComposableArrows.ext₀ rfl
  · refine (congrArg (fun φ ↦ opObjEquiv (φ.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (Join.edge c (0 : Fin 1))))) hFq).trans ?_
    rw [MarkedPointed.app_nerveMap_edge, LabelledSemiInert.dual_edge]
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

variable {b : (SemiInertFrom.{u} n)ᵒᵖ}

/-- The arrow between a piece and a point under it is inert. -/
theorem isInert_of_hom_point {p : Below (Sparse n) b} (hp : IsPiece b p)
    {t : Fin b.unop.obj.right.card} (m : point b t ⟶ p) :
    FinPtd.IsInert m.left.hom.unop.hom.right := by
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 (ne_none_of_hom_point m)
  have h : m.left.hom.unop.hom.right = FinPtd.rho p.left.obj.unop.obj.right.card z :=
    hp.cancel ((targetMap_comp m).trans
      (FinPtd.IsInert.comp_rho.{u, u} (α := fun _ : PUnit.{u + 1} ↦ targetMap p) (c := ⟨⟩) hp hz).symm)
  rw [h]
  exact NFin.isInertEdge_rho _ z

section Diagram

variable [IsSymmetricMonoidal q] (D : nerve (Below (Sparse n) b) ⟶ C.op)
  (hDq : D ≫ opFunctor.map q =
    nerveMap (Join.inclLeft _ (Fin 1) ⋙ outsideCone (Sparse n) b) ≫ dual (𝟭 _) (targets n))
  (hD : ∀ {e e' : Below (Sparse n) b} (m : e ⟶ e'), FinPtd.IsInert m.left.hom.unop.hom.right →
      IsCoCartesianEdge q (opObjEquiv (D.app (op ⦋1⦌) (ComposableArrows.mk₁ m))))

include hDq hD

/-- At a piece the points under it form a limit cone. -/
theorem isColimitOver_piece (p : ObjectProperty.FullSubcategory (IsPiece b)) :
    NerveCone.IsColimitOver (opFunctor.map q)
      (nerveMap (cone (IsPoint b) (ComposableArrows.mk₀ p)) ≫
        nerveMap (ObjectProperty.ι (IsPiece b)) ≫ D) := by
  let Ψ : Join (Below (IsPoint b) p) (Fin 1) ⥤ Below (Sparse n) b :=
    cone (IsPoint b) (ComposableArrows.mk₀ p) ⋙ ObjectProperty.ι _
  let Φ : Join (Below (IsPoint b) p) (Fin 1) ⥤ (SemiInertFrom.{u} n)ᵒᵖ :=
    Ψ ⋙ Join.inclLeft _ (Fin 1) ⋙ outsideCone (Sparse n) b
  change NerveCone.IsColimitOver _ (nerveMap Ψ ≫ D)
  have hinert : ∀ c : Below (IsPoint b) p, FinPtd.IsInert c.hom.hom.left.hom.unop.hom.right :=
    fun c ↦ by
      obtain ⟨t, ht⟩ := c.left.property
      obtain ⟨⟨⟨x, hx⟩, hx'⟩, ⟨⟨⟩⟩, f⟩ := c
      obtain rfl : x = point b t := ht
      exact isInert_of_hom_point p.2 f.hom
  have hleg : ∀ c : Below (IsPoint b) p, (Φ.map (Join.edge c (0 : Fin 1))).unop.hom.right =
      c.hom.hom.left.hom.unop.hom.right := fun c ↦ Category.id_comp _
  have hlegD : ∀ c : Below (IsPoint b) p,
      (Ψ.map (Join.edge c (0 : Fin 1))).left.hom.unop.hom.right =
        c.hom.hom.left.hom.unop.hom.right := fun c ↦ Category.id_comp _
  refine isColimitOver_of_legs Φ _ (by rw [Category.assoc, hDq]; rfl)
    (fun c ↦ (hleg c).symm ▸ hinert c) (fun z ↦ ?_) fun c ↦ ?_
  rotate_left
  · rw [MarkedPointed.app_nerveMap_edge]
    exact hD _ ((hlegD c).symm ▸ hinert c)
  obtain ⟨t, ht, -⟩ := p.2 z
  obtain ⟨m⟩ := exists_hom_point p.2 (t := t) (by rw [ht]; simp)
  let c₀ : Below (IsPoint b) p := CostructuredArrow.mk
    (Y := (⟨⟨point b t, isPiece_point t⟩, t, rfl⟩ : ObjectProperty.FullSubcategory (IsPoint b)))
    (ObjectProperty.homMk m)
  have hfac : ∀ (c : Below (IsPoint b) p),
      (Φ.map (Join.edge c (0 : Fin 1))).unop.hom.right z = targetMap c.left.obj.obj t := fun c ↦
    (congrFun (hleg c) z).trans (((congrArg (fun o ↦ Option.bind o _) ht).symm).trans
      (congrFun (targetMap_comp c.hom.hom) t))
  refine ⟨c₀, fun h ↦ (targetMap_point_eq_none_iff t t).1 ((hfac c₀).symm.trans h) rfl,
    fun c hc ↦ ?_⟩
  have hc' : targetMap c.left.obj.obj t ≠ none := fun h ↦ hc ((hfac c).trans h)
  obtain ⟨t', ht'⟩ := c.left.property
  have e : t = t' := by
    by_contra hne
    rw [ht'] at hc'
    exact hc' ((targetMap_point_eq_none_iff t' t).2 hne)
  subst e
  obtain ⟨⟨⟨x, hx⟩, hx'⟩, ⟨⟨⟩⟩, f⟩ := c
  obtain rfl : x = point b t := ht'
  obtain rfl : f = ObjectProperty.homMk m := ObjectProperty.hom_ext _ (hom_ext_piece p.2 _ _)
  rfl

omit hDq hD in
/-- The cone of all the objects restricted to the points of the target. -/
theorem isColimitOver_points (F : nerve (Join (Below (Sparse n) b) (Fin 1)) ⟶ C.op)
    (hFq : F ≫ opFunctor.map q = nerveMap (outsideCone (Sparse n) b) ≫ dual (𝟭 _) (targets n))
    (hlegs : ∀ t, IsCoCartesianEdge q
      (opObjEquiv (F.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge (point b t) (0 : Fin 1)))))) :
    NerveCone.IsColimitOver (opFunctor.map q)
      (nerveMap (JoinChains.part 0 (IsPoint b)) ≫ nerveMap (inclFull (IsPiece b) 0) ≫ F) := by
  let Ψ : Join (ObjectProperty.FullSubcategory (IsPoint b)) (Fin 1) ⥤
      Join (Below (Sparse n) b) (Fin 1) :=
    JoinChains.part 0 (IsPoint b) ⋙ inclFull (IsPiece b) 0
  let Φ : Join (ObjectProperty.FullSubcategory (IsPoint b)) (Fin 1) ⥤ (SemiInertFrom.{u} n)ᵒᵖ :=
    Ψ ⋙ outsideCone (Sparse n) b
  change NerveCone.IsColimitOver _ (nerveMap Ψ ≫ F)
  have hleg : ∀ c : ObjectProperty.FullSubcategory (IsPoint b),
      (Φ.map (Join.edge c (0 : Fin 1))).unop.hom.right = targetMap c.obj.obj := fun c ↦
    Category.id_comp _
  refine isColimitOver_of_legs Φ _ (by rw [Category.assoc, hFq]; rfl)
    (fun c ↦ (hleg c).symm ▸ c.obj.2) (fun t ↦ ?_) fun c ↦ ?_
  rotate_left
  · obtain ⟨t, ht⟩ := c.property
    obtain ⟨⟨x, hx⟩, hx'⟩ := c
    obtain rfl : x = point b t := ht
    have e : ComposableArrows.mk₁ (Ψ.map (Join.edge
        (⟨⟨point b t, hx⟩, hx'⟩ : ObjectProperty.FullSubcategory (IsPoint b)) (0 : Fin 1))) =
          ComposableArrows.mk₁ (Join.edge (point b t) (0 : Fin 1)) :=
      ComposableArrows.ext₁ rfl rfl (Subsingleton.elim (α := PUnit) _ _)
    rw [MarkedPointed.app_nerveMap_edge, e]
    exact hlegs t
  let c₀ : ObjectProperty.FullSubcategory (IsPoint b) := ⟨⟨point b t, isPiece_point t⟩, t, rfl⟩
  refine ⟨c₀, fun h ↦ (targetMap_point_eq_none_iff t t).1 ((congrFun (hleg c₀) t).symm.trans h) rfl,
    fun c hc ↦ ?_⟩
  have hc' : targetMap c.obj.obj t ≠ none := fun h ↦ hc ((congrFun (hleg c) t).trans h)
  obtain ⟨t', ht'⟩ := c.property
  have e : t = t' := by
    by_contra hne
    rw [ht'] at hc'
    exact hc' ((targetMap_point_eq_none_iff t' t).2 hne)
  subst e
  exact ObjectProperty.FullSubcategory.ext (ObjectProperty.FullSubcategory.ext ht')

/-- **A cone with coCartesian legs at the points is a limit cone.** -/
theorem isColimitOver_of_points (F : nerve (Join (Below (Sparse n) b) (Fin 1)) ⟶ C.op)
    (hFq : F ≫ opFunctor.map q = nerveMap (outsideCone (Sparse n) b) ≫ dual (𝟭 _) (targets n))
    (hFD : nerveMap (Join.inclLeft _ (Fin 1)) ≫ F = D)
    (hlegs : ∀ t, IsCoCartesianEdge q
      (opObjEquiv (F.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge (point b t) (0 : Fin 1)))))) :
    NerveCone.IsColimitOver (opFunctor.map q) F := by
  have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  have := SSet.JoyalHorn.innerFibration_op (F := q)
  refine isColimitOver_of_restrict (hasReflections_isPiece (b := b)) ?_
  refine isColimitOver_of_restriction (P := IsPoint b) _ (fun p _ ↦ ?_)
    (isColimitOver_points F hFq hlegs)
  refine Eq.mp (congrArg (NerveCone.IsColimitOver _) ?_) (isColimitOver_piece D hDq hD p)
  subst hFD
  rfl

/-- **The cone exists.** -/
theorem exists_cone : ∃ F : nerve (Join (Below (Sparse n) b) (Fin 1)) ⟶ C.op,
    nerveMap (Join.inclLeft _ (Fin 1)) ≫ F = D ∧
      F ≫ opFunctor.map q = nerveMap (outsideCone (Sparse n) b) ≫ dual (𝟭 _) (targets n) ∧
      NerveCone.IsColimitOver (opFunctor.map q) F ∧
      ∀ t, IsCoCartesianEdge q
        (opObjEquiv (F.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge (point b t) (0 : Fin 1))))) := by
  have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  have := SSet.JoyalHorn.innerFibration_op (F := q)
  let Pts := ObjectProperty.FullSubcategory (IsPoint b)
  let Ψ : Join Pts (Fin 1) ⥤ Join (Below (Sparse n) b) (Fin 1) :=
    JoinChains.part 0 (IsPoint b) ⋙ inclFull (IsPiece b) 0
  let Φ : Join Pts (Fin 1) ⥤ (SemiInertFrom.{u} n)ᵒᵖ := Ψ ⋙ outsideCone (Sparse n) b
  let w : nerve (Join Pts (Fin 1)) ⟶ NFin.{u}.op := nerveMap Φ ≫ dual (𝟭 _) (targets n)
  let y : Pts → C _⦋0⦌ := fun c ↦ opObjEquiv (D.app (op ⦋0⦌) (nerveEquiv.symm c.obj.obj))
  have hy : ∀ c : Pts, q.app _ (y c) = NFin.pt c.obj.obj.left.obj.unop.obj.right.card := fun c ↦
    (congrArg (fun φ ↦ opObjEquiv (φ.app (op ⦋0⦌) (nerveEquiv.symm c.obj.obj))) hDq).trans
      (ComposableArrows.ext₀ rfl)
  have hpart : ∀ t, ∃! c : Pts, targetMap c.obj.obj t ≠ none := fun t ↦ by
    refine ⟨⟨⟨point b t, isPiece_point t⟩, t, rfl⟩,
      fun h ↦ (targetMap_point_eq_none_iff t t).1 h rfl, fun c hc ↦ ?_⟩
    obtain ⟨t', ht'⟩ := c.property
    have e : t = t' := by
      by_contra hne
      change targetMap c.obj.obj t ≠ none at hc
      rw [ht'] at hc
      exact hc ((targetMap_point_eq_none_iff t' t).2 hne)
    subst e
    exact ObjectProperty.FullSubcategory.ext (ObjectProperty.FullSubcategory.ext ht')
  obtain ⟨x, hx, he⟩ := exists_coCartesian_edges_of_partition (p := q)
    (m := b.unop.obj.right.card) (k := fun c : Pts ↦ c.obj.obj.left.obj.unop.obj.right.card)
    (α := fun c : Pts ↦ targetMap c.obj.obj) (fun c ↦ c.obj.2) hpart y hy
  choose e he heq using he
  obtain ⟨F₀, hF₀x, hF₀e⟩ := NerveCone.exists_of_edges fun c ↦ opEdge (e c)
  have hF₀q : F₀ ≫ opFunctor.map q = w := by
    refine NerveCone.hom_ext_of_edges ?_ fun c ↦ opObjEquiv.injective ?_
    · refine (congrArg ((opFunctor.map q).app (op ⦋0⦌)) hF₀x).trans ?_
      exact congrArg opObjEquiv.symm (hx.trans (ComposableArrows.ext₀ rfl))
    · refine ((congrArg (fun z ↦ q.app (op ⦋1⦌) (opObjEquiv z)) (hF₀e c)).trans (heq c)).trans ?_
      rw [MarkedPointed.app_nerveMap_edge, LabelledSemiInert.dual_edge]
      exact ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hF₀D : nerveMap (Join.inclLeft Pts (Fin 1)) ≫ F₀ =
      nerveMap (ObjectProperty.ι (IsPoint b)) ≫ nerveMap (ObjectProperty.ι (IsPiece b)) ≫ D := by
    refine NerveCone.hom_ext_of_isDiscrete fun c ↦ ?_
    have h : (nerve (Join Pts (Fin 1))).δ 1
        (ComposableArrows.mk₁ (Join.edge c (0 : Fin 1))) = nerveEquiv.symm (Join.left c) :=
      ComposableArrows.ext₀ rfl
    refine Eq.trans ?_ ((opEdge (e c)).src_eq.trans (opObjEquiv.symm_apply_apply _))
    refine Eq.trans ?_ (congrArg (C.op.δ 1) (hF₀e c))
    refine Eq.trans (congrArg (F₀.app (op ⦋0⦌)) ?_) (δ_naturality_apply F₀ 1 _)
    exact Eq.trans (ComposableArrows.ext₀ rfl) h.symm
  let w₂ : nerve (Join (ObjectProperty.FullSubcategory (IsPiece b)) (Fin 1)) ⟶ NFin.{u}.op :=
    nerveMap (inclFull (IsPiece b) 0 ⋙ outsideCone (Sparse n) b) ≫ dual (𝟭 _) (targets n)
  obtain ⟨F₁, hF₁D, hF₁i, hF₁q, hF₁⟩ := InfinityCat.KanExtension.exists_cone_extension
    (P := IsPoint b) (q := opFunctor.map q) (nerveMap (ObjectProperty.ι (IsPiece b)) ≫ D) F₀ w₂
    hF₀D (by rw [Category.assoc, hDq]; rfl) hF₀q (fun p _ ↦ isColimitOver_piece D hDq hD p)
  have hlim₀ : NerveCone.IsColimitOver (opFunctor.map q) F₀ := by
    have hleg : ∀ c : Pts, (Φ.map (Join.edge c (0 : Fin 1))).unop.hom.right =
        targetMap c.obj.obj := fun c ↦ Category.id_comp _
    exact isColimitOver_of_legs Φ F₀ hF₀q (fun c ↦ (hleg c).symm ▸ c.obj.2)
      (fun t ↦ (existsUnique_congr fun c ↦
        not_congr (iff_of_eq (congrArg (· = none) (congrFun (hleg c) t)))).2 (hpart t)) fun c ↦ (hF₀e c).symm ▸ he c
  obtain ⟨F, hFi, hFD, hFq, hF⟩ := exists_isColimitOver_extension
    (p := opFunctor.map q) (hasReflections_isPiece (b := b)) F₁ D
    (nerveMap (outsideCone (Sparse n) b) ≫ dual (𝟭 _) (targets n)) hF₁q hDq hF₁D.symm
    (hF₁ hlim₀)
  refine ⟨F, hFD, hFq, hF, fun t ↦ ?_⟩
  let c : Pts := ⟨⟨point b t, isPiece_point t⟩, t, rfl⟩
  have hc : nerveMap Ψ ≫ F = F₀ := by
    rw [← hF₁i, ← hFi]
    rfl
  have hedge : (nerveMap Ψ).app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge c (0 : Fin 1))) =
      ComposableArrows.mk₁ (Join.edge (point b t) (0 : Fin 1)) :=
    ComposableArrows.ext₁ rfl rfl (Subsingleton.elim (α := PUnit) _ _)
  rw [← hedge]
  exact (congrArg (fun φ ↦ IsCoCartesianEdge q (opObjEquiv
    (φ.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge c (0 : Fin 1)))))) hc).mpr
      ((hF₀e c).symm ▸ he c)

end Diagram

/-- The values of a map at an arrow between sparse objects under `b`. -/
theorem below_edge (G : nerve (SemiInertFrom.{u} n) ⟶ C) {e e' : Below (Sparse n) b}
    (m : e ⟶ e') :
    opObjEquiv ((nerveMap (Join.inclLeft _ (Fin 1) ⋙ outsideCone (Sparse n) b) ≫
      dual (𝟭 _) G).app (op ⦋1⦌) (ComposableArrows.mk₁ m)) =
        G.app (op ⦋1⦌) (ComposableArrows.mk₁ m.left.hom.unop) := by
  rw [MarkedPointed.app_nerveMap_edge, LabelledSemiInert.dual_edge]
  rfl

/-- **The cone of an inert-preserving family is a limit cone.** -/
theorem isColimitOver_outsideCone [IsSymmetricMonoidal q] {G : nerve (SemiInertFrom.{u} n) ⟶ C}
    (hG : SemiInertOver.IsInertPreserving _ q G) (b : (SemiInertFrom.{u} n)ᵒᵖ) :
    NerveCone.IsColimitOver (opFunctor.map q)
      (nerveMap (outsideCone (Sparse n) b) ≫ dual (𝟭 _) G) := by
  refine isColimitOver_of_points _ ?_
    (fun m hm ↦ (below_edge G m).symm ▸ hG.2 _ _ _ (Subsingleton.elim (α := Fin 1) _ _) hm)
    _ ?_ rfl fun t ↦ ?_
  · simp only [Category.assoc, dual_comp_opFunctor_map, hG.1]
    rfl
  · rw [Category.assoc, dual_comp_opFunctor_map, hG.1]
  · rw [MarkedPointed.app_nerveMap_edge, LabelledSemiInert.dual_edge]
    refine hG.2 _ _ _ (Subsingleton.elim (α := Fin 1) _ _) ?_
    exact (congrArg FinPtd.IsInert (Category.id_comp (targetMap (point b t)))).mpr (isPiece_point t)

end InfinityCat.SemiInertFrom
