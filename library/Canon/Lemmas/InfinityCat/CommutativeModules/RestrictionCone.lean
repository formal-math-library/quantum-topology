import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.CommutativeModules.RestrictionPieces
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.KanExtension.ReflectiveCone
import Canon.Lemmas.InfinityCat.KanExtension.OutsideExtension
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# The cones of restriction

In a map that gives a restriction, an arrow to a single point that keeps the level, or rises to
the marked point at the level `1`, is coCartesian: it is an inert arrow followed by the
invertible edge between the two levels.  So by the Segal condition the cones of a restriction are
limit cones (compare Lurie, *Higher algebra*, Lemma 3.4.3.3, Corollary 3.4.3.4).

## Main results

* `InfinityCat.MarkedPointed.isCoCartesianEdge_leg`
* `InfinityCat.MarkedPointed.isColimitOver_piece`
* `InfinityCat.MarkedPointed.isColimitOver_outsideCone`: the cone of restriction is a limit cone.
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open InfinityCat.KanExtension InfinityCat.Reflective

namespace InfinityCat.MarkedPointed

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}

/-- A marked point other than the base point on `⟨1⟩` is the identity of `⟨1⟩`. -/
theorem eq_mk_id (x : MarkedPointed.{u}) (h₁ : x.right = FinPtd.of 1)
    (h : ¬ FinPtd.IsNull x.hom) : x = Under.mk (𝟙 (FinPtd.of.{u} 1)) := by
  obtain ⟨⟨⟨⟩⟩, r, α⟩ := x
  obtain rfl : r = FinPtd.of 1 := h₁
  refine congrArg (Comma.mk _ _) (funext fun i ↦ ?_)
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨i, hi⟩ := not_forall.1 h
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hi
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : z = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact hz

/-- **Legs at singletons are coCartesian.** -/
theorem isCoCartesianEdge_leg [InnerFibration q] {G : nerve WithLevel.{u} ⟶ C}
    (hG : G ∈ restrictionFamilies q) {y z : WithLevel.{u}} (h : y ⟶ z)
    (hi : FinPtd.IsInert h.1.right) (hz : z.1.right = FinPtd.of 1)
    (hl : y.2 = z.2 ∨ ¬ FinPtd.IsNull z.1.hom ∧ z.2 = 1) :
    IsCoCartesianEdge q (G.app (op ⦋1⦌) (ComposableArrows.mk₁ h)) := by
  by_cases he : y.2 = z.2
  · exact hG.1 _ he hi
  obtain ⟨hn, h₁⟩ := hl.resolve_left he
  obtain ⟨x, l⟩ := z
  obtain rfl : l = 1 := h₁
  obtain rfl := eq_mk_id x hz hn
  have hy : y.2 = 0 := by
    rcases Fin.eq_zero_or_eq_succ y.2 with h | ⟨j, h⟩
    · exact h
    · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact absurd h he
  let m : y ⟶ ((Under.mk (𝟙 (FinPtd.of.{u} 1)), 0) : WithLevel.{u}) :=
    Prod.mkHom h.1 (homOfLE hy.le)
  let t : (nerve WithLevel.{u}) _⦋2⦌ :=
    ComposableArrows.mk₂ m (Prod.mkHom (𝟙 _) (homOfLE (Fin.zero_le (1 : Fin (1 + 1)))))
  have e₂ : (nerve WithLevel.{u}).δ 2 t = ComposableArrows.mk₁ m := nerve.δ₂_two _
  have e₀ : (nerve WithLevel.{u}).δ 0 t = levelEdge := nerve.δ₂_zero _
  have e₁ : (nerve WithLevel.{u}).δ 1 t = ComposableArrows.mk₁ h :=
    ComposableArrows.ext₁ rfl rfl (by
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      exact Prod.ext (Category.comp_id h.1) (Subsingleton.elim _ _))
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have hQ : Quasicategory C := quasicategory_of_innerFibration q
  rw [← e₁, δ_naturality_apply]
  refine IsCoCartesianEdge.long_of_triangle (p := q) ‹_› _ ?_ ?_
  · rw [← δ_naturality_apply, e₂]
    exact hG.1 _ hy hi
  · rw [← δ_naturality_apply, e₀]
    exact isCoCartesianEdge_of_isInvertibleEdge ‹_› (Edge.mk' (G.app _ levelEdge))
      ((isInvertibleEdge_iff_edge _).1 hG.2)

/-- An arrow read backwards by the dual of a map. -/
theorem dual_edge {Z : SSet.{u}} (G : nerve WithLevel.{u} ⟶ Z) {a c : WithLevel.{u}ᵒᵖ}
    (φ : a ⟶ c) :
    opObjEquiv ((dual (𝟭 WithLevel.{u}ᵒᵖ) G).app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) =
      G.app (op ⦋1⦌) (ComposableArrows.mk₁ φ.unop) := by
  refine congrArg (G.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl ?_)
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- An inert map onto `⟨1⟩` is the projection to the point that it keeps. -/
theorem exists_eq_rho {n : ℕ} (f : FinPtd.of.{u} n ⟶ FinPtd.of 1) (hf : FinPtd.IsInert f) :
    ∃ t, f = FinPtd.rho.{u} n t ∧ ∀ i, f i ≠ none ↔ i = t := by
  obtain ⟨t, ht, hu⟩ := hf (0 : Fin 1)
  have h : ∀ i, f i ≠ none ↔ i = t := fun i ↦ by
    refine ⟨fun hne ↦ hu i ?_, fun e ↦ by rw [e, ht]; simp⟩
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hne
    exact hz.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
  refine ⟨t, funext fun i ↦ ?_, h⟩
  by_cases e : i = t
  · exact (e ▸ ht).trans (if_pos e).symm
  · exact (not_ne_iff.1 (mt (h i).1 e)).trans (if_neg e).symm

/-- An edge of a map, along a functor. -/
theorem app_nerveMap_edge {D E : Type u} [Category.{0} D] [Category.{0} E] {Z : SSet.{u}}
    (Φ : D ⥤ E) (φ : nerve E ⟶ Z) {a c : D} (f : a ⟶ c) :
    (nerveMap Φ ≫ φ).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      φ.app (op ⦋1⦌) (ComposableArrows.mk₁ (Φ.map f)) :=
  congrArg (φ.app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- A discrete cone of coCartesian legs over a partition of the points is a limit cone. -/
theorem isColimitOver_of_legs [IsSymmetricMonoidal q] {K : Type u} [Category.{0} K]
    [IsDiscrete K] (Φ : Join K (Fin 1) ⥤ WithLevel.{u}ᵒᵖ) (F : nerve (Join K (Fin 1)) ⟶ C.op)
    (hFq : F ≫ opFunctor.map q = nerveMap Φ ≫ dual (𝟭 _) levelTarget)
    (hi : ∀ c, FinPtd.IsInert (Φ.map (Join.edge c (0 : Fin 1))).unop.1.right)
    (hb : ∀ t, ∃! c, (Φ.map (Join.edge c (0 : Fin 1))).unop.1.right t ≠ none)
    (hcart : ∀ c, IsCoCartesianEdge q
      (opObjEquiv (F.app (op ⦋1⦌) (ComposableArrows.mk₁ (Join.edge c (0 : Fin 1)))))) :
    NerveCone.IsColimitOver (opFunctor.map q) F := by
  refine NerveCone.isColimitOver_opFunctor_map_of_partition
    (m := (Φ.obj (.right 0)).unop.1.right.card) (k := fun c ↦ (Φ.obj (.left c)).unop.1.right.card)
    (α := fun c ↦ (Φ.map (Join.edge c (0 : Fin 1))).unop.1.right) hi hb F ?_ (fun c ↦ ?_) hcart
  · refine (congrArg (fun φ ↦ opObjEquiv (φ.app (op ⦋0⦌)
      (nerveEquiv.symm (Join.right (0 : Fin 1) : Join K (Fin 1))))) hFq).trans ?_
    exact ComposableArrows.ext₀ rfl
  · refine (congrArg (fun φ ↦ opObjEquiv (φ.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (Join.edge c (0 : Fin 1))))) hFq).trans ?_
    rw [app_nerveMap_edge, dual_edge]
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

section Reduction

variable {b : WithLevel.{u}ᵒᵖ}

/-- Singleton pieces at the lowest levels that kill the same points are equal. -/
theorem eq_of_killed {l : Fin (1 + 1)} {e e' : Below IsGivenPart.{u} b} (he : IsPiece b e)
    (he' : IsPiece b e') (h₁ : e.left.obj.unop.1.right = FinPtd.of 1)
    (h₁' : e'.left.obj.unop.1.right = FinPtd.of 1) (hl : IsLowest b l e)
    (hl' : IsLowest b l e')
    (h : ∀ t, (arrowOf b e).1.right t = none ↔ (arrowOf b e').1.right t = none) : e = e' := by
  have hn : FinPtd.IsNull e.left.obj.unop.1.hom ↔ FinPtd.IsNull e'.left.obj.unop.1.hom := by
    rw [isNull_iff, isNull_iff]
    refine forall_congr' fun i ↦ ?_
    cases b.unop.1.hom i with
    | none => simp
    | some t => exact h t
  have hle : e'.left.obj.unop.2 = e.left.obj.unop.2 := by
    by_cases hnull : FinPtd.IsNull e.left.obj.unop.1.hom
    · exact (hl' (hn.1 hnull)).trans (hl hnull).symm
    · exact (e'.left.property.resolve_right (mt hn.2 hnull)).trans
        (e.left.property.resolve_right hnull).symm
  obtain ⟨m⟩ := exists_homUnder (e := e) he' hle.le fun i ↦ (h i).2
  exact eq_of_hom_of_isLowest he he' h₁ h₁' hl hl' m

/-- A piece of one point keeps a single point. -/
theorem eq_of_not_killed {e : Below IsGivenPart.{u} b} (he : IsPiece b e)
    (h₁ : e.left.obj.unop.1.right = FinPtd.of 1) {t t' : Fin b.unop.1.right.card}
    (ht : (arrowOf b e).1.right t ≠ none) (ht' : (arrowOf b e).1.right t' ≠ none) : t = t' := by
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 ht
  obtain ⟨z', hz'⟩ := Option.ne_none_iff_exists'.1 ht'
  have e₀ : z = z' := Fin.cast_injective (congrArg FinPtd.card h₁)
    (Subsingleton.elim (α := Fin 1) _ _)
  exact (he z).unique hz (e₀ ▸ hz')

/-- The arrow between two pieces is inert. -/
theorem isInert_of_hom {e e' : Below IsGivenPart.{u} b} (he : IsPiece b e) (he' : IsPiece b e')
    (m : e ⟶ e') : FinPtd.IsInert m.left.hom.unop.1.right := by
  intro j
  obtain ⟨t, ht, hu⟩ := he j
  have hw := congrArg (fun h : b.unop ⟶ _ ↦ h.1.right) (w_under m)
  have hfac : ∀ i, ((arrowOf b e').1.right i).bind m.left.hom.unop.1.right =
      (arrowOf b e).1.right i := fun i ↦ congrFun hw i
  cases hz : (arrowOf b e').1.right t with
  | none => exact absurd (ht.symm.trans ((hfac t).symm.trans
      (congrArg (fun o ↦ Option.bind o _) hz))) (Option.some_ne_none _)
  | some z =>
    refine ⟨z, ((congrArg (fun o ↦ Option.bind o _) hz).symm.trans (hfac t)).trans ht,
      fun z' hz' ↦ ?_⟩
    obtain ⟨t', ht', -⟩ := he' z'
    obtain rfl : t' = t := hu t' ((hfac t').symm.trans
      ((congrArg (fun o ↦ Option.bind o _) ht').trans hz'))
    exact Option.some.inj (ht'.symm.trans hz)

/-- The lowest singleton pieces under a piece form a discrete category. -/
instance (p : ObjectProperty.FullSubcategory (IsPiece b)) :
    IsDiscrete (ObjectProperty.FullSubcategory fun s : Below (IsSingleton b) p ↦
      IsLowest b p.obj.left.obj.unop.2 s.left.obj.obj) where
  subsingleton x y := ⟨fun m m' ↦ ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _
    (ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (hom_ext_piece y.obj.left.obj.2 _ _))))⟩
  eq_of_hom {x y} m := by
    have hobj := eq_of_hom_of_isLowest x.obj.left.obj.2 y.obj.left.obj.2 x.obj.left.2 y.obj.left.2
      x.2 y.2 m.hom.left.hom.hom
    obtain ⟨⟨⟨⟨x, hx⟩, hx'⟩, ⟨⟨⟩⟩, f⟩, hxl⟩ := x
    obtain ⟨⟨⟨⟨y, hy⟩, hy'⟩, ⟨⟨⟩⟩, g⟩, hyl⟩ := y
    obtain rfl : x = y := hobj
    obtain rfl : f = g := ObjectProperty.hom_ext _ (hom_ext_piece p.2 _ _)
    rfl

/-- The lowest singleton pieces form a discrete category. -/
instance : IsDiscrete (ObjectProperty.FullSubcategory
    fun s : ObjectProperty.FullSubcategory (IsSingleton b) ↦ IsLowest b b.unop.2 s.obj.obj) where
  subsingleton _ y := ⟨fun _ _ ↦ ObjectProperty.hom_ext _
    (ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (hom_ext_piece y.obj.obj.2 _ _)))⟩
  eq_of_hom {x y} m := ObjectProperty.FullSubcategory.ext (ObjectProperty.FullSubcategory.ext
    (ObjectProperty.FullSubcategory.ext (eq_of_hom_of_isLowest x.obj.obj.2 y.obj.obj.2 x.obj.2
      y.obj.2 x.2 y.2 m.hom.hom.hom)))

/-- The leg at a lowest piece keeps the level or rises to the marked point. -/
theorem level_leg {l : Fin (1 + 1)} {e : Below IsGivenPart.{u} b} (h : IsLowest b l e) :
    l = e.left.obj.unop.2 ∨
      ¬ FinPtd.IsNull e.left.obj.unop.1.hom ∧ e.left.obj.unop.2 = 1 := by
  by_cases hn : FinPtd.IsNull e.left.obj.unop.1.hom
  · exact Or.inl (h hn).symm
  · exact Or.inr ⟨hn, e.left.property.resolve_right hn⟩

/-- Every point is kept by exactly one of the lowest singleton pieces. -/
theorem existsUnique_lowest_singleton (b : WithLevel.{u}ᵒᵖ)
    {r : ∀ c : ObjectProperty.FullSubcategory (fun s : ObjectProperty.FullSubcategory
      (IsSingleton b) ↦ IsLowest b b.unop.2 s.obj.obj),
        b.unop.1.right ⟶ c.obj.obj.obj.left.obj.unop.1.right}
    (hr : ∀ c, r c = (arrowOf b c.obj.obj.obj).1.right) (t : Fin b.unop.1.right.card) :
    ∃! c, r c t ≠ none := by
  obtain ⟨e, he, he₁, hel, het, -⟩ := exists_singleton (b := b) b.unop.2 le_rfl t
  let c : ObjectProperty.FullSubcategory (fun s : ObjectProperty.FullSubcategory
      (IsSingleton b) ↦ IsLowest b b.unop.2 s.obj.obj) := ⟨⟨⟨e, he⟩, he₁⟩, hel⟩
  refine ⟨c, fun h ↦ het ((congrFun (hr c) t).symm.trans h), fun c' hc' ↦ ?_⟩
  have hc'' : (arrowOf b c'.obj.obj.obj).1.right t ≠ none :=
    fun h ↦ hc' ((congrFun (hr c') t).trans h)
  exact ObjectProperty.FullSubcategory.ext (ObjectProperty.FullSubcategory.ext
    (ObjectProperty.FullSubcategory.ext (eq_of_killed c'.obj.obj.2 he c'.obj.2 he₁ c'.2 hel
      fun i ↦ ⟨fun h ↦ not_ne_iff.1 fun hne ↦ hc'' (eq_of_not_killed he he₁ het hne ▸ h),
        fun h ↦ not_ne_iff.1 fun hne ↦
          het (eq_of_not_killed c'.obj.obj.2 c'.obj.2 hc'' hne ▸ h)⟩)))

variable [IsSymmetricMonoidal q] (D : nerve (Below IsGivenPart.{u} b) ⟶ C.op)
  (hDq : D ≫ opFunctor.map q =
    nerveMap (Join.inclLeft _ (Fin 1) ⋙ outsideCone IsGivenPart.{u} b) ≫ dual (𝟭 _) levelTarget)
  (hD : ∀ {e e' : Below IsGivenPart.{u} b} (m : e ⟶ e'),
    e'.left.obj.unop.2 = e.left.obj.unop.2 → FinPtd.IsInert m.left.hom.unop.1.right →
      IsCoCartesianEdge q (opObjEquiv (D.app (op ⦋1⦌) (ComposableArrows.mk₁ m))))

include hDq hD

/-- At a piece the singleton pieces under it form a limit cone. -/
theorem isColimitOver_piece (p : ObjectProperty.FullSubcategory (IsPiece b)) :
    NerveCone.IsColimitOver (opFunctor.map q)
      (nerveMap (cone (IsSingleton b) (ComposableArrows.mk₀ p)) ≫
        nerveMap (ObjectProperty.ι (IsPiece b)) ≫ D) := by
  have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  have := SSet.JoyalHorn.innerFibration_op (F := q)
  refine isColimitOver_of_restrict (hasReflections_isLowest_below p) ?_
  let P : Below (IsSingleton b) p → Prop := fun s ↦
    IsLowest b p.obj.left.obj.unop.2 s.left.obj.obj
  let Ψ : Join (ObjectProperty.FullSubcategory P) (Fin 1) ⥤ Below IsGivenPart.{u} b :=
    inclFull P 0 ⋙ cone (IsSingleton b) (ComposableArrows.mk₀ p) ⋙ ObjectProperty.ι _
  let Φ : Join (ObjectProperty.FullSubcategory P) (Fin 1) ⥤ WithLevel.{u}ᵒᵖ :=
    Ψ ⋙ Join.inclLeft _ (Fin 1) ⋙ outsideCone IsGivenPart.{u} b
  change NerveCone.IsColimitOver _ (nerveMap Ψ ≫ D)
  have hleg : ∀ c : ObjectProperty.FullSubcategory P,
      (Φ.map (Join.edge c (0 : Fin 1))).unop.1.right =
        c.obj.hom.hom.left.hom.unop.1.right := fun c ↦ Category.id_comp _
  have hlegD : ∀ c : ObjectProperty.FullSubcategory P,
      (Ψ.map (Join.edge c (0 : Fin 1))).left.hom.unop.1.right =
        c.obj.hom.hom.left.hom.unop.1.right := fun c ↦ Category.id_comp _
  refine isColimitOver_of_legs Φ _ (by rw [Category.assoc, hDq]; rfl) (fun c ↦ ?_) (fun z ↦ ?_)
    fun c ↦ ?_
  rotate_left 2
  · rw [app_nerveMap_edge]
    refine hD _ ?_ (hlegD c ▸ isInert_of_hom c.obj.left.obj.2 p.2 c.obj.hom.hom)
    change p.obj.left.obj.unop.2 = c.obj.left.obj.obj.left.obj.unop.2
    by_cases hn : FinPtd.IsNull c.obj.left.obj.obj.left.obj.unop.1.hom
    · exact (c.2 hn).symm
    · have hp : ¬ FinPtd.IsNull p.obj.left.obj.unop.1.hom := fun h ↦
        hn (isNull_of_hom c.obj.hom.hom.left.hom.unop.1 h)
      exact (p.obj.left.property.resolve_right hp).trans
        (c.obj.left.obj.obj.left.property.resolve_right hn).symm
  · rw [hleg]
    exact isInert_of_hom c.obj.left.obj.2 p.2 c.obj.hom.hom
  obtain ⟨t, ht, -⟩ := p.2 z
  have hfac : ∀ (c : ObjectProperty.FullSubcategory P) i,
      ((arrowOf b p.obj).1.right i).bind c.obj.hom.hom.left.hom.unop.1.right =
        (arrowOf b c.obj.left.obj.obj).1.right i := fun c i ↦
    congrFun (congrArg (fun h : b.unop ⟶ _ ↦ h.1.right) (w_under c.obj.hom.hom)) i
  have hz : ∀ c : ObjectProperty.FullSubcategory P,
      (Φ.map (Join.edge c (0 : Fin 1))).unop.1.right z =
        (arrowOf b c.obj.left.obj.obj).1.right t := fun c ↦
    (congrFun (hleg c) z).trans
      ((congrArg (fun o ↦ Option.bind o _) ht).symm.trans (hfac c t))
  obtain ⟨e, he, he₁, hel, het, hle⟩ :=
    exists_singleton (b := b) p.obj.left.obj.unop.2 (leOfHom (arrowOf b p.obj).2) t
  obtain ⟨m⟩ := exists_homUnder (e := e) p.2 hle fun i hi ↦ not_ne_iff.1 fun hne ↦
    Option.some_ne_none _ ((eq_of_not_killed he he₁ het hne ▸ ht).symm.trans hi)
  let c : ObjectProperty.FullSubcategory P :=
    ⟨CostructuredArrow.mk
      (Y := (⟨⟨e, he⟩, he₁⟩ : ObjectProperty.FullSubcategory (IsSingleton b)))
      (ObjectProperty.homMk m), hel⟩
  refine ⟨c, fun h ↦ het ((hz c).symm.trans h), fun c' hc' ↦ ?_⟩
  have hc'' : (arrowOf b c'.obj.left.obj.obj).1.right t ≠ none :=
    fun h ↦ hc' ((hz c').trans h)
  have hobj : c'.obj.left.obj.obj = e := eq_of_killed c'.obj.left.obj.2 he c'.obj.left.2 he₁
    c'.2 hel fun i ↦ by
      refine ⟨fun h ↦ not_ne_iff.1 fun hne ↦ ?_, fun h ↦ not_ne_iff.1 fun hne ↦ ?_⟩
      · exact hc'' (eq_of_not_killed he he₁ het hne ▸ h)
      · exact het (eq_of_not_killed c'.obj.left.obj.2 c'.obj.left.2 hc'' hne ▸ h)
  obtain ⟨⟨⟨⟨e', he'⟩, he₁'⟩, ⟨⟨⟩⟩, m'⟩, hl'⟩ := c'
  obtain rfl : e' = e := hobj
  refine ObjectProperty.FullSubcategory.ext ?_
  obtain rfl : m' = ObjectProperty.homMk m := ObjectProperty.hom_ext _ (hom_ext_piece p.2 _ _)
  rfl

end Reduction

/-- The values of a map of the class at an arrow between objects under `b`. -/
theorem below_edge {Z : SSet.{u}} (G : nerve WithLevel.{u} ⟶ Z) {b : WithLevel.{u}ᵒᵖ}
    {e e' : Below IsGivenPart.{u} b} (m : e ⟶ e') :
    opObjEquiv ((nerveMap (Join.inclLeft _ (Fin 1) ⋙ outsideCone IsGivenPart.{u} b) ≫
      dual (𝟭 _) G).app (op ⦋1⦌) (ComposableArrows.mk₁ m)) =
        G.app (op ⦋1⦌) (ComposableArrows.mk₁ m.left.hom.unop) := by
  rw [app_nerveMap_edge, dual_edge]
  rfl

/-- **The cone of restriction is a limit cone.** -/
theorem isColimitOver_outsideCone [IsSymmetricMonoidal q] {G : nerve WithLevel.{u} ⟶ C}
    (hG : G ∈ restrictionFamilies q) (hGq : G ≫ q = levelTarget) (b : WithLevel.{u}ᵒᵖ) :
    NerveCone.IsColimitOver (opFunctor.map q)
      (nerveMap (outsideCone IsGivenPart.{u} b) ≫ dual (𝟭 _) G) := by
  have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  have := SSet.JoyalHorn.innerFibration_op (F := q)
  let D : nerve (Below IsGivenPart.{u} b) ⟶ C.op :=
    nerveMap (Join.inclLeft _ (Fin 1) ⋙ outsideCone IsGivenPart.{u} b) ≫ dual (𝟭 _) G
  have hDq : D ≫ opFunctor.map q = nerveMap (Join.inclLeft _ (Fin 1) ⋙
      outsideCone IsGivenPart.{u} b) ≫ dual (𝟭 _) levelTarget := by
    rw [Category.assoc, dual_comp_opFunctor_map, hGq]
  refine isColimitOver_of_restrict (hasReflections_isPiece (b := b)) ?_
  refine isColimitOver_of_restriction (P := IsSingleton b) _ (fun p _ ↦ ?_) ?_
  · refine Eq.mp (congrArg (NerveCone.IsColimitOver _) ?_) (isColimitOver_piece D hDq
      (fun m hl hi ↦ (below_edge G m).symm ▸ hG.1 _ hl hi) p)
    rfl
  refine isColimitOver_of_restrict (hasReflections_isLowest (b := b)) ?_
  let P : ObjectProperty.FullSubcategory (IsSingleton b) → Prop := fun s ↦
    IsLowest b b.unop.2 s.obj.obj
  let Φ : Join (ObjectProperty.FullSubcategory P) (Fin 1) ⥤ WithLevel.{u}ᵒᵖ :=
    inclFull P 0 ⋙ JoinChains.part 0 (IsSingleton b) ⋙ inclFull (IsPiece b) 0 ⋙
      outsideCone IsGivenPart.{u} b
  change NerveCone.IsColimitOver _ (nerveMap Φ ≫ dual (𝟭 _) G)
  have hleg : ∀ c : ObjectProperty.FullSubcategory P,
      (Φ.map (Join.edge c (0 : Fin 1))).unop.1.right = (arrowOf b c.obj.obj.obj).1.right :=
    fun c ↦ Category.id_comp _
  refine isColimitOver_of_legs Φ _ (by rw [Category.assoc, dual_comp_opFunctor_map, hGq])
    (fun c ↦ hleg c ▸ c.obj.obj.2) (fun t ↦ ?_) fun c ↦ ?_
  rotate_left
  · rw [app_nerveMap_edge, dual_edge]
    exact isCoCartesianEdge_leg hG _ (hleg c ▸ c.obj.obj.2) c.obj.2 (level_leg c.2)
  exact existsUnique_lowest_singleton b hleg t

end InfinityCat.MarkedPointed
