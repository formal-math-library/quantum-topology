import Canon.Lemmas.InfinityCat.PluralFamiliesMonoidal
import Canon.Lemmas.InfinityCat.TypeFamiliesAlgebra

/-!
# A monoidal infinity-category without good relative tensor products

Among the plural types, the types with no element or at least two, with the disjoint union as
tensor product, a quotient of three points by `0 ~ 1` and the quotient by `1 ~ 2` are a pair of
bimodules over the algebra of the three points, all multiplications and actions being the
quotient maps.  The simplicial object of their bar construction has no colimit among the plural
types: a colimit would be a single point.  So relative tensor products are not good.

## Main results

* `InfinityCat.PluralFam.not_hasGoodRelativeTensorProducts_deltaProj`: the plural types with one
  tensor product do not have good relative tensor products.
* `InfinityCat.PluralFam.isUnderlyingMonoidal_deltaProj`: they are their own underlying monoidal
  infinity-category.
-/

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

namespace PluralFam

/-! ### The span of quotients of three points -/

/-- On three points, the relation that the interval `[a, b]` of `[2]` imposes: `0 ~ 1` if it
begins at `0` and `1 ~ 2` if it ends at `2`. -/
def spanRel (a b : Fin 3) (x y : {_c : Fin 3 // a ≤ 1 ∧ 1 ≤ b}) : Prop :=
  (a = 0 ∧ x.1 = 0 ∧ y.1 = 1) ∨ (b = 2 ∧ x.1 = 1 ∧ y.1 = 2)

/-- The value at an interval of `[2]`: empty if the interval misses `1`, otherwise the
quotient of the three points by its relation. -/
def Span (a b : Fin 3) : Type :=
  Quot (spanRel a b)

/-- A larger interval has a coarser quotient. -/
def Span.map {a b a' b' : Fin 3} (ha : a' ≤ a) (hb : b ≤ b') : Span a b → Span a' b' :=
  Quot.map (fun x => ⟨x.1, ha.trans x.2.1, x.2.2.trans hb⟩) fun x y h => by
    rcases h with ⟨h0, h⟩ | ⟨h2, h⟩
    · exact Or.inl ⟨by omega, h⟩
    · exact Or.inr ⟨by omega, h⟩

/-- The maps of quotients compose. -/
theorem Span.map_map {a b a' b' a'' b'' : Fin 3} (ha : a' ≤ a) (hb : b ≤ b') (ha' : a'' ≤ a')
    (hb' : b' ≤ b'') (x : Span a b) :
    Span.map ha' hb' (Span.map ha hb x) = Span.map (ha'.trans ha) (hb.trans hb') x := by
  induction x using Quot.ind with
  | mk c => rfl

/-- The map of an equal interval is a bijection. -/
theorem Span.map_bijective {a b a' b' : Fin 3} (ha : a' = a) (hb : b = b') :
    Function.Bijective (Span.map ha.le hb.le) := by
  subst ha hb
  refine Function.bijective_iff_has_inverse.2 ⟨id, ?_, ?_⟩ <;>
  · intro x
    induction x using Quot.ind with
    | mk c => rfl

/-- On an interval with at most two vertices the quotient is plural. -/
theorem isPlural_span {a b : Fin 3} (h : (b : ℕ) ≤ a + 1) : IsPlural (Span a b) := by
  intro x
  induction x using Quot.ind with
  | mk c =>
    let g : Span a b → Bool :=
      Quot.lift (fun z => if a = 0 then z.1 = 2 else decide (z.1 = 0)) fun z w hzw => by
        rcases hzw with ⟨ha, hz, hw⟩ | ⟨hb, hz, hw⟩
        · simp [ha, hz, hw]
        · have ha : a ≠ 0 := by omega
          simp [ha, hz, hw]
    let q : Fin 3 → Span a b := fun i => Quot.mk _ ⟨i, c.2⟩
    have hq : g (q 0) ≠ g (q 2) := by
      by_cases ha : a = 0 <;> simp [g, q, ha]
    by_cases h0 : g (q 0) = g (Quot.mk _ c)
    · exact ⟨q 2, fun e => hq (h0.trans (congrArg g e).symm)⟩
    · exact ⟨q 0, fun e => h0 (congrArg g e)⟩

/-- The cell of `X` of number `i`. -/
abbrev cellAt (X : Over (DeltaN.of.{1} DeltaN.two)) (i : Fin (DeltaN.numCells X.left.shape)) :
    Fin (X.left.shape 0).len :=
  (DeltaN.cellEquiv X.left.shape).symm i 0

/-- The beginning in `[2]` of a cell of an object over `[2]`. -/
abbrev lower (X : Over (DeltaN.of.{1} DeltaN.two)) (i : Fin (DeltaN.numCells X.left.shape)) :
    Fin 3 :=
  (X.hom 0).toOrderHom (cellAt X i).castSucc

/-- The end in `[2]` of a cell of an object over `[2]`. -/
abbrev upper (X : Over (DeltaN.of.{1} DeltaN.two)) (i : Fin (DeltaN.numCells X.left.shape)) :
    Fin 3 :=
  (X.hom 0).toOrderHom (cellAt X i).succ

/-- The family of the quotients at the cells of an object over `[2]`. -/
abbrev spanObj (X : Over (DeltaN.of.{1} DeltaN.two)) : TypeFam :=
  ⟨DeltaN.numCells X.left.shape, fun i => Span (lower X i) (upper X i)⟩

/-- A cell lies in the cell that covers it, also after mapping to `[2]`. -/
theorem le_of_cut_eq_some {X Y : Over (DeltaN.of.{1} DeltaN.two)} (g : Y ⟶ X)
    {i : Fin (DeltaN.numCells X.left.shape)} {j : Fin (DeltaN.numCells Y.left.shape)}
    (h : (DeltaN.cut 1).map g.left.op i = some j) :
    lower Y j ≤ lower X i ∧ upper X i ≤ upper Y j := by
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv X.left.shape).surjective i
  obtain ⟨d, rfl⟩ := (DeltaN.cellEquiv Y.left.shape).surjective j
  have hk := (DeltaN.cut_map_eq_some_iff g.left c d).1 h 0
  have hw : ∀ v, (X.hom 0).toOrderHom ((g.left 0).toOrderHom v) = (Y.hom 0).toOrderHom v :=
    fun v => congrArg (fun f : Y.left ⟶ DeltaN.of.{1} DeltaN.two => (f 0).toOrderHom v)
      (Over.w g)
  simp only [lower, upper, cellAt, Equiv.symm_apply_apply]
  rw [← hw, ← hw]
  exact ⟨(X.hom 0).toOrderHom.monotone hk.1, (X.hom 0).toOrderHom.monotone hk.2⟩

/-- A cell of an inert morphism over `[2]` has the ends of the cell over it. -/
theorem lower_upper_eq_of_cut_eq_some {X Y : Over (DeltaN.of.{1} DeltaN.two)} (g : Y ⟶ X)
    (hg : DeltaN.IsInert g.left) {i : Fin (DeltaN.numCells X.left.shape)}
    {j : Fin (DeltaN.numCells Y.left.shape)} (h : (DeltaN.cut 1).map g.left.op i = some j) :
    lower Y j = lower X i ∧ upper X i = upper Y j := by
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv X.left.shape).surjective i
  obtain ⟨d, rfl⟩ := (DeltaN.cellEquiv Y.left.shape).surjective j
  have hk := (DeltaN.cut_map_eq_some_iff g.left c d).1 h 0
  have hv : ∀ v, (X.hom 0).toOrderHom ((g.left 0).toOrderHom v) = (Y.hom 0).toOrderHom v :=
    fun v => congrArg (fun f : Y.left ⟶ DeltaN.of.{1} DeltaN.two => (f 0).toOrderHom v)
      (Over.w g)
  have h2 := hg 0 (d 0).succ
  have h3 := hg 0 (d 0).castSucc
  have hk1 := hk.1
  have hk2 := hk.2
  rw [Fin.le_def, Fin.val_castSucc] at hk1
  rw [Fin.le_def, Fin.val_succ] at hk2
  rw [Fin.val_succ] at h2
  rw [Fin.val_castSucc] at h3
  simp only [lower, upper, cellAt, Equiv.symm_apply_apply]
  rw [← hv, ← hv]
  exact ⟨congrArg _ (Fin.ext (by simp only [Fin.val_castSucc]; omega)),
    congrArg _ (Fin.ext (by simp only [Fin.val_succ]; omega))⟩

/-- The partial map between the families of quotients of a morphism over `[2]`. -/
def spanFun {X Y : Over (DeltaN.of.{1} DeltaN.two)} (g : Y ⟶ X) (x : (spanObj X).total) :
    Option (spanObj Y).total :=
  match h : (DeltaN.cut 1).map g.left.op x.1 with
  | none => none
  | some j => some ⟨j, Span.map (le_of_cut_eq_some g h).1 (le_of_cut_eq_some g h).2 x.2⟩

/-- The partial map where the cut functor keeps the cell. -/
theorem spanFun_of_eq_some {X Y : Over (DeltaN.of.{1} DeltaN.two)} (g : Y ⟶ X)
    {x : (spanObj X).total} {j : Fin (spanObj Y).card}
    (h : (DeltaN.cut 1).map g.left.op x.1 = some j) :
    spanFun g x =
      some ⟨j, Span.map (le_of_cut_eq_some g h).1 (le_of_cut_eq_some g h).2 x.2⟩ := by
  unfold spanFun
  split
  · next h' => exact absurd (h'.symm.trans h) (by simp)
  · next j' h' =>
    obtain rfl : j' = j := Option.some.inj (h'.symm.trans h)
    rfl

/-- The partial map lies over the cut functor. -/
theorem spanFun_map_fst {X Y : Over (DeltaN.of.{1} DeltaN.two)} (g : Y ⟶ X)
    (x : (spanObj X).total) :
    (spanFun g x).map Sigma.fst = (DeltaN.cut 1).map g.left.op x.1 := by
  unfold spanFun
  split
  · next h => exact h.symm
  · next j h => exact h.symm

/-- The partial map where the cut functor forgets the cell. -/
theorem spanFun_of_eq_none {X Y : Over (DeltaN.of.{1} DeltaN.two)} (g : Y ⟶ X)
    {x : (spanObj X).total} (h : (DeltaN.cut 1).map g.left.op x.1 = none) :
    spanFun g x = none :=
  Option.map_eq_none_iff.1 ((spanFun_map_fst g x).trans h)

/-- The quotients at the cells, as a functor to the finite families of types. -/
def spanFam : (Over (DeltaN.of.{1} DeltaN.two))ᵒᵖ ⥤ TypeFam where
  obj X := spanObj X.unop
  map g := ⟨((DeltaN.cut 1).map g.unop.left.op, spanFun g.unop), spanFun_map_fst g.unop⟩
  map_id X := by
    refine TypeFam.hom_ext ((DeltaN.cut 1).map_id (op X.unop.left)) (funext fun x => ?_)
    obtain ⟨i, s⟩ := x
    have h : (DeltaN.cut 1).map (𝟙 X : X ⟶ X).unop.left.op i = some i :=
      congrFun ((DeltaN.cut 1).map_id (op X.unop.left)) i
    refine (spanFun_of_eq_some (x := ⟨i, s⟩) (𝟙 X : X ⟶ X).unop h).trans ?_
    induction s using Quot.ind with
    | mk c => rfl
  map_comp {X Y Z} g g' := by
    have hc : ∀ i : Fin (spanObj X.unop).card, (DeltaN.cut 1).map (g ≫ g').unop.left.op i =
        ((DeltaN.cut 1).map g.unop.left.op i).bind ((DeltaN.cut 1).map g'.unop.left.op) :=
      congrFun ((DeltaN.cut 1).map_comp g.unop.left.op g'.unop.left.op)
    refine TypeFam.hom_ext (funext hc) (funext fun x => ?_)
    change spanFun (g ≫ g').unop x = (spanFun g.unop x).bind (spanFun g'.unop)
    cases h : (DeltaN.cut 1).map g.unop.left.op x.1 with
    | none =>
      exact (spanFun_of_eq_none _ ((hc x.1).trans (congrArg
        (fun o : Option (Fin (spanObj Y.unop).card) =>
          o.bind ((DeltaN.cut 1).map g'.unop.left.op)) h))).trans
        (congrArg (fun o : Option (spanObj Y.unop).total => o.bind (spanFun g'.unop))
          (spanFun_of_eq_none g.unop h)).symm
    | some j =>
      refine Eq.trans ?_ (congrArg (fun o : Option (spanObj Y.unop).total =>
        o.bind (spanFun g'.unop)) (spanFun_of_eq_some g.unop h)).symm
      have hc' := (hc x.1).trans (congrArg
        (fun o : Option (Fin (spanObj Y.unop).card) =>
          o.bind ((DeltaN.cut 1).map g'.unop.left.op)) h)
      cases h' : (DeltaN.cut 1).map g'.unop.left.op j with
      | none =>
        exact (spanFun_of_eq_none _ (hc'.trans h')).trans
          (spanFun_of_eq_none g'.unop (x := ⟨j, _⟩) h').symm
      | some l =>
        exact (spanFun_of_eq_some _ (hc'.trans h')).trans
          ((congrArg (fun z => some (Sigma.mk l z))
            (Span.map_map (le_of_cut_eq_some g.unop h).1 (le_of_cut_eq_some g.unop h).2
              (le_of_cut_eq_some g'.unop h').1 (le_of_cut_eq_some g'.unop h').2 x.2).symm).trans
            (spanFun_of_eq_some g'.unop (x := ⟨j, _⟩) h').symm)

/-- At a cellular object over `[2]` all the quotients are plural. -/
theorem isPlural_spanObj (c : DeltaN.CellOver.{1} DeltaN.two)
    (i : Fin (spanObj c.obj).card) : IsPlural ((spanObj c.obj).mem i) :=
  isPlural_span (c.property 0 _)

/-- The span of quotients as a pair of bimodules in the families of plural types. -/
def spanPlural : (DeltaN.CellOver.{1} DeltaN.two)ᵒᵖ ⥤ PluralFam where
  obj c := ⟨spanObj c.unop.obj, isPlural_spanObj c.unop⟩
  map g := ObjectProperty.homMk (spanFam.map ((DeltaN.cellular DeltaN.two).ι.map g.unop).op)
  map_id c := ObjectProperty.hom_ext _
    (spanFam.map_id ((DeltaN.cellular DeltaN.two).ι.op.obj c))
  map_comp g g' := ObjectProperty.hom_ext _
    (spanFam.map_comp ((DeltaN.cellular DeltaN.two).ι.op.map g)
      ((DeltaN.cellular DeltaN.two).ι.op.map g'))

/-- The pair of bimodules over the cellular objects over `[2]`. -/
noncomputable def spanAlg :
    NDelta.cellOver.{1} DeltaN.two ⟶ pullback proj (NDelta.cut.{1} 1) :=
  (isPullback_deltaProj 1).lift (nerveMap spanPlural) (NDelta.cellOverProj DeltaN.two) rfl

/-- The families of plural types of the pair of bimodules. -/
theorem spanAlg_fst :
    spanAlg ≫ pullback.fst proj (NDelta.cut.{1} 1) = nerveMap spanPlural :=
  (isPullback_deltaProj 1).lift_fst _ _ _

/-- The pair of bimodules lies over the base. -/
theorem spanAlg_snd : spanAlg ≫ deltaProj 1 = NDelta.cellOverProj DeltaN.two :=
  (isPullback_deltaProj 1).lift_snd _ _ _

/-- The pair of bimodules is an algebra. -/
theorem isDeltaAlg_spanAlg :
    IsDeltaAlg (NDelta.cellOverProj DeltaN.two) (deltaProj 1) spanAlg := by
  refine ⟨spanAlg_snd, fun e _ hin => ?_⟩
  obtain ⟨c, c', g, rfl⟩ := ComposableArrows.mk₁_surjective e
  apply IsCoCartesianEdge.of_isPullback (isPullback_deltaProj 1)
  have h1 : (pullback.fst proj (NDelta.cut.{1} 1)).app _
      (spanAlg.app (op ⦋1⦌) (ComposableArrows.mk₁ g)) =
      ComposableArrows.mk₁ (spanPlural.map g) :=
    (congrArg (fun φ : NDelta.cellOver.{1} DeltaN.two ⟶ nerve PluralFam =>
      φ.app (op ⦋1⦌) (ComposableArrows.mk₁ g))
        spanAlg_fst).trans (nerveMap_app_mk₁ spanPlural g)
  rw [h1]
  refine isCoCartesianEdge_of_bijective _ fun y => ?_
  obtain ⟨j, s⟩ := y
  change Fin (DeltaN.numCells c'.unop.obj.left.shape) at j
  let w := (DeltaN.cellular DeltaN.two).ι.map g.unop
  have hw : DeltaN.IsInert w.left := hin
  obtain ⟨i, hi, hi'⟩ := DeltaN.existsUnique_cut_map_eq_some_of_isInert hw j
  have hle := le_of_cut_eq_some w hi
  have heq := lower_upper_eq_of_cut_eq_some w hw hi
  obtain ⟨s₀, hs₀⟩ := (Span.map_bijective heq.1 heq.2).2 s
  refine ⟨⟨i, s₀⟩, (spanFun_of_eq_some (x := ⟨i, s₀⟩) w hi).trans ?_, ?_⟩
  · exact congrArg some (congrArg (Sigma.mk j) hs₀)
  · rintro ⟨i', s'⟩ h
    have hi'' : (DeltaN.cut 1).map w.left.op i' = some j :=
      (spanFun_map_fst w ⟨i', s'⟩).symm.trans (congrArg (Option.map Sigma.fst) h)
    obtain rfl := hi' i' hi''
    have h4 := Option.some.inj ((spanFun_of_eq_some (x := ⟨i', s'⟩) w hi'').symm.trans h)
    exact congrArg (Sigma.mk i')
      ((Span.map_bijective heq.1 heq.2).1 ((eq_of_heq (Sigma.mk.inj h4).2).trans hs₀.symm))

/-! ### The bar construction -/

/-- The maps of the bar construction are active. -/
theorem isActive_barOver_map {X Y : DeltaN.{1} 1} (f : X ⟶ Y) :
    DeltaN.IsActive (DeltaN.barOver.map f).left := fun k => by
  obtain rfl : k = 0 := Subsingleton.elim _ _
  exact ⟨rfl, DeltaN.barFun_last _⟩

/-- Every cell of a value of the bar construction is kept by the maps of the construction. -/
theorem isSome_spanFun_bar {X Y : (DeltaN.{1} 1)ᵒᵖ} (f : X ⟶ Y)
    (x : (spanObj (DeltaN.barOverObj X.unop)).total) :
    (spanFun (DeltaN.barOver.map f.unop) x).isSome :=
  Option.ne_none_iff_isSome.1 fun hn =>
    DeltaN.cut_map_ne_none_of_isActive (isActive_barOver_map f.unop) x.1
      ((spanFun_map_fst (DeltaN.barOver.map f.unop) x).symm.trans
        (congrArg (Option.map Sigma.fst) hn))

/-- The simplicial plural type of the bar construction: at `[a]` the disjoint union of the
quotients at the cells of `[a + 2]`. -/
def pushed : (DeltaN.{1} 1)ᵒᵖ ⥤ PluralType where
  obj X := ⟨(spanObj (DeltaN.barOverObj X.unop)).total,
    IsPlural.sigma fun i => isPlural_spanObj (DeltaN.bar.obj X.unop) i⟩
  map f := ObjectProperty.homMk
    (↾fun x => (spanFun (DeltaN.barOver.map f.unop) x).get (isSome_spanFun_bar f x))
  map_id X := by
    refine ObjectProperty.hom_ext _ (ConcreteCategory.hom_ext _ _ fun x => ?_)
    apply Option.some_injective
    refine (Option.some_get _).trans ?_
    have h : spanFam.map (DeltaN.barOver.op.map (𝟙 X)) = 𝟙 _ := by
      rw [DeltaN.barOver.op.map_id, spanFam.map_id]
    exact congrArg (fun φ : spanFam.obj (DeltaN.barOver.op.obj X) ⟶
      spanFam.obj (DeltaN.barOver.op.obj X) => φ.1.2 x) h
  map_comp {X Y Z} f g := by
    refine ObjectProperty.hom_ext _ (ConcreteCategory.hom_ext _ _ fun x => ?_)
    apply Option.some_injective
    refine (Option.some_get _).trans ?_
    have h : spanFam.map (DeltaN.barOver.op.map (f ≫ g)) =
        spanFam.map (DeltaN.barOver.op.map f) ≫ spanFam.map (DeltaN.barOver.op.map g) := by
      rw [DeltaN.barOver.op.map_comp, spanFam.map_comp]
    refine (congrArg (fun φ : spanFam.obj (DeltaN.barOver.op.obj X) ⟶
      spanFam.obj (DeltaN.barOver.op.obj Z) => φ.1.2 x) h).trans ?_
    change (spanFun (DeltaN.barOver.map f.unop) x).bind _ = _
    conv_lhs => rw [← Option.some_get (isSome_spanFun_bar f x)]
    exact (Option.some_get _).symm

/-- The morphisms from the values of the bar construction to their disjoint unions. -/
def push : DeltaN.bar.{1}.op ⋙ spanPlural ⟶ pushed ⋙ single where
  app X := ObjectProperty.homMk
    ⟨(fun _ => some (0 : Fin 1), fun x => some ⟨(0 : Fin 1), x⟩), fun _ => rfl⟩
  naturality X Y f := by
    refine ObjectProperty.hom_ext _ (TypeFam.hom_ext (funext fun i => ?_) (funext fun x => ?_))
    · change ((DeltaN.cut 1).map (DeltaN.barOver.map f.unop).left.op i).bind
        (fun _ => some (0 : Fin 1)) = some (0 : Fin 1)
      obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1
        (DeltaN.cut_map_ne_none_of_isActive (isActive_barOver_map f.unop) i)
      rw [hj]
      rfl
    · change (spanFun (DeltaN.barOver.map f.unop) x).bind
          (fun y => some (⟨(0 : Fin 1), y⟩ : Σ _ : Fin 1, _)) =
        some ⟨(0 : Fin 1), (spanFun (DeltaN.barOver.map f.unop) x).get (isSome_spanFun_bar f x)⟩
      conv_lhs => rw [← Option.some_get (isSome_spanFun_bar f x)]
      rfl

/-- The morphisms to the disjoint unions lie over the active morphisms from `[1]`. -/
theorem transformationFunctor_push_comp_index :
    transformationFunctor push ⋙ index =
      transformationFunctor PropFam.barEnds.{1} ⋙ DeltaN.cut 1 := by
  have hends : ∀ (X : (DeltaN.{1} 1)ᵒᵖ)
      (i : Fin (DeltaN.numCells (DeltaN.barOverObj X.unop).left.shape)),
      (DeltaN.cut 1).map (PropFam.barEnds.app X) i = some (0 : Fin 1) := fun X i => by
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1
      (DeltaN.cut_map_ne_none_of_isActive (f := (PropFam.barEnds.app X).unop)
        (fun _ => ⟨rfl, rfl⟩) i)
    exact hj.trans (congrArg some (Fin.ext (Nat.lt_one_iff.1
      (j.isLt.trans_eq (DeltaN.numCells_corolla.{1} 1)))))
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨k, X⟩
    fin_cases k <;> rfl
  · rintro ⟨k, X⟩ ⟨l, Y⟩ ⟨f, g⟩
    fin_cases k <;> fin_cases l
    · exact heq_of_eq rfl
    · refine heq_of_eq (funext fun i => ?_)
      change some (0 : Fin 1) = _
      exact ((congrFun ((DeltaN.cut 1).map_comp (PropFam.barEnds.app X) (𝟙 _)) i).trans
        ((congrArg (fun o : Option _ => o.bind ((DeltaN.cut 1).map (𝟙 _))) (hends X i)).trans
          (congrFun ((DeltaN.cut 1).map_id (op (DeltaN.corolla.{1} 1))) _))).symm
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
    · refine heq_of_eq ?_
      change _ = (DeltaN.cut 1).map (𝟙 (op (DeltaN.corolla.{1} 1)))
      refine Eq.trans ?_ ((DeltaN.cut 1).map_id (op (DeltaN.corolla.{1} 1))).symm
      funext a
      rfl

/-- The element of the quotient at the first or the second cell of `[2]` given by one of the
three points. -/
def point (d : Fin 2) (c : Fin 3) : (pushed.obj (op (DeltaN.of.{1} fun _ => ⦋0⦌))).obj :=
  ⟨DeltaN.cellEquiv _ fun _ => d, Quot.mk _ ⟨c, by
    simp only [lower, upper, cellAt]
    fin_cases d <;> exact ⟨by decide, by decide⟩⟩⟩

/-- The map of the bar construction induced by a vertex `v` sends the point `r` of a cell to
the point `r` of the first or of the second cell of `[2]`. -/
theorem pushed_map_vert (X : DeltaN.{1} 1) (v : ∀ k, Fin ((X.shape k).len + 1))
    (i : Fin ((X.shape 0).len + 2)) (d : Fin 2)
    (h : (d = 0 ∧ (i : ℕ) ≤ v 0) ∨ (d = 1 ∧ (v 0 : ℕ) < i)) (r : Fin 3)
    (hr : lower (DeltaN.barOverObj X) (DeltaN.cellEquiv _ fun _ => i) ≤ 1 ∧
      1 ≤ upper (DeltaN.barOverObj X) (DeltaN.cellEquiv _ fun _ => i)) :
    (pushed.map (TypeFam.vert X v).op).hom
        (⟨DeltaN.cellEquiv _ fun _ => i, Quot.mk _ ⟨r, hr⟩⟩ :
          (spanObj (DeltaN.barOverObj X)).total) = point d r := by
  have hcut := TypeFam.cut_map_barOver_vert X v i d h
  have hfun := spanFun_of_eq_some (DeltaN.barOver.map (TypeFam.vert X v))
    (x := ⟨DeltaN.cellEquiv _ fun _ => i, Quot.mk _ ⟨r, hr⟩⟩) hcut
  exact Option.get_of_eq_some _ hfun

/-- No cocone under the simplicial plural type of the bar construction is a colimit. -/
theorem isEmpty_isColimit_pushed (c : Cocone pushed) : IsEmpty (IsColimit c) := by
  refine ⟨fun hc => ?_⟩
  let o : DeltaN.{1} 1 := DeltaN.of fun _ => ⦋0⦌
  let leg : ∀ X, (pushed.obj X).obj → c.pt.obj := fun X => (c.ι.app X).hom
  have hmap : ∀ (X : DeltaN.{1} 1) (v : ∀ k, Fin ((X.shape k).len + 1))
      (i : Fin ((X.shape 0).len + 2)) (d : Fin 2),
      (d = 0 ∧ (i : ℕ) ≤ v 0) ∨ (d = 1 ∧ (v 0 : ℕ) < i) →
      ∀ (r : Fin 3) (hr : _),
        leg (op X) ⟨DeltaN.cellEquiv _ fun _ => i, Quot.mk _ ⟨r, hr⟩⟩ =
          leg (op o) (point d r) := by
    intro X v i d h r hr
    have hn := congrArg (fun φ => φ.hom) (c.w (TypeFam.vert X v).op)
    exact (ConcreteCategory.congr_hom hn _).symm.trans
      (congrArg (leg (op o)) (pushed_map_vert X v i d h r hr))
  have h1 : ∀ r : Fin 3, leg (op o) (point 0 r) = leg (op o) (point 1 r) := fun r => by
    let one : DeltaN.{1} 1 := DeltaN.of fun _ => ⦋1⦌
    have hr : lower (DeltaN.barOverObj one)
        (DeltaN.cellEquiv _ fun _ => (1 : Fin 3)) ≤ 1 ∧
        1 ≤ upper (DeltaN.barOverObj one) (DeltaN.cellEquiv _ fun _ => (1 : Fin 3)) := by
      simp only [lower, upper, cellAt]
      exact ⟨by decide, by decide⟩
    exact (hmap one (fun _ => (1 : Fin 2)) (1 : Fin 3) 0 (Or.inl ⟨rfl, le_refl _⟩) r hr).symm.trans
      (hmap one (fun _ => (0 : Fin 2)) (1 : Fin 3) 1 (Or.inr ⟨rfl, Nat.zero_lt_one⟩) r hr)
  have h01 : leg (op o) (point 0 0) = leg (op o) (point 0 1) := by
    refine congrArg (leg (op o)) (congrArg (Sigma.mk _) (Quot.sound (Or.inl ⟨?_, rfl, rfl⟩)))
    simp only [lower, cellAt]
    rfl
  have h12 : leg (op o) (point 1 1) = leg (op o) (point 1 2) := by
    refine congrArg (leg (op o)) (congrArg (Sigma.mk _) (Quot.sound (Or.inr ⟨?_, rfl, rfl⟩)))
    simp only [upper, cellAt]
    rfl
  have hall : ∀ d r, leg (op o) (point d r) = leg (op o) (point 0 0) := by
    intro d r
    have h0 : leg (op o) (point 0 r) = leg (op o) (point 0 0) := by
      fin_cases r
      · rfl
      · exact h01.symm
      · exact (h1 2).trans (h12.symm.trans ((h1 1).symm.trans h01.symm))
    fin_cases d
    · exact h0
    · exact (h1 r).symm.trans h0
  have hleg : ∀ X x, leg X x = leg (op o) (point 0 0) := by
    rintro ⟨X⟩ ⟨i, s⟩
    obtain ⟨i, rfl⟩ := (DeltaN.cellEquiv (DeltaN.barOverObj X).left.shape).surjective i
    obtain ⟨i, rfl⟩ : ∃ i₀ : Fin ((X.shape 0).len + 2), i = fun _ => i₀ :=
      ⟨i 0, funext fun k => by rw [Subsingleton.elim k 0]⟩
    induction s using Quot.ind with
    | mk r =>
      obtain ⟨r, hr⟩ := r
      by_cases hi : (i : ℕ) = 0
      · exact (hmap X (fun _ => 0) i 0 (Or.inl ⟨rfl, hi.le⟩) r hr).trans (hall 0 r)
      · exact (hmap X (fun _ => 0) i 1 (Or.inr ⟨rfl, Nat.pos_of_ne_zero hi⟩) r hr).trans
          (hall 1 r)
  let two : PluralType := ⟨Bool, fun b => ⟨!b, by cases b <;> decide⟩⟩
  classical
  let g₁ : c.pt ⟶ two :=
    ObjectProperty.homMk (↾fun x => decide (x = leg (op o) (point 0 0)))
  let g₂ : c.pt ⟶ two := ObjectProperty.homMk (↾fun _ => true)
  have hg : g₁ = g₂ := hc.hom_ext fun X =>
    ObjectProperty.hom_ext _ (ConcreteCategory.hom_ext _ _ fun x =>
      decide_eq_true (hleg X x))
  obtain ⟨y, hy⟩ := c.pt.property (leg (op o) (point 0 0))
  exact hy (of_decide_eq_true
    (ConcreteCategory.congr_hom (congrArg (fun φ : c.pt ⟶ two => φ.hom) hg) y))

/-- The plural types with one tensor product do not have good relative tensor products: the
bar construction of the span of quotients of three points has no colimit. -/
theorem not_hasGoodRelativeTensorProducts_deltaProj :
    ¬ HasGoodRelativeTensorProducts (deltaProj 1) := by
  intro hgood
  have sq := isPullback_deltaProj 1
  obtain ⟨e, he⟩ := exists_deltaUnderlying_iso_of_isPullback_cut sq
  let d : NDelta.{1} 1 ⟶ (deltaUnderlying 1 (deltaProj 1) : SSet.{1}) :=
    nerveMap pushed ≫ underlyingIso.hom ≫ e.inv
  let G : NDelta.{1} 1 ⊗ Δ[1] ⟶ pullback proj (NDelta.cut.{1} 1) :=
    sq.lift (nerveHomotopy push) (nerveHomotopy PropFam.barEnds.{1})
      (congrArg (fun X => prismMap (DeltaN.{1} 1)ᵒᵖ 1 ≫ nerveMap X)
        transformationFunctor_push_comp_index)
  have hGt : G ≫ pullback.fst proj (NDelta.cut.{1} 1) = nerveHomotopy push := sq.lift_fst _ _ _
  have hGp : G ≫ deltaProj 1 = nerveHomotopy PropFam.barEnds.{1} := sq.lift_snd _ _ _
  have hact : IsActivePushforward (deltaProj 1) G := by
    intro k
    obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective k
    have ht : (pullback.fst proj (NDelta.cut.{1} 1)).app (op ⦋1⦌)
        (SSet.yonedaEquiv (lift (const (nerveEquiv.symm X)) (𝟙 Δ[1]) ≫ G)) =
        ComposableArrows.mk₁ (push.app X) := by
      rw [← component_nerveHomotopy push X, ← hGt]
      rfl
    have hp : (deltaProj 1).app (op ⦋1⦌)
        (SSet.yonedaEquiv (lift (const (nerveEquiv.symm X)) (𝟙 Δ[1]) ≫ G)) =
        ComposableArrows.mk₁ (PropFam.barEnds.app X) := by
      rw [← component_nerveHomotopy PropFam.barEnds.{1} X, ← hGp]
      rfl
    refine ⟨IsCoCartesianEdge.of_isPullback sq ?_,
      (congrArg NDelta.IsActiveEdge hp).mpr fun _ => ⟨rfl, rfl⟩⟩
    rw [ht]
    refine isCoCartesianEdge_of_bijective _ fun y => ?_
    obtain ⟨i, x⟩ := y
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨x, rfl, fun x' h => eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2⟩
  have h0 : ι₀ ≫ G = NDelta.bar ≫ spanAlg := by
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, hGt]
      refine (ι₀_nerveHomotopy _).trans ?_
      rw [Category.assoc]
      exact (congrArg (NDelta.bar ≫ ·) spanAlg_fst).symm
    · rw [Category.assoc, hGp]
      refine (ι₀_nerveHomotopy _).trans ?_
      rw [Category.assoc]
      exact (congrArg (NDelta.bar ≫ ·) spanAlg_snd).symm
  have h1 : ι₁ ≫ G = d ≫ (deltaUnderlying 1 (deltaProj 1)).ι := by
    have he' : e.inv ≫ (deltaUnderlying 1 (deltaProj 1)).ι ≫
        pullback.fst proj (NDelta.cut.{1} 1) = (underlying proj).ι := by
      rw [← he, e.inv_hom_id_assoc]
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, hGt]
      refine (ι₁_nerveHomotopy _).trans ?_
      refine (nerveMap_comp' _ _).trans ((congrArg (nerveMap pushed ≫ ·)
        (underlyingIso_hom_ι.symm.trans (congrArg (underlyingIso.hom ≫ ·) he'.symm))).trans ?_)
      exact ((Category.assoc _ _ _).trans
        (congrArg (nerveMap pushed ≫ ·) (Category.assoc _ _ _))).symm
    · rw [Category.assoc, hGp]
      refine (ι₁_nerveHomotopy _).trans ?_
      rw [Category.assoc]
      refine (nerveMap_const (op (DeltaN.corolla.{1} 1))).trans ?_
      exact ((congrArg (d ≫ ·) (fibre_ι_comp (deltaProj 1) (NDelta.corolla 1))).trans
        (comp_const _ _)).symm
  obtain ⟨⟨h, x, hd, hcol⟩, -⟩ := hgood.2 spanAlg d G isDeltaAlg_spanAlg hact h0 h1
  have hcol' := (hcol.comp_iso e).comp_iso underlyingIso.symm
  obtain ⟨hx, -⟩ := id hcol'
  let h' : nerve (DeltaN.{1} 1)ᵒᵖ ⊗ Δ[1] ⟶ nerve PluralType :=
    (h ≫ e.hom) ≫ underlyingIso.symm.hom
  have h₀' : ι₀ ≫ h' = nerveMap pushed := by
    refine (congrArg (ι₀ ≫ ·) (Category.assoc h e.hom underlyingIso.symm.hom)).trans
      ((Category.assoc ι₀ h _).symm.trans
        ((congrArg (· ≫ e.hom ≫ underlyingIso.symm.hom) hd).trans ?_))
    have hid : (underlyingIso.hom ≫ e.inv) ≫ e.hom ≫ underlyingIso.inv = 𝟙 _ := by simp
    exact (Category.assoc _ _ _).trans ((congrArg (nerveMap pushed ≫ ·) hid).trans
      (Category.comp_id _))
  let a : PluralType := nerveEquiv (underlyingIso.symm.hom.app _ (e.hom.app _ x))
  have h₁' : ι₁ ≫ h' = nerveMap ((Functor.const _).obj a) := by
    refine hx.trans (Eq.trans ?_ (nerveMap_const a).symm)
    exact congrArg SSet.const (nerveEquiv.symm_apply_apply _).symm
  have hh' : h' = nerveCocone (⟨a, homotopyTransformation h' h₀' h₁'⟩ : Cocone pushed) :=
    eq_nerveHomotopy h' h₀' h₁'
  have hcol'' : IsColimitCocone (nerveCocone
      (⟨a, homotopyTransformation h' h₀' h₁'⟩ : Cocone pushed)) (nerveEquiv.symm a) := by
    rw [← hh']
    exact (congrArg (IsColimitCocone h') (nerveEquiv.symm_apply_apply _)).mpr hcol'
  obtain ⟨hc⟩ := (isColimitCocone_nerveCocone_iff _).1 hcol''
  exact (isEmpty_isColimit_pushed _).false hc

/-- The plural types with one tensor product are their own underlying monoidal
infinity-category. -/
theorem isUnderlyingMonoidal_deltaProj :
    IsUnderlyingMonoidal (deltaProj 1) 0 (deltaProj 1) := by
  have hincl : DeltaN.incl.{1} (0 : Fin 1) = 𝟭 (DeltaN.{1} 1) := by
    refine CategoryTheory.Functor.hext (fun X => ?_) fun X Y f => ?_
    · exact congrArg DeltaN.of (funext fun j => by
        obtain rfl : j = 0 := Subsingleton.elim _ _
        rfl)
    · refine Function.hfunext rfl fun j j' h => ?_
      obtain rfl : j = j' := eq_of_heq h
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl
  have h : NDelta.incl.{1} (0 : Fin 1) = 𝟙 (NDelta.{1} 1) := by
    unfold NDelta.incl
    rw [hincl]
    rfl
  refine ⟨isDeltaMonoidal_deltaProj 1, 𝟙 _, ?_⟩
  rw [h]
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

end PluralFam

end InfinityCat
