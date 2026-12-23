import Canon.Lemmas.InfinityCat.CommutativeModules.Insertion
import Canon.Lemmas.InfinityCat.CommutativeModules.OverNerve
import Canon.Lemmas.InfinityCat.SpanDiagram.Simplices
import Canon.Lemmas.InfinityCat.SpanDiagram.TupleInsertion

/-!
# Pushing correspondences of tuples along semi-inert maps

A simplex of correspondences of tuples over a chain of pointed sets and a chain of semi-inert maps
out of it give a simplex over the targets: every tuple is pushed along the map at the last end of
its interval.  Pushes along null maps are the correspondences of units and pushes along identities
change nothing, as `InfinityCat.commutativeModules.insertion` asks.

## Main definitions and results

* `InfinityCat.spanDiagramsOver.push`, `InfinityCat.spanDiagramsOver.units`.
* `InfinityCat.spanDiagramsOver.push_proj`, `InfinityCat.spanDiagramsOver.push_null`,
  `InfinityCat.spanDiagramsOver.push_diagonal`, `InfinityCat.spanDiagramsOver.units_push`.
* `InfinityCat.spanDiagramsOver.toModules`: correspondences are modules over the units.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace spanDiagramsOver

open PointedTuple

variable {C : Type (u + 1)} [Category.{u} C] {one : C} (hone : IsTerminal one)
  (F : PointedTuple C ⥤ SSet.{u})

/-- The correspondences of tuples with chains of semi-inert maps out of their positions. -/
abbrev Pairs : SSet.{u + 1} :=
  (matchedPairs (proj F toFinPtd : spanDiagramsOver F toFinPtd ⟶ NFin.{u + 1})
    semiInertArrows.source : SSet.{u + 1})

variable {F} {n : SimplexCategoryᵒᵖ} (z : (Pairs F).obj n)

/-- The chain of semi-inert maps. -/
abbrev arrows : ComposableArrows FinPtd.SemiInertArrow.{u + 1} n.unop.len :=
  z.1.2

/-- The positions are the sources of the semi-inert maps at the last ends. -/
theorem index_eq :
    z.1.1.1.1.1 ⋙ toFinPtd = SpanShape.lastFunctor n.unop.len ⋙
      (arrows z ⋙ ObjectProperty.ι _ ⋙ Arrow.leftFunc) :=
  z.1.1.2.trans (congrArg (SpanShape.lastFunctor n.unop.len ⋙ ·) z.2)

/-- The semi-inert map out of the positions of the tuple at an interval. -/
def pushArrow (x : SpanShape.{u} n.unop.len) :
    (z.1.1.1.1.1.obj x).index ⟶ ((arrows z).obj x.last).obj.right :=
  eqToHom (Functor.congr_obj (index_eq z) x) ≫ ((arrows z).obj x.last).obj.hom

/-- The semi-inert maps out of the positions are natural. -/
theorem pushArrow_naturality {x y : SpanShape.{u} n.unop.len} (φ : x ⟶ y) :
    pushArrow z x ≫ ((arrows z).map ((SpanShape.lastFunctor n.unop.len).map φ)).hom.right =
      (z.1.1.1.1.1.map φ).index ≫ pushArrow z y := by
  have h := Functor.congr_hom (index_eq z) φ
  change (z.1.1.1.1.1.map φ).index = eqToHom _ ≫
    ((arrows z).map ((SpanShape.lastFunctor n.unop.len).map φ)).hom.left ≫ eqToHom _ at h
  rw [h, pushArrow, pushArrow]
  have key : ∀ {a a' b b' c c' : FinPtd.{u + 1}} (e : a = b) (e' : a' = b') (L : b ⟶ b')
      (f : b ⟶ c) (f' : b' ⟶ c') (R : c ⟶ c'), L ≫ f' = f ≫ R →
      (eqToHom e ≫ f) ≫ R = (eqToHom e ≫ L ≫ eqToHom e'.symm) ≫ eqToHom e' ≫ f' := by
    rintro a a' b b' c c' rfl rfl L f f' R hw
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact hw.symm
  exact key _ _ _ _ _ _ (Arrow.w ((arrows z).map ((SpanShape.lastFunctor n.unop.len).map φ)).hom)

/-- The diagram of tuples pushed along the semi-inert maps at the last ends. -/
noncomputable def pushDiagram : SpanShape.{u} n.unop.len ⥤ PointedTuple C :=
  insertDiagram hone z.1.1.1.1.1
    (SpanShape.lastFunctor n.unop.len ⋙ (arrows z ⋙ ObjectProperty.ι _ ⋙ Arrow.rightFunc))
    (pushArrow z) (fun x => ((arrows z).obj x.last).property.eqToHom_comp _)
    (pushArrow_naturality z)

/-- Pushes commute with simplex operators. -/
theorem pushDiagram_map {m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) :
    pushDiagram hone ((Pairs F).map θ z) = SpanShape.map θ.unop ⋙ pushDiagram hone z :=
  rfl

/-- **The push of correspondences along semi-inert maps.** -/
noncomputable def push
    (hadm : ∀ n (z : (Pairs F).obj n), SpanShape.IsAdmissible F (pushDiagram hone z)) :
    Pairs F ⟶ spanDiagramsOver F toFinPtd where
  app n := ↾fun z => ⟨(⟨pushDiagram hone z, hadm n z⟩, semiInertArrows.target.app n z.1.2), rfl⟩
  naturality m n θ := by
    refine ConcreteCategory.hom_ext _ _ fun z => Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
    · exact pushDiagram_map hone z θ
    · exact NatTrans.naturality_apply semiInertArrows.target θ _

variable (hunits : ∀ (n : ℕ) (a : ComposableArrows FinPtd.{u + 1} n),
  SpanShape.IsAdmissible F (SpanShape.lastFunctor.{u} n ⋙ a ⋙ PointedTuple.units hone))

/-- The correspondences of units. -/
noncomputable def units : NFin.{u + 1} ⟶ spanDiagramsOver F toFinPtd where
  app n := ↾fun a =>
    ⟨(⟨SpanShape.lastFunctor n.unop.len ⋙ a ⋙ PointedTuple.units hone, hunits _ a⟩, a), rfl⟩
  naturality m n θ := by
    refine ConcreteCategory.hom_ext _ _ fun a => Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
    · rfl
    · rfl

/-- The units lie over their pointed sets. -/
theorem units_proj : units hone hunits ≫ proj F toFinPtd = 𝟙 NFin.{u + 1} :=
  rfl

variable (hadm : ∀ n (z : (Pairs F).obj n), SpanShape.IsAdmissible F (pushDiagram hone z))

/-- Pushes lie over the targets of the semi-inert maps. -/
theorem push_proj : push hone hadm ≫ proj F toFinPtd =
    (matchedPairs (proj F toFinPtd : _ ⟶ NFin.{u + 1}) semiInertArrows.source).ι ≫ snd _ _ ≫
      semiInertArrows.target :=
  rfl

/-- Pushes along null maps are the units. -/
theorem push_null (hz : z.1.2 ∈ semiInertArrows.null.obj n) :
    (push hone hadm).app n z = (units hone hunits).app n (semiInertArrows.target.app n z.1.2) := by
  refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
  change pushDiagram hone z = _
  refine insertDiagram_isNull hone _ _ _ _ _ fun x i => ?_
  exact by
    have : ∀ {c a b : FinPtd.{u + 1}} (e : c = a) {f : a ⟶ b}, FinPtd.IsNull f →
        FinPtd.IsNull (eqToHom e ≫ f) := by
      rintro c a b rfl f hf
      rwa [eqToHom_refl, Category.id_comp]
    exact this _ (hz x.last) i

/-- Pushes of the units are units. -/
theorem units_push :
    matchedPairs.map (units hone hunits) (proj F toFinPtd : _ ⟶ NFin.{u + 1})
        semiInertArrows.source ≫ push hone hadm =
      (matchedPairs (units hone hunits ≫ (proj F toFinPtd : _ ⟶ NFin.{u + 1}))
        semiInertArrows.source).ι ≫ snd _ _ ≫ semiInertArrows.target ≫ units hone hunits := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun p => ?_
  let z : (Pairs F).obj n := (matchedPairs.map (units hone hunits)
    (proj F toFinPtd : _ ⟶ NFin.{u + 1}) semiInertArrows.source).app n p
  change (push hone hadm).app n z =
    (units hone hunits).app n (semiInertArrows.target.app n p.1.2)
  refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
  change pushDiagram hone z = _
  exact insertDiagram_eq_units hone _ _ _ _ _ fun x j => insertEntry_units _ (fun _ => rfl) _ j

/-- Pushes along identities change nothing. -/
theorem push_diagonal (x : (spanDiagramsOver F toFinPtd).obj n) (z : (Pairs F).obj n)
    (hz : z.1 = (x, semiInertArrows.diagonal.app n x.1.2)) :
    (push hone hadm).app n z = x := by
  obtain ⟨v, hv⟩ := z
  subst hz
  refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
  let D := x.1.1.1
  have key : ∀ (a : SpanShape.{u} n.unop.len ⥤ FinPtd.{u + 1}) (_ : D ⋙ toFinPtd = a)
      (σ : ∀ y, (D.obj y).index ⟶ a.obj y) (hσ : ∀ y, FinPtd.IsSemiInert (σ y))
      (hnat : ∀ {y y' : SpanShape.{u} n.unop.len} (φ : y ⟶ y'),
        σ y ≫ a.map φ = (D.map φ).index ≫ σ y'),
      (∀ y, ∃ h : (D.obj y).index = a.obj y, σ y = eqToHom h) →
        insertDiagram hone D a σ hσ hnat = D := by
    rintro a rfl σ hσ hnat hy
    obtain rfl : σ = fun y => 𝟙 (D.obj y).index := funext fun y => by
      obtain ⟨h, e⟩ := hy y
      exact e.trans (eqToHom_refl _ h)
    exact insertDiagram_id hone D hσ hnat
  let z : (Pairs F).obj n := ⟨(x, semiInertArrows.diagonal.app n x.1.2), hv⟩
  exact key _ x.2 (pushArrow z) _ (pushArrow_naturality z)
    fun y => ⟨Functor.congr_obj x.2 y, Category.comp_id _⟩

section Modules

variable {T : SSet.{u + 1}} {q : T ⟶ NFin.{u + 1}} (Φ : spanDiagramsOver F toFinPtd ⟶ T)
  (hΦ : Φ ≫ q = (proj F toFinPtd : spanDiagramsOver F toFinPtd ⟶ NFin.{u + 1}))
  (hinert : ∀ (x : (spanDiagramsOver F toFinPtd) _⦋0⦌) (p : (Pairs F) _⦋1⦌),
    p.1.1 = (spanDiagramsOver F toFinPtd).σ 0 x →
      NFin.IsInertEdge (semiInertArrows.target.app _ p.1.2) →
        IsCoCartesianEdge q (Φ.app _ ((push hone hadm).app _ p)))
  (hsec : IsOperadMap (𝟙 NFin.{u + 1}) q (units hone hunits ≫ Φ))

/-- **Correspondences are modules over the units.** -/
noncomputable def toModules :
    spanDiagramsOver F toFinPtd ⟶
      (commutativeModulesOver q (algebraOfOperadMap hsec) : SSet.{u + 1}) :=
  commutativeModules.insertion (push hone hadm) (units hone hunits) Φ
    ((congrArg (push hone hadm ≫ ·) hΦ).trans (push_proj hone hadm))
    (fun _ p hp => congrArg (Φ.app _) (push_null hone hunits hadm (z := p) hp))
    hinert hsec

/-- The modules lie over the positions of the correspondences. -/
theorem toModules_proj : toModules hone hunits hadm Φ hΦ hinert hsec ≫
    commutativeModulesOver.proj q _ = proj F toFinPtd :=
  commutativeModules.insertion_proj _ _ _ _ _ _ _

/-- The module of a correspondence has its value. -/
theorem toModules_forget : toModules hone hunits hadm Φ hΦ hinert hsec ≫
    (commutativeModulesOver q _).ι ≫ commutativeModules.forget q = Φ := by
  refine (commutativeModules.insertion_forget _ _ _ _ _ _ _).trans ?_
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
  exact congrArg (Φ.app n) (push_diagonal hone hadm x _ rfl)

/-- The units are the algebra as a module over itself. -/
theorem units_toModules : units hone hunits ≫ toModules hone hunits hadm Φ hΦ hinert hsec =
    regularAlgebra q (algebraOfOperadMap hsec) :=
  commutativeModules.section_comp_insertion _ _ _ _ _ _ _ (units_proj hone hunits)
    (units_push hone hunits hadm)

end Modules

end spanDiagramsOver

end InfinityCat
