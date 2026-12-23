import Canon.Lemmas.HigherCat.HomotopyPullbackPasting
import Canon.Lemmas.HigherCat.IteratedSpans.Basic
import Canon.Lemmas.HigherCat.UnderlyingSegalTerminal
import Canon.Lemmas.InfinityCat.Stable.DiagramExtension
import Canon.Lemmas.Links2.FunctionSpectrum.Omega
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# Mapping spaces as iterated spans

Let a space `E` be cut into parts along a grid.  For every space `X` the spaces of maps from the
parts of `E` to `X` are a grid of iterated spans: a cut of a part gives a homotopy pullback of the
spaces of maps.

## Main definitions and results

* `HigherCat.mapDiagram D X`: the maps from the parts `D` of a space to a diagram `X` of spaces.
* `HigherCat.IsCutAlong D`: the parts `D` of a space cut it along a grid.
* `HigherCat.IsCutAlong.isSpanDiagram`: the maps from these parts are a diagram of grids of iterated
  spans.
* `HigherCat.toMapDiagram`: a diagram maps to the spaces of maps to its value at a smallest shape.
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
open MonoidalClosed Supplements SSet

namespace HigherCat

noncomputable section

attribute [local instance 1100] FunctorToTypes.monoidalClosed

section Disjoint

variable {ι : Type}

/-- Maps out of a coproduct are families of maps out of its summands. -/
theorem isIso_lift_pre {K : ι → SSet.{0}} {c : Cofan K} (hc : IsColimit c) (W : SSet.{0}) :
    IsIso (Limits.Pi.lift fun j => (pre (c.inj j)).app W) := by
  let sw : ∀ {K T : SSet.{0}}, (T ⟶ (ihom K).obj W) → (K ⟶ (ihom T).obj W) := fun a =>
    curry ((β_ _ _).hom ≫ uncurry a)
  have sw_sw : ∀ {K T : SSet.{0}} (a : T ⟶ (ihom K).obj W), sw (sw a) = a := fun a => by
    simp only [sw, uncurry_curry, SymmetricCategory.symmetry_assoc, curry_uncurry]
  have sw_pre : ∀ {K K' T : SSet.{0}} (g : K ⟶ K') (a : T ⟶ (ihom K').obj W),
      sw (a ≫ (pre g).app W) = g ≫ sw a := fun g a => by
    simp only [sw]
    rw [uncurry_natural_left, uncurry_pre, whisker_exchange_assoc, ← uncurry_eq,
      ← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc]
  have key : ∀ j, sw (Cofan.IsColimit.desc hc fun j => sw (Limits.Pi.π _ j)) ≫
      (pre (c.inj j)).app W = Limits.Pi.π _ j := fun j => by
    rw [← sw_sw (_ ≫ _), sw_pre, sw_sw, Cofan.IsColimit.fac, sw_sw]
  refine ⟨sw (Cofan.IsColimit.desc hc fun j => sw (Limits.Pi.π _ j)), ?_,
    Limits.Pi.hom_ext _ _ fun j => ?_⟩
  · rw [← sw_sw (_ ≫ _), ← sw_sw (𝟙 _)]
    refine congrArg sw (Cofan.IsColimit.hom_ext hc _ _ fun j => ?_)
    refine (sw_pre _ _).symm.trans ((congrArg sw ?_).trans (sw_pre _ _))
    rw [Category.assoc, key, Limits.Pi.lift_π, Category.id_comp]
  · rw [Category.assoc, Limits.Pi.lift_π, key, Category.id_comp]

/-- A simplicial set is the coproduct of subcomplexes that partition its simplices. -/
theorem nonempty_isColimit_of_existsUnique {E : SSet.{0}} {A : E.Subcomplex} {U : ι → E.Subcomplex}
    (h : ∀ j, U j ≤ A) (hU : ∀ d, ∀ σ ∈ A.obj d, ∃! j, σ ∈ (U j).obj d) :
    Nonempty (IsColimit (Cofan.mk (A : SSet.{0}) fun j => Subcomplex.homOfLE (h j))) := by
  refine ⟨evaluationJointlyReflectsColimits _ fun d => (isColimitMapCoconeCofanMkEquiv
    ((evaluation _ _).obj d) _ _).symm (Nonempty.some ?_)⟩
  rw [Cofan.nonempty_isColimit_iff_bijective_fromSigma]
  refine ⟨?_, ?_⟩
  · rintro ⟨j, σ, hσ⟩ ⟨j', σ', hσ'⟩ e
    obtain rfl : σ = σ' := congrArg Subtype.val e
    obtain rfl := (hU d σ (h j d hσ)).unique hσ hσ'
    rfl
  · rintro ⟨σ, hσ⟩
    obtain ⟨j, hj, -⟩ := hU d σ hσ
    exact ⟨⟨j, σ, hj⟩, rfl⟩

end Disjoint

/-- A Kan complex is the space of maps to it from a contractible space. -/
theorem isWeakEquivalence_curry_snd {K : SSet.{0}} (hK : IsWeakEquivalence (toUnit K))
    (Y : SSet.{0}) [SSet.KanComplex Y] : IsWeakEquivalence (curry (snd K Y)) := by
  have : IsIso (curry (λ_ Y).hom) := by
    refine ⟨(λ_ _).inv ≫ (ihom.ev (𝟙_ SSet)).app Y, ?_, uncurry_injective ?_⟩
    · rw [leftUnitor_inv_naturality_assoc, whiskerLeft_curry_ihom_ev_app, Iso.inv_hom_id]
    · rw [uncurry_natural_left, uncurry_curry, leftUnitor_naturality, Iso.hom_inv_id_assoc,
        uncurry_id_eq_ev]
  have h := (isWeakEquivalence_of_isIso (curry (λ_ Y).hom)).comp (hK.pre_app Y)
  rwa [curry_pre_app, leftUnitor_hom, whiskerRight_snd] at h

variable {n m : ℕ} {k : Fin n → SimplexCategory} {R : Type} [SmallCategory R] {E : SSet.{0}}

/-- The spaces of maps from the parts of a space `E` to the values of a diagram `X`. -/
def mapDiagram (D : SpanShape m k →o E.Subcomplex) (X : R ⥤ SSet.{0}) :
    (SpanShape m k)ᵒᵖ × R ⥤ SSet.{0} :=
  (𝟭 _).prod X ⋙ Functor.uncurry.obj ((D.monotone.functor ⋙ Subcomplex.toSSetFunctor).op ⋙
    internalHom)

/-- Restriction of maps to smaller parts. -/
def mapDiagramHom {D D' : SpanShape m k →o E.Subcomplex} (h : D ≤ D') (X : R ⥤ SSet.{0}) :
    mapDiagram D' X ⟶ mapDiagram D X :=
  Functor.whiskerLeft _ (Functor.uncurry.map (Functor.whiskerRight (NatTrans.op
    (F := D.monotone.functor ⋙ Subcomplex.toSSetFunctor)
    (G := D'.monotone.functor ⋙ Subcomplex.toSSetFunctor)
    { app := fun x => Subcomplex.homOfLE (h x) }) internalHom))

/-- Restriction to smaller parts is a weak equivalence if their inclusions are. -/
theorem isWeakEquivalence_mapDiagramHom_app {D D' : SpanShape m k →o E.Subcomplex} (h : D ≤ D')
    {X : R ⥤ SSet.{0}} (hX : ∀ r, SSet.KanComplex (X.obj r))
    (hD : ∀ x, IsWeakEquivalence (Subcomplex.homOfLE (h x))) (p : (SpanShape m k)ᵒᵖ × R) :
    IsWeakEquivalence ((mapDiagramHom h X).app p) :=
  have := hX p.2
  (hD p.1.unop).pre_app (X.obj p.2)

theorem sectL_mapDiagram_map (D : SpanShape m k →o E.Subcomplex) (X : R ⥤ SSet.{0}) (r : R)
    {x y : SpanShape m k} (f : y ≤ x) : (Prod.sectL _ r ⋙ mapDiagram D X).map (homOfLE f).op =
      (pre (Subcomplex.homOfLE (D.monotone f))).app (X.obj r) := by
  refine Eq.trans ?_ (Category.comp_id _)
  exact congrArg (_ ≫ ·) ((congrArg _ (X.map_id r)).trans (CategoryTheory.Functor.map_id _ _))

/-- The parts of a space are *cut along a grid*: a part that is cut in one direction is the union of
its two pieces, which meet in the part at the cut, a part at a single place in one direction is not
changed by the later directions, and the labels divide each part into disjoint pieces. -/
structure IsCutAlong (D : SpanShape m k →o E.Subcomplex) : Prop where
  bicartSq {i : Fin n} {x y z w : SpanShape m k} (h : SpanShape.IsCut i x y z w) :
    Subcomplex.BicartSq (D w) (D y) (D z) (D x)
  eq {i : Fin n} {x y : SpanShape m k} (h : y ≤ x) (hi : (x.box i).fst = (x.box i).snd)
    (hj : ∀ j < i, y.box j = x.box j) (hl : y.labels = x.labels) : D y = D x
  existsUnique {ι : Type} (x : SpanShape m k) (U : ι → Set (Fin (m + 1)))
    (hU : ∀ a ∈ x.labels, ∃! j, a ∈ U j) (d : SimplexCategoryᵒᵖ) (σ : E.obj d)
    (hσ : σ ∈ (D x).obj d) : ∃! j, σ ∈ (D (x.part (U j))).obj d

variable {D : SpanShape m k →o E.Subcomplex} {X : R ⥤ SSet.{0}}

/-- The maps from the parts of a space that is cut along a grid are a family of grids of iterated
spans. -/
theorem IsCutAlong.isSpanFamily (hD : IsCutAlong D) (r : R) [SSet.KanComplex (X.obj r)] :
    IsSpanFamily (Prod.sectL _ r ⋙ mapDiagram D X) where
  kanComplex x := inferInstanceAs (SSet.KanComplex ((ihom _).obj (X.obj r)))
  isHomotopyPullback {i x y z w} h hy hz hwy hwz := by
    rw [sectL_mapDiagram_map, sectL_mapDiagram_map, sectL_mapDiagram_map, sectL_mapDiagram_map]
    have := fibration_pre_app (Subcomplex.homOfLE (D.monotone hwy)) (X.obj r)
    have h' := CobordismSingularities.Pullback.isHomotopyPullback_of_isPullback_of_fibration_left
      (InfinityCat.isPullback_pre (C := X.obj r) (hD.bicartSq h).isPushout.flip)
    exact h'
  isWeakEquivalence {i x y} h hi hj hl := by
    rw [sectL_mapDiagram_map]
    have : IsIso (Subcomplex.homOfLE (D.monotone h)) :=
      (Subcomplex.eqToIso (hD.eq h hi hj hl)).isIso_hom
    exact (isWeakEquivalence_of_isIso _).pre_app _
  isWeakEquivalence_lift {ι} _ x U hU := by
    simp_rw [sectL_mapDiagram_map]
    obtain ⟨hc⟩ := nonempty_isColimit_of_existsUnique (fun j => D.monotone (x.part_le (U j)))
      (hD.existsUnique x U hU)
    exact @isWeakEquivalence_of_isIso _ _ _ (isIso_lift_pre hc (X.obj r))

/-- The maps from the parts of a space that is cut along a grid to a diagram of spaces. -/
theorem IsCutAlong.isSpanDiagram {S : Set R} (hD : IsCutAlong D)
    (hX : ∀ r, SSet.KanComplex (X.obj r)) (hS : ∀ r ∈ S, IsWeakEquivalence (toUnit (X.obj r))) :
    IsSpanDiagram S m k (mapDiagram D X) :=
  ⟨fun r => hD.isSpanFamily r, fun r hr x => by
    have : IsIso (toUnit ((ihom (D x.unop : SSet.{0})).obj (𝟙_ SSet.{0}))) :=
      ⟨curry (toUnit _), uncurry_injective (toUnit_unique _ _), toUnit_unique _ _⟩
    have : SSet.KanComplex (𝟙_ SSet.{0}) := kanComplex_of_isTerminal isTerminalTensorUnit
    have h := (Published2.isWeakEquivalence_ihom_map (D x.unop : SSet.{0}) (hS r hr)).comp
      (isWeakEquivalence_of_isIso (toUnit _))
    rwa [comp_toUnit] at h⟩

variable {o : SpanShape m k}

/-- The maps from the values of a diagram at the shapes that contain `o` to its value at `o`, over
the parts of a space, where only such shapes have parts. -/
def toValue (h : ∀ {x d} {σ : E.obj d}, σ ∈ (D x).obj d → o ≤ x)
    (F : (SpanShape m k)ᵒᵖ × R ⥤ SSet.{0}) (x : SpanShape m k) (r : R) :
    (D x : SSet.{0}) ⊗ F.obj (op x, r) ⟶ F.obj (op o, r) where
  app d := ↾fun z => (F.map (Prod.mkHom (homOfLE (h z.1.2)).op (𝟙 r))).app d z.2
  naturality d d' θ := by
    ext z
    exact NatTrans.naturality_apply (F.map _) θ z.2

theorem map_comp_curry_toValue (h : ∀ {x d} {σ : E.obj d}, σ ∈ (D x).obj d → o ≤ x)
    (F : (SpanShape m k)ᵒᵖ × R ⥤ SSet.{0}) {x y : SpanShape m k} (f : y ≤ x) {r s : R} (g : r ⟶ s) :
    F.map (Prod.mkHom (homOfLE f).op g) ≫ curry (toValue h F y s) =
      curry (toValue h F x r) ≫ (pre (Subcomplex.homOfLE (D.monotone f))).app _ ≫
        (ihom _).map (F.map (Prod.mkHom (𝟙 _) g)) := by
  rw [← curry_natural_left, curry_pre_app_assoc, ← curry_natural_right]
  refine congrArg curry ?_
  ext d z
  change (F.map (Prod.mkHom (homOfLE f).op g) ≫ F.map (Prod.mkHom (homOfLE (h z.1.2)).op (𝟙 s))).app
    d z.2 = (F.map (Prod.mkHom (homOfLE (h (D.monotone f _ z.1.2))).op (𝟙 r)) ≫
      F.map (Prod.mkHom (𝟙 _) g)).app d z.2
  rw [← F.map_comp, ← F.map_comp]
  refine congrArg (fun a => (F.map a).app d z.2) (Prod.ext (Subsingleton.elim _ _) ?_)
  exact (Category.comp_id g).trans (Category.id_comp g).symm

/-- A diagram maps to the spaces of maps to its value at `o`, by constant maps. -/
def toMapDiagram (h : ∀ {x d} {σ : E.obj d}, σ ∈ (D x).obj d → o ≤ x)
    (F : (SpanShape m k)ᵒᵖ × R ⥤ SSet.{0}) : F ⟶ mapDiagram D (Prod.sectR (op o) R ⋙ F) where
  app x := curry (toValue h F x.1.unop x.2)
  naturality _ _ f := map_comp_curry_toValue h F (leOfHom f.1.unop) f.2

theorem isWeakEquivalence_toMapDiagram_app (h : ∀ {x d} {σ : E.obj d}, σ ∈ (D x).obj d → o ≤ x)
    {F : (SpanShape m k)ᵒᵖ × R ⥤ SSet.{0}} {x : SpanShape m k} {r : R} (hx : o ≤ x)
    (hD : IsWeakEquivalence (toUnit (D x : SSet.{0}))) [SSet.KanComplex (F.obj (op o, r))]
    (hF : IsWeakEquivalence (F.map (Prod.mkHom (homOfLE hx).op (𝟙 r)))) :
    IsWeakEquivalence ((toMapDiagram h F).app (op x, r)) := by
  have e : toValue h F x r = (D x : SSet.{0}) ◁ F.map (Prod.mkHom (homOfLE hx).op (𝟙 r)) ≫
      snd _ _ := rfl
  refine (congrArg IsWeakEquivalence ((congrArg curry e).trans (curry_natural_left _ _))).mpr ?_
  exact hF.comp (isWeakEquivalence_curry_snd hD _)

end

end HigherCat
