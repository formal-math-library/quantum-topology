import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.GoodDirections
import Canon.Bridge.Proofs.InfinityCat.Powers.RestrictionDirections
import Canon.Bridge.Proofs.InfinityCat.Rectification.GridIndex
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Line
import Canon.Lemmas.InfinityCat.CutAxis
import Canon.Lemmas.Links2.Proofs.InfinityCat.Good

/-!
# The tensor products that come from a symmetric monoidal infinity-category

In the proofs a symmetric monoidal quasicategory `S` has an underlying `E_n`-monoidal quasicategory,
a diagram on the opposite of `Δⁿ`, and the isomorphism
`Canon.SymmetricMonoidalQuasicategory.underlyingEnLineIso` identifies its restriction to an axis
with the underlying monoidal quasicategory. The relative nerve turns `S` into a symmetric monoidal
infinity-category `q` and the diagrams into infinity-categories with `n` compatible tensor products.
These come from `q` in the official sense, the restriction to the axis is an official one, and the
isomorphism is the identification of the two that the official definitions give.

## Main results

* `Published2.Links.UnderlyingEn.isPullback_toTotal`: the tensor products come from `q`.
* `Published2.Links.UnderlyingEn.isPullback_underlyingEnLineIso`: the restriction to an axis.
* `Published2.Links.UnderlyingEn.underlyingEnLineIso_toTotal`: the identification.
-/

universe u

open CategoryTheory Limits Opposite Simplicial
open Canon (MultiSimplex SegalGamma)
open Canon.MultiSimplex (lineThrough lineTuples tupleEquiv)
open Canon.RelativeNerve (mapNat)
open HigherCat.Bridge (diagramBase downFunctor)
open InfinityCat hiding FinPtd.of
open Published2.Links.GoodMonoidal (diagram total)

noncomputable section

namespace Published2.Links.UnderlyingEn

section Nerve

variable {A : Type} [SmallCategory A] {P P' : A ⥤ SSet.{u}} {B : Type u} [SmallCategory B]

/-- Isomorphic diagrams have isomorphic relative nerves. -/
theorem isIso_mapNat (α : P ≅ P') : IsIso (mapNat α.hom) :=
  ⟨mapNat α.inv,
    SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s =>
      show (mapNat α.inv).app m ((mapNat α.hom).app m s) = s from
      Canon.RelativeNerve.Simplex.ext rfl (heq_of_eq (funext fun i => ConcreteCategory.congr_hom
        (NatTrans.congr_app (α.hom_inv_id_app (s.base.obj i)) _) (s.fibre i))),
    SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s =>
      show (mapNat α.hom).app m ((mapNat α.inv).app m s) = s from
      Canon.RelativeNerve.Simplex.ext rfl (heq_of_eq (funext fun i => ConcreteCategory.congr_hom
        (NatTrans.congr_app (α.inv_hom_id_app (s.base.obj i)) _) (s.fibre i)))⟩

/-- The relative nerve of a restricted diagram maps to that of the diagram. -/
def reindex (G : A ⥤ B) (Q : B ⥤ SSet.{u}) :
    Canon.relativeNerve (G ⋙ Q) ⟶ Canon.relativeNerve Q where
  app _ := ↾fun s =>
    { base := s.base ⋙ G
      fibre := s.fibre
      compat := s.compat }
  naturality _ _ _ := rfl

/-- Equal functors give equal maps of relative nerves. -/
theorem mapNat_comp_reindex_congr {Q : B ⥤ SSet.{u}} {G G' : A ⥤ B} (h : G = G') {α : P ⟶ G ⋙ Q}
    {α' : P ⟶ G' ⋙ Q} (hα : α ≫ Functor.whiskerRight (eqToHom h) Q = α') :
    mapNat α ≫ reindex G Q = mapNat α' ≫ reindex G' Q := by
  subst h
  obtain rfl : α = α' := by simpa using hα
  rfl

end Nerve

variable (S : Canon.SymmetricMonoidalQuasicategory.{u}) (n : ℕ)

/-- The renumbering of the cells of a multi-simplex, from the order of the proofs to the
lexicographic one. -/
def renumber (a : MultiSimplex n) : Fin (1 * ∏ i, (a i).len) ≃ Fin (DeltaN.numCells a) :=
  (tupleEquiv a).symm.trans (DeltaN.cellEquiv a)

/-- The number of a cell. -/
theorem renumber_tupleEquiv (a : MultiSimplex n) (c : MultiSimplex.Cell a) :
    renumber n a (tupleEquiv a c) = DeltaN.cellEquiv a c :=
  congrArg (DeltaN.cellEquiv a) (Equiv.symm_apply_apply _ c)

/-- The renumbering as an isomorphism of pointed sets. -/
def cellIso (a : MultiSimplex n) :
    SegalGamma.mk (1 * ∏ i, (a i).len) ≅ SegalGamma.mk (DeltaN.numCells a) where
  hom := ⟨fun x => some (renumber n a x)⟩
  inv := ⟨fun x => some ((renumber n a).symm x)⟩
  hom_inv_id :=
    SegalGamma.Hom.ext (funext fun x => congrArg some ((renumber n a).symm_apply_apply x))
  inv_hom_id :=
    SegalGamma.Hom.ext (funext fun x => congrArg some ((renumber n a).apply_symm_apply x))

/-- The renumbering is natural. -/
theorem cellIso_naturality {a b : MultiSimplex n} (θ : b ⟶ a) :
    SegalGamma.smash.map (X := (SegalGamma.mk 1, SegalGamma.mk (∏ i, (a i).len)))
        (Y := (SegalGamma.mk 1, SegalGamma.mk (∏ i, (b i).len)))
        (𝟙 _, (SegalGamma.ofSimplices n).map θ.op) ≫ (cellIso n b).hom =
      (cellIso n a).hom ≫
        FinPtd.toSegal.map ((DeltaN.cut.{u} n).map ((DeltaN.lift.{u} n).map θ).op) := by
  refine SegalGamma.Hom.ext (funext fun x => Option.ext fun z => ?_)
  obtain ⟨c, rfl⟩ := (tupleEquiv a).surjective x
  obtain ⟨d, rfl⟩ := (DeltaN.cellEquiv b).surjective z
  have h₁ := (forall_covers_iff n θ d c).symm.trans (MultiSimplex.gridMap_eq_some_iff θ c d).symm
  have h₂ := DeltaN.cut_map_eq_some_iff ((DeltaN.lift.{u} n).map θ) c d
  refine Iff.trans ?_ (h₁.symm.trans (h₂.symm.trans ?_))
  · refine Option.bind_eq_some_iff.trans
      ⟨?_, fun h => ⟨_, h, congrArg some (renumber_tupleEquiv n b d)⟩⟩
    rintro ⟨y, hy, e⟩
    rwa [← (renumber n b).injective (Option.some.inj (e.trans
      (congrArg some (renumber_tupleEquiv n b d)).symm))]
  · exact (congrArg (fun y => (DeltaN.cut.{u} n).map ((DeltaN.lift.{u} n).map θ).op y =
      some (DeltaN.cellEquiv b d)) (renumber_tupleEquiv n a c).symm).to_iff

/-- The pointed set of the cells of a multi-simplex. -/
abbrev cells : (MultiSimplex n)ᵒᵖ ⥤ ULiftHom.{u} FinPtd.{u} :=
  ((DeltaN.lift.{u} n).op ⋙ DeltaN.cut.{u} n) ⋙ ULiftHom.up

/-- The diagram of the underlying `E_n`-monoidal quasicategory has at a multi-simplex the value of
`S` at its cells. -/
def diagramIso : (S.underlyingEn n).diagram ≅ cells n ⋙ diagram S :=
  NatIso.ofComponents (fun a => S.diagram.mapIso (cellIso n a.unop)) fun {_ _} θ =>
    (S.diagram.map_comp _ _).symm.trans ((congrArg S.diagram.map
      (cellIso_naturality n θ.unop)).trans (S.diagram.map_comp _ _))

/-- The relative nerve of the underlying `E_n`-monoidal quasicategory maps to that of `S`. -/
def toTotal : Canon.relativeNerve (S.underlyingEn n).diagram ⟶ Export.relativeNerve (diagram S) :=
  mapNat (diagramIso S n).hom ≫ reindex (cells n) (diagram S) ≫
    (HigherCategory.relativeNerveIso _).hom

/-- **The tensor products come from the symmetric monoidal structure.** The relative nerve of the
underlying `E_n`-monoidal quasicategory of `S` comes from that of `S` in the official sense
`InfinityCat.IsDeltaOfSymmetric`, for all `n`. -/
theorem isPullback_toTotal : IsPullback (toTotal S n) (diagramBase (S.underlyingEn n).diagram)
    (total S) (NDelta.cut.{u} n) := by
  have := isIso_mapNat (diagramIso S n)
  have h₁ : IsPullback (mapNat (diagramIso S n).hom) (diagramBase (S.underlyingEn n).diagram)
      (diagramBase (cells n ⋙ diagram S)) (𝟙 _) := .of_horiz_isIso ⟨rfl⟩
  have h₂ : IsPullback (reindex (cells n) (diagram S)) (diagramBase (cells n ⋙ diagram S))
      ((HigherCategory.relativeNerveIso _).hom ≫ total S) (NDelta.cut.{u} n) := by
    refine IsPullback.of_forall_isPullback_app fun m =>
      (Types.isPullback_iff _ _ _ _).2 ⟨rfl, fun s t h => ?_, fun s c h => ?_⟩
    · obtain ⟨b, f, hf⟩ := s
      obtain ⟨b', f', hf'⟩ := t
      obtain ⟨h₁, h₂⟩ := h
      obtain rfl : b = b' := congrArg (fun y : ComposableArrows (DeltaN.{u} n)ᵒᵖ m.unop.len =>
        y ⋙ (downFunctor.{u} n).op) h₂
      obtain rfl : f = f' := eq_of_heq (Canon.RelativeNerve.Simplex.mk.inj h₁).2
      rfl
    · obtain ⟨b, f, hf⟩ := s
      obtain rfl : b = ((show ComposableArrows (DeltaN.{u} n)ᵒᵖ m.unop.len from c) ⋙
          (downFunctor.{u} n).op) ⋙ cells n :=
        congrArg (fun y : ComposableArrows FinPtd.{u} m.unop.len =>
          y ⋙ (ULiftHom.up : FinPtd.{u} ⥤ ULiftHom.{u} FinPtd.{u})) h
      exact ⟨⟨(show ComposableArrows (DeltaN.{u} n)ᵒᵖ m.unop.len from c) ⋙ (downFunctor.{u} n).op,
        f, hf⟩, rfl, rfl⟩
  have h₃ : IsPullback (HigherCategory.relativeNerveIso (diagram S)).hom
      ((HigherCategory.relativeNerveIso _).hom ≫ total S) (total S) (𝟙 _) :=
    .of_horiz_isIso ⟨by simp⟩
  simpa [toTotal] using h₁.paste_horiz (h₂.paste_horiz h₃)

/-- The inclusion of one axis in the official form. -/
theorem axes_eq_incl (σ : Fin 1 ↪ Fin n) : NDelta.axes.{u} σ = NDelta.incl (σ 0) := by
  have h : 𝟭 (DeltaN.{u} 1) = DeltaN.incl 0 := DeltaN.functor_ext fun j => by
    obtain rfl := Subsingleton.elim j 0
    rfl
  exact congrArg (fun F : DeltaN.{u} 1 ⥤ DeltaN.{u} n => nerveMap F.op)
    ((congrArg (· ⋙ DeltaN.axes.{u} σ) h).trans (DeltaN.incl_comp_axes σ 0))

/-- **The restriction to an axis.** The isomorphism of the proofs makes the relative nerve of the
underlying monoidal quasicategory of `S` the restriction of that of the underlying `E_n`-monoidal
quasicategory to one axis, in the official sense `InfinityCat.IsDeltaRestriction`. -/
theorem isPullback_underlyingEnLineIso (σ : Fin 1 ↪ Fin n) :
    IsPullback (mapNat (S.underlyingEnLineIso (σ 0)).hom ≫ lineNerve _ (σ 0))
      (diagramBase (S.underlyingEn 1).diagram) (diagramBase (S.underlyingEn n).diagram)
      (NDelta.axes.{u} σ) := by
  have := isIso_mapNat (S.underlyingEnLineIso (σ 0))
  have h : IsPullback (mapNat (S.underlyingEnLineIso (σ 0)).hom)
      (diagramBase (S.underlyingEn 1).diagram)
      (diagramBase ((lineThrough (σ 0)).op ⋙ (S.underlyingEn n).diagram)) (𝟙 _) :=
    .of_horiz_isIso ⟨rfl⟩
  simpa [axes_eq_incl] using h.paste_horiz (isPullback_lineNerve _ (σ 0))

/-- The cells of the multi-simplices on a line are those of the simplices. -/
theorem lineThrough_comp_cells (i : Fin n) : (lineThrough i).op ⋙ cells.{u} n = cells.{u} 1 :=
  congrArg (fun G : (DeltaN.{u} 1)ᵒᵖ ⥤ FinPtd.{u} => ((DeltaN.lift.{u} 1).op ⋙ G) ⋙
    (ULiftHom.up : FinPtd.{u} ⥤ ULiftHom.{u} FinPtd.{u})) (DeltaN.incl_op_comp_cut i)

/-- The identification of the cells of a simplex with those of the multi-simplex on a line. -/
def lineHom (i : Fin n) (a : MultiSimplex 1) : SegalGamma.mk (1 * ∏ j, (a j).len) ⟶
    SegalGamma.mk (1 * ∏ j, ((lineThrough i).obj a j).len) :=
  SegalGamma.smash.map (X := (SegalGamma.mk 1, SegalGamma.mk (∏ j, (a j).len)))
    (Y := (SegalGamma.mk 1, SegalGamma.mk (∏ j, ((lineThrough i).obj a j).len)))
    (𝟙 _, (SegalGamma.ofSimplicesLineIso i).hom.app (op a))

/-- The identification on a cell. -/
theorem lineHom_tupleEquiv (i : Fin n) (a : MultiSimplex 1) (c : MultiSimplex.Cell a) :
    (lineHom n i a).toFun (tupleEquiv a c) = some (tupleEquiv _ (lineTuples i a c)) := by
  have hc : finPiFinEquiv.symm (finProdFinEquiv.symm (tupleEquiv a c)).2 = c := by simp [tupleEquiv]
  show some (finProdFinEquiv ((finProdFinEquiv.symm (tupleEquiv a c)).1,
    finPiFinEquiv (lineTuples i a (finPiFinEquiv.symm _)))) = _
  rw [hc]
  exact congrArg (fun z : Fin 1 => some (finProdFinEquiv (z, _))) (Subsingleton.elim _ _)

/-- An equality of pointed sets keeps the numbers of the points. -/
theorem toFun_eqToHom {X Y : SegalGamma} (h : X = Y) (x : Fin X.card) :
    (eqToHom h).toFun x = some (Fin.cast (congrArg SegalGamma.card h) x) := by
  subst h
  rfl

/-- In the lexicographic order the identification keeps the numbers of the cells. -/
theorem lineHom_comp_cellIso (i : Fin n) (a : MultiSimplex 1)
    (h : SegalGamma.mk (DeltaN.numCells ((lineThrough i).obj a)) =
      SegalGamma.mk (DeltaN.numCells a)) :
    lineHom n i a ≫ (cellIso n ((lineThrough i).obj a)).hom ≫ eqToHom h = (cellIso 1 a).hom := by
  refine SegalGamma.Hom.ext (funext fun x => ?_)
  obtain ⟨c, rfl⟩ := (tupleEquiv a).surjective x
  show ((lineHom n i a).toFun (tupleEquiv a c)).bind (fun y =>
    (eqToHom h).toFun (renumber n _ y)) = some (renumber 1 a (tupleEquiv a c))
  rw [lineHom_tupleEquiv, Option.bind_some, toFun_eqToHom, renumber_tupleEquiv, renumber_tupleEquiv]
  refine congrArg some (Fin.ext ?_)
  refine (DeltaN.cellEquiv_incl_val i ((DeltaN.lift.{0} 1).obj a) _).trans ?_
  exact (if_pos rfl).trans (DeltaN.cellEquiv_one a c).symm

/-- **The identification of the restriction to an axis.** Both infinity-categories in
`isPullback_underlyingEnLineIso` come from the relative nerve of `S`, and the isomorphism of the
proofs is compatible with their maps to it. So it is the identification of the restriction to the
axis with the underlying monoidal infinity-category that the official definitions give. -/
theorem underlyingEnLineIso_toTotal (i : Fin n) :
    mapNat (S.underlyingEnLineIso i).hom ≫ lineNerve _ i ≫ toTotal S n = toTotal S 1 := by
  have h := mapNat_comp_reindex_congr (Q := diagram S) (lineThrough_comp_cells n i)
    (α := (S.underlyingEnLineIso i).hom ≫
      Functor.whiskerLeft (lineThrough i).op (diagramIso S n).hom) (α' := (diagramIso S 1).hom) ?_
  · exact congrArg (· ≫ (HigherCategory.relativeNerveIso _).hom) h
  · refine NatTrans.ext (funext fun a => ?_)
    have e := congrArg (ULiftHom.down ⋙ FinPtd.toSegal).obj
      (congrArg (fun G => G.obj a) (lineThrough_comp_cells.{u} n i))
    have h₁ : (ULiftHom.down ⋙ FinPtd.toSegal).map
        ((eqToHom (lineThrough_comp_cells.{u} n i)).app a) = eqToHom e := by
      rw [eqToHom_app, eqToHom_map]
    refine Eq.trans ?_ ((congrArg S.diagram.map (lineHom_comp_cellIso n i a.unop e)))
    refine Eq.trans ?_ (S.diagram.map_comp _ _).symm
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Eq.trans ?_
      (S.diagram.map_comp _ _).symm))
    exact congrArg (fun f => _ ≫ S.diagram.map f) h₁

end Published2.Links.UnderlyingEn
