/-
The fibres of the space of coverings with lifts.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Coverings.Fibre
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Coverings.Proofs.Renumbering
import Canon.Lemmas.FurtherProofs.SimplicialSpaces.FiniteSets

/-!
# Coverings with one fibre

A covering whose fibres are all `S` with lifts to `B` is a map from the families of elements of `S`
to `W` with lifts to `B` of the values at the constant families.

## Main definitions

* `constantCovering`: lifts of families of elements of `S` as coverings with lifts.
-/

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherFusion Limits CobordismProgram.Descent
open SSet (baseChange.complex)

namespace FurtherProofs.MultifusionClassification

open CoveringSimplex FiniteSets

variable {B W : Superspace.{w}} {Br : B ⟶ W} (S : Numbers)

/-- The string of finite sets that is constant. -/
abbrev constantString (n : ℕ) : ComposableArrows Numbers n := (Functor.const _).obj S

variable {S} {K : SSet.{w}}

theorem map_operator_apply {l m : SimplexCategory} (θ : l ⟶ m) {n : SimplexCategory}
    (y : Fin (m.len + 1) ⥤ Fin (n.len + 1)) (x : K.obj (op n)) :
    K.map θ.op (K.map (operator y).op x) =
      K.map (operator (θ.toOrderHom.monotone.functor ⋙ y)).op x :=
  (K.map_comp_apply (operator y).op θ.op x).symm

/-- A point of a covering with one fibre is the same everywhere. -/
theorem point_eq {m n : ℕ}
    (y : ComposableArrows (constantString S n ⋙ Numbers.elements).Elements m) (i : Fin (m + 1)) :
    (y.obj 0).2 = (y.obj i).2 :=
  (y.map (homOfLE (Fin.zero_le i))).2

/-- A lift of families of elements as a covering with lifts. -/
def constantCovering (b : points.{w} ⟨S.last⟩ ⊗ K ⟶ B.X) (w : codiscrete.{w} ⟨S.last⟩ ⊗ K ⟶ W.X)
    (h : b ≫ Br.hom = constants ⟨S.last⟩ ▷ K ≫ w) : K ⟶ (coveringSpace Br).X where
  app m := ↾fun x =>
    { sheets := constantString S m.unop.len
      lift :=
        { app := fun l y => b.app (op l)
            (⟨(y.obj 0).2⟩, K.map (operator (y ⋙ CategoryOfElements.π _)).op x)
          map_app := fun l' l θ y => (NatTrans.naturality_apply b θ.op _).symm.trans
            (congrArg (b.app (op l')) (Prod.ext (congrArg ULift.up (point_eq y _))
              (map_operator_apply θ _ x))) }
      value :=
        { app := fun l y => w.app (op l)
            (⟨fun i => (y.obj i).point⟩, K.map (operator (y ⋙ Selection.forget _)).op x)
          map_app := fun l' l θ y => (NatTrans.naturality_apply w θ.op _).symm.trans
            (congrArg (w.app (op l')) (Prod.ext rfl (map_operator_apply θ _ x))) }
      comm := fun l y =>
        let z : (points.{w} ⟨S.last⟩ ⊗ K).obj (op l) :=
          (⟨(y.obj 0).2⟩, K.map (operator (y ⋙ CategoryOfElements.π _)).op x)
        have e : (constants ⟨S.last⟩ ▷ K).app (op l) z = (⟨fun i => (y.obj i).2⟩, z.2) :=
          Prod.ext (congrArg ULift.up (funext fun i => point_eq y i)) rfl
        (congrArg (fun f => f.app (op l) z) h).trans (congrArg (w.app (op l)) e) }
  naturality m m' θ := by
    ext x
    exact ext_maps (t := constantString S m'.unop.len)
      (fun l y => congrArg (fun z => b.app (op l) (⟨(y.obj 0).2⟩, z))
        (K.map_comp_apply θ (operator (y ⋙ CategoryOfElements.π _)).op x).symm)
      fun l y => congrArg (fun z => w.app (op l) (⟨fun i => (y.obj i).point⟩, z))
        (K.map_comp_apply θ (operator (y ⋙ Selection.forget _)).op x).symm

section

variable (f : K ⟶ (coveringSpace Br).X)
  (hf : ∀ m x, CoveringSimplex.sheets (f.app m x) = constantString S m.unop.len)

/-- The lifts of the points of coverings with fibres `S`. -/
def pointLift : points.{w} ⟨S.last⟩ ⊗ K ⟶ B.X where
  app m := ↾fun z => liftAt (f.app m z.2) (hf m z.2) (fun _ => z.1.down) fun _ => rfl
  naturality m m' θ := by
    ext z
    refine Eq.trans ?_ (map_liftAt θ.unop (f.app m z.2) (hf m z.2) (fun _ => z.1.down)
      fun _ => rfl).symm
    exact liftAt_congr (NatTrans.naturality_apply f θ z.2) _ _ _ _ fun _ => HEq.rfl

/-- The values of coverings with fibres `S` at families of their points. -/
def familyLift : codiscrete.{w} ⟨S.last⟩ ⊗ K ⟶ W.X where
  app m := ↾fun z => valueAt (f.app m z.2) (hf m z.2) z.1.down
  naturality m m' θ := by
    ext z
    refine Eq.trans ?_ (map_valueAt θ.unop (f.app m z.2) (hf m z.2) z.1.down).symm
    exact valueAt_congr (NatTrans.naturality_apply f θ z.2) _ _ fun _ => HEq.rfl

theorem pointLift_comp :
    pointLift f hf ≫ Br.hom = constants ⟨S.last⟩ ▷ K ≫ familyLift f hf := by
  ext m z
  exact comm_liftAt (f.app m z.2) (hf m z.2) (fun _ => z.1.down) fun _ => rfl

theorem app_operator {l m : SimplexCategory} (φ : l ⟶ m) (x : K.obj (op m)) :
    f.app (op l) (K.map (operator φ.toOrderHom.monotone.functor).op x) =
      restrict φ (f.app (op m) x) :=
  (congrArg (fun ψ : l ⟶ m => f.app (op l) (K.map ψ.op x))
    (SimplexCategory.Hom.ext (operator φ.toOrderHom.monotone.functor) φ
      (OrderHom.ext _ _ rfl))).trans
      (NatTrans.naturality_apply f φ.op x)

theorem constantCovering_pointLift :
    constantCovering (pointLift f hf) (familyLift f hf) (pointLift_comp f hf) = f := by
  ext m x
  refine ext_at (t := constantString S m.unop.len) rfl (hf m x) (fun {l} φ i hi => ?_)
    fun {l} φ i => ?_
  · have e (j : Fin (l.len + 1)) : i 0 = i j := hi (homOfLE (Fin.zero_le j))
    exact liftAt_congr (app_operator f φ x) (t := constantString S l.len)
      (t' := constantString S l.len) (hf _ _) _ (i := fun _ => i 0) (i' := i) (fun _ => rfl) hi
      fun j => heq_of_eq (e j)
  · exact valueAt_congr (app_operator f φ x) (t := constantString S l.len)
      (t' := constantString S l.len) (hf _ _) _ (i := i) (i' := i) fun _ => HEq.rfl

end

theorem pointLift_constantCovering (b : points.{w} ⟨S.last⟩ ⊗ K ⟶ B.X)
    (w : codiscrete.{w} ⟨S.last⟩ ⊗ K ⟶ W.X)
    (h : b ≫ Br.hom = constants ⟨S.last⟩ ▷ K ≫ w) :
    pointLift (constantCovering b w h) (fun _ _ => rfl) = b := by
  ext m z
  exact congrArg (fun x => b.app m (z.1, x)) (K.map_id_apply _ z.2)

theorem familyLift_constantCovering (b : points.{w} ⟨S.last⟩ ⊗ K ⟶ B.X)
    (w : codiscrete.{w} ⟨S.last⟩ ⊗ K ⟶ W.X)
    (h : b ≫ Br.hom = constants ⟨S.last⟩ ▷ K ≫ w) :
    familyLift (constantCovering b w h) (fun _ _ => rfl) = w := by
  ext m z
  exact congrArg (fun x => w.app m (z.1, x)) (K.map_id_apply _ z.2)

/-! ### The fibres -/

variable (Br S) in
/-- The families of elements of `W` with lifts to `B` of the values at constant families. -/
noncomputable abbrev familyLifts : SSet.{w} :=
  pullback ((ihom (points.{w} ⟨S.last⟩)).map Br.hom)
    ((MonoidalClosed.pre (constants.{w} ⟨S.last⟩)).app W.X)

theorem uncurry_comp : MonoidalClosed.uncurry (pullback.fst _ _ : familyLifts Br S ⟶ _) ≫ Br.hom =
    constants ⟨S.last⟩ ▷ familyLifts Br S ≫ MonoidalClosed.uncurry (pullback.snd _ _) := by
  refine MonoidalClosed.curry_injective ?_
  rw [MonoidalClosed.curry_natural_right, MonoidalClosed.curry_uncurry, pullback.condition,
    ← MonoidalClosed.curry_pre_app, MonoidalClosed.curry_uncurry]

variable (Br S) in
/-- Families with lifts as coverings with fibres `S`. -/
noncomputable def ofFamilyLifts : familyLifts Br S ⟶ (coveringSpace Br).X :=
  constantCovering _ _ uncurry_comp

/-- Coverings with fibres `S` as families with lifts. -/
noncomputable def toFamilyLifts (f : K ⟶ (coveringSpace Br).X)
    (hf : ∀ m x, CoveringSimplex.sheets (f.app m x) = constantString S m.unop.len) :
    K ⟶ familyLifts Br S :=
  pullback.lift (MonoidalClosed.curry (pointLift f hf)) (MonoidalClosed.curry (familyLift f hf)) (by
    rw [← MonoidalClosed.curry_natural_right, MonoidalClosed.curry_pre_app, pointLift_comp])

theorem comp_toFamilyLifts {K' : SSet.{w}} (g : K' ⟶ K) (f : K ⟶ (coveringSpace Br).X)
    (hf : ∀ m x, CoveringSimplex.sheets (f.app m x) = constantString S m.unop.len)
    {f' : K' ⟶ (coveringSpace Br).X} (h : g ≫ f = f')
    (hf' : ∀ m x, CoveringSimplex.sheets (f'.app m x) = constantString S m.unop.len) :
    g ≫ toFamilyLifts f hf = toFamilyLifts f' hf' := by
  subst h
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, toFamilyLifts, pullback.lift_fst, toFamilyLifts, pullback.lift_fst,
      ← MonoidalClosed.curry_natural_left]
    rfl
  · rw [Category.assoc, toFamilyLifts, pullback.lift_snd, toFamilyLifts, pullback.lift_snd,
      ← MonoidalClosed.curry_natural_left]
    rfl

theorem toFamilyLifts_ofFamilyLifts :
    toFamilyLifts (ofFamilyLifts Br S) (fun _ _ => rfl) = 𝟙 _ := by
  refine pullback.hom_ext ((pullback.lift_fst _ _ _).trans ?_) ((pullback.lift_snd _ _ _).trans ?_)
  · rw [Category.id_comp]
    exact (congrArg _ (pointLift_constantCovering _ _ _)).trans (MonoidalClosed.curry_uncurry _)
  · rw [Category.id_comp]
    exact (congrArg _ (familyLift_constantCovering _ _ _)).trans (MonoidalClosed.curry_uncurry _)

theorem comp_constantCovering {K' : SSet.{w}} (g : K' ⟶ K) (b : points.{w} ⟨S.last⟩ ⊗ K ⟶ B.X)
    (w : codiscrete.{w} ⟨S.last⟩ ⊗ K ⟶ W.X) (h : b ≫ Br.hom = constants ⟨S.last⟩ ▷ K ≫ w)
    (h' : (points ⟨S.last⟩ ◁ g ≫ b) ≫ Br.hom =
      constants ⟨S.last⟩ ▷ K' ≫ codiscrete ⟨S.last⟩ ◁ g ≫ w) :
    g ≫ constantCovering b w h =
      constantCovering (points ⟨S.last⟩ ◁ g ≫ b) (codiscrete ⟨S.last⟩ ◁ g ≫ w) h' := by
  ext m x
  exact ext_maps (t := constantString S m.unop.len)
    (fun l y => congrArg (fun z => b.app (op l) (⟨(y.obj 0).2⟩, z))
      (NatTrans.naturality_apply g (operator (y ⋙ CategoryOfElements.π _)).op x).symm)
    fun l y => congrArg (fun z => w.app (op l) (⟨fun i => (y.obj i).point⟩, z))
      (NatTrans.naturality_apply g (operator (y ⋙ Selection.forget _)).op x).symm

theorem constantCovering_congr {b b' : points.{w} ⟨S.last⟩ ⊗ K ⟶ B.X}
    {w w' : codiscrete.{w} ⟨S.last⟩ ⊗ K ⟶ W.X} (hb : b = b') (hw : w = w')
    (h : b ≫ Br.hom = constants ⟨S.last⟩ ▷ K ≫ w) (h' : b' ≫ Br.hom = constants ⟨S.last⟩ ▷ K ≫ w') :
    constantCovering b w h = constantCovering b' w' h' := by
  subst hb hw
  rfl

theorem toFamilyLifts_comp (f : K ⟶ (coveringSpace Br).X)
    (hf : ∀ m x, CoveringSimplex.sheets (f.app m x) = constantString S m.unop.len) :
    toFamilyLifts f hf ≫ ofFamilyLifts Br S = f := by
  have hb : _ ◁ toFamilyLifts f hf ≫ MonoidalClosed.uncurry (pullback.fst _ _) =
      pointLift f hf := by
    rw [← MonoidalClosed.uncurry_natural_left, toFamilyLifts, pullback.lift_fst,
      MonoidalClosed.uncurry_curry]
  have hw : _ ◁ toFamilyLifts f hf ≫ MonoidalClosed.uncurry (pullback.snd _ _) =
      familyLift f hf := by
    rw [← MonoidalClosed.uncurry_natural_left, toFamilyLifts, pullback.lift_snd,
      MonoidalClosed.uncurry_curry]
  have h := hb ▸ hw ▸ pointLift_comp f hf
  exact (comp_constantCovering _ _ _ _ h).trans
    ((constantCovering_congr hb hw h _).trans (constantCovering_pointLift f hf))

/-- The fibre of a vertex of the nerve of the finite sets. -/
abbrev vertexSet (b : Δ[0] ⟶ numbersSpace.{w}.X) : Numbers := (SSet.yonedaEquiv b).down.obj 0

theorem app_vertex (b : Δ[0] ⟶ numbersSpace.{w}.X) (m : SimplexCategoryᵒᵖ)
    (u : (Δ[0] : SSet.{w}).obj m) : b.app m u = ⟨constantString (vertexSet b) m.unop.len⟩ := by
  have h : (SSet.stdSimplex.asOrderHom u).monotone.functor = (Functor.const _).obj 0 :=
    CategoryTheory.Functor.ext fun _ => Subsingleton.elim (α := Fin 1) _ _
  refine (Renumbering.app_eq b u).trans (congrArg ULift.up ((congrArg (· ⋙ _) h).trans ?_))
  exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    ((SSet.yonedaEquiv b).down.map_id 0).trans (Category.comp_id _).symm

variable (Br) in
/-- The fibre over a vertex as coverings with constant fibres. -/
theorem sheets_toSource (b : Δ[0] ⟶ numbersSpace.{w}.X) (m : SimplexCategoryᵒᵖ)
    (z : (baseChange.complex b (coveringSpace.sheets Br).hom : SSet.{w}).obj m) :
    CoveringSimplex.sheets ((toSource b (coveringSpace.sheets Br).hom).app m z) =
      constantString (vertexSet b) m.unop.len :=
  congrArg ULift.down (z.2.trans (app_vertex b m z.1.2))

variable (Br) in
/-- The fibre over a vertex is the space of families with lifts. -/
theorem isIso_toFamilyLifts (b : Δ[0] ⟶ numbersSpace.{w}.X) :
    IsIso (toFamilyLifts (toSource b (coveringSpace.sheets Br).hom) (sheets_toSource Br b)) := by
  have sq := isPullback b (coveringSpace.sheets Br).hom
  refine ⟨sq.lift (ofFamilyLifts Br _) (SSet.stdSimplex.isTerminalObj₀.from _) ?_,
    sq.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _), ?_⟩
  · ext m x
    exact (app_vertex b m _).symm
  · rw [Category.assoc, sq.lift_fst, toFamilyLifts_comp, Category.id_comp]
  · exact (comp_toFamilyLifts _ _ _ (sq.lift_fst _ _ _) _).trans toFamilyLifts_ofFamilyLifts

end FurtherProofs.MultifusionClassification
