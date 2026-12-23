/-
The contexts are the numbered coverings with lifts.
-/
import Canon.CobordismProgram.Descent.Proofs.Fibrewise
import Canon.HigherCat.EquivariantWeakEquivalence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Coverings.Proofs.Fibration
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Coverings.Proofs.Sharp
import Canon.Lemmas.FurtherProofs.MultifusionClassification.WittPaths

/-!
# Contexts are coverings with lifts

The nerve of the contexts and the space of coverings with lifts are sharp over the nerve of the
groupoid of finite sets. Over a set `S` the fibre of the contexts is the nerve of the contexts on
`S`, which are the families of elements of `S` in a completion with lifts, as groupoid objects are
effective.

## Main results

* `isWeakEquivalence_toCoveringSpace`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherFusion Limits
  HomotopicalAlgebra CobordismProgram.Descent
open scoped SSet.modelCategoryQuillen
open SSet (baseChange.complex baseChange.map)

namespace FurtherProofs.MultifusionClassification

namespace Context

variable {k : Type u} [Field k] {I : Type*} [Category* I] {S : Numbers}

variable (k S) in
/-- Contexts on a fixed set. -/
def ofSet : WittContext.{u, u} k S.last ⥤ Context k where
  obj X := ⟨S, X⟩
  map f := ⟨𝟙 S, f⟩

/-- A family of contexts on one set. -/
def onSet (c : I ⥤ Context k) (h : c ⋙ numbers = (Functor.const _).obj S) :
    I ⥤ WittContext.{u, u} k S.last :=
  restrict c
    { toFun := fun i => Equiv.toFun ((eqToHom h.symm).app i)
      map_comp := fun f => congrArg Equiv.toFun ((eqToHom h.symm).naturality f).symm }

theorem onSet_congr {c c' : I ⥤ Context k} (e : c = c')
    (h : c ⋙ numbers = (Functor.const _).obj S) (h' : c' ⋙ numbers = (Functor.const _).obj S) :
    onSet c h = onSet c' h' := by
  subst e
  rfl

variable (x : I ⥤ WittContext.{u, u} k S.last)

theorem onSet_ofSet : onSet (x ⋙ ofSet k S) rfl = x :=
  CategoryTheory.Functor.ext (F := onSet (x ⋙ ofSet k S) rfl) (fun _ => rfl) fun i j f => by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact Category.comp_id _

theorem renumber_eqToHom (c : I ⥤ Context k) {s : I ⥤ Numbers} (h : s = c ⋙ numbers) :
    renumber c (eqToHom h) = c := by
  subst h
  exact renumber_id c

theorem onSet_comp_ofSet (c : I ⥤ Context k) (h : c ⋙ numbers = (Functor.const _).obj S) :
    onSet c h ⋙ ofSet k S = c :=
  renumber_eqToHom c h.symm

/-- The contexts on a set as the fibre of all contexts. -/
def toFibre (b : Δ[0] ⟶ numbersSpace.{u + 1}.X) :
    (contextNerve k).obj (op ⟨(vertexSet b).last⟩) ⟶ baseChange.complex b (numbersNerve k) where
  app m := ↾fun x => ⟨(x ⋙ ofSet k (vertexSet b),
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.isTerminalZero.from _)),
      (app_vertex b m _).symm⟩
  naturality m m' θ := by
    ext x
    exact Subtype.ext (Prod.ext rfl (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)))

theorem isWeakEquivalence_toFibre (b : Δ[0] ⟶ numbersSpace.{u + 1}.X) :
    IsWeakEquivalence (toFibre (k := k) b) := by
  refine isWeakEquivalence_of_bijective _ fun m => ⟨?_, fun z => ?_⟩
  · intro (x : ComposableArrows (WittContext.{u, u} k (vertexSet b).last) m.unop.len)
      (y : ComposableArrows (WittContext.{u, u} k (vertexSet b).last) m.unop.len) h
    have e : x ⋙ ofSet k (vertexSet b) = y ⋙ ofSet k (vertexSet b) := congrArg (fun z => z.1.1) h
    exact (onSet_ofSet x).symm.trans ((onSet_congr e rfl rfl).trans (onSet_ofSet y))
  · have h : z.1.1 ⋙ numbers = (Functor.const _).obj (vertexSet b) :=
      congrArg ULift.down (z.2.trans (app_vertex b m z.1.2))
    exact ⟨onSet z.1.1 h, Subtype.ext (Prod.ext (onSet_comp_ofSet _ h)
      (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)))⟩

variable {B W : Superspace.{u + 1}} {v : wittVertices k ⟶ B} {w : witt k ⟶ W} {Br : B ⟶ W}
  (h : v ≫ Br = wittClass k ≫ w)

include h in
theorem toLifts_condition :
    v.hom ≫ Br.hom = FiniteSets.ofPoint (contextNerve k) ≫ toWitt k ≫ w.hom := by
  rw [← Category.assoc, ofPoint_toWitt]
  exact congrArg (fun f : wittVertices k ⟶ W => f.hom) h

open WittContext in
theorem restrict_ofSet {T : ℕ} (r : Marking (x ⋙ ofSet k S) T)
    (g : Fin (T + 1) → Fin (S.last + 1)) (h : ∀ i, r.toFun i = g) :
    restrict (x ⋙ ofSet k S) r = x ⋙ reindex g := by
  obtain ⟨f, hf⟩ := r
  obtain rfl : f = fun _ => g := funext h
  refine CategoryTheory.Functor.ext (F := restrict (x ⋙ ofSet k S) _) (fun _ => rfl) fun i j f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact Category.comp_id _

/-- On a fixed set of objects the map to coverings with lifts is the map to families with lifts. -/
theorem toFamilyLifts_toCoveringSpace (S : Numbers) :
    toFamilyLifts (nerveMap (ofSet k S) ≫ (toCoveringSpace v w h).hom) (fun _ _ => rfl) =
      FiniteSets.toLifts (A := contextNerve k) v.hom (toWitt k ≫ w.hom) Br.hom
        (toLifts_condition h) ⟨S.last⟩ := by
  refine pullback.hom_ext ((pullback.lift_fst _ _ _).trans (Eq.trans (congrArg _ ?_)
    (pullback.lift_fst _ _ _).symm)) ((pullback.lift_snd _ _ _).trans (Eq.trans (congrArg _ ?_)
      (pullback.lift_snd _ _ _).symm))
  · ext m ⟨⟨s⟩, x⟩
    exact congrArg (v.hom.app m) (restrict_ofSet x _ (fun _ => s) fun _ => rfl)
  · ext m ⟨⟨t⟩, x⟩
    exact congrArg (w.hom.app m) (restrict_ofSet x _ t fun _ => rfl)

end Context

open Context in
/-- The contexts are the coverings with lifts. -/
theorem isWeakEquivalence_toCoveringSpace {k : Type u} [Field k] {B W : Superspace.{u + 1}}
    [SSet.KanComplex B.X] [SSet.KanComplex W.X] {v : wittVertices k ⟶ B} {w : witt k ⟶ W}
    {Br : B ⟶ W} (h : v ≫ Br = wittClass k ≫ w) (hv : IsEquivariantWeakEquivalence v)
    (hw : IsEquivariantWeakEquivalence w) (hA : FiniteSets.GluesUpToHomotopy (contextNerve k)) :
    IsEquivariantWeakEquivalence (Context.toCoveringSpace v w h) := by
  have := fibration_sheets Br
  have hX : IsSharp ((toCoveringSpace v w h).hom ≫ (coveringSpace.sheets Br).hom) :=
    isSharp_numbersNerve k
  refine (isUniversal_of_fibrewise hX (isSharp_of_fibration _) fun b => ?_).isWeakEquivalence
  have := isIso_toFamilyLifts Br b
  refine (isWeakEquivalence_toFibre b).of_comp_left ((isWeakEquivalence_of_isIso
    (toFamilyLifts _ (sheets_toSource Br b))).of_comp_right ?_)
  exact (congrArg IsWeakEquivalence ((comp_toFamilyLifts _ _ (sheets_toSource Br b)
    (f' := nerveMap (ofSet k (vertexSet b)) ≫ (toCoveringSpace v w h).hom) rfl
      fun _ _ => rfl).trans (toFamilyLifts_toCoveringSpace h _))).mpr
        (FiniteSets.isWeakEquivalence_toLifts hA hv ((isWeakEquivalence_of_bijective _ fun _ =>
          Function.bijective_id).comp hw) _ _)

end FurtherProofs.MultifusionClassification
