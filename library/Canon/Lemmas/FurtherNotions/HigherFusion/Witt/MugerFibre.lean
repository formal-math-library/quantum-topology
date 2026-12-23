import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.ContextsOver
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.GrothendieckFibre
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.SharpDiagonal

/-!
# The Witt space is the fibre of the Müger centre

The strings of Witt equivalences over all symmetric multifusion categories form a space, a model of
the 4-groupoid of objects of the Morita 4-category of braided multifusion categories.  Its map to
the 2-groupoid of symmetric multifusion categories is the Müger centre.  The homotopy fibre at super
vector spaces is the Witt space.

## Main definitions

* `FurtherNotions.MugerFibre.moritaSpace k`: the space of all braided multifusion categories with their
  Witt equivalences.
* `FurtherNotions.MugerFibre.mugerCentre k`: the Müger centre.

## Main results

* `FurtherNotions.MugerFibre.isHomotopyPullback_witt`: `Witt(sVect)` is the homotopy fibre of the Müger
  centre at `sVect`.
-/

open CategoryTheory Opposite Limits Simplicial HigherFusion HigherCat TensorCat Published2.SharpMap
open FurtherProofs.MultifusionClassification
open CobordismProgram.Bisimplicial (diag)

namespace FurtherNotions.MugerFibre

variable (k : Type 1) [Field k]

/-- The contexts over all symmetric multifusion categories. -/
def contexts (n : ℕ) : (SymmetricMultifusion k)ᵒᵖ ⥤ Cat.{1, 2} where
  obj A := .of (ContextOver.{1, 1, 1, 1} k A.unop.carrier n)
  map f := (restrictContexts f.unop.functor n).toCatHom
  map_id _ := congrArg Functor.toCatHom (restrictContexts_id n)
  map_comp f g := congrArg Functor.toCatHom
    (restrictContexts_comp g.unop.functor f.unop.functor n)

/-- Restriction along a map of sets of objects. -/
def reindexContexts {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) : contexts k n ⟶ contexts k m where
  app A := (reindexOver k A.unop.carrier f).toCatHom

/-- Restriction along the identity. -/
theorem reindexContexts_id (n : ℕ) : reindexContexts k (id : Fin (n + 1) → _) = 𝟙 _ := rfl

/-- Restriction along a composite. -/
theorem reindexContexts_comp {l m n : ℕ} (f : Fin (l + 1) → Fin (m + 1))
    (g : Fin (m + 1) → Fin (n + 1)) :
    reindexContexts k (g ∘ f) = reindexContexts k g ≫ reindexContexts k f := rfl

/-- The spaces of strings of Witt equivalences over all symmetric multifusion categories. -/
def moritaNerve : SimplexCategoryᵒᵖ ⥤ SSet.{2} where
  obj n := nerve (Grothendieck (contexts k n.unop.len))
  map φ := nerveMap (Grothendieck.map (reindexContexts k φ.unop.toOrderHom))
  map_id n := nerveMap_map_id (reindexContexts_id k n.unop.len)
  map_comp φ ψ := nerveMap_map_comp (reindexContexts_comp k ψ.unop.toOrderHom φ.unop.toOrderHom)

/-- The realisation of these spaces: its points are the braided multifusion categories with an
identification of their Müger centre, its paths come from their Witt equivalences. -/
abbrev moritaSpace : SSet.{2} := diag.obj (moritaNerve k)

/-- The Müger centre of the braided categories of a context. -/
def mugerCentreMap : moritaNerve k ⟶ (Functor.const _).obj (nerve (SymmetricMultifusion k)ᵒᵖ) where
  app n := nerveMap (Grothendieck.forget (contexts k n.unop.len))

/-- The Müger centre of the braided categories of a string of Witt equivalences. -/
abbrev mugerCentre : moritaSpace k ⟶ nerve (SymmetricMultifusion k)ᵒᵖ :=
  diagTo (mugerCentreMap k)

/-- The Müger centre is sharp: its fibres are homotopy fibres. -/
theorem isSharp_mugerCentre : IsSharp (mugerCentre k) :=
  isSharp_diagTo fun n => isSharp_nerveMap_forget.{1, 1, 2} (contexts k n.unop.len) fun _ _ f =>
    isWeakEquivalence_restrictContexts f.unop.functor n.unop.len

/-- The strings of Witt equivalences over super vector spaces. -/
noncomputable def wittToMorita : (witt k).X ⟶ moritaSpace k where
  app n := ↾fun x : ComposableArrows (WittContext.{1, 1} k n.unop.len) n.unop.len =>
    (x ⋙ Grothendieck.ι (contexts k n.unop.len) (op (superVec k)) :
      ComposableArrows (Grothendieck (contexts k n.unop.len)) n.unop.len)
  naturality n m φ := by
    ext x
    exact congrArg (fun F : WittContext k n.unop.len ⥤ Grothendieck (contexts k m.unop.len) =>
      (φ.unop.toOrderHom.monotone.functor ⋙ (x : Fin (n.unop.len + 1) ⥤ _) ⋙ F :
        ComposableArrows (Grothendieck (contexts k m.unop.len)) m.unop.len))
      (ι_comp_map (reindexContexts k φ.unop.toOrderHom) (op (superVec k))).symm

/-- The point of an object in the nerve of a category. -/
def objectPoint {C : Type 2} [Category.{1} C] (c : C) : (Δ[0] : SSet.{2}) ⟶ nerve C :=
  SSet.const (ComposableArrows.mk₀ c)

/-- Its simplices are constant. -/
theorem objectPoint_app {C : Type 2} [Category.{1} C] (c : C) (n : SimplexCategoryᵒᵖ)
    (s : (Δ[0] : SSet.{2}).obj n) :
    (objectPoint c).app n s = (Functor.const (Fin (n.unop.len + 1))).obj c :=
  Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- The Witt space is the fibre of the Müger centre at super vector spaces. -/
theorem isPullback_witt : IsPullback (SSet.stdSimplex.isTerminalObj₀.from (witt k).X)
    (wittToMorita k) (objectPoint (op (superVec k))) (mugerCentre k) := by
  refine IsPullback.of_forall_isPullback_app fun n => ?_
  rw [Types.isPullback_iff]
  refine ⟨?_, fun x y h => comp_ι_injective (F := contexts k n.unop.len) (c := op (superVec k)) h.2,
    fun x y h => ?_⟩
  · ext x
    refine (objectPoint_app (op (superVec k)) n
      ((SSet.stdSimplex.isTerminalObj₀.from (witt k).X).app n x)).trans ?_
    exact Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl
  · obtain ⟨z, hz⟩ := exists_comp_ι_eq (F := contexts k n.unop.len) (c := op (superVec k)) (x := y)
      (h.symm.trans (objectPoint_app _ n x))
    exact ⟨z, SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _), hz⟩

/-- **The Witt space is the homotopy fibre of the Müger centre** at super vector spaces. -/
theorem isHomotopyPullback_witt :
    IsHomotopyPullback (SSet.stdSimplex.isTerminalObj₀.from (witt k).X) (wittToMorita k)
      (objectPoint (op (superVec k))) (mugerCentre k) :=
  AdditionalLemmas.PBordSegal.isHomotopyPullback_of_isSharp (isSharp_mugerCentre k) (isPullback_witt k)

end FurtherNotions.MugerFibre
