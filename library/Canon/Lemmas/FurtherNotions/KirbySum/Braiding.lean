/-
The braiding of the category of relative 2-handlebodies.
-/
import Canon.Lemmas.FurtherNotions.KirbyAssembly.HandlebodyValue
import Canon.Lemmas.FurtherNotions.KirbyAssembly.StandardValue
import Canon.Lemmas.FurtherNotions.KirbyPair.PairValue
import Canon.Lemmas.FurtherNotions.KirbySlide.SlideInvariance
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.StandardUnique

/-!
# The braiding

The 2-handles of a relative 2-handlebody without 1-handles run along a framed tangle in which the
bundle of the first `2 s` strands passes over the bundle of the last `2 t`.  Then its value is the
braiding of the category of relative 2-handlebodies.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.exists_isBuiltFrom_braiding`: such handlebodies exist.
* `FurtherNotions.RelativeHandlebody.Handlebody.IsBuiltFrom.hasVal_braiding`: their value.
-/

open CategoryTheory MonoidalCategory Kirby Kirby.KirbyTangleCat TangleB
open FurtherNotions.KirbyHandles FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement

noncomputable section

namespace FurtherNotions

variable {s t a c : ℕ}

namespace KirbyHandles.NormalForm

/-- The crossing of the first `2 s` strands over the last `2 t`. -/
def pairsCrossing (s t : ℕ) : Undotted.bundle (2 * (s + t)) ⟶ Undotted.bundle (2 * (t + s)) :=
  eqToHom (congrArg Undotted.bundle (Nat.mul_add 2 s t)) ≫
    (β_ (Undotted.bundle (2 * s)) (Undotted.bundle (2 * t))).hom ≫
      eqToHom (congrArg Undotted.bundle (Nat.mul_add 2 t s)).symm

/-- The crossing of the two bundles, as a Kirby tangle, is the braiding of the category of
relative 2-handlebodies. -/
theorem toHom_pairsCrossing (s t : ℕ) :
    toHom (.ofHom (pairsCrossing s t)) = braidClass s t := by
  have h : Undotted.toKirby.map (pairsCrossing s t) = braidClass s t := by
    rw [pairsCrossing, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    rfl
  exact (Category.id_comp _).trans h

end KirbyHandles.NormalForm

namespace RelativeHandlebody.Handlebody

attribute [local instance] KirbyValue.rightRigidCategory

variable {v w : List Bool}

/-- The crossings of bundles of framed strands are drawn by those of undotted strands. -/
theorem draws_pairsCrossing (hv : v.length = 2 * s) (hw : w.length = 2 * t) {S : FramedTangleB a c}
    (hS : FT.IsMember (β_ (FT.of v) (FT.of w)).hom S) :
    Undotted.Draws (NormalForm.pairsCrossing s t) S := by
  have h := Undotted.DrawsClass.braiding_hom v w
  rw [hv, hw] at h
  have key : ∀ {A A' B B' : Undotted} (hA : A' = A) (hB : B = B') {T : A ⟶ B},
      Undotted.Draws T S → Undotted.Draws (eqToHom hA ≫ T ≫ eqToHom hB) S := by
    rintro A _ B _ rfl rfl T hT
    simpa using hT
  exact key _ _ (h.draws hS)

/-- There are relative 2-handlebodies built from a crossing of two bundles of strands. -/
theorem exists_isBuiltFrom_braiding (hv : v.length = 2 * s) (hw : w.length = 2 * t) :
    ∃ (a c : ℕ) (S : FramedTangleB a c) (W : Handlebody (s + t) (t + s)),
      FT.IsMember (β_ (FT.of v) (FT.of w)).hom S ∧ W.IsBuiltFrom 0 (fun _ => 0) S := by
  obtain ⟨W, ⟨a, c, S, hS, hW⟩, -⟩ :=
    NormalForm.exists_realises_hasVal (.ofHom (NormalForm.pairsCrossing s t))
  obtain ⟨a', c', S', hS'⟩ := FramedHom.exists_isClassOf (β_ (FT.of v) (FT.of w)).hom
  have hd := draws_pairsCrossing hv hw hS'
  obtain ⟨rfl, rfl⟩ := hS.components hd
  obtain ⟨σ, τ, h⟩ := hS.exists_reverse hd
  obtain ⟨W', -, hW'⟩ := hW.exists_reverse σ τ
  exact ⟨a, c, _, W', FramedHom.IsClassOf.of_freeEndIsotopic hS' h.symm, hW'⟩

/-- **The braiding**: the value of the relative 2-handlebodies built from a crossing of two bundles
of strands. -/
theorem IsBuiltFrom.hasVal_braiding (hv : v.length = 2 * s) (hw : w.length = 2 * t)
    {S : FramedTangleB a c} (hS : FT.IsMember (β_ (FT.of v) (FT.of w)).hom S)
    {W : Handlebody (s + t) (t + s)} (hW : W.IsBuiltFrom 0 (fun _ => 0) S) :
    W.HasVal ((linear kirbyRings _).of (idClass (s + t) ≫ braidClass s t)) := by
  have hx : NormalForm.Realises (.ofHom (NormalForm.pairsCrossing s t)) W :=
    ⟨a, c, S, draws_pairsCrossing hv hw hS, hW⟩
  obtain ⟨W', hW', h⟩ := NormalForm.exists_realises_hasVal (.ofHom (NormalForm.pairsCrossing s t))
  rw [NormalForm.toHom_pairsCrossing, ← idClass_comp_braidClass, ← Category.assoc,
    idClass_comp_idClass] at h
  exact ((hx.twoEquivalent hW').hasVal_iff (fun W => W.existsUnique_hasVal) (·.hasVal) (·.hasVal)
    _).2 h

end RelativeHandlebody.Handlebody

end FurtherNotions

end
