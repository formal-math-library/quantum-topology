/-
Excisive presheaves with Kan fibrations as restrictions.
-/
import Canon.Bridge.Proofs.HigherCat.DeloopDense.Level
import Canon.Bridge.Proofs.HigherCat.RestrictionTower.Extension
import Canon.Lemmas.CobordismProgram.Excision.HomotopyPullbackGap
import Canon.Published2.HomotopySheaf
import Canon.TangleGeneral.Labels.Proofs.Descent

/-!
# Excisive presheaves

`TangleGeneral.Labels.IsExcisive F` asks that the presheaf `F` of simplicial sets sends two open
sets to a fibre product and an increasing sequence to a limit, up to weak equivalence.  The official
`Published2.HomotopySheaf.IsExcisive` has the homotopy fibre product and the homotopy limit.  The
first notion is the special case of the second where the values are Kan complexes and the
restrictions are Kan fibrations.

## Main results

* `Published2.Links.HomotopySheaf.isHomotopyLimit_iff_of_tower`: a cone over a tower of Kan
  fibrations is a homotopy limit when its map to the limit is a weak equivalence.
* `Published2.Links.HomotopySheaf.isExcisive_iff`: the comparison.
-/

open CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory HomotopicalAlgebra
open SSet.modelCategoryQuillen HigherCat HigherCat.Bridge

namespace Published2.Links.HomotopySheaf

/-- The limit of a tower of Kan fibrations of Kan complexes is a Kan complex. -/
theorem kanComplex_of_tower {Y : ℕᵒᵖ ⥤ SSet.{0}} (hY : ∀ m, SSet.KanComplex (Y.obj m))
    (hp : ∀ m : ℕ, Fibration (Y.map (homOfLE (Nat.le_succ m)).op)) {c : Cone Y} (hc : IsLimit c) :
    SSet.KanComplex c.pt := by
  have := Canon.mapSpace.isIso_coneMap hc
  have : SSet.KanComplex (Canon.mapSpace (𝟙_ (ℕᵒᵖ ⥤ SSet.{0})) Y) :=
    Canon.mapSpace.kanComplex (Canon.isInjectivelyFibrant_of_fibrations hY hp)
  exact kanComplex_of_isIso (Canon.mapSpace.coneMap c)

/-- **Towers of Kan fibrations.**  A cone is a homotopy limit exactly when its map to the limit is a
weak equivalence. -/
theorem isHomotopyLimit_iff_of_tower {Y : ℕᵒᵖ ⥤ SSet.{0}} (hY : ∀ m, SSet.KanComplex (Y.obj m))
    (hp : ∀ m : ℕ, Fibration (Y.map (homOfLE (Nat.le_succ m)).op)) {c : Cone Y} (hc : IsLimit c)
    (s : Cone Y) : HomotopyLimit.IsHomotopyLimit s ↔ IsWeakEquivalence (hc.lift s) := by
  have := kanComplex_of_tower hY hp hc
  have h : IsWeakEquivalence
      (constToCoherentNat c.pt ≫ coherentNat.postcomp (𝟙_ (ℕᵒᵖ ⥤ SSet.{0})) c.π) :=
    (isWeakEquivalence_constToCoherentNat _).comp (isWeakEquivalence_postcomp_cone hY hp hc c (by
      rw [hc.lift_self]
      exact isWeakEquivalence_id _))
  have e : constToCoherentNat s.pt ≫ coherentNat.postcomp (𝟙_ (ℕᵒᵖ ⥤ SSet.{0})) s.π =
      hc.lift s ≫ constToCoherentNat c.pt ≫ coherentNat.postcomp (𝟙_ (ℕᵒᵖ ⥤ SSet.{0})) c.π := by
    have hs : s.π = (Functor.const ℕᵒᵖ).map (hc.lift s) ≫ c.π :=
      NatTrans.ext (funext fun j => (hc.fac s j).symm)
    rw [hs, coherentNat.postcomp_comp, ← Category.assoc, constToCoherentNat_naturality,
      Category.assoc]
  have h' : HomotopyLimit.IsHomotopyLimit s ↔ IsWeakEquivalence
      (constToCoherentNat s.pt ≫ coherentNat.postcomp (𝟙_ (ℕᵒᵖ ⥤ SSet.{0})) s.π) := by
    refine ⟨fun ⟨Y', w, hY', hw, h⟩ => ?_, fun h => ⟨Y, 𝟙 Y, hY, fun _ => isWeakEquivalence_id _,
      by rwa [Category.comp_id]⟩⟩
    refine (isWeakEquivalence_postcomp _ hw hY hY').of_comp_right ?_
    rwa [Category.assoc, ← coherentNat.postcomp_comp]
  rw [h', e]
  exact ⟨fun i => h.of_comp_right i, fun i => i.comp h⟩

variable {X : Type} [TopologicalSpace X] {F : (Opens X)ᵒᵖ ⥤ SSet.{0}}

/-- **Excisive presheaves agree**: those of the proofs are the excisive presheaves whose values are
Kan complexes and whose restrictions are Kan fibrations. -/
theorem isExcisive_iff : TangleGeneral.Labels.IsExcisive F ↔
    (∀ U, SSet.KanComplex (F.obj (op U))) ∧
      (∀ {U V : Opens X} (h : U ≤ V), Fibration (F.map (homOfLE h).op)) ∧
      HomotopySheaf.IsExcisive F := by
  have key (hK : ∀ U, SSet.KanComplex (F.obj (op U)))
      (hF : ∀ {U V : Opens X} (h : U ≤ V), Fibration (F.map (homOfLE h).op)) :
      ((∀ U V, IsWeakEquivalence (TangleGeneral.Labels.restrictionPair F U V)) ∧
        ∀ {U : ℕ → Opens X} (hU : Monotone U),
          IsWeakEquivalence (TangleGeneral.Labels.restrictionLimit F hU)) ↔
        HomotopySheaf.IsExcisive F := by
    have h1 (U V : Opens X) :
        IsHomotopyPullback (F.map (homOfLE (le_sup_left : U ≤ U ⊔ V)).op)
          (F.map (homOfLE (le_sup_right : V ≤ U ⊔ V)).op)
          (F.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op)
          (F.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op) ↔
        IsWeakEquivalence (TangleGeneral.Labels.restrictionPair F U V) := by
      have := hK U
      have := hK V
      have := hK (U ⊓ V)
      have := hF (inf_le_left : U ⊓ V ≤ U)
      exact CobordismProgram.isHomotopyPullback_iff_pullbackLift _
    have h2 (U : ℕ →o Opens X) := isHomotopyLimit_iff_of_tower (fun m => hK _)
      (fun m => hF (U.monotone (Nat.le_succ m)))
      (limit.isLimit ((TangleGeneral.Labels.openSequence U.monotone).op ⋙ F))
      (TangleGeneral.Labels.restrictionCone F U.monotone)
    exact ⟨fun h => ⟨fun U V => (h1 U V).2 (h.1 U V), fun U => (h2 U).2 (h.2 U.monotone)⟩,
      fun h => ⟨fun U V => (h1 U V).1 (h.1 U V), fun {U} hU => (h2 ⟨U, hU⟩).1 (h.2 ⟨U, hU⟩)⟩⟩
  exact ⟨fun h => ⟨h.1, h.2, (key h.1 h.2).1 ⟨h.3, h.4⟩⟩, fun ⟨hK, hF, h⟩ =>
    ⟨hK, hF, ((key hK hF).2 h).1, ((key hK hF).2 h).2⟩⟩

end Published2.Links.HomotopySheaf
