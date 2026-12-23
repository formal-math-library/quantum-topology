/-
The vanishing cycles with coefficients in a double cover of square roots.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.CochainModel
import Canon.Lemmas.FurtherTheory.LagrangianFloer.OddCone

/-!
# Vanishing cycles twisted by a double cover of square roots

An isomorphism of a double cover with the cover of the square roots of a function identifies the
two complexes of twisted vanishing cycles.
-/

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

open FarTopology.SkeinFloer (sqrtCover sqrtDeck logSqrtCover logSqrtDeck twistedNearbyComparison
  twistedVanishingCycles restrictedCochains)

variable (k : Type) [Field k] {U P : TopCat.{0}}

section

variable {f φ : U → ℂ} (i : P ⟶ U) {q : Over U} {τ : q ⟶ q} (u : q ⟶ sqrtCover φ)
  (hu : τ ≫ u = u ≫ sqrtDeck φ)

/-- A map to the double cover of square roots, on the pulled back covers. -/
def toLogSqrtCover : (logCover f).obj q ⟶ logSqrtCover f φ :=
  Over.homMk (TopCat.ofHom ⟨fun p => ⟨(q.hom p.1.1, (u.left p.1.1).1.2, p.1.2), by
    rw [(u.left p.1.1).2]; exact congrArg φ (ConcreteCategory.congr_hom (Over.w u) p.1.1), p.2⟩, by
      refine Continuous.subtype_mk ?_ _
      have : Continuous u.left := u.left.hom.continuous
      fun_prop⟩)

include hu in
theorem toLogSqrtCover_comm : (logCover f).map τ ≫ toLogSqrtCover (f := f) u =
    toLogSqrtCover u ≫ logSqrtDeck f φ := by
  ext p
  have h := ConcreteCategory.congr_hom (congrArg CommaMorphism.left hu) p.1.1
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ rfl))
  · exact ConcreteCategory.congr_hom (Over.w τ) p.1.1
  · exact congrArg (fun a : (sqrtCover φ).left => a.1.2) h

theorem toLogSqrtCover_projection : toLogSqrtCover (f := f) u ≫
    FarTopology.SkeinFloer.logProjection f φ = (logProjection f).app q ≫ u := by
  ext p
  exact Subtype.ext (Prod.ext (ConcreteCategory.congr_hom (Over.w u) p.1.1).symm rfl)

/-- The map from the vanishing cycles twisted by square roots to those of a cover which maps to
the cover of square roots. -/
def toOddVanishingCycles : CochainComplex.mappingCone (twistedNearbyComparison k f φ i) ⟶
    oddVanishingCycles k f i q τ :=
  oddConeMap (restrictedCochains k i)
    (FarTopology.SkeinFloer.logSqrtDeck_comp_logProjection f φ) ((logProjection f).naturality τ)
    u hu (toLogSqrtCover u) (toLogSqrtCover_comm u hu) (toLogSqrtCover_projection u)

/-- The pulled back cover of the cover of square roots. -/
def logSqrtIso : (logCover f).obj (sqrtCover φ) ≅ logSqrtCover f φ where
  hom := toLogSqrtCover (𝟙 _)
  inv := Over.homMk (TopCat.ofHom (X := (logSqrtCover f φ).left)
    (Y := ((logCover f).obj (sqrtCover φ)).left)
    ⟨fun p => ⟨(⟨(p.1.1, p.1.2.1), p.2.1⟩, p.1.2.2), p.2.2⟩,
      (((continuous_fst.comp continuous_subtype_val).prodMk ((continuous_fst.comp
        continuous_snd).comp continuous_subtype_val)).subtype_mk _).prodMk
          ((continuous_snd.comp continuous_snd).comp continuous_subtype_val) |>.subtype_mk _⟩)
  hom_inv_id := by ext p; rfl
  inv_hom_id := by ext p; rfl

theorem map_comp_logSqrtIso : (logCover f).map u ≫ logSqrtIso.hom = toLogSqrtCover (f := f) u := by
  ext p
  exact Subtype.ext (Prod.ext (ConcreteCategory.congr_hom (Over.w u) p.1.1) rfl)

theorem isIso_toOddVanishingCycles [IsIso u] : IsIso (toOddVanishingCycles k (f := f) i u hu) := by
  have : IsIso (toLogSqrtCover (f := f) u) := map_comp_logSqrtIso (f := f) u ▸ inferInstance
  exact isIso_oddConeMap (restrictedCochains k i) _ _ u hu (toLogSqrtCover u) _ _

/-- The vanishing cycles twisted by square roots are those of an isomorphic double cover. -/
def oddVanishingCyclesIso [IsIso u] :
    CochainComplex.mappingCone (twistedNearbyComparison k f φ i) ≅ oddVanishingCycles k f i q τ :=
  have := isIso_toOddVanishingCycles k (f := f) i u hu
  asIso (toOddVanishingCycles k i u hu)

/-- The shifted vanishing cycles twisted by square roots are those of an isomorphic double cover. -/
def twistedVanishingCyclesIso [IsIso u] (n : ℕ) :
    twistedVanishingCycles k f φ i n ≅ (oddVanishingCycles k f i q τ)⟦(n : ℤ) - 1⟧ :=
  (shiftFunctor _ ((n : ℤ) - 1)).mapIso (oddVanishingCyclesIso k i u hu)

end

end FurtherTheory.LagrangianFloer

end
