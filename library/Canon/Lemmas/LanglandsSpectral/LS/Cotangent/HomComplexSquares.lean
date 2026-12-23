import Canon.CategoryTheory.Enriched.ChainComplexDG
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.ArrowFamilies
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeloopedSquares
import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# Morphisms out of a complex into exact squares

Composition with a chain map is composition in each component.  Into an exact square the morphism
complexes form a pullback, surjective in positive degrees when the source consists of projective
modules and vanishes below degree minus one.

## Main results

* `LanglandsSpectral.existsUnique_postCycle_of_exactSquare`.
* `LanglandsSpectral.surjective_postCycle_of_exactSquare`.
-/

noncomputable section

universe u

open CategoryTheory Limits CategoryTheory.EnrichedDGCategory CochainComplex.HomComplex

namespace LanglandsSpectral

variable {R : Type u} [CommRing R] {L E E' : ChainComplex (ModuleCat.{u} R) ℤ}

/-- A morphism of a degree, as a cochain. -/
abbrev asCochain {m : ℤ} (x : (hom (k := ℤ) L E).X m) :
    Cochain (reindexUp (ModuleCat.{u} R) L) (reindexUp (ModuleCat.{u} R) E) (-m) :=
  x

/-- **Composition with a chain map is composition in each component.** -/
theorem postCycle_chainMapCycles_v (φ : E ⟶ E') (m : ℤ) (x : (hom (k := ℤ) L E).X m) (p q : ℤ)
    (hpq : p + -m = q) :
    (asCochain (((postCycle L ((chainMapCycles (ModuleCat.{u} R)).map φ)).f m).hom x)).v p q hpq =
      (asCochain x).v p q hpq ≫ φ.f (-q) := by
  have h : asCochain (((postCycle L ((chainMapCycles (ModuleCat.{u} R)).map φ)).f m).hom x) =
      (asCochain x).comp (Cochain.ofHom
        ((ChainComplex.cochainComplexEquivalence (ModuleCat.{u} R)).functor.map φ))
        (add_zero (-m)) := rfl
  refine (Cochain.congr_v h p q hpq).trans ((Cochain.comp_zero_cochain_v
    (asCochain x) _ p q hpq).trans ?_)
  exact congrArg ((asCochain x).v p q hpq ≫ ·) (Cochain.ofHom_v _ q)

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}
  {L : ChainComplex (ModuleCat.{u} K) ℤ}
  {S : WithInitial WalkingCospan ⥤ ChainComplex (ModuleCat.{u} K) ℤ}

/-- **The morphisms into an exact square form a pullback.** -/
theorem existsUnique_postCycle_of_exactSquare (hS : IsExactComplexSquare S) (m : ℤ)
    (x : (hom (k := ℤ) L (S.obj (WithInitial.incl.obj WalkingCospan.left))).X m)
    (y : (hom (k := ℤ) L (S.obj (WithInitial.incl.obj WalkingCospan.right))).X m)
    (h : ((postCycle L ((chainMapCycles _).map
        (S.map (WithInitial.incl.map WalkingCospan.Hom.inl)))).f m).hom x =
      ((postCycle L ((chainMapCycles _).map
        (S.map (WithInitial.incl.map WalkingCospan.Hom.inr)))).f m).hom y) :
    ∃! z : (hom (k := ℤ) L (S.obj WithInitial.star)).X m,
      ((postCycle L ((chainMapCycles _).map
          (S.map (WithInitial.homTo WalkingCospan.left)))).f m).hom z = x ∧
        ((postCycle L ((chainMapCycles _).map
          (S.map (WithInitial.homTo WalkingCospan.right)))).f m).hom z = y := by
  have sq := fun n : ℤ => isPullback_of_existsUnique
    (congrArg (fun φ => HomologicalComplex.Hom.f φ n) complexSquare_comm) (hS.existsUnique n)
  have hv : ∀ p q (hpq : p + -m = q), (asCochain x).v p q hpq ≫
      (S.map (WithInitial.incl.map WalkingCospan.Hom.inl)).f (-q) = (asCochain y).v p q hpq ≫
        (S.map (WithInitial.incl.map WalkingCospan.Hom.inr)).f (-q) := fun p q hpq => by
    rw [← postCycle_chainMapCycles_v, ← postCycle_chainMapCycles_v]
    exact Cochain.congr_v h p q hpq
  refine ⟨Cochain.mk fun p q hpq => (sq (-q)).lift _ _ (hv p q hpq), ⟨?_, ?_⟩, fun z hz => ?_⟩
  · refine Cochain.ext _ _ fun p q hpq => ?_
    refine (postCycle_chainMapCycles_v _ m _ p q hpq).trans ?_
    exact (sq (-q)).lift_fst _ _ (hv p q hpq)
  · refine Cochain.ext _ _ fun p q hpq => ?_
    refine (postCycle_chainMapCycles_v _ m _ p q hpq).trans ?_
    exact (sq (-q)).lift_snd _ _ (hv p q hpq)
  · refine Cochain.ext _ _ fun p q hpq => (sq (-q)).hom_ext ?_ ?_
    · refine Eq.trans ?_ ((sq (-q)).lift_fst _ _ (hv p q hpq)).symm
      exact (postCycle_chainMapCycles_v _ m z p q hpq).symm.trans (Cochain.congr_v hz.1 p q hpq)
    · refine Eq.trans ?_ ((sq (-q)).lift_snd _ _ (hv p q hpq)).symm
      exact (postCycle_chainMapCycles_v _ m z p q hpq).symm.trans (Cochain.congr_v hz.2 p q hpq)

/-- **The morphisms into the left edge of an exact square lift in positive degrees.** -/
theorem surjective_postCycle_of_exactSquare (hS : IsExactComplexSquare S)
    (hproj : ∀ i, Projective (L.X i)) (hL : ∀ i < -1, IsZero (L.X i)) (m : ℕ) :
    Function.Surjective ((postCycle L ((chainMapCycles _).map
      (S.map (WithInitial.incl.map WalkingCospan.Hom.inl)))).f ((m + 1 : ℕ) : ℤ)).hom := by
  intro y
  have key : ∀ p q (hpq : p + -((m + 1 : ℕ) : ℤ) = q), ∃ c : L.X (-p) ⟶
      (S.obj (WithInitial.incl.obj WalkingCospan.left)).X (-q),
      c ≫ (S.map (WithInitial.incl.map WalkingCospan.Hom.inl)).f (-q) =
        (asCochain y).v p q hpq := by
    intro p q hpq
    rcases lt_or_ge (-p) (-1) with hp | hp
    · exact ⟨0, (hL _ hp).eq_of_src _ _⟩
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, -q = (n : ℤ) := ⟨(-q).toNat, by omega⟩
      have : Epi ((S.map (WithInitial.incl.map WalkingCospan.Hom.inl)).f (-q)) := by
        rw [ModuleCat.epi_iff_surjective, hn]
        exact hS.surjective n
      have hP := hproj (-p)
      let t : L.X (-p) ⟶ (S.obj (WithInitial.incl.obj WalkingCospan.one)).X (-q) :=
        (asCochain y).v p q hpq
      exact ⟨Projective.factorThru t _, Projective.factorThru_comp t _⟩
  choose c hc using key
  refine ⟨Cochain.mk c, Cochain.ext _ _ fun p q hpq => ?_⟩
  exact (postCycle_chainMapCycles_v _ _ _ p q hpq).trans (hc p q hpq)

end LanglandsSpectral

end
