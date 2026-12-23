/-
The strips of multiplicity zero of a joining as an isomorphism of hat complexes.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.Proofs.ContinuationMap
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Invariant.Proofs.Relation
import Canon.Lemmas.FloerAnalysis.Flavours.HatLevel
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.RegularLevels
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.LevelEquivalence

/-!
# Strips of multiplicity zero

On an admissible diagram with one basepoint the strips of multiplicity zero of a joining of two
paths are an isomorphism of the hat complexes of the paths that keeps the relative degree.

## Main definitions

* `FurtherProofs.FloerNaturality.IsHatIso`: isomorphisms of hat complexes that keep the degree.
* `FurtherProofs.FloerNaturality.hatStrips`: the strips of multiplicity zero.

## Main results

* `FurtherProofs.FloerNaturality.isHatIso_hatStrips`: the strips of a joining.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerTheory.AbsoluteGrading (hasDegreeDifference_of_class)
open FloerAnalysis.FlavourLevels (PlusPath hatLevelEquiv levelMap_hatLevelEquiv)
open scoped Manifold ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {E : PointedDiagram}

/-- An isomorphism of the hat complexes of two paths that keeps the relative degree. -/
structure IsHatIso (E : PointedDiagram) (J J' : PlusPath E)
    (Φ : (E.Generator →₀ ZMod 2) →ₗ[ZMod 2] (E.Generator →₀ ZMod 2)) : Prop where
  /-- It is bijective. -/
  bijective : Bijective Φ
  /-- It commutes with the differentials. -/
  comm : ∀ v, Φ (E.hatDifferential J v) = E.hatDifferential J' (Φ v)
  /-- It keeps the relative degree. -/
  degree : ∀ x y, Φ (Finsupp.single x 1) y ≠ 0 → E.HasDegreeDifference x y 0

/-- The strips of multiplicity zero of the paths `S t`. -/
def hatStrips (m : Fin E.k) (S : ℝ → PlusPath E) :
    (E.Generator →₀ ZMod 2) →ₗ[ZMod 2] (E.Generator →₀ ZMod 2) :=
  have := E.finite_generator
  Finsupp.linearCombination (ZMod 2) fun x => Finsupp.equivFunOnFinite.symm fun y =>
    continuationCount (range ∘ E.lower) (range ∘ E.upper) (E.w m) (fun s t => S t s) x.1 y.1 0

theorem hatStrips_single_apply (m : Fin E.k) (S : ℝ → PlusPath E) (x y : E.Generator) :
    hatStrips m S (Finsupp.single x 1) y = continuationCount (range ∘ E.lower) (range ∘ E.upper)
      (E.w m) (fun s t => S t s) x.1 y.1 0 := by
  have := E.finite_generator
  rw [hatStrips, Finsupp.linearCombination_single, one_smul,
    Finsupp.equivFunOnFinite_symm_apply_apply]

/-- **The strips of a joining** are an isomorphism of hat complexes. -/
theorem isHatIso_hatStrips {A : AnalyticData E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {J J' : PlusPath E}
    {S : ℝ → PlusPath E} {T : ℝ} (hk : E.k = 1) (hE : E.IsAdmissible) (m : Fin E.k) (hp : 2 < p)
    (hp' : p ≠ ⊤) (H : IsLowRegularJoining A p univ S J J' T) :
    IsHatIso E J J' (hatStrips m S) := by
  have : Subsingleton (Fin E.k) := by rw [hk]; infer_instance
  have := E.finite_generator
  obtain ⟨g, hg, hb, -⟩ := H.exists_bijective_inducesOnHomology hk m hp hp'
    (fun _ _ _ => iff_of_true trivial trivial) Flavour.hat
    (FlavourLevels.hasDomainAntichain_of_isAdmissible hE _)
    fun h => absurd (show (-1 : ℤ) = 0 from h) (by norm_num)
  set e := hatLevelEquiv (ZMod 2) (Equiv.Set.univ E.Generator)
  have hd : ∀ P v, levelDifferential (FlavourLevels.setCount E m P univ) Flavour.hat.levels (e v) =
      e (E.hatDifferential P v) := fun P =>
    levelMap_hatLevelEquiv (FlavourLevels.setCount_of_neg m P univ) _ _
      fun x y => MinusTriangle.levelCount_zero E.w m P x.1 y.1
  have hs : ∀ v, levelMap (stripCount E m (fun s t => S t s) univ) Flavour.hat.levels (e v) =
      e (hatStrips m S v) :=
    levelMap_hatLevelEquiv (fun x y n hn => (continuationCount_eq_pointCount m S x.1 y.1 n).trans
      (H.pointCount_of_neg m y.1 hn)) _ _ fun x y => hatStrips_single_apply m S x.1 y.1
  refine ⟨?_, fun v => e.injective ?_, fun x y hne => ?_⟩
  · have h : hatStrips m S = e.symm ∘ levelMap (stripCount E m (fun s t => S t s) univ)
        Flavour.hat.levels ∘ e := funext fun v => (e.symm_apply_eq.2 (hs v)).symm
    rw [h]
    exact e.symm.bijective.comp (hb.comp e.bijective)
  · exact (hs _).symm.trans ((congrArg _ (hd J v).symm).trans
      ((LinearMap.congr_fun hg.1 (e v)).trans ((congrArg _ (hs v)).trans (hd J' _))))
  · rw [hatStrips_single_apply] at hne
    obtain ⟨u, φ, hμ, hn, -⟩ := nonempty_of_ncard_ne_zero fun h0 => hne (by
      rw [continuationCount, h0, Nat.cast_zero])
    simpa using hasDegreeDifference_of_class hk m φ ((hμ 0).2 rfl) ((hn 0).2 rfl)

end FurtherProofs.FloerNaturality
