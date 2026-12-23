/-
The signed number of the rigid discs as one of discs with a time.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.PairEnds
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.SectionValues

/-!
# Rigid discs with a time

Let a set contain one translate of each rigid disc, which a function isolates that grows when the
disc is translated.  Then these discs have the signs of the rigid discs, and the signed numbers are
the same.

## Main results

* `SeidelSmith.cutSign_eq_diskSign`: the sign of a rigid disc.
* `SeidelSmith.cutCount_eq_signedCount`: the signed numbers.
-/

open scoped Manifold ContDiff ENNReal
open Metric HeegaardFloer FloerAnalysis Function
open EmbeddedKahler (rigidStrips)
open FloerAnalysis.Orientation (IsTamedPath FramedTori)

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {o : CoherentOrientation 𝒥 Tα Tβ} {F : FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y} {u : C(closedBall (0 : ℂ) 1, X)}
  {G : C(closedBall (0 : ℂ) 1, X) → Fin 1 → ℝ} (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed Tα)
  (hβ : IsClosed Tβ) (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
  (hF : F.ExtendsLocally) (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥)
include hp hp' hα hβ hT hJ hF h𝒥

/-- **The sign of a rigid disc** is that of a function that isolates it and grows when it is
translated. -/
theorem cutSign_eq_diskSign [T2Space X]
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ)
    (hreg : IsRegularOfIndex p Tα Tβ J (x : X) y u 1) {h : MeanCondition d X 1}
    (hh : h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) G u) {c : Fin 1 → ℝ}
    (hc : 0 < c 0) (hder : HasDerivAt (fun t => h.value (stripForm (translate t u))) c 0) :
    cutSign o J φ G u = o.diskSign J φ {w | IsTranslate u w} ∧ cutSign o J φ G u ≠ 0 := by
  obtain ⟨ε, hε, hs⟩ := exists_hasCutSign (o := o) hp hp' hα hβ hT hJ hF h𝒥 hu hreg hh
    (isRegularAt_of_translate hp hp' hT hJ ((mem_moduliSpace_iff hJ.1 x.2 y.2).1 hu).1 hreg hh.1
      hder hc.ne')
  rw [hs.cutSign_eq hp hp' hα hβ hT hJ hF hu hreg]
  refine ⟨(FloerAnalysis.Orientation.diskSign_eq o (HasFieldSign.hasDiskSign ⟨u, hu, rfl⟩
    (IsTranslate.refl u) hu (hs.hasFieldSign hp hp' hα hβ hT hJ hF hu hreg hh)
      fun r hr hmap hl => ?_)).symm, by rcases hε with rfl | rfl <;> decide⟩
  exact hc.trans_eq ((hasDerivAt_pi.1 (h.hasDerivAt_stripVelocity hT hJ hu hr hmap hl hh.1)
    0).unique (hasDerivAt_pi.1 hder 0)).symm

/-- **The signed number of the rigid discs** is that of the discs of a set that contains one
translate of each. -/
theorem cutCount_eq_signedCount [T2Space X]
    {P : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop} (hP : ∀ φ, P x y φ)
    [Finite (SignedOrbits o J P x y)] {S : Set C(closedBall (0 : ℂ) 1, X)}
    (hreg : ∀ φ, ∀ u ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ,
      IsRegularOfIndex p Tα Tβ J (x : X) y u 1 ∧ ∃ h : MeanCondition d X 1,
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) G u ∧ ∃ c : Fin 1 → ℝ,
          0 < c 0 ∧ HasDerivAt (fun t => h.value (stripForm (translate t u))) c 0)
    (hS : ∀ u, IsDiscBetween Tα Tβ J x y u → {v | IsTranslate u v} ∈ rigidStrips J Tα Tβ (x : X) y →
      ∃ t, translate t u ∈ S)
    (hSt : ∀ u ∈ S, ∀ t, translate t u ∈ S → translate t u = u) :
    cutCount o J G S x y = o.signedCount J x y (P x y) := by
  have key (t : SignedDiscs o J G S x y) : cutSign o J t.1.1 G t.1.2 =
      o.diskSign J t.1.1 {w | IsTranslate t.1.2 w} := by
    obtain ⟨h1, h, hh, c, hc, hder⟩ := hreg _ _ t.2.1
    exact (cutSign_eq_diskSign hp hp' hα hβ hT hJ hF h𝒥 t.2.1.2 h1 hh hc hder).1
  let e : SignedDiscs o J G S x y → SignedOrbits o J P x y := fun t =>
    ⟨(t.1.1, {w | IsTranslate t.1.2 w}), hP _, (key t).symm.trans_ne t.2.2⟩
  have he : Bijective e := by
    constructor
    · rintro ⟨⟨φ, u⟩, hu, hs⟩ ⟨⟨φ', v⟩, hv, hs'⟩ h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val h)
      have h3 : {w | IsTranslate u w} = {w | IsTranslate v w} := h2
      obtain ⟨t, rfl⟩ := GLUB.exists_translate_eq (h3.ge (IsTranslate.refl v))
      exact Subtype.ext (Prod.ext h1 (hSt u hu.1 t hv.1).symm)
    · rintro ⟨⟨φ, O⟩, hφ, hs⟩
      obtain ⟨u, hu, hO⟩ := mem_unparametrizedModuli_of_diskSign_ne_zero hs
      obtain rfl : {w | IsTranslate u w} = O := hO.symm
      obtain ⟨t, ht⟩ := hS u ((mem_moduliSpace_iff hJ.1 x.2 y.2).1 hu).1
        (mem_rigidStrips_of_diskSign_ne_zero hs)
      have hv : translate t u ∈ S ∩ _ := ⟨ht, translate_mem_moduliSpace hu t⟩
      obtain ⟨h1, h, hh, c, hc, hder⟩ := hreg _ _ hv
      exact ⟨⟨(φ, translate t u), hv, (cutSign_eq_diskSign hp hp' hα hβ hT hJ hF h𝒥 hv.2 h1 hh hc
        hder).2⟩, Subtype.ext (Prod.ext rfl (GLUB.isTranslate_translate t u).setOf_eq)⟩
  have := Finite.of_injective e he.1
  rw [cutCount_eq_weightedCount, weightedCount_eq_finsum_signedDiscs,
    signedCount_eq_finsum_signedOrbits]
  exact finsum_eq_of_bijective e he fun t => by rw [Pi.one_apply, mul_one, key]

end SeidelSmith
