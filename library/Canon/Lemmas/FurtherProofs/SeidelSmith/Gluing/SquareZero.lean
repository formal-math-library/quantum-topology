/-
The square of the Floer differential of a confined pair is zero.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Compactness.Breaking
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Compactness.FiniteStrips
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.EvenPairs
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Charts

/-!
# The square of the Floer differential

When all discs of a confined pair are cut out transversally, with index the difference of the
degrees of their ends, the pairs of consecutive rigid strips between two common points are even.
So the square of the differential is zero.

## Main results

* `SeidelSmith.IsConfinedPair.natCard_rigidStrips_eq_zero`: the pairs of rigid strips are even.
* `SeidelSmith.IsConfinedPair.discDifferential_comp_self`: the square of the differential is zero.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis
open EmbeddedKahler (IsCutOutWithIndex rigidStrips)

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] {Tα Tβ K : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {e : X → W}
  {θ : W → W →L[ℝ] ℝ} {gα gβ : W → ℝ} {x y z : X} {deg : X → ℤ}

/-- **Discs with given indices are regular** in every chart family. -/
theorem HasIndices.hasRegularDiscs (h : HasIndices J Tα Tβ deg)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : Orientation.IsTamedPath Tα Tβ J) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) : HasRegularDiscs p Tα Tβ J deg := fun x y u hu => by
  have hm := (mem_moduliSpace_iff hJ.1 hu.left_mem hu.right_mem).2 ⟨hu, rfl⟩
  obtain ⟨⟨n, hn⟩, hdeg⟩ := h x hu.left_mem y hu.right_mem _ u hm
  exact ⟨n, hT.isRegularOfIndex hJ hI hu.left_mem hu.right_mem hm hp hp' hn, hdeg n hn⟩

/-- Where the indices of the discs are the differences of the degrees of their ends, the rigid
strips are the orbits of the discs that lower the degree by one. -/
theorem HasIndices.rigidStrips_eq (h : HasIndices J Tα Tβ deg)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) :
    rigidStrips J Tα Tβ x y = {O | deg x - deg y = 1 ∧
      ∃ u ∈ {u | IsDiscBetween Tα Tβ J x y u}, O = {v | IsTranslate u v}} := by
  ext O
  constructor
  · rintro ⟨φ, hO, u, hu, hc⟩
    obtain ⟨rfl, hm⟩ := GLUB.eq_setOf_isTranslate hO hu
    exact ⟨((h x hx y hy φ u hm).2 1 hc).symm, u, ((mem_moduliSpace_iff hJ hx hy).1 hm).1, rfl⟩
  · rintro ⟨hdeg, u, hu, rfl⟩
    have hm := (mem_moduliSpace_iff hJ hx hy).2 ⟨hu, rfl⟩
    obtain ⟨⟨n, hn⟩, hn'⟩ := h x hx y hy _ u hm
    obtain rfl : n = 1 := by have := hn' n hn; omega
    exact ⟨_, ⟨u, hm, rfl⟩, u, IsTranslate.refl u, hn⟩

namespace IsConfinedPair

variable (h : IsConfinedPair Tα Tβ J e θ gα gβ K) (hind : HasIndices J Tα Tβ deg)
  (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
include h hind hI

/-- **Finitely many rigid strips** join two common points. -/
theorem finite_rigidStrips_of_hasIndices (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) :
    (rigidStrips J Tα Tβ x y).Finite := by
  rw [hind.rigidStrips_eq h.tamedPath.1 hx hy]
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  by_cases hxy : deg x - deg y = 1
  · exact (h.finite_orbits (p := 3) (by norm_num) (by norm_num)
      (hind.hasRegularDiscs hI h.straight h.tamedPath (by norm_num) (by norm_num)) hxy).subset
      fun O hO => hO.2
  · exact finite_empty.subset fun O hO => hxy hO.1

/-- **The pairs of rigid strips are even.** -/
theorem natCard_rigidStrips_eq_zero (hx : x ∈ Tα ∩ Tβ) (hz : z ∈ Tα ∩ Tβ) :
    (Nat.card (Σ y : ↥(Tα ∩ Tβ), rigidStrips J Tα Tβ y z × rigidStrips J Tα Tβ x y) : ZMod 2) =
      0 := by
  have hemb := h.isClosedEmbedding.isEmbedding
  have : SecondCountableTopology X := hemb.secondCountableTopology
  have hdeg : ∀ {a b : X}, a ∈ Tα ∩ Tβ → b ∈ Tα ∩ Tβ → ∀ O ∈ rigidStrips J Tα Tβ a b,
      deg a - deg b = 1 := fun ha hb O hO => by
    rw [hind.rigidStrips_eq h.tamedPath.1 ha hb] at hO
    exact hO.1
  by_cases hxz : deg x - deg z = 2
  · have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
    have hp : (2 : ℝ≥0∞) < 3 := by norm_num
    have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
    have hreg := hind.hasRegularDiscs hI h.straight h.tamedPath hp hp'
    have := h.finite_inter.to_subtype
    have : ∀ y : ↥(Tα ∩ Tβ), Finite (rigidStrips J Tα Tβ y z × rigidStrips J Tα Tβ x y) :=
      fun y => by
        have := (h.finite_rigidStrips_of_hasIndices hind hI y.2 hz).to_subtype
        have := (h.finite_rigidStrips_of_hasIndices hind hI hx y.2).to_subtype
        infer_instance
    have hone : ∀ {a b : X} {u : C(closedBall (0 : ℂ) 1, X)}, IsDiscBetween Tα Tβ J a b u →
        deg a - deg b = 1 → {v | IsTranslate u v} ∈ rigidStrips J Tα Tβ a b := fun hu hab => by
      rw [hind.rigidStrips_eq h.tamedPath.1 hu.left_mem hu.right_mem]
      exact ⟨hab, _, hu, rfl⟩
    refine h.straight.natCard_rigidStrips_eq_zero h.tamedPath hemb hp hp' hx hz
      (fun he => by simp [he] at hxz) (fun a b u hu hO => ?_) (fun u hu => ?_) fun φ w => ?_
    · have hab := hdeg hu.left_mem hu.right_mem _ hO
      obtain ⟨n, hn, hd⟩ := hreg a b u hu
      obtain rfl : n = 1 := by omega
      exact ⟨fun he => by simp [he] at hab, hn⟩
    · obtain ⟨n, hn, hd⟩ := hreg x z u hu
      obtain rfl : n = 2 := by omega
      exact hn
    · refine (h.exists_tendsto_or_isNearBroken hp hp' hreg hx hz hxz w).imp_right ?_
      rintro ⟨y, u, v, hu, hv, h₁, h₂, hφ, hk⟩
      exact ⟨y, u, v, hu, hv, hone hu h₁, hone hv h₂, hφ, hk⟩
  · have : IsEmpty (Σ y : ↥(Tα ∩ Tβ), rigidStrips J Tα Tβ y z × rigidStrips J Tα Tβ x y) :=
      ⟨fun ⟨y, O₂, O₁⟩ => hxz (by
        have := hdeg hx y.2 _ O₁.2
        have := hdeg y.2 hz _ O₂.2
        omega)⟩
    simp

/-- **The square of the Floer differential is zero.** -/
theorem discDifferential_comp_self :
    discDifferential J Tα Tβ ∘ₗ discDifferential J Tα Tβ = 0 := by
  have := h.finite_inter.to_subtype
  have : ∀ y x : ↥(Tα ∩ Tβ), Finite (rigidStrips J Tα Tβ x y) :=
    fun y x => (h.finite_rigidStrips_of_hasIndices hind hI x.2 y.2).to_subtype
  refine Finsupp.lhom_ext' fun z => LinearMap.ext_ring (Finsupp.ext fun x => ?_)
  exact (BrokenCount.comp_single_apply_eq_natCard
    (M := fun y x : ↥(Tα ∩ Tβ) => rigidStrips J Tα Tβ x y)
    (N := fun y x : ↥(Tα ∩ Tβ) => rigidStrips J Tα Tβ x y)
    (fun y x => by rw [Nat.card_coe_set_eq]) (fun y x => by rw [Nat.card_coe_set_eq]) z x).trans
    (h.natCard_rigidStrips_eq_zero hind hI x.2 z.2)

end IsConfinedPair

end SeidelSmith
