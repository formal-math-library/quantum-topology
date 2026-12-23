/-
Lemmas only: hat homology of generators with given signs in a given absolute degree.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.Tubes.Proofs.JoinedSigns
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.HomogeneousMap
import Canon.Lemmas.FurtherProofs.FloerNaturality.Equivalences.Proofs.ChangeInverses

/-!
# Hat homology in one absolute degree

The hat complex of torsion generators has homology in a given absolute degree at one regular path
exactly when it does at all regular paths of all data.

## Main definitions

* `FurtherNotions.KnotFloer.HasCycle N r d`: the map `d` has a cycle of degree `r` that is no boundary.
* `FurtherNotions.KnotFloer.HasHat δ E S r`: the hat complex of the generators in `S` has homology in
  the degree `r`.

## Main results

* `FurtherNotions.KnotFloer.hasCycle_iff`: graded maps that are bijective in homology.
* `FurtherNotions.KnotFloer.hasHat_of_areDegreeKeptEquivalentOn`: equivalent sets of generators.
* `FurtherNotions.KnotFloer.hasHat_of_hasCycle`: one regular path suffices.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  FloerTheory.AbsoluteGrading FloerAnalysis.FlavourLevels FurtherProofs.FloerNaturality Grid Finsupp
open scoped ENNReal

noncomputable section

namespace FurtherNotions.KnotFloer

section Algebra

variable {α β k : Type*} [CommRing k] {N : α → ℚ} {N' : β → ℚ} {r : ℚ}
  {d : Module.End k (α →₀ k)} {d' : Module.End k (β →₀ k)} {φ : (α →₀ k) →ₗ[k] (β →₀ k)}

/-- The linear map has a cycle of degree `r` that is no boundary. -/
def HasCycle (N : α → ℚ) (r : ℚ) (d : Module.End k (α →₀ k)) : Prop :=
  ∃ z ∈ supported k k {x | N x = r}, d z = 0 ∧ z ∉ LinearMap.range d

/-- **Degree by degree.**  A chain map that keeps degrees and is bijective in homology joins
complexes with and without homology in a given degree. -/
theorem hasCycle_iff (hd : ∀ x, d (single x 1) ∈ supported k k {y | N y = N x - 1})
    (hd' : ∀ x, d' (single x 1) ∈ supported k k {y | N' y = N' x - 1})
    (hφ : ∀ x, φ (single x 1) ∈ supported k k {y | N' y = N x}) (hcomm : ∀ z, d' (φ z) = φ (d z))
    (hinj : ∀ z, d z = 0 → φ z ∈ LinearMap.range d' → z ∈ LinearMap.range d)
    (hsurj : ∀ w, d' w = 0 → ∃ z, d z = 0 ∧ φ z - w ∈ LinearMap.range d') :
    HasCycle N r d ↔ HasCycle N' r d' := by
  have hφ₀ : ∀ b v, supportedPart {y | N' y = b} (φ v) = φ (supportedPart {x | N x = b} v) :=
    fun b v => by
      simpa using SignedKnotFloer.supportedPart_of_homogeneous (c := 0) (by simpa using hφ) b v
  have hd₀ : supportedPart {y | N y = r - 1} ∘ₗ d = d ∘ₗ supportedPart {x | N x = r} :=
    LinearMap.ext fun v => by
      simpa [sub_eq_add_neg] using SignedKnotFloer.supportedPart_of_homogeneous (N' := N) (c := -1)
        (by simpa [sub_eq_add_neg] using hd) r v
  have hd₀' : ∀ v, supportedPart {y | N' y = r} (d' v) = d' (supportedPart {x | N' x = r + 1} v) :=
    fun v => by
      simpa using SignedKnotFloer.supportedPart_of_homogeneous (N' := N') (c := -1)
        (by simpa [sub_eq_add_neg] using hd') (r + 1) v
  constructor
  · rintro ⟨z, hz, hz0, hzr⟩
    refine ⟨φ z, ?_, by rw [hcomm, hz0, map_zero], fun h => hzr (hinj z hz0 h)⟩
    rw [← supportedPart_eq_self hz, ← hφ₀]
    exact supportedPart_mem _ _
  · rintro ⟨w, hw, hw0, hwr⟩
    obtain ⟨z, hz, u, hu⟩ := hsurj w hw0
    refine ⟨supportedPart {x | N x = r} z, supportedPart_mem _ _, ?_, fun ⟨v, hv⟩ => hwr ?_⟩
    · rw [← LinearMap.comp_apply, ← hd₀, LinearMap.comp_apply, hz, map_zero]
    · refine ⟨φ v - supportedPart {x | N' x = r + 1} u, ?_⟩
      rw [map_sub, hcomm, hv, ← hφ₀, ← hd₀', hu, map_sub, supportedPart_eq_self hw, sub_sub_cancel]

end Algebra

variable {δ : PointedDegree} {E : PointedDiagram} {S : Set E.Generator} {r : ℚ}

/-- At regular paths of all data the hat complex of the generators in `S` has homology in the
degree `r`. -/
def HasHat (δ : PointedDegree) (E : PointedDiagram) (S : Set E.Generator) (r : ℚ) : Prop :=
  ∀ (A : AnalyticData E) (J : PlusPath E), IsPlusRegular A J → ∀ m : Fin E.k,
    HasCycle (fun p : S × Flavour.hat.levels => δ E p.1.1) r
      (levelDifferential (setCount E m J S) Flavour.hat.levels)

variable (hδ : IsMoveDegree δ) (hk : E.k = 1) (ht : ∀ x ∈ S, IsTorsionAt E x)
include hδ hk ht

/-- The hat differential of torsion generators lowers the degree by one. -/
theorem levelDifferential_mem_supported (m : Fin E.k) (J : PlusPath E)
    (x : S × Flavour.hat.levels) :
    levelDifferential (setCount E m J S) Flavour.hat.levels (single x 1) ∈
      supported (ZMod 2) (ZMod 2) {y | δ E y.1.1 = δ E x.1.1 - 1} := by
  have := E.finite_generator
  have : Finite S := Subtype.finite
  obtain ⟨x, i, hi⟩ := x
  refine (mem_supported _ _).2 fun ⟨y, j, hj⟩ hy => ?_
  have hne := mem_support_iff.1 hy
  change levelMap (setCount E m J S) Flavour.hat.levels _ _ ≠ 0 at hne
  rw [levelMap_single_apply (isSummable_hat_plus (setCount_of_neg m J S)).1, one_mul] at hne
  obtain rfl : i = 0 := hi
  obtain rfl : j = 0 := hj
  simp only [setCount, levelCount] at hne
  split_ifs at hne with hn
  · exact absurd rfl hne
  obtain ⟨φ, hμ, ⟨-, hk'⟩, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero hne
  have := hδ.classes E hk x y _ (ht x x.2) (hasDegreeDifference_of_class hk m φ hμ ((hk' _).2 rfl))
  push_cast at this
  simp only [mem_ofPred_eq]
  linarith

/-- **A set of torsion generators is equivalent to itself** at regular paths of all data, by maps
that keep the degree. -/
theorem areDegreeKeptEquivalentOn_of_isTorsionAt (hE : E.IsAdmissible) (hS : IsClassClosed E S) :
    AreDegreeKeptEquivalentOn δ E S E S := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have : Subsingleton (Fin E.k) := by rw [hk]; infer_instance
  have := E.finite_generator
  have : Finite S := Subtype.finite
  intro A A' J J' hJ hJ' m m' N
  rw [Subsingleton.elim m' m]
  have one : ∀ (B : AnalyticData E) {K K' : PlusPath E}, IsPlusRegular B K → IsPlusRegular B K' →
      ∃ f, IsEquivUpTo N (setCount E m K S) (setCount E m K' S) f ∧
        ShiftsDegrees (setPotential δ E S) (setPotential δ E S) f := fun B {K K'} hK hK' => by
    obtain ⟨f, hf, hcls⟩ := B.exists_isEquivUpTo_setCount_classes hp ENNReal.ofNat_ne_top hk m
      hK.1 hK.2 hK'.1 hK'.2 (hasDomainAntichain_of_isAdmissible hE S) hS N
    refine ⟨f, hf, fun x y n hne => ?_⟩
    obtain ⟨φ, hμ, hn⟩ := hcls x y n hne
    have := hδ.classes E hk x y _ (ht x x.2) (hasDegreeDifference_of_class hk m φ hμ hn)
    push_cast at this
    simp only [setPotential]
    linarith
  refine A.rel_of_two_data A' (fun K => E.IsMinusRegular 3 K)
    (R := fun K K' => AreShiftEquivalentUpTo N (setPotential δ E S) (setPotential δ E S)
      (setCount E m K S) (setCount E m K' S))
    (fun K L P h h' => h.trans h' (setCount_of_neg m K S) (setCount_of_neg m L S)
      (setCount_of_neg m P S))
    (fun K K' h h' hr hr' => ⟨one A ⟨h, hr⟩ ⟨h', hr'⟩, one A ⟨h', hr'⟩ ⟨h, hr⟩⟩)
    (fun K K' h h' hr hr' => ⟨one A' ⟨h, hr⟩ ⟨h', hr'⟩, one A' ⟨h', hr'⟩ ⟨h, hr⟩⟩)
    (fun B _ => ?_) hJ.1 hJ.2 hJ'.1 hJ'.2
  obtain ⟨G, hG, hGd, hGP⟩ := AnalyticData.holdsForGenericPath_isMinusRegular B hp
    ENNReal.ofNat_ne_top
  exact ⟨G, hG, hGd, fun K hK => (hGP K hK).2⟩

/-- **Equivalent sets of torsion generators**: when the first hat complex has homology in a degree at
one regular path, the second has it at all regular paths of all data. -/
theorem hasHat_of_areDegreeKeptEquivalentOn {E' : PointedDiagram} {S' : Set E'.Generator}
    (hk' : E'.k = 1) (ht' : ∀ x ∈ S', IsTorsionAt E' x) (hS : AreDegreeKeptEquivalentOn δ E S E' S')
    {A : AnalyticData E} {J : PlusPath E} (hJ : IsPlusRegular A J) {m : Fin E.k}
    (h : HasCycle (fun p : S × Flavour.hat.levels => δ E p.1.1) r
      (levelDifferential (setCount E m J S) Flavour.hat.levels)) : HasHat δ E' S' r := by
  intro A' J' hJ' m'
  have := E.finite_generator
  have := E'.finite_generator
  have : Finite S := Subtype.finite
  have : Finite S' := Subtype.finite
  obtain ⟨⟨f, hf, hfd⟩, -⟩ := hS A A' J J' hJ hJ' m m' 0
  refine (hasCycle_iff (levelDifferential_mem_supported hδ hk ht m J)
    (levelDifferential_mem_supported hδ hk' ht' m' J') (fun ⟨x, i, hi⟩ => ?_) hf.hat_comm
      hf.isHatBijective.1 hf.isHatBijective.2).1 h
  refine (mem_supported _ _).2 fun ⟨y, j, hj⟩ hy => ?_
  have hne := mem_support_iff.1 hy
  rw [levelMap_single_apply (isSummable_hat_plus hf.eq_zero_of_neg).1, one_mul] at hne
  have := hfd x y _ hne
  obtain rfl : i = 0 := hi
  obtain rfl : j = 0 := hj
  simpa [setPotential] using this

/-- **One regular path suffices.** -/
theorem hasHat_of_hasCycle (hE : E.IsAdmissible) (hS : IsClassClosed E S) {A : AnalyticData E}
    {J : PlusPath E} (hJ : IsPlusRegular A J) {m : Fin E.k}
    (h : HasCycle (fun p : S × Flavour.hat.levels => δ E p.1.1) r
      (levelDifferential (setCount E m J S) Flavour.hat.levels)) : HasHat δ E S r :=
  hasHat_of_areDegreeKeptEquivalentOn hδ hk ht hk ht
    (areDegreeKeptEquivalentOn_of_isTorsionAt hδ hk ht hE hS) hJ h

end FurtherNotions.KnotFloer
