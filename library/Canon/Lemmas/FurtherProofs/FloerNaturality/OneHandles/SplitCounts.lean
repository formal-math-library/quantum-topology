/-
Complexes of levels whose generators are in two parts.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopClass.TopLevels
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Extension

/-!
# Counts on two sets of generators

When no count leads from one part of the generators to the other one, the first part spans a
subcomplex on each set of levels and the second one the quotient.  A cycle with the highest class of
the subcomplex keeps this property when the quotient has no classes of such a high degree.

## Main definitions

* `FurtherProofs.FloerNaturality.IsExtensionCount`: the counts.
* `FurtherProofs.FloerNaturality.chainsOn`, `FurtherProofs.FloerNaturality.partOn`: the
  inclusion and the projection.

## Main results

* `FurtherProofs.FloerNaturality.IsExtensionCount.isSplitExtension`: the extension of complexes.
* `FurtherProofs.FloerNaturality.IsExtensionCount.isTopCycle`: the highest class.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels FloerAnalysis.GradedTower
open FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {R G₀ G G₁ : Type*} [CommRing R] {L : Set ℤ}

variable (R L) in
/-- Chains on some of the generators. -/
abbrev chainsOn (ι : G₀ → G) : (G₀ × L →₀ R) →ₗ[R] (G × L →₀ R) :=
  Finsupp.lmapDomain R R (Prod.map ι id)

variable (R L) in
/-- The part of a chain on some of the generators. -/
abbrev partOn {ν : G₁ → G} (hν : Injective ν) : (G × L →₀ R) →ₗ[R] (G₁ × L →₀ R) :=
  Finsupp.lcomapDomain (Prod.map ν id) (hν.prodMap injective_id)

/-- Chains on some of the generators and the variable. -/
theorem lowerLevel_comp_chainsOn (ι : G₀ → G) : lowerLevel R G L ∘ₗ chainsOn R L ι =
    chainsOn R L ι ∘ₗ lowerLevel R G₀ L := by
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [LinearMap.comp_apply, lowerLevel, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    Finsupp.linearCombination_single, map_smul, Prod.map_snd, id_eq, Prod.map_fst]
  split_ifs with hl <;> simp

/-- The part of a chain on some of the generators on these. -/
theorem partOn_comp_chainsOn {ν : G₁ → G} (hν : Injective ν) :
    partOn R L hν ∘ₗ chainsOn R L ν = LinearMap.id :=
  LinearMap.ext fun v => Finsupp.ext fun p =>
    Finsupp.mapDomain_apply (hν.prodMap injective_id) v p

/-- A chain on other generators has no part on these. -/
theorem partOn_comp_chainsOn_eq_zero {ι : G₀ → G} {ν : G₁ → G} (hν : Injective ν)
    (h : ∀ x y, ι x ≠ ν y) : partOn R L hν ∘ₗ chainsOn R L ι = 0 :=
  LinearMap.ext fun _ => Finsupp.ext fun p => Finsupp.mapDomain_of_notMem_range _ _ fun ⟨q, hq⟩ =>
    h q.1 p.1 (congrArg Prod.fst hq)

/-- The degree of a chain on some of the generators. -/
theorem chainsOn_mem_degreeChains {ι : G₀ → G} {M : G → ℤ} {k : ℤ} {v : G₀ × L →₀ R}
    (hv : v ∈ degreeChains R L (M ∘ ι) k) : chainsOn R L ι v ∈ degreeChains R L M k := by
  classical
  refine (Finsupp.mem_supported R _).2 fun p hp => ?_
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hp)
  exact (Finsupp.mem_supported R _).1 hv hq

/-- The degree of the part of a chain. -/
theorem partOn_mem_degreeChains {ν : G₁ → G} (hν : Injective ν) {M : G → ℤ} {k : ℤ}
    {v : G × L →₀ R} (hv : v ∈ degreeChains R L M k) :
    partOn R L hν v ∈ degreeChains R L (M ∘ ν) k :=
  (Finsupp.mem_supported' R _).2 fun p hp => (Finsupp.mem_supported' R _).1 hv (Prod.map ν id p) hp

/-- The generators are in two parts, no count leads from the first to the second one, and the
others are given on each part. -/
structure IsExtensionCount (c₀ : G₀ → G₀ → ℤ → R) (c : G → G → ℤ → R) (c₁ : G₁ → G₁ → ℤ → R)
    (ι : G₀ → G) (ν : G₁ → G) : Prop where
  /-- The two parts. -/
  bijective : Bijective (Sum.elim ι ν)
  /-- The counts on the first part. -/
  sub : ∀ x y n, c (ι x) (ι y) n = c₀ x y n
  /-- The counts on the second part. -/
  quot : ∀ x y n, c (ν x) (ν y) n = c₁ x y n
  /-- None lead from the first to the second part. -/
  eq_zero : ∀ x y n, c (ι x) (ν y) n = 0

namespace IsExtensionCount

variable {c₀ : G₀ → G₀ → ℤ → R} {c : G → G → ℤ → R} {c₁ : G₁ → G₁ → ℤ → R} {ι : G₀ → G}
  {ν : G₁ → G} (h : IsExtensionCount c₀ c c₁ ι ν)

include h

/-- The first part has distinct generators. -/
theorem injective_sub : Injective ι := fun x y e =>
  Sum.inl_injective (h.bijective.1 (a₁ := .inl x) (a₂ := .inl y) e)

/-- The second part has distinct generators. -/
theorem injective_quot : Injective ν := fun x y e =>
  Sum.inr_injective (h.bijective.1 (a₁ := .inr x) (a₂ := .inr y) e)

/-- The two parts are disjoint. -/
theorem ne (x : G₀) (y : G₁) : ι x ≠ ν y := fun e =>
  Sum.inl_ne_inr (h.bijective.1 (a₁ := .inl x) (a₂ := .inr y) e)

/-- Linear maps agree when they do so on the chains on both parts. -/
theorem linearMap_ext {M : Type*} [AddCommGroup M] [Module R M] {f g : (G × L →₀ R) →ₗ[R] M}
    (h₀ : f ∘ₗ chainsOn R L ι = g ∘ₗ chainsOn R L ι)
    (h₁ : f ∘ₗ chainsOn R L ν = g ∘ₗ chainsOn R L ν) : f = g := by
  refine Finsupp.lhom_ext fun ⟨z, i⟩ r => ?_
  obtain ⟨x | x, rfl⟩ := h.bijective.2 z
  · simpa using LinearMap.congr_fun h₀ (Finsupp.single (x, i) r)
  · simpa using LinearMap.congr_fun h₁ (Finsupp.single (x, i) r)

/-- A chain is the sum of its parts. -/
theorem chainsOn_comp_partOn_add : chainsOn R L ι ∘ₗ partOn R L h.injective_sub +
    chainsOn R L ν ∘ₗ partOn R L h.injective_quot = LinearMap.id := by
  refine h.linearMap_ext ?_ ?_
  · rw [LinearMap.add_comp, LinearMap.comp_assoc, LinearMap.comp_assoc, partOn_comp_chainsOn,
      partOn_comp_chainsOn_eq_zero _ h.ne, LinearMap.comp_zero, add_zero]
    rfl
  · rw [LinearMap.add_comp, LinearMap.comp_assoc, LinearMap.comp_assoc, partOn_comp_chainsOn,
      partOn_comp_chainsOn_eq_zero _ fun x y => (h.ne y x).symm, LinearMap.comp_zero, zero_add]
    rfl

variable [Finite G] (hs : IsSummable c L)

include hs

/-- The differential on the first part. -/
theorem levelDifferential_comp_chainsOn : levelDifferential c L ∘ₗ chainsOn R L ι =
    chainsOn R L ι ∘ₗ levelDifferential c₀ L := by
  have : Finite G₀ := Finite.of_injective ι h.injective_sub
  have hs₀ : IsSummable c₀ L := fun x y i hi => by simpa only [h.sub] using hs (ι x) (ι y) i hi
  refine Finsupp.lhom_ext fun ⟨x, i⟩ r => Finsupp.ext fun ⟨z, j⟩ => ?_
  have h₁ : levelDifferential c L (chainsOn R L ι (Finsupp.single (x, i) r)) (z, j) =
      r * c (ι x) z (i - j) := by
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    exact levelMap_single_apply hs (ι x) i r z j
  refine h₁.trans ?_
  obtain ⟨y | y, rfl⟩ := h.bijective.2 z
  · refine (congrArg (r * ·) (h.sub x y _)).trans ?_
    refine (levelMap_single_apply hs₀ x i r y j).symm.trans ?_
    exact (Finsupp.mapDomain_apply (h.injective_sub.prodMap injective_id) _ (y, j)).symm
  · refine (mul_eq_zero_of_right r (h.eq_zero x y _)).trans ?_
    exact (Finsupp.mapDomain_of_notMem_range _ _ fun ⟨q, hq⟩ =>
      h.ne q.1 y (congrArg Prod.fst hq)).symm

/-- The differential on the second part. -/
theorem partOn_comp_levelDifferential : partOn R L h.injective_quot ∘ₗ levelDifferential c L =
    levelDifferential c₁ L ∘ₗ partOn R L h.injective_quot := by
  have : Finite G₁ := Finite.of_injective ν h.injective_quot
  have hs₁ : IsSummable c₁ L := fun x y i hi => by simpa only [h.quot] using hs (ν x) (ν y) i hi
  refine h.linearMap_ext ?_ ?_
  · rw [LinearMap.comp_assoc, h.levelDifferential_comp_chainsOn hs, ← LinearMap.comp_assoc,
      partOn_comp_chainsOn_eq_zero _ h.ne, LinearMap.zero_comp, LinearMap.comp_assoc,
      partOn_comp_chainsOn_eq_zero _ h.ne, LinearMap.comp_zero]
  · rw [LinearMap.comp_assoc _ (partOn R L h.injective_quot), partOn_comp_chainsOn,
      LinearMap.comp_id]
    refine Finsupp.lhom_ext fun ⟨x, i⟩ r => Finsupp.ext fun ⟨y, j⟩ => ?_
    refine Eq.trans ?_ (levelMap_single_apply hs₁ x i r y j).symm
    rw [← h.quot]
    refine Eq.trans ?_ (levelMap_single_apply hs (ν x) i r (ν y) j)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
    rfl

/-- **The extension of complexes** given by counts on two parts. -/
theorem isSplitExtension : IsSplitExtension (lowerLevel R G₀ L) (levelDifferential c₀ L)
    (lowerLevel R G L) (levelDifferential c L) (lowerLevel R G₁ L) (levelDifferential c₁ L)
    (chainsOn R L ι) (partOn R L h.injective_quot) := by
  have h₀ := partOn_comp_chainsOn (R := R) (L := L) h.injective_sub
  have h₁ := partOn_comp_chainsOn (R := R) (L := L) h.injective_quot
  have h₀₁ := partOn_comp_chainsOn_eq_zero (R := R) (L := L) h.injective_quot h.ne
  have h₁₀ := partOn_comp_chainsOn_eq_zero (R := R) (L := L) h.injective_sub
    fun x y => (h.ne y x).symm
  refine ⟨⟨(lowerLevel_comp_chainsOn ι).symm, (h.levelDifferential_comp_chainsOn hs).symm⟩,
    ⟨h.linearMap_ext ?_ ?_, h.partOn_comp_levelDifferential hs⟩,
    partOn R L h.injective_sub, chainsOn R L ν, h.linearMap_ext ?_ ?_,
    (lowerLevel_comp_chainsOn ν).symm, h₀, h₁, h.chainsOn_comp_partOn_add⟩
  all_goals
    simp only [LinearMap.comp_assoc, lowerLevel_comp_chainsOn]
    simp only [← LinearMap.comp_assoc, h₀, h₁, h₀₁, h₁₀]
    simp

omit hs in
/-- **The highest class** of the first part is the highest class when the second part has no classes
of its degree or higher ones. -/
theorem isTopCycle {M : G → ℤ} (H : IsGradedBy c M)
    (hsq : ∀ v, levelDifferential c L (levelDifferential c L v) = 0) {e : ℤ} {θ : G₀ × L →₀ R}
    (hθ : IsTopCycle c₀ (M ∘ ι) L e θ)
    (hν : ∀ k, e ≤ k → ∀ v ∈ degreeChains R L (M ∘ ν) k, levelDifferential c₁ L v = 0 →
      v ∈ LinearMap.range (levelDifferential c₁ L)) :
    IsTopCycle c M L e (chainsOn R L ι θ) := by
  have hs := isSummable_of_finite H.finite L
  have : Finite G₁ := Finite.of_injective ν h.injective_quot
  have H₁ : IsGradedBy c₁ (M ∘ ν) := ⟨fun x y n hn => h.quot x y n ▸ H.eq_zero_of_neg _ _ n hn,
    fun x y n hn => H.degree_eq _ _ n (h.quot x y n ▸ hn)⟩
  have hd := fun v => LinearMap.congr_fun (h.levelDifferential_comp_chainsOn hs) v
  have hπ := fun v => LinearMap.congr_fun (h.partOn_comp_levelDifferential hs) v
  have hinj : Injective (chainsOn R L ι) :=
    Finsupp.mapDomain_injective (h.injective_sub.prodMap injective_id)
  have hπι : ∀ v, partOn R L h.injective_quot (chainsOn R L ι v) = 0 := fun v =>
    LinearMap.congr_fun (partOn_comp_chainsOn_eq_zero h.injective_quot h.ne) v
  -- up to a boundary a chain is one of the first part when its part on the second one is a cycle
  have key : ∀ k, e ≤ k → ∀ v ∈ degreeChains R L M k,
      levelDifferential c₁ L (partOn R L h.injective_quot v) = 0 →
      ∃ v₀ ∈ degreeChains R L (M ∘ ι) k, ∃ w, v = chainsOn R L ι v₀ + levelDifferential c L w := by
    intro k hk v hv h0
    have hπv := partOn_mem_degreeChains h.injective_quot hv
    obtain ⟨w, hw, hwv⟩ := exists_mem_degreeChains H₁ hπv (hν k hk _ hπv h0)
    have hv' : v - levelDifferential c L (chainsOn R L ν w) ∈ degreeChains R L M k := by
      have := levelDifferential_mem_degreeChains H (chainsOn_mem_degreeChains hw)
      rw [add_sub_cancel_right] at this
      exact sub_mem hv this
    refine ⟨_, partOn_mem_degreeChains h.injective_sub hv', chainsOn R L ν w, ?_⟩
    have h1 := LinearMap.congr_fun (h.chainsOn_comp_partOn_add (R := R) (L := L))
      (v - levelDifferential c L (chainsOn R L ν w))
    have h2 : partOn R L h.injective_quot (v - levelDifferential c L (chainsOn R L ν w)) = 0 := by
      have h3 := hπ (chainsOn R L ν w)
      have h4 := LinearMap.congr_fun (partOn_comp_chainsOn (R := R) (L := L) h.injective_quot) w
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at h3
      rw [LinearMap.comp_apply] at h4
      rw [map_sub, h3, h4, LinearMap.id_apply, hwv, sub_self]
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, h2, map_zero, add_zero,
      LinearMap.id_apply] at h1
    rw [h1, sub_add_cancel]
  have hdeg := chainsOn_mem_degreeChains hθ.mem_degreeChains
  refine ⟨hdeg, ?_, fun hm => ?_, fun v hv hv0 => ?_, fun k hk v hv hv0 => ?_⟩
  · refine (hd θ).trans ?_
    rw [LinearMap.comp_apply, hθ.differential_eq_zero, map_zero]
  · obtain ⟨u, hu, hu'⟩ := exists_mem_degreeChains H hdeg hm
    obtain ⟨v₀, -, w, rfl⟩ := key _ (by omega) u hu (by
      refine (hπ u).symm.trans ?_
      rw [LinearMap.comp_apply, hu', hπι])
    rw [map_add, hsq, add_zero] at hu'
    exact hθ.notMem_range ⟨v₀, hinj ((hd v₀).symm.trans hu')⟩
  · obtain ⟨v₀, hv₀, w, rfl⟩ := key _ le_rfl v hv (by
      refine (hπ v).symm.trans ?_
      rw [LinearMap.comp_apply, hv0, map_zero])
    rw [map_add, hsq, add_zero] at hv0
    obtain ⟨t, z, hz⟩ := hθ.exists_sub_mem_range v₀ hv₀
      (hinj ((hd v₀).symm.trans (hv0.trans (map_zero _).symm)))
    refine ⟨t, chainsOn R L ι z + w, ?_⟩
    rw [map_add, add_sub_right_comm, ← map_smul, ← map_sub, ← hz]
    exact congrArg (· + _) (hd z)
  · obtain ⟨v₀, hv₀, w, rfl⟩ := key _ hk.le v hv (by
      refine (hπ v).symm.trans ?_
      rw [LinearMap.comp_apply, hv0, map_zero])
    rw [map_add, hsq, add_zero] at hv0
    obtain ⟨z, hz⟩ := hθ.mem_range_of_lt k hk v₀ hv₀
      (hinj ((hd v₀).symm.trans (hv0.trans (map_zero _).symm)))
    refine ⟨chainsOn R L ι z + w, ?_⟩
    rw [map_add, ← hz]
    exact congrArg (· + _) (hd z)

end IsExtensionCount

end FurtherProofs.FloerNaturality

end
