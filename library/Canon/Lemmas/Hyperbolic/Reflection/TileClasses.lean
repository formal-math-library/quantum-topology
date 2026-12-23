/-
The filled domains of all classes of forgotten planes of a tile.
-/
import Canon.Lemmas.Hyperbolic.Reflection.TileFilled
import Canon.Lemmas.Hyperbolic.Reflection.TileNull

/-!
# All classes of forgotten planes

Let classes of forgotten planes represent every forgotten plane up to the symmetries, and no two
classes share one. The translates of their filled domains are then equal or disjoint, no boundary
of one of them meets another, and what they leave of the sphere is null as soon as almost every
point at infinity is conical for the whole group.

## Main results

* `Hyperbolic.RightAngledWalls.IsClassFamily`: the hypothesis.
* `Hyperbolic.RightAngledWalls.IsClassFamily.eq_and_mem_tileStab`: precise invariance.
* `Hyperbolic.RightAngledWalls.IsClassFamily.disjoint_frontier`: the boundaries lie outside.
* `Hyperbolic.RightAngledWalls.IsClassFamily.volume_preimage_compl_eq_zero`: the rest is null.
-/

open Filter Topology Set MeasureTheory
open scoped OnePoint

noncomputable section

namespace Hyperbolic.RightAngledWalls

variable {ι J : Type*} (P : RightAngledWalls ι)

/-- The classes `A j`, with the symmetries `πA j`, represent the forgotten planes up to the
symmetries, each once. -/
structure IsClassFamily (π : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (K : Set ι)
    (A : J → Set ι) (πA : J → Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) : Prop where
  /-- Each is a class of forgotten planes. -/
  isForgottenClass : ∀ j, P.IsForgottenClass π K (A j) (πA j)
  /-- No symmetry carries a plane of one class into another. -/
  eq_of_mem : ∀ j k, ∀ a ∈ π, ∀ i ∈ A j, ∀ i' ∈ A k,
    (∀ p, (P.wall i').value (a p) = (P.wall i).value p) → j = k
  /-- Every forgotten plane is a translate of one in a class. -/
  exists_mem : ∀ i ∉ K, ∃ j, ∃ a ∈ π, ∃ i' ∈ A j,
    ∀ p, (P.wall i).value (a p) = (P.wall i').value p

variable {P} {π : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {K : Set ι} {A : J → Set ι}
  {πA : J → Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

namespace IsClassFamily

variable (hA : P.IsClassFamily π K A πA)
include hA

/-- **Precise invariance of the family.** An element moving one filled domain to meet another
moves it to itself. -/
theorem eq_and_mem_tileStab (hP : P.IsLocallyFinite) (hπ : P.IsPermutedBy π)
    (hK : (P.restrict K).IsPermutedBy π) {j k : J} {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : g ∈ π ⊔ (P.restrict K).group)
    (hne : (sphereMap g '' P.filledDomain K (A j) (πA j) ∩
      P.filledDomain K (A k) (πA k)).Nonempty) :
    j = k ∧ g ∈ P.tileStab K (A j) (πA j) := by
  obtain ⟨a, ha, i, hi, i', hi', hval, -⟩ :=
    (hA.isForgottenClass j).exists_eq_mul_of_filled hP hπ hK (hA.isForgottenClass k) hg hne
  obtain rfl := hA.eq_of_mem j k a ha i hi i' hi' hval
  exact ⟨rfl, (hA.isForgottenClass j).mem_tileStab_of_filled hP hπ hK hg hne⟩

/-- The boundary of a filled domain meets no translate of a filled domain. -/
theorem disjoint_frontier (hP : P.IsLocallyFinite) (hπ : P.IsPermutedBy π)
    (hK : (P.restrict K).IsPermutedBy π) (j k : J) {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : g ∈ π ⊔ (P.restrict K).group) :
    Disjoint (frontier (P.filledDomain K (A j) (πA j)))
      (sphereMap g '' P.filledDomain K (A k) (πA k)) := by
  rw [Set.disjoint_left, isOpen_filledDomain.frontier_eq]
  rintro x ⟨hxcl, hx⟩ hxg
  have hopen : IsOpen (sphereMap g '' P.filledDomain K (A k) (πA k)) := by
    rw [sphereMap_image_eq_preimage]
    exact isOpen_filledDomain.preimage (continuous_sphereMap _)
  obtain ⟨hkj, hst⟩ :=
    hA.eq_and_mem_tileStab hP hπ hK (j := k) (k := j) hg (mem_closure_iff.1 hxcl _ hopen hxg)
  subst hkj
  exact hx (sphereMap_image_filledDomain hst ▸ hxg)

/-- A point outside all translates of the filled domains is outside all translates of forgotten
caps. -/
theorem mem_tileComplement {x : OnePoint ℂ} (hx : ∀ j, ∀ g ∈ π ⊔ (P.restrict K).group,
    x ∉ sphereMap g '' P.filledDomain K (A j) (πA j)) : x ∈ P.tileComplement π K := by
  by_contra h
  obtain ⟨g, hg, i, hi, y, hy, rfl⟩ := P.notMem_tileComplement_iff.1 h
  obtain ⟨j, a, ha, i', hi', hval⟩ := hA.exists_mem i hi
  refine hx j (g * a) (mul_mem hg (Subgroup.mem_sup_left ha)) ⟨sphereMap a⁻¹ y,
    tileDomain_subset_filledDomain (caps_subset_tileDomain (mem_iUnion₂.2 ⟨i', hi', ?_⟩)), ?_⟩
  · rw [← Wall.sphereMap_mem_cap_iff hval, sphereMap_apply_inv]
    exact hy
  · rw [sphereMap_mul, sphereMap_apply_inv]

/-- **The rest of the sphere is null.** -/
theorem volume_preimage_compl_eq_zero (hP : P.IsLocallyFinite) (hπ : P.IsPermutedBy π)
    (hK : (P.restrict K).IsPermutedBy π)
    (hc : ∀ᵐ z : ℂ, Kleinian.IsConical ((π ⊔ P.group).comap moebius) z) {j : J}
    (hne : (A j).Nonempty) :
    volume (((↑) : ℂ → OnePoint ℂ) ⁻¹' {x | ∀ j, ∀ g ∈ π ⊔ (P.restrict K).group,
      x ∉ sphereMap g '' P.filledDomain K (A j) (πA j)}) = 0 :=
  measure_mono_null (preimage_mono fun _ hx => hA.mem_tileComplement hx)
    (volume_tileComplement_eq_zero hP hπ hK hc ((hA.isForgottenClass j).notMem _ hne.some_mem))

end IsClassFamily

end Hyperbolic.RightAngledWalls
