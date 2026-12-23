/-
Lemmas only: the part of a linear map between free modules that keeps the levels of the generators.
-/
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.HomogeneousMap
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The part of a map that keeps the levels

The generators of two free modules have levels.  A linear map that does not raise them has a part
that keeps them, which is the map between the associated graded modules; taking this part respects
composition.  So the part of a differential is a differential, and that of a chain homotopy
equivalence is one.

## Main results

* `FurtherNotions.LinkKnotFloer.levelPart`: the part of a map.
* `FurtherNotions.LinkKnotFloer.levelPart_comp`: composites.
-/

open Finsupp

noncomputable section

namespace FurtherNotions.LinkKnotFloer

variable {k G G' G'' Γ : Type*} [CommRing k]

/-- The part of the linear map `f` that sends a generator of level `A x` to those of its image with
the same level. -/
def levelPart (A : G → Γ) (B : G' → Γ) (f : (G →₀ k) →ₗ[k] (G' →₀ k)) :
    (G →₀ k) →ₗ[k] (G' →₀ k) :=
  linearCombination k fun x => supportedPart {y | B y = A x} (f (single x 1))

variable {A : G → Γ} {B : G' → Γ} {C : G'' → Γ} {f : (G →₀ k) →ₗ[k] (G' →₀ k)}

theorem levelPart_single (x : G) :
    levelPart A B f (single x 1) = supportedPart {y | B y = A x} (f (single x 1)) := by
  rw [levelPart, linearCombination_single, one_smul]

/-- An entry between generators of one level is that of the map. -/
theorem levelPart_single_apply_of_eq {x : G} {y : G'} (h : B y = A x) :
    levelPart A B f (single x 1) y = f (single x 1) y := by
  classical
  rw [levelPart_single, supportedPart_apply]
  exact filter_apply_pos _ _ h

/-- An entry between generators of different levels is zero. -/
theorem levelPart_single_apply_of_ne {x : G} {y : G'} (h : B y ≠ A x) :
    levelPart A B f (single x 1) y = 0 := by
  classical
  rw [levelPart_single, supportedPart_apply]
  exact filter_apply_neg _ _ h

/-- A generator in the image of another under the part has its level and lies in its image. -/
theorem mem_support_levelPart {x : G} {y : G'} :
    y ∈ (levelPart A B f (single x 1)).support ↔ B y = A x ∧ y ∈ (f (single x 1)).support := by
  rw [mem_support_iff, mem_support_iff]
  by_cases h : B y = A x
  · rw [levelPart_single_apply_of_eq h, and_iff_right h]
  · rw [levelPart_single_apply_of_ne h]
    exact ⟨fun h0 => absurd rfl h0, fun h0 => absurd h0.1 h⟩

/-- A map all of whose entries are between generators of one level is its own part. -/
theorem levelPart_eq_self (h : ∀ x, ∀ y ∈ (f (single x 1)).support, B y = A x) :
    levelPart A B f = f :=
  lhom_ext' fun x => LinearMap.ext_ring <| by
    change levelPart A B f (single x 1) = f (single x 1)
    rw [levelPart_single]
    exact supportedPart_eq_self fun y hy => h x y hy

/-- The part does not change when the levels change alike where the map has an entry. -/
theorem levelPart_congr {Γ' : Type*} {A' : G → Γ'} {B' : G' → Γ'}
    (h : ∀ x, ∀ y ∈ (f (single x 1)).support, B y = A x ↔ B' y = A' x) :
    levelPart A B f = levelPart A' B' f :=
  lhom_ext' fun x => LinearMap.ext_ring <| Finsupp.ext fun y => by
    change levelPart A B f (single x 1) y = levelPart A' B' f (single x 1) y
    by_cases hy : y ∈ (f (single x 1)).support
    · by_cases hl : B y = A x
      · rw [levelPart_single_apply_of_eq hl, levelPart_single_apply_of_eq ((h x y hy).1 hl)]
      · rw [levelPart_single_apply_of_ne hl,
          levelPart_single_apply_of_ne fun hl' => hl ((h x y hy).2 hl')]
    · have h₁ : y ∉ (levelPart A B f (single x 1)).support := fun h' =>
        hy (mem_support_levelPart.1 h').2
      have h₂ : y ∉ (levelPart A' B' f (single x 1)).support := fun h' =>
        hy (mem_support_levelPart.1 h').2
      rw [notMem_support_iff.1 h₁, notMem_support_iff.1 h₂]

theorem levelPart_zero : levelPart A B (0 : (G →₀ k) →ₗ[k] (G' →₀ k)) = 0 :=
  levelPart_eq_self fun x y hy => by simp at hy

theorem levelPart_id : levelPart A A (LinearMap.id : (G →₀ k) →ₗ[k] (G →₀ k)) = LinearMap.id :=
  levelPart_eq_self fun x y hy => by
    rw [LinearMap.id_apply] at hy
    rw [Finset.mem_singleton.1 (support_single_subset hy)]

theorem levelPart_add (f g : (G →₀ k) →ₗ[k] (G' →₀ k)) :
    levelPart A B (f + g) = levelPart A B f + levelPart A B g :=
  lhom_ext' fun x => LinearMap.ext_ring <| by
    change levelPart A B (f + g) (single x 1) =
      levelPart A B f (single x 1) + levelPart A B g (single x 1)
    rw [levelPart_single, levelPart_single, levelPart_single, LinearMap.add_apply, map_add]

theorem levelPart_sub (f g : (G →₀ k) →ₗ[k] (G' →₀ k)) :
    levelPart A B (f - g) = levelPart A B f - levelPart A B g :=
  lhom_ext' fun x => LinearMap.ext_ring <| by
    change levelPart A B (f - g) (single x 1) =
      levelPart A B f (single x 1) - levelPart A B g (single x 1)
    rw [levelPart_single, levelPart_single, levelPart_single, LinearMap.sub_apply, map_sub]

/-- **Composites.**  For maps that do not raise the levels the part of a composite is the composite
of the parts. -/
theorem levelPart_comp [PartialOrder Γ] {g : (G' →₀ k) →ₗ[k] (G'' →₀ k)}
    (hf : ∀ x, ∀ y ∈ (f (single x 1)).support, B y ≤ A x)
    (hg : ∀ y, ∀ z ∈ (g (single y 1)).support, C z ≤ B y) :
    levelPart A C (g ∘ₗ f) = levelPart B C g ∘ₗ levelPart A B f := by
  refine lhom_ext' fun x => LinearMap.ext_ring ?_
  change levelPart A C (g ∘ₗ f) (single x 1) = levelPart B C g (levelPart A B f (single x 1))
  -- both sides are the sum over the generators in the image of `x`
  have key : ∀ v : G' →₀ k, (∀ y ∈ v.support, B y ≤ A x) →
      supportedPart {z | C z = A x} (g v) =
        levelPart B C g (supportedPart {y | B y = A x} v) := fun v => by
    induction v using Finsupp.induction with
    | zero => simp
    | single_add y a v hy ha ih =>
      intro h
      have hs := support_single_add hy ha
      rw [map_add, map_add, map_add, map_add,
        ih fun y' hy' => h y' (hs ▸ Finset.mem_cons_of_mem hy')]
      congr 1
      have hyA : B y ≤ A x := h y (hs ▸ Finset.mem_cons_self _ _)
      rw [← smul_single_one y a]
      simp only [map_smul]
      congr 1
      by_cases hl : B y = A x
      · rw [supportedPart_eq_self (s := {y | B y = A x}) (single_mem_supported k _ hl),
          levelPart_single, hl]
      · rw [supportedPart_eq_zero (t := {y}) (Set.disjoint_singleton_right.2 hl)
          (single_mem_supported k _ rfl), map_zero]
        refine supportedPart_eq_zero (t := ((g (single y 1)).support : Set G''))
          (Set.disjoint_left.2 fun z hz hz' => hl (le_antisymm hyA ?_)) fun z hz => hz
        exact (show C z = A x from hz) ▸ hg y z hz'
  rw [levelPart_single, levelPart_single, LinearMap.comp_apply]
  exact key _ (hf x)

end FurtherNotions.LinkKnotFloer

end
