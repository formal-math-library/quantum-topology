import Canon.Lemmas.GarsideBaxter.Garside.GermInterval
import Canon.Lemmas.GarsideBaxter.Garside.GluedSplit
import Canon.Lemmas.GarsideBaxter.Garside.SplitFlag
import Canon.Lemmas.GarsideBaxter.Polyhedron.IntervalSubgroup

/-!
# The graded image of a horizontal splitting

The interval below an element of a Coxeter group, for the reflection length, is balanced. If it
has a horizontal splitting whose completed germ has meets, it has a graded image in a group with
a finitely null flag complex.

* `GarsideBaxter.coxeterBalanced`: the interval as a balanced interval.
* `GarsideBaxter.exists_isGradedMap_of_horizontal`: the graded image.
-/

namespace GarsideBaxter

open Polyhedron PreGerm Horizontal

variable {B W : Type*} [_root_.Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (w : W)

/-- The interval `[1, w]` of the reflection length as a balanced interval. -/
noncomputable def coxeterBalanced : BalancedInterval W where
  len := reflectionLength cs
  delta := w
  len_one := reflectionLength_one cs
  eq_one := eq_one_of_reflectionLength_eq_zero cs
  mul_le := reflectionLength_mul_le cs
  balanced x := by
    rw [show w * x⁻¹ = x * (x⁻¹ * w) * x⁻¹ by group, reflectionLength_conj, add_comm]

variable {cs w} {ι : Type*} [Fintype ι] [Nonempty ι]
  (H : (coxeterBalanced cs w).toPreGerm.Horizontal ι)

/-- A horizontal splitting with meets in the completed germ gives a graded image of the interval
in a group, remembering products, with a finitely null flag complex. -/
theorem exists_isGradedMap_of_horizontal
    (hmeet : ∀ p q : H.Glued, ∃ d, (∃ x, H.GluedMul d x p) ∧ (∃ y, H.GluedMul d y q) ∧
      ∀ e, (∃ x, H.GluedMul e x p) → (∃ y, H.GluedMul e y q) → ∃ z, H.GluedMul e z d) :
    ∃ (G : Subgroup (GluedGroup hmeet)) (φ : W → G) (deg : G → ℤ), IsGradedMap cs w φ deg ∧
      (∀ a ∈ reflectionInterval cs w, ∀ b ∈ reflectionInterval cs w,
        ∀ c ∈ reflectionInterval cs w, φ a * φ b = φ c → a * b = c) ∧
      IsFinitelyNull (flag (φ '' reflectionInterval cs w)) := by
  classical
  let ψ : W → GluedGroup hmeet := fun a =>
    if h : a ∈ reflectionInterval cs w then oldGen hmeet ⟨a, h⟩ else 1
  have hψ : ∀ a (h : a ∈ reflectionInterval cs w), ψ a = oldGen hmeet ⟨a, h⟩ := fun a h =>
    dif_pos h
  have himage : ψ '' reflectionInterval cs w = (gluedSplit hmeet).wPart := by
    rw [gluedSplit_wPart]
    ext g
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, (hψ a ha).symm⟩
    · rintro ⟨⟨a, ha⟩, rfl⟩
      exact ⟨a, ha, hψ a ha⟩
  have hgraded : IsGradedMap cs w ψ fun g => (H.degHom hmeet g).toAdd := by
    refine ⟨fun a ha b hb hab hl => ?_, fun a ha b hb h => ?_, fun g h => by simp, fun a ha => ?_⟩
    · rw [hψ a ha, hψ b hb, hψ _ hab]
      exact (oldGen_mul hmeet (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (c := ⟨a * b, hab⟩)
        ⟨rfl, hl.symm⟩).symm
    · rw [hψ a ha, hψ b hb] at h
      exact congrArg Subtype.val (oldGen_injective hmeet h)
    · rw [hψ a ha, degHom_oldGen]
      rfl
  have hmem : ∀ u ∈ reflectionInterval cs w,
      ψ u ∈ Subgroup.closure (gluedSplit hmeet).wPart := fun u hu =>
    Subgroup.subset_closure (himage ▸ Set.mem_image_of_mem ψ hu)
  refine ⟨_, _, _, hgraded.codRestrict hmem, fun a ha b hb c hc h => ?_, ?_⟩
  · have h' := congrArg Subtype.val h
    simp only [Subgroup.coe_mul, coe_toSubgroup (hmem a ha), coe_toSubgroup (hmem b hb),
      coe_toSubgroup (hmem c hc), hψ a ha, hψ b hb, hψ c hc] at h'
    exact ((oldGen_mul_iff hmeet).1 h').1
  · convert (gluedSplit hmeet).isFinitelyNull_flag using 2
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [Set.mem_preimage, coe_toSubgroup (hmem u hu), ← himage]
      exact Set.mem_image_of_mem ψ hu
    · intro hx
      obtain ⟨u, hu, he⟩ := (Set.ext_iff.1 himage (x : GluedGroup hmeet)).2 hx
      exact ⟨u, hu, Subtype.ext ((coe_toSubgroup (hmem u hu)).trans he)⟩

end GarsideBaxter
