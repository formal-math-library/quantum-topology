/-
Classes represented by given generators.
-/
import Canon.FloerAnalysis.Naturality.LevelMap
import Canon.HeegaardFloer.ContactClass

/-!
# Classes on a set of generators

In the homology of a complex on pairs of a generator and a level some classes are represented by
cycles whose generators lie in a given set.  A map given by coefficients carries such classes to
such classes when its coefficients lead from the one set to the other, whatever their values are.

Over the field with two elements the classes on one generator are zero and the class of the
generator, if it is a cycle.  So an isomorphism that carries the classes on one generator to those
on another, and whose inverse does the same, carries the class of the first to that of the second:
nothing has to be counted.

## Main definitions

* `FurtherProofs.ContactClass.IsClassOn T h`: the class `h` has a cycle on the generators in `T`.

## Main results

* `FurtherProofs.ContactClass.IsClassOn.map`: maps given by coefficients.
* `FurtherProofs.ContactClass.IsClassOn.eq_zero_or`: the classes on one generator.
* `FurtherProofs.ContactClass.eq_of_forall_isClassOn`: the class of a generator is carried along.
-/

open FloerAnalysis HeegaardFloer
open scoped Polynomial

noncomputable section

namespace FurtherProofs.ContactClass

section Basic

variable {R : Type*} [CommRing R] {G G' : Type*} {L : Set ℤ} {c : G → G → ℤ → R}
  {c' : G' → G' → ℤ → R} {T U : Set G} {T' : Set G'}

/-- The class `h` is represented by a cycle whose generators lie in `T`. -/
def IsClassOn (T : Set G) (h : levelHomology c L) : Prop :=
  ∃ (v : G × L →₀ R) (hv : Module.AEval'.of (lowerLevel R G L) v ∈
      stableCycles (lowerLevel R G L) (levelDifferential c L)),
    (∀ p ∈ v.support, p.1 ∈ T) ∧ Submodule.Quotient.mk ⟨_, hv⟩ = h

theorem IsClassOn.mono {h : levelHomology c L} (hh : IsClassOn T h) (hTU : T ⊆ U) :
    IsClassOn U h :=
  let ⟨v, hv, hT, e⟩ := hh
  ⟨v, hv, fun p hp => hTU (hT p hp), e⟩

private theorem mk_zero (hv : Module.AEval'.of (lowerLevel R G L) 0 ∈
    stableCycles (lowerLevel R G L) (levelDifferential c L)) :
    (Submodule.Quotient.mk ⟨_, hv⟩ : levelHomology c L) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (by
    have : (⟨_, hv⟩ : ↥(stableCycles (lowerLevel R G L) (levelDifferential c L))) = 0 :=
      Subtype.ext (map_zero _)
    rw [this]
    exact Submodule.zero_mem _)

theorem isClassOn_zero : IsClassOn T (0 : levelHomology c L) :=
  ⟨0, by simp, by simp, mk_zero _⟩

/-- The only class on no generator is zero. -/
theorem IsClassOn.eq_zero {h : levelHomology c L} (hh : IsClassOn ∅ h) : h = 0 := by
  obtain ⟨v, hv, hT, rfl⟩ := hh
  obtain rfl : v = 0 := Finsupp.support_eq_empty.1
    (Finset.eq_empty_of_forall_notMem fun p hp => hT p hp)
  exact mk_zero hv

/-- A generator has at most one class. -/
theorem eq_of_isGeneratorClass {x : G} {h h' : levelHomology c Flavour.hat.levels}
    (hh : IsGeneratorClass x h) (hh' : IsGeneratorClass x h') : h = h' :=
  let ⟨_, e⟩ := hh
  let ⟨_, e'⟩ := hh'
  e.symm.trans e'

/-- The class of a generator in `T` is a class on `T`. -/
theorem isClassOn_of_isGeneratorClass {x : G} {h : levelHomology c Flavour.hat.levels}
    (hh : IsGeneratorClass x h) (hx : x ∈ T) : IsClassOn T h := by
  obtain ⟨hv, e⟩ := hh
  refine ⟨_, hv, fun p hp => ?_, e⟩
  have := Finsupp.support_single_subset hp
  rw [Finset.mem_singleton] at this
  rwa [this]

/-- **Maps given by coefficients** carry the classes on `T` to classes on `T'` when no coefficient
leads from `T` out of `T'`. -/
theorem IsClassOn.map {k : G → G' → ℤ → R} {m : levelHomology c L →ₗ[R[X]] levelHomology c' L}
    (hm : InducesOnHomology (levelMap k L) m)
    (hk : ∀ x ∈ T, ∀ y ∉ T', ∀ i ∈ L, ∀ j ∈ L, k x y (i - j) = 0) {h : levelHomology c L}
    (hh : IsClassOn T h) : IsClassOn T' (m h) := by
  obtain ⟨v, hv, hT, rfl⟩ := hh
  obtain ⟨hfv, e⟩ := hm.2.2 v hv
  refine ⟨_, hfv, fun q hq => ?_, e.symm⟩
  by_contra hqT
  refine Finsupp.mem_support_iff.1 hq ?_
  rw [levelMap, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finsupp.smul_apply, smul_eq_zero_of_right]
  by_cases hfin : (Function.support fun p' : G' × L =>
      Finsupp.single p' (k p.1 p'.1 ((p.2 : ℤ) - p'.2))).Finite
  · rw [finsum_eq_sum _ hfin, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun p' _ => ?_
    by_cases hpq : p' = q
    · rw [hpq, Finsupp.single_eq_same, hk p.1 (hT p hp) q.1 hqT p.2 p.2.2 q.2 q.2.2]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hpq)]
  · rw [finsum_of_infinite_support hfin, Finsupp.coe_zero, Pi.zero_apply]

end Basic

section ModTwo

variable {G G' : Type*} {c : G → G → ℤ → ZMod 2} {c' : G' → G' → ℤ → ZMod 2} {T : Set G}
  {T' : Set G'} {x : G} {x' : G'}

/-- **The classes on one generator** are zero and the class of the generator. -/
theorem IsClassOn.eq_zero_or {h : levelHomology c Flavour.hat.levels} (hh : IsClassOn T h)
    (hT : T ⊆ {x}) : h = 0 ∨ IsGeneratorClass x h := by
  obtain ⟨v, hv, hvT, rfl⟩ := hh
  obtain ⟨r, rfl⟩ : ∃ r, v = Finsupp.single (x, ⟨0, rfl⟩) r := by
    refine ⟨v (x, ⟨0, rfl⟩), Finsupp.ext fun p => ?_⟩
    by_cases hp : p = (x, ⟨0, rfl⟩)
    · rw [hp, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne hp]
      by_contra h0
      exact hp (Prod.ext (hT (hvT p (Finsupp.mem_support_iff.2 h0))) (Subtype.ext p.2.2))
  obtain rfl | rfl : r = 0 ∨ r = 1 := (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r
  · left
    have h0 : Finsupp.single (x, (⟨0, rfl⟩ : Flavour.hat.levels)) (0 : ZMod 2) = 0 :=
      Finsupp.single_zero _
    simp only [h0] at hv ⊢
    exact mk_zero hv
  · exact Or.inr ⟨hv, rfl⟩

/-- **The class of a generator is carried along.**  When an isomorphism and its inverse carry the
classes on the one of two generators to those on the other, the class of the first goes to the
class of the second. -/
theorem eq_of_forall_isClassOn
    (e : levelHomology c Flavour.hat.levels ≃ₗ[(ZMod 2)[X]] levelHomology c' Flavour.hat.levels)
    (h₁ : ∀ h, IsClassOn {x} h → IsClassOn {x'} (e h))
    (h₂ : ∀ h, IsClassOn {x'} h → IsClassOn {x} (e.symm h))
    {h : levelHomology c Flavour.hat.levels} {h' : levelHomology c' Flavour.hat.levels}
    (hx : IsGeneratorClass x h) (hx' : IsGeneratorClass x' h') : e h = h' := by
  rcases (h₁ h (isClassOn_of_isGeneratorClass hx rfl)).eq_zero_or subset_rfl with h0 | h0
  · rcases (h₂ h' (isClassOn_of_isGeneratorClass hx' rfl)).eq_zero_or subset_rfl with h0' | h0'
    · rw [h0, e.symm.map_eq_zero_iff.1 h0']
    · rw [← e.apply_symm_apply h', eq_of_isGeneratorClass h0' hx]
  · exact eq_of_isGeneratorClass h0 hx'

end ModTwo

end FurtherProofs.ContactClass

end
