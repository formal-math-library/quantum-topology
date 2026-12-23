import Canon.Lemmas.GroupHomology.CocycleExtension
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree

/-!
# Degree two for the trivial representation over a ring isomorphic to `ℤ`

For a ring `k` isomorphic to `ℤ` (such as `ULift ℤ`, which lives in the universe of the group)
the second homology of a group in `k` is the group of cycle classes, and a cocycle of which
every cocycle is a multiple up to a coboundary generates the second cohomology.

## Main statements

* `FurtherProofs.DInvariant.GroupHomologyTwo.exists_generator_H2`
-/

open Finsupp

namespace FurtherProofs.DInvariant.GroupHomologyTwo

universe u

variable {k G : Type u} [CommRing k] [Group G] (e : k ≃+* ℤ)

include e

/-- A cocycle of the trivial representation as a cocycle with integer values. -/
def cocycleOfRep (c : groupCohomology.cocycles₂ (Rep.trivial k G k)) : GroupTwoCocycle G ℤ where
  toFun g h := e (c (g, h))
  map_assoc g h j := by
    have := congrArg e ((groupCohomology.mem_cocycles₂_iff (A := Rep.trivial k G k) ⇑c).1 c.2 g h j)
    simp at this
    omega

omit e in
@[simp] theorem cocycleOfRep_apply (e : k ≃+* ℤ)
    (c : groupCohomology.cocycles₂ (Rep.trivial k G k)) (g h : G) :
    cocycleOfRep e c g h = e (c (g, h)) := rfl

/-- **A generator of the second cohomology.** -/
theorem exists_generator_H2 (u : GroupTwoCocycle G ℤ)
    (hspan : ∀ c : GroupTwoCocycle G ℤ, ∃ (n : ℤ) (b : G → ℤ),
      ∀ g h, c g h = n * u g h + (b g + b h - b (g * h)))
    (hfree : ∀ (n : ℤ) (b : G → ℤ), (∀ g h, n * u g h = b g + b h - b (g * h)) → n = 0)
    (c : groupCohomology.cocycles₂ (Rep.trivial k G k)) {m : ℤ}
    (hc : ∃ b : G → ℤ, ∀ g h, cocycleOfRep e c g h = m * u g h + (b g + b h - b (g * h))) :
    ∃ v : groupCohomology.H2 (Rep.trivial k G k), (∀ x, ∃ n : ℤ, x = n • v) ∧
      (∀ n : ℤ, n • v = 0 → n = 0) ∧
      groupCohomology.H2π (Rep.trivial k G k) c = m • v := by
  let A := Rep.trivial k G k
  let w : groupCohomology.cocycles₂ A :=
    ⟨fun p => e.symm (u p.1 p.2), (groupCohomology.mem_cocycles₂_iff (A := A) _).2 fun g h j => by
      refine e.injective ?_
      simp [A]
      exact eq_sub_iff_add_eq.1 (eq_sub_iff_add_eq'.2 (u.map_assoc g h j))⟩
  have cls : ∀ (x : groupCohomology.cocycles₂ A) (n : ℤ),
      (∃ b : G → ℤ, ∀ g h, e (x (g, h)) = n * u g h + (b g + b h - b (g * h))) →
        groupCohomology.H2π A x = n • groupCohomology.H2π A w := by
    rintro x n ⟨b, hb⟩
    rw [← map_zsmul, groupCohomology.H2π_eq_iff]
    let b' : G → k := fun g => e.symm (b g)
    refine ⟨b', funext fun p => e.injective ?_⟩
    obtain ⟨g, h⟩ := p
    show e (b' h - b' (g * h) + b' g) = e (x (g, h) - n • w.1 (g, h))
    simp only [b', map_add, map_sub, map_zsmul, smul_eq_mul, RingEquiv.apply_symm_apply, w, hb]
    ring
  refine ⟨groupCohomology.H2π A w, fun x => ?_, fun n hn => ?_, cls c m hc⟩
  · induction x using groupCohomology.H2_induction_on with
    | h x =>
      obtain ⟨n, b, hb⟩ := hspan (cocycleOfRep e x)
      exact ⟨n, cls x n ⟨b, hb⟩⟩
  · rw [← map_zsmul, groupCohomology.H2π_eq_zero_iff] at hn
    obtain ⟨b, hb⟩ := hn
    refine hfree n (fun g => e (b g)) fun g h => ?_
    have h' : e (b h - b (g * h) + b g) = e (n • w.1 (g, h)) := congrArg e (congrFun hb (g, h))
    simp only [map_add, map_sub, map_zsmul, smul_eq_mul, RingEquiv.apply_symm_apply, w] at h'
    linarith

end FurtherProofs.DInvariant.GroupHomologyTwo
