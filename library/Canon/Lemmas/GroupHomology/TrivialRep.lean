/-
Mathlib's degree-two homology and cohomology of a trivial representation in terms of the
universal cocycle.
-/
import Canon.Lemmas.GroupHomology.CycleGenerator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Degree two for the trivial representation over a ring isomorphic to `ℤ`

For a ring `k` isomorphic to `ℤ` (such as `ULift ℤ`, which lives in the universe of the group)
the second homology of a group in `k` is the group of cycle classes, and a cocycle of which
every cocycle is a multiple up to a coboundary generates the second cohomology.

## Main statements

* `GroupHomologyTwo.nonempty_H2_addEquiv_cycleClasses`
* `GroupHomologyTwo.exists_generator_H2`
-/

open Finsupp

namespace GroupHomologyTwo

universe u

variable {k G : Type u} [CommRing k] [Group G] (e : k ≃+* ℤ)

include e

/-- The second homology of the trivial representation is the group of cycle classes. -/
theorem nonempty_H2_addEquiv_cycleClasses :
    Nonempty (groupHomology.H2 (Rep.trivial k G k) ≃+ cycleClasses G) := by
  let A := Rep.trivial k G k
  let E : (G × G →₀ k) ≃+ (G × G →₀ ℤ) := Finsupp.mapRange.addEquiv e.toAddEquiv
  let E₁ : (G →₀ k) ≃+ (G →₀ ℤ) := Finsupp.mapRange.addEquiv e.toAddEquiv
  have hd : ∀ x : G × G →₀ k,
      boundaryHom (E x) = E₁ ((groupHomology.d₂₁ A).hom x) := fun x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp only [map_add, hv, hw]
    | single p a =>
      obtain ⟨g, h⟩ := p
      erw [groupHomology.d₂₁_single (A := A) (g, h) a]
      simp only [map_add, map_sub]
      simp [E, E₁, A]
  have hB : ∀ x : G × G →₀ k, x ∈ groupHomology.boundaries₂ A ↔ E x ∈ boundaries G := fun x => by
    constructor
    · rintro ⟨y, rfl⟩
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add v w hv hw => rw [map_add, map_add]; exact AddSubgroup.add_mem _ hv hw
      | single t a =>
        have h : E ((groupHomology.d₃₂ A).hom (single t a)) = e a • tripleBoundary t := by
          erw [groupHomology.d₃₂_single (A := A) t a]
          simp only [map_add, map_sub]
          simp [E, A, tripleBoundary, smul_sub, smul_add]
        rw [h]
        refine AddSubgroup.zsmul_mem _ ?_ _
        exact AddSubgroup.subset_closure ⟨t, rfl⟩
    · intro hx
      suffices h : boundaries G ≤
          (groupHomology.boundaries₂ A).toAddSubgroup.comap E.symm.toAddMonoidHom by
        simpa using h hx
      refine (AddSubgroup.closure_le _).2 ?_
      rintro _ ⟨t, rfl⟩
      show E.symm (tripleBoundary t) ∈ groupHomology.boundaries₂ A
      refine ⟨single t (e.symm 1), E.injective ?_⟩
      rw [E.apply_symm_apply]
      erw [groupHomology.d₃₂_single (A := A) t (e.symm 1)]
      simp only [map_add, map_sub]
      simp [E, A, tripleBoundary]
  let φ : groupHomology.cycles₂ A →+ cycleClasses G :=
    AddMonoidHom.mk' (fun x => ⟨QuotientAddGroup.mk (E x.1), by
      show boundaryHom (E x.1) = 0
      rw [hd, show (groupHomology.d₂₁ A).hom x.1 = 0 from x.2, map_zero]⟩)
      fun x y => Subtype.ext (by simp)
  let π : groupHomology.cycles₂ A →+ groupHomology.H2 A :=
    (groupHomology.H2π A).hom.toAddMonoidHom
  have hπ : Function.Surjective π := fun y => by
    induction y using groupHomology.H2_induction_on with
    | h x => exact ⟨x, rfl⟩
  have hφ : Function.Surjective φ := by
    rintro ⟨z, hz⟩
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective z
    refine ⟨⟨E.symm z, E₁.injective ?_⟩, Subtype.ext (by simp [φ])⟩
    rw [← hd, map_zero, E.apply_symm_apply]
    exact hz
  have hker : π.ker = φ.ker := by
    ext x
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
    refine (groupHomology.H2π_eq_zero_iff x).trans ((hB x.1).trans ?_)
    rw [Subtype.ext_iff]
    exact (QuotientAddGroup.eq_zero_iff _).symm
  exact ⟨((QuotientAddGroup.quotientKerEquivOfSurjective π hπ).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq hker)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hφ)⟩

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
      linarith [u.map_assoc g h j]⟩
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

end GroupHomologyTwo
