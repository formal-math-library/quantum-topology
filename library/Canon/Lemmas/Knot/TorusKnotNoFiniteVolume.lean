/-
The complement of a torus knot has no complete hyperbolic structure of finite volume.
-/
import Canon.Lemmas.Alexander.TorusKnot
import Canon.Lemmas.Hyperbolic.CentralCovolume
import Canon.Lemmas.Hyperbolic.StructureTransport
import Canon.Lemmas.Knot.TorusKnotGroup

/-!
# Torus knot complements have no complete hyperbolic structure of finite volume

The group `⟨x, y | x ^ p = y ^ q⟩` of the torus knot `T(p, q)` has a central element other than
the identity: `x ^ p` when `p q ≠ 0`, and a generator of the group, which is then infinite cyclic,
when `p q = 0`.  The group of a complete hyperbolic structure on the complement of the knot is
isomorphic to the opposite of this group, so it has a nontrivial centre, and a group of isometries
of hyperbolic 3-space that acts freely and properly discontinuously and has a nontrivial centre
has infinite covolume (`Hyperbolic.CompleteStructure.volume_eq_top_of_central`).

## Main results

* `PresentedGroup.exists_ne_one_forall_mul_comm_zpowRelator`: the centre of
  `⟨x, y | x ^ p = y ^ q⟩` is not trivial for coprime `p`, `q`.
* `Hyperbolic.CompleteStructure.exists_mem_ne_one_forall_mul_comm`: a nontrivial central element
  of the fundamental group gives one of the group of a complete hyperbolic structure.
* `Knot.volume_eq_top_of_completeStructure_complement_torusKnot`: every complete hyperbolic
  structure on the complement of a torus knot has infinite volume.
-/

open scoped Manifold

/-- For coprime integers `p`, `q` the group `⟨x, y | x ^ p = y ^ q⟩` has a central element other
than the identity. -/
theorem PresentedGroup.exists_ne_one_forall_mul_comm_zpowRelator (p q : ℤ)
    (h : Int.gcd p q = 1) :
    ∃ z : PresentedGroup {FreeGroup.zpowRelator p q}, z ≠ 1 ∧ ∀ g, g * z = z * g := by
  set x : PresentedGroup {FreeGroup.zpowRelator p q} := PresentedGroup.of 0 with hx
  set y : PresentedGroup {FreeGroup.zpowRelator p q} := PresentedGroup.of 1 with hy
  have hrel : x ^ p = y ^ q := PresentedGroup.of_zero_zpow_eq_of_one_zpow p q
  -- an element that commutes with the two generators is central
  have central : ∀ z : PresentedGroup {FreeGroup.zpowRelator p q}, x * z = z * x →
      y * z = z * y → ∀ g, g * z = z * g := by
    intro z hzx hzy g
    have hg : g ∈ Subgroup.closure
        (Set.range (PresentedGroup.of : Fin 2 → PresentedGroup {FreeGroup.zpowRelator p q})) := by
      rw [PresentedGroup.closure_range_of]
      exact Subgroup.mem_top g
    have hc : Subgroup.closure
        (Set.range (PresentedGroup.of : Fin 2 → PresentedGroup {FreeGroup.zpowRelator p q})) ≤
        Subgroup.centralizer {z} := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
      intro w hw
      rw [Set.mem_singleton_iff] at hw
      subst hw
      fin_cases i
      · exact hzx.symm
      · exact hzy.symm
    exact (Subgroup.mem_centralizer_iff.1 (hc hg) z rfl).symm
  have hφx : Alexander.torusGroupHom p q x = Multiplicative.ofAdd q :=
    Alexander.torusGroupHom_of_zero p q
  have hφy : Alexander.torusGroupHom p q y = Multiplicative.ofAdd p :=
    Alexander.torusGroupHom_of_one p q
  by_cases hp : p = 0
  · -- `q = ±1`, so `y = 1` and `x` generates
    subst hp
    have hq : q = 1 ∨ q = -1 := by
      rw [Int.gcd_zero_left] at h
      omega
    have hy1 : y = 1 := by
      rw [zpow_zero] at hrel
      rcases hq with rfl | rfl
      · rw [zpow_one] at hrel
        exact hrel.symm
      · rw [zpow_neg_one, eq_comm, inv_eq_one] at hrel
        exact hrel
    refine ⟨x, fun hx1 => ?_, central x rfl (by rw [hy1, one_mul, mul_one])⟩
    have h1 : Multiplicative.ofAdd q = 1 := by rw [← hφx, hx1, map_one]
    have h2 : q = 0 := by simpa using h1
    omega
  by_cases hq : q = 0
  · -- `p = ±1`, so `x = 1` and `y` generates
    subst hq
    have hp' : p = 1 ∨ p = -1 := by
      rw [Int.gcd_zero_right] at h
      omega
    have hx1 : x = 1 := by
      rw [zpow_zero] at hrel
      rcases hp' with rfl | rfl
      · rw [zpow_one] at hrel
        exact hrel
      · rw [zpow_neg_one, inv_eq_one] at hrel
        exact hrel
    refine ⟨y, fun hy1 => ?_, central y (by rw [hx1, one_mul, mul_one]) rfl⟩
    have h1 : Multiplicative.ofAdd p = 1 := by rw [← hφy, hy1, map_one]
    have h2 : p = 0 := by simpa using h1
    exact hp h2
  · refine ⟨x ^ p, fun h1 => ?_, central (x ^ p) ?_ ?_⟩
    · have h2 : Multiplicative.ofAdd q ^ p = 1 := by rw [← hφx, ← map_zpow, h1, map_one]
      rw [← Int.ofAdd_mul] at h2
      have h3 : q * p = 0 := by simpa using h2
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact hq h4
      · exact hp h4
    · rw [← zpow_one_add, ← zpow_add_one, add_comm]
    · rw [hrel, ← zpow_one_add, ← zpow_add_one, add_comm]

namespace Hyperbolic.CompleteStructure

variable {X : Type*} [TopologicalSpace X]

/-- If the fundamental group of a space with a complete hyperbolic structure has a central element
other than the identity, then so has the group of the structure: the two groups are opposite to
each other. -/
theorem exists_mem_ne_one_forall_mul_comm (S : CompleteStructure X) (p : UpperHalfSpace)
    {z : FundamentalGroup X (S.proj p)} (hz1 : z ≠ 1) (hzc : ∀ g, g * z = z * g) :
    ∃ w ∈ S.Γ, w ≠ 1 ∧ ∀ g ∈ S.Γ, g * w = w * g := by
  have : IsIsometricSMul S.Γ UpperHalfSpace := ⟨fun g => g.1.isometry⟩
  have e : FundamentalGroup X (S.proj p) ≃* (S.Γ)ᵐᵒᵖ :=
    S.proj_isQuotientCoveringMap.fundamentalGroupEquiv ⟨p, rfl⟩
  refine ⟨((e z).unop : S.Γ), (e z).unop.2, fun h1 => hz1 ?_, fun g hg => ?_⟩
  · apply e.injective
    rw [map_one]
    exact MulOpposite.unop_injective (Subtype.ext h1)
  · have h2 := hzc (e.symm (MulOpposite.op ⟨g, hg⟩))
    have h3 := congrArg (fun c => (e c).unop) h2
    simp only [map_mul, MulEquiv.apply_symm_apply, MulOpposite.unop_mul,
      MulOpposite.unop_op] at h3
    have h4 := congrArg (Subtype.val : S.Γ → UpperHalfSpace ≃ᵢ UpperHalfSpace) h3
    simpa using h4.symm

end Hyperbolic.CompleteStructure

namespace Knot

/-- **Torus knot complements have no complete hyperbolic structure of finite volume.**  Every
complete hyperbolic structure on the complement of the torus knot `T(p, q)` in the 3-sphere has
infinite volume: the centre of its group is not trivial. -/
theorem volume_eq_top_of_completeStructure_complement_torusKnot (p q : ℤ) (h : Int.gcd p q = 1)
    (S : Hyperbolic.CompleteStructure ↥(torusKnot p q h).complement) : S.volume = ⊤ := by
  obtain ⟨Φ⟩ := nonempty_mulEquiv_fundamentalGroup_complement_torusKnot p q h
    (S.proj (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos))
  obtain ⟨z, hz1, hzc⟩ := PresentedGroup.exists_ne_one_forall_mul_comm_zpowRelator p q h
  obtain ⟨w, hw, hw1, hwc⟩ := S.exists_mem_ne_one_forall_mul_comm
    (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos) (z := Φ.symm z)
    (fun h1 => hz1 (by rw [← Φ.apply_symm_apply z, h1, map_one]))
    (fun g => by
      apply Φ.injective
      rw [map_mul, map_mul, Φ.apply_symm_apply]
      exact hzc (Φ g))
  exact S.volume_eq_top_of_central w hw hw1 hwc

end Knot
