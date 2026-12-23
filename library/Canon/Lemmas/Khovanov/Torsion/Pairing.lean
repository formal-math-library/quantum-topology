import Canon.Khovanov.Homology
import Canon.Lemmas.Khovanov.MergeSplit
import Mathlib.GroupTheory.OrderOfElement

/-!
# Classes of order two from a pairing modulo four

A chain `y` and a chain `u` one height above it witness a class of order two when the boundary of
`y` is even, the coboundary of `u` is even, and the value of `u` on the boundary of `y` is not
divisible by four: half the boundary of `y` is then a cycle whose double is a boundary, and the
chain `u` separates it from the boundaries modulo two.  The condition is symmetric in `y` and `u`,
which is what makes it pass to the mirror image.

## Main statements

* `KhovanovB.HasTwoTorsionPairing`: the condition.
* `KhovanovB.exists_addOrderOf_eq_two_bracketHomology`: it gives a class of order two.
-/

namespace KhovanovB

open Diagram

/-- A chain `y` in height `i - 1` and a chain `u` in height `i`, both of degree `j`, with even
boundary and even coboundary, such that the value of `u` on the boundary of `y` is not divisible
by four. -/
def HasTwoTorsionPairing (D : PD) (i j : ℤ) : Prop :=
  ∃ y ∈ bracketPiece ℤ D (i - 1) j, ∃ u ∈ bracketPiece ℤ D i j,
    (∀ t, (2 : ℤ) ∣ differential ℤ D y t) ∧
      (∀ x, (2 : ℤ) ∣ ∑ t, incidence D x t * u t) ∧
      ¬ (4 : ℤ) ∣ ∑ t, differential ℤ D y t * u t

/-- A pairing modulo four gives a class of order exactly two in the homology of the bracket. -/
theorem exists_addOrderOf_eq_two_bracketHomology {D : PD} (hD : IsMergeSplit D) {i j : ℤ}
    (h : HasTwoTorsionPairing D i j) :
    ∃ a : bracketHomology ℤ D i j, addOrderOf a = 2 := by
  obtain ⟨y, hy, u, -, hev, hu, hodd⟩ := h
  set z : EnhancedState D → ℤ := fun t => differential ℤ D y t / 2 with hz
  have hzy : (2 : ℤ) • z = differential ℤ D y := by
    funext t
    simp only [hz, Pi.smul_apply, smul_eq_mul]
    exact Int.mul_ediv_cancel' (hev t)
  have hpiece : differential ℤ D y ∈ bracketPiece ℤ D i j := by
    have h1 := hD.differential_mem_bracketPiece ℤ hy
    rwa [sub_add_cancel] at h1
  have hzp : z ∈ bracketPiece ℤ D i j := by
    intro t ht
    refine hpiece t ?_
    rw [← hzy, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero two_ne_zero ht
  have hzk : z ∈ LinearMap.ker (differential ℤ D) := by
    rw [LinearMap.mem_ker]
    have h1 : differential ℤ D (differential ℤ D y) = 0 :=
      LinearMap.congr_fun (hD.differential_comp_differential ℤ) y
    rw [← hzy, map_smul] at h1
    exact (smul_eq_zero.1 h1).resolve_left two_ne_zero
  suffices key : addOrderOf (Submodule.Quotient.mk ⟨z, Submodule.mem_inf.2 ⟨hzk, hzp⟩⟩ :
      ↥(LinearMap.ker (differential ℤ D) ⊓ bracketPiece ℤ D i j) ⧸
        ((bracketPiece ℤ D (i - 1) j).map (differential ℤ D)).comap
          (LinearMap.ker (differential ℤ D) ⊓ bracketPiece ℤ D i j).subtype) = 2 from ⟨_, key⟩
  refine addOrderOf_eq_prime_iff.2 ⟨?_, ?_⟩
  · rw [two_nsmul]
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨y, hy, ?_⟩
    simp [← hzy, two_smul]
  · intro h0
    obtain ⟨y', -, hy'⟩ := (Submodule.Quotient.mk_eq_zero _).1 h0
    refine hodd ?_
    have hy'' : differential ℤ D y' = z := hy'
    obtain ⟨g, hg⟩ : ∃ g : EnhancedState D → ℤ, ∀ x, ∑ t, incidence D x t * u t = 2 * g x :=
      ⟨fun x => (hu x).choose, fun x => (hu x).choose_spec⟩
    refine ⟨∑ x, y' x * g x, ?_⟩
    have h1 : ∑ t, z t * u t = 2 * ∑ x, y' x * g x := by
      rw [← hy'']
      simp only [differential_apply, Int.cast_id, Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      calc ∑ t, y' x * incidence D x t * u t = y' x * ∑ t, incidence D x t * u t := by
            rw [Finset.mul_sum]; simp only [mul_assoc]
        _ = 2 * (y' x * g x) := by rw [hg x]; exact mul_left_comm _ _ _
    simp only [← hzy, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, h1]
    ring

end KhovanovB
