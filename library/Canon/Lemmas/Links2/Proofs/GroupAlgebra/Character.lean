import Canon.Published2.GroupVonNeumann.Character
import Canon.Subfactor.Witnesses.CyclicQuotient

/-!
# The action of the characters on a group von Neumann algebra

The examples of crossed products by cyclic groups conjugate the von Neumann algebra of a group by
the operator of a character. This is the official automorphism given by the character.

## Main results

* `Published2.Links.GroupAlgebra.coe_phaseAut_eq`: the two maps agree.
-/

namespace Published2.Links.GroupAlgebra

open _root_.GroupVonNeumann (GroupL2 groupVN mem_groupVN_iff phaseOp phaseAut coe_phaseAut)
open Published2.GroupVonNeumann (algebra characterAut leftRegular mulUnitary)

variable {G : Type*} [Group G]

/-- The von Neumann algebra of the examples lies in the official one. -/
theorem mem_algebra_of_mem_groupVN {x : GroupL2 G →L[ℂ] GroupL2 G}
    (hx : x ∈ groupVN (⊤ : Subgroup G)) : x ∈ algebra G := by
  refine (StarSubalgebra.mem_centralizer_iff ℂ).2 fun y hy => ?_
  have key : ∀ z ∈ StarSubalgebra.centralizer ℂ
      (Set.range fun g => (leftRegular G g : GroupL2 G →L[ℂ] GroupL2 G)), z * x = x * z :=
    fun z hz => mem_groupVN_iff.1 hx z fun h _ =>
      ((StarSubalgebra.mem_centralizer_iff ℂ).1 hz _ ⟨h, rfl⟩).1
  exact ⟨key y hy, key _ (star_mem hy)⟩

/-- For every character `χ` of `G`, the map `GroupVonNeumann.phaseAut χ` of the von Neumann algebra
of `G` is the official automorphism given by `χ`. -/
theorem coe_phaseAut_eq (χ : G →* Circle) (x : (groupVN (⊤ : Subgroup G)).toSubalgebra) :
    (phaseAut χ x : GroupL2 G →L[ℂ] GroupL2 G) =
      characterAut χ ⟨x, mem_algebra_of_mem_groupVN x.2⟩ := by
  have h : phaseOp χ⁻¹ = star (mulUnitary χ : GroupL2 G →L[ℂ] GroupL2 G) := by
    rw [← Unitary.coe_star, Unitary.star_eq_inv, ← map_inv]
    rfl
  rw [coe_phaseAut, h]
  rfl

end Published2.Links.GroupAlgebra
