/-
Linking parameters with one entry.
-/
import Canon.Published3.Hopf.LinkingParameters

/-!
# One pair of linked vertices

The linking parameter of two vertices that can be linked is arbitrary.

## Main definition

* `Published3.Links.singleLink`: the family with one parameter.
-/

namespace Published3.Links

variable {k Γ I : Type*} [Field k] [CommGroup Γ] [Fintype I] [LinearOrder I]
  {C : _root_.QuantumGroup.CartanDatum I} {D : CartanTypeDatum k Γ C}

/-- The family of linking parameters with the entry `c` at one pair of vertices. -/
def singleLink {i j : I} (hij : i < j) (hc : C.component i ≠ C.component j)
    (hg : D.g i * D.g j ≠ 1) (hχ : D.χ i * D.χ j = 1) (c : k) : D.LinkingParameters where
  scalar a b := if a = i ∧ b = j then c else 0
  eq_zero_of_le a b h := if_neg <| by
    rintro ⟨rfl, rfl⟩
    exact h.not_gt hij
  eq_zero_of_component_eq a b h := if_neg <| by
    rintro ⟨rfl, rfl⟩
    exact hc h
  eq_zero_of_g_mul_eq_one a b h := if_neg <| by
    rintro ⟨rfl, rfl⟩
    exact hg h
  eq_zero_of_χ_mul_ne_one a b h := if_neg <| by
    rintro ⟨rfl, rfl⟩
    exact h hχ

@[simp] theorem singleLink_scalar {i j : I} (hij : i < j) (hc : C.component i ≠ C.component j)
    (hg : D.g i * D.g j ≠ 1) (hχ : D.χ i * D.χ j = 1) (c : k) :
    (singleLink hij hc hg hχ c).scalar i j = c :=
  if_pos ⟨rfl, rfl⟩

end Published3.Links
