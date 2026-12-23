/-
Homomorphisms of the group of a piece of a union which factor over the overlap.
-/
import Canon.Lemmas.FundamentalGroup.VanKampen

/-!
# Homomorphisms which factor over the overlap

Let a space be the union of two open path connected sets `U` and `V` with path connected overlap.
If on the loops of the overlap a homomorphism `f` of the group of `U` depends only on the value of
a homomorphism of the group of `V`, then `f` extends to the group of the space and so vanishes on
the loops which are null-homotopic there.

## Main results

* `FundamentalGroup.eq_one_of_map_eq_one_union`
-/

open Set Function

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X] {H K : Type*} [Group H] [Group K] {U V : Set X} {x₀ : X}

/-- **Loops null in a union.**  A homomorphism of the group of `U` vanishes on what dies in the
union of `U` and `V` if on the overlap it factors through one of the group of `V`. -/
theorem eq_one_of_map_eq_one_union (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    (hUc : IsPathConnected U) (hVc : IsPathConnected V) (hUVc : IsPathConnected (U ∩ V))
    (hx₀ : x₀ ∈ U ∩ V) (f : FundamentalGroup U ⟨x₀, hx₀.1⟩ →* H)
    (s : FundamentalGroup V ⟨x₀, hx₀.2⟩ →* K)
    (hs : Surjective (s.comp (map (ContinuousMap.inclusion inter_subset_right)
      (⟨x₀, hx₀⟩ : ↥(U ∩ V)))))
    (hfs : ∀ c : FundamentalGroup ↥(U ∩ V) ⟨x₀, hx₀⟩,
      s (map (ContinuousMap.inclusion inter_subset_right) _ c) = 1 →
        f (map (ContinuousMap.inclusion inter_subset_left) _ c) = 1)
    {g : FundamentalGroup U ⟨x₀, hx₀.1⟩}
    (hg : map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, X)) ⟨x₀, hx₀.1⟩ g = 1) : f g = 1 := by
  let l := f.comp (map (ContinuousMap.inclusion inter_subset_left) (⟨x₀, hx₀⟩ : ↥(U ∩ V)))
  let r := s.comp (map (ContinuousMap.inclusion inter_subset_right) (⟨x₀, hx₀⟩ : ↥(U ∩ V)))
  let k : K →* H := r.liftOfSurjective hs ⟨l, fun c hc => hfs c hc⟩
  have hk : ∀ c, k (r c) = l c := r.liftOfRightInverse_comp_apply _ _ _
  obtain ⟨h, ⟨h1, -⟩, -⟩ := existsUnique_monoidHom_of_isOpen_union hU hV hUV hUc hVc hUVc hx₀.1
    hx₀.2 f (k.comp s) fun c => (hk c).symm
  rw [← h1, MonoidHom.comp_apply, hg, map_one]

end FundamentalGroup
