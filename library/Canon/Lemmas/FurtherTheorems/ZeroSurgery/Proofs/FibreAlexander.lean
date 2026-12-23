/-
The commutator subgroup of the group of a surface bundle over the circle.
-/
import Canon.Lemmas.Surface.FirstHomology
import Canon.Lemmas.Topology.CircleBundleSequence
import Canon.Topology.FiberBundle.Classical

/-!
# The commutator subgroup of a surface bundle over the circle

Let `M` be a bundle over the circle whose fibre is a closed surface of genus `g`, and let `M` have
infinite cyclic first homology.  The commutator subgroup of the fundamental group of `M` is then
the fundamental group of the fibre, so its abelianisation is free of rank `2 g`.

## Main result

* `FurtherTheorems.ZeroSurgery.nonempty_addEquiv_abelianization_ker`
-/

namespace FurtherTheorems.ZeroSurgery

/-- Two homomorphisms of a group onto the integers have the same kernel if one kernel contains the
other. -/
theorem ker_eq_of_ker_le {G : Type*} [Group G] {φ ψ : G →* Multiplicative ℤ}
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ) (h : φ.ker ≤ ψ.ker) :
    ψ.ker = φ.ker := by
  refine le_antisymm (fun x hx => ?_) h
  obtain ⟨t, ht⟩ := hφ (Multiplicative.ofAdd 1)
  have key : ∀ y, ψ y = ψ t ^ (φ y).toAdd := fun y => by
    have hy : y * t ^ (-(φ y).toAdd) ∈ φ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_zpow, ht, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_neg,
        ofAdd_toAdd, mul_inv_cancel]
    have := h hy
    rwa [MonoidHom.mem_ker, map_mul, map_zpow, mul_eq_one_iff_eq_inv, ← zpow_neg, neg_neg] at this
  obtain ⟨y, hy⟩ := hψ (Multiplicative.ofAdd 1)
  have h1 : (φ y).toAdd * (ψ t).toAdd = 1 := by
    have := congrArg Multiplicative.toAdd ((key y).symm.trans hy)
    rwa [toAdd_zpow, toAdd_ofAdd, smul_eq_mul] at this
  have h2 : (φ x).toAdd * (ψ t).toAdd = 0 := by
    have := congrArg Multiplicative.toAdd ((key x).symm.trans hx)
    rwa [toAdd_zpow, toAdd_one, smul_eq_mul] at this
  exact Multiplicative.toAdd.injective
    ((mul_eq_zero.1 h2).resolve_right (right_ne_zero_of_mul_eq_one h1))

/-- **The commutator subgroup of a surface bundle.**  Let `M` be a bundle over the circle whose
fibre is a closed surface of genus `g`, and let `φ` be a homomorphism of its group onto the integers
whose kernel is the commutator subgroup.  Then the abelianised kernel is free of rank `2 g`. -/
theorem nonempty_addEquiv_abelianization_ker {M F : Type*} [TopologicalSpace M]
    [PathConnectedSpace M] [TopologicalSpace F] {g : ℕ} (hF : Surface.IsOfType F g 0 0)
    {p : C(M, Circle)} (hp : Bundle.IsFiberBundle F p) {x : M}
    {φ : FundamentalGroup M x →* Multiplicative ℤ} (hφ : Function.Surjective φ)
    (hker : φ.ker = commutator (FundamentalGroup M x)) :
    Nonempty (Additive (Abelianization φ.ker) ≃+ (Fin (2 * g) → ℤ)) := by
  have := hF.pathConnectedSpace
  obtain ⟨x₀⟩ : Nonempty F := inferInstance
  obtain ⟨y, i, ψ, hi, hψi, hψ⟩ := Bundle.exists_exact_sequence_of_trivialization hp x₀
  let c : FundamentalGroup M x ≃* FundamentalGroup M y :=
    FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x y)
  have h1 : φ.ker = (c.symm.toMonoidHom.comp i).range := by
    rw [← ker_eq_of_ker_le (ψ := ψ.comp c.toMonoidHom) hφ (hψ.comp c.surjective)
      (hker.trans_le (Abelianization.commutator_subset_ker _))]
    ext a
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker, hψi]
    exact exists_congr fun b => (c.symm_apply_eq (x := i b) (y := a)).symm
  obtain ⟨e⟩ := hF.nonempty_addEquiv_abelianization_of_closed x₀
  let k : φ.ker ≃* FundamentalGroup F x₀ := (MulEquiv.subgroupCongr h1).trans
    (MonoidHom.ofInjective (f := c.symm.toMonoidHom.comp i) (c.symm.injective.comp hi)).symm
  exact ⟨k.abelianizationCongr.toAdditive.trans e⟩

end FurtherTheorems.ZeroSurgery
