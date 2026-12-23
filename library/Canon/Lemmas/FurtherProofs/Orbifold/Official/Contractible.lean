/-
Official complexes with homotopies which the automorphisms of the marked bundles keep.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ClassNumbers

/-!
# Contractible complexes

The official complex is the sum of the complexes of all marked bundles, and each of them is the
quotient of a complex over the orbifold by a group.  If the identity of this complex is homotopic to
zero by a homotopy which the group keeps, for all bundles, then the official complex is exact.  The
square of the differential need not be zero.

## Main result

* `FurtherProofs.Orbifold.Official.ker_le_range_of_forall_isQuotient`
-/

open Set

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {C : Type*} {d : (C →₀ ZMod 2) →ₗ[ZMod 2] C →₀ ZMod 2}

namespace IsQuotient

section Image

variable {X : Type*} [Fintype X] {D : Matrix X X (ZMod 2)} {p : X → C}

/-- The image of a chain in the quotient. -/
private def image (p : X → C) : (X → ZMod 2) →ₗ[ZMod 2] C →₀ ZMod 2 :=
  Finsupp.lmapDomain (ZMod 2) (ZMod 2) p ∘ₗ
    (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) X).symm

private theorem image_apply (v : X → ZMod 2) :
    image p v = (Finsupp.equivFunOnFinite.symm v).mapDomain p := rfl

private theorem image_single [DecidableEq X] (s : X) (a : ZMod 2) :
    image p (Pi.single s a) = .single (p s) a := by
  rw [image_apply, Finsupp.equivFunOnFinite_symm_single, Finsupp.mapDomain_single]

/-- A linear map of the quotient which is given by a matrix on the generators. -/
private theorem comp_image {f : (C →₀ ZMod 2) →ₗ[ZMod 2] C →₀ ZMod 2} {A : Matrix X X (ZMod 2)}
    (hf : ∀ s, f (.single (p s) 1) = image p (A s)) (v : X → ZMod 2) :
    f (image p v) = image p (Matrix.vecMul v A) := by
  classical
  refine LinearMap.congr_fun (f := f ∘ₗ image p) (g := image p ∘ₗ Matrix.vecMulLinear A)
    (LinearMap.pi_ext' fun s => LinearMap.ext_ring ?_) v
  show f (image p (Pi.single s 1)) = image p (Matrix.vecMul (Pi.single s 1) A)
  rw [image_single, hf, Matrix.single_one_vecMul]
  rfl

/-- The chains on the quotient. -/
private theorem exists_image_eq {x : C →₀ ZMod 2} (hx : ↑x.support ⊆ range p) :
    ∃ v, image p v = x := by
  classical
  suffices h : x ∈ LinearMap.range (image p) from h
  rw [← Finsupp.sum_single x]
  refine Submodule.sum_mem _ fun c hc => ?_
  obtain ⟨s, rfl⟩ := hx hc
  exact ⟨_, image_single s _⟩

private theorem support_image_subset (v : X → ZMod 2) : ↑(image p v).support ⊆ range p := by
  classical
  refine (Finset.coe_subset.2 Finsupp.mapDomain_support).trans ?_
  rw [Finset.coe_image]
  exact image_subset_range _ _

end Image

variable {X : Type*} [Fintype X] [DecidableEq X] {D : Matrix X X (ZMod 2)} {p : X → C}
  {Γ : Subgroup (Equiv.Perm X)} (h : IsQuotient d D p Γ)
include h

/-- **Cycles on the quotient are boundaries** if the group keeps a homotopy from zero to the
identity. -/
private theorem mem_range {H : Matrix X X (ZMod 2)} (hH : ∀ γ ∈ Γ, ∀ s t, H (γ s) (γ t) = H s t)
    (h1 : D * H + H * D = 1) {x : C →₀ ZMod 2} (hx : ↑x.support ⊆ range p) (h0 : d x = 0) :
    x ∈ d.range := by
  classical
  have h2 {γ : Equiv.Perm X} (hγ : γ ∈ Γ) (t : X) : image p (H t) = image p (H (γ t)) := by
    have h3 : Finsupp.equivFunOnFinite.symm (H (γ t)) =
        (Finsupp.equivFunOnFinite.symm (H t)).mapDomain γ := Finsupp.ext fun u => by
      obtain ⟨u, rfl⟩ := γ.surjective u
      rw [Finsupp.mapDomain_apply γ.injective]
      exact hH γ hγ t u
    have h4 : p ∘ γ = p := funext fun u => (h.apply_eq_iff.2 ⟨γ, hγ, rfl⟩).symm
    rw [image_apply, image_apply, h3, ← Finsupp.mapDomain_comp, h4]
  let K := Finsupp.linearCombination (ZMod 2) fun c =>
    if hc : c ∈ range p then image p (H hc.choose) else 0
  have hK (s : X) : K (.single (p s) 1) = image p (H s) := by
    have hs : p s ∈ range p := ⟨s, rfl⟩
    obtain ⟨γ, hγ, h3⟩ := h.apply_eq_iff.1 hs.choose_spec
    rw [Finsupp.linearCombination_single, one_smul, dif_pos hs, h2 hγ, h3]
  obtain ⟨v, rfl⟩ := exists_image_eq hx
  have h3 : d (K (image p v)) + K (d (image p v)) = image p v := by
    rw [comp_image hK, comp_image h.differential_eq, comp_image h.differential_eq, comp_image hK,
      ← map_add, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.vecMul_add, add_comm, h1,
      Matrix.vecMul_one]
  rw [h0, map_zero, add_zero] at h3
  exact ⟨_, h3⟩

omit [DecidableEq X] in
/-- **The part of a cycle** on the quotient is a cycle. -/
private theorem differential_filter_eq_zero [DecidablePred (· ∈ range p)] {x : C →₀ ZMod 2}
    (h0 : d x = 0) : d (x.filter (· ∈ range p)) = 0 := by
  ext c
  by_cases hc : c ∈ range p
  · obtain ⟨s, rfl⟩ := hc
    have h1 : d (x.filter (· ∉ range p)) (p s) = 0 := by
      rw [← Finsupp.sum_single (x.filter (· ∉ range p)), Finsupp.sum, map_sum,
        Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun c hc => ?_
      rw [Finsupp.support_filter, Finset.mem_filter] at hc
      rw [← mul_one (Finsupp.filter _ x c), ← smul_eq_mul, ← Finsupp.smul_single, map_smul,
        Finsupp.smul_apply, h.differential_apply hc.2, smul_zero]
    have h2 := congrArg (fun y => d y (p s)) (x.filter_add_filter_not (· ∈ range p))
    rwa [map_add, Finsupp.add_apply, h1, add_zero, h0] at h2
  · obtain ⟨v, hv⟩ := exists_image_eq (p := p) (x := x.filter (· ∈ range p)) fun c hc => by
      rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hc
      exact hc.2
    rw [← hv, comp_image h.differential_eq]
    exact Finsupp.notMem_support_iff.1 fun h1 => hc (support_image_subset _ h1)

end IsQuotient

/-- **Exactness**: cycles are boundaries if for every bundle the group keeps a homotopy from zero to
the identity. -/
theorem ker_le_range_of_forall_isQuotient (h : ∀ c, ∃ (X : Type) (_ : Fintype X)
    (_ : DecidableEq X) (D H : Matrix X X (ZMod 2)) (p : X → C) (Γ : Subgroup (Equiv.Perm X)),
      IsQuotient d D p Γ ∧ c ∈ range p ∧ (∀ γ ∈ Γ, ∀ s t, H (γ s) (γ t) = H s t) ∧
        D * H + H * D = 1) : d.ker ≤ d.range := by
  classical
  intro x h0
  induction hn : x.support.card using Nat.strong_induction_on generalizing x with | _ n ih
  rcases x.support.eq_empty_or_nonempty with hx | ⟨c, hc⟩
  · rw [Finsupp.support_eq_empty.1 hx]
    exact zero_mem _
  obtain ⟨X, _, _, D, H, p, Γ, h1, hp, hH, h2⟩ := h c
  have h3 := h1.differential_filter_eq_zero h0
  have h4 := x.filter_add_filter_not (· ∈ range p)
  rw [← h4]
  refine add_mem (h1.mem_range hH h2 (fun c hc => ?_) h3) (ih _ ?_ ?_ rfl)
  · rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hc
    exact hc.2
  · rw [← hn, Finsupp.support_filter]
    exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨c, hc, not_not.2 hp⟩)
  · have h5 := congrArg d h4
    rw [map_add, h3, zero_add] at h5
    exact h5.trans h0

end FurtherProofs.Orbifold.Official
