/-
The basis of wedges of the exterior algebra of a free module, and its multiplication in
characteristic two.
-/
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-!
# Wedges of basis vectors

Let `b` be a basis, indexed by a linearly ordered type `I`, of a module `M` over a commutative
ring `R`.  The wedges `e_S` of basis vectors, one for each finite set `S` of indices, form a
basis of the exterior algebra of `M`.  This file records what the odd Khovanov complex needs
of this basis:

* `e_∅ = 1`, `e_{i} = ι (b i)`, and `e_S` lies in degree `#S`;
* the degree `k` part is spanned by the `e_S` with `#S = k`, so has rank `binom(#I, k)`;
* when `2 = 0` in `R` there are no signs: `e_S e_T = e_{S ∪ T}` or `0`, and the algebra map
  induced by `f : I → J` sends `e_S` to `e_{f S}` when `f` is injective on `S` and to `0`
  otherwise.
-/

namespace KhovanovOdd

open Module ExteriorAlgebra

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrder I]
  (b : Basis I R M)

/-- The wedge of no basis vectors is `1`. -/
theorem basis_wedge_empty : b.ExteriorAlgebra ∅ = 1 := by
  rw [basis_apply_ofCard b (n := 0) (s := ∅) rfl]
  exact ιMulti_zero_apply _

/-- The wedge of one basis vector is that vector. -/
theorem basis_wedge_singleton (i : I) : b.ExteriorAlgebra {i} = ι R (b i) := by
  rw [basis_apply_ofCard b (n := 1) (s := {i}) (Finset.card_singleton i)]
  have h : Set.powersetCard.ofFinEmbEquiv.symm
      (Set.powersetCard.ofCard (Finset.card_singleton i)) 0 = i := by
    have h' := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
      (Set.powersetCard.ofCard (Finset.card_singleton i)) i).2
      (Finset.mem_singleton_self i)
    obtain ⟨j, hj⟩ := h'
    rwa [Subsingleton.elim 0 j]
  simp only [ιMulti_family, ιMulti_apply, List.ofFn_succ, List.ofFn_zero, List.prod_cons,
    List.prod_nil, mul_one, Function.comp_apply, h]

/-- The wedge of the basis vectors of a set `S` has degree `#S`. -/
theorem basis_wedge_mem (s : Finset I) : b.ExteriorAlgebra s ∈ ⋀[R]^s.card M := by
  have h := basis_eq_coe_basis b (m := s.card) (Set.powersetCard.ofCard rfl)
  rw [Set.powersetCard.val_ofCard] at h
  rw [h]
  exact Subtype.coe_prop _

/-- The part of degree `k` is spanned by the wedges of sets of `k` basis vectors. -/
theorem exteriorPower_eq_span_wedge (k : ℕ) :
    ⋀[R]^k M = Submodule.span R (b.ExteriorAlgebra '' {s : Finset I | s.card = k}) := by
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
  · have h : (⟨x, hx⟩ : ⋀[R]^k M) ∈ Submodule.span R (Set.range (b.exteriorPower k)) := by
      rw [Basis.span_eq]
      trivial
    have hx' : x ∈ Submodule.map (⋀[R]^k M).subtype
        (Submodule.span R (Set.range (b.exteriorPower k))) :=
      ⟨⟨x, hx⟩, h, rfl⟩
    rw [Submodule.map_span, ← Set.range_comp] at hx'
    refine Submodule.span_mono ?_ hx'
    rintro _ ⟨s, rfl⟩
    exact ⟨s.val, Set.powersetCard.card_eq s, basis_eq_coe_basis b s⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact hs ▸ basis_wedge_mem b s

/-- An element has degree `k` exactly when its coordinates at the wedges of other degrees
vanish. -/
theorem mem_exteriorPower_iff_repr (k : ℕ) (x : ExteriorAlgebra R M) :
    x ∈ ⋀[R]^k M ↔ ∀ s, b.ExteriorAlgebra.repr x s ≠ 0 → s.card = k := by
  rw [exteriorPower_eq_span_wedge b k, b.ExteriorAlgebra.mem_span_image]
  exact ⟨fun h s hs => h (Finsupp.mem_support_iff.2 hs),
    fun h s hs => h s (Finsupp.mem_support_iff.1 hs)⟩

section CharTwo

variable (h2 : (2 : R) = 0)

include h2 in
/-- Over a ring with `2 = 0` a sign acts trivially. -/
theorem units_zsmul_eq_self {N : Type*} [AddCommGroup N] [Module R N] (u : ℤˣ) (x : N) :
    u • x = x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact one_smul _ x
  · have h : x + x = 0 := by
      rw [← two_smul R x, h2, zero_smul]
    rw [Units.smul_def, Units.val_neg, Units.val_one, neg_one_zsmul]
    exact neg_eq_of_add_eq_zero_left h

include h2 in
/-- Over a ring with `2 = 0` two wedges multiply without sign. -/
theorem basis_wedge_mul (s t : Finset I) :
    b.ExteriorAlgebra s * b.ExteriorAlgebra t =
      if Disjoint s t then b.ExteriorAlgebra (s ∪ t) else 0 := by
  split_ifs with h
  · have key := basis_mul_of_disjoint b (Set.powersetCard.ofCard (s := s) rfl)
      (Set.powersetCard.ofCard (s := t) rfl) h
    rw [Set.powersetCard.val_ofCard, Set.powersetCard.val_ofCard] at key
    rw [key, units_zsmul_eq_self h2]
    congr 1
    exact Finset.disjUnion_eq_union s t h
  · have key := basis_mul_of_not_disjoint b (Set.powersetCard.ofCard (s := s) rfl)
      (Set.powersetCard.ofCard (s := t) rfl) h
    rwa [Set.powersetCard.val_ofCard, Set.powersetCard.val_ofCard] at key

include h2 in
/-- Over a ring with `2 = 0`, a basis vector times a wedge. -/
theorem ι_mul_basis_wedge (i : I) (s : Finset I) :
    ι R (b i) * b.ExteriorAlgebra s =
      if i ∈ s then 0 else b.ExteriorAlgebra (insert i s) := by
  rw [← basis_wedge_singleton b i, basis_wedge_mul b h2]
  by_cases hi : i ∈ s
  · rw [if_neg (by simpa using hi), if_pos hi]
  · rw [if_pos (by simpa using hi), if_neg hi, Finset.singleton_union]

variable {M' J : Type*} [AddCommGroup M'] [Module R M'] [LinearOrder J] (b' : Basis J R M')

include h2 in
/-- Over a ring with `2 = 0`, an algebra map that sends the basis vector `i` to the basis vector
`f i` sends the wedge of `S` to the wedge of `f S` when `f` is injective on `S`, and to `0`
otherwise. -/
theorem algHom_basis_wedge (F : ExteriorAlgebra R M →ₐ[R] ExteriorAlgebra R M') (f : I → J)
    (hF : ∀ i, F (ι R (b i)) = ι R (b' (f i))) (s : Finset I) :
    (Set.InjOn f s → F (b.ExteriorAlgebra s) = b'.ExteriorAlgebra (s.image f)) ∧
      (¬ Set.InjOn f s → F (b.ExteriorAlgebra s) = 0) := by
  induction s using Finset.induction_on with
  | empty => simp [basis_wedge_empty]
  | @insert i s hi ih =>
    have e : b.ExteriorAlgebra (insert i s) = ι R (b i) * b.ExteriorAlgebra s := by
      rw [ι_mul_basis_wedge b h2, if_neg hi]
    rw [e, map_mul, hF, Finset.coe_insert, Set.injOn_insert (by simpa using hi),
      Finset.image_insert]
    constructor
    · rintro ⟨hs, hfi⟩
      rw [ih.1 hs, ι_mul_basis_wedge b' h2, if_neg (by simpa using hfi)]
    · intro h
      by_cases hs : Set.InjOn f s
      · have hfi : f i ∈ s.image f := by
          by_contra hc
          exact h ⟨hs, by simpa using hc⟩
        rw [ih.1 hs, ι_mul_basis_wedge b' h2, if_pos hfi]
      · rw [ih.2 hs, mul_zero]

end CharTwo

end KhovanovOdd
