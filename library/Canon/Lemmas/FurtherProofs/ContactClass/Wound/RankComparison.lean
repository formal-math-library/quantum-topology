/-
The map from a cone to its quotient is seen on a second differential.
-/
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Comparing two cones

Let two differentials on `V × V` keep the first factor and be the same `U` on the second one, as
those of one diagram at two basepoints.  Let the second one be exact, and let the two differ on the
first factor at one vector `e` only, which is closed for `U` and for the second one up to multiples
and is not a boundary of `U`.  If the first one is not exact, some cycle of it has a second
coordinate that is not a boundary: by the ranks the map to the quotient cannot vanish on homology.

## Main definitions

* `FurtherProofs.ContactClass.coneMap S M U`: the map `(a, b) ↦ (S a + M b, U b)`.

## Main results

* `FurtherProofs.ContactClass.exists_coneMap_eq_zero_notMem_range`: the comparison.
-/

open Module Submodule LinearMap

namespace FurtherProofs.ContactClass

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The map `(a, b) ↦ (S a + M b, U b)`. -/
def coneMap (S M U : V →ₗ[K] V) : V × V →ₗ[K] V × V :=
  (S.coprod M).prod (U ∘ₗ LinearMap.snd K V V)

theorem coneMap_apply (S M U : V →ₗ[K] V) (a b : V) : coneMap S M U (a, b) = (S a + M b, U b) :=
  rfl

variable [FiniteDimensional K V] {S M U S' M' : V →ₗ[K] V}

/-- When the second coordinates of the cycles are the boundaries of `U`, the cycles are as many as
the cycles of `S` and the boundaries of `U` together. -/
theorem finrank_ker_coneMap (hsq : ∀ x, coneMap S M U (coneMap S M U x) = 0)
    (h : ∀ a b, coneMap S M U (a, b) = 0 → b ∈ range U) :
    finrank K (ker (coneMap S M U)) = finrank K (ker S) + finrank K (range U) := by
  have h1 := finrank_range_add_finrank_ker
    (LinearMap.snd K V V ∘ₗ (ker (coneMap S M U)).subtype)
  have hr : range (LinearMap.snd K V V ∘ₗ (ker (coneMap S M U)).subtype) = range U := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨⟨⟨a, b⟩, hx⟩, rfl⟩
      exact h a b hx
    · rintro _ ⟨b, rfl⟩
      exact ⟨⟨coneMap S M U (0, b), hsq _⟩, rfl⟩
  have hk : finrank K (ker (LinearMap.snd K V V ∘ₗ (ker (coneMap S M U)).subtype)) =
      finrank K (ker S) := by
    refine LinearEquiv.finrank_eq (LinearEquiv.ofBijective
      ((((LinearMap.fst K V V).domRestrict _).domRestrict _).codRestrict (ker S) ?_) ⟨?_, ?_⟩)
    · rintro ⟨⟨⟨a, b⟩, hx⟩, hb⟩
      obtain rfl : b = 0 := hb
      have := congrArg Prod.fst (show coneMap S M U (a, 0) = 0 from hx)
      simpa [coneMap_apply] using this
    · rintro ⟨⟨⟨a, b⟩, hx⟩, hb⟩ ⟨⟨⟨a', b'⟩, hx'⟩, hb'⟩ e
      obtain rfl : b = 0 := hb
      obtain rfl : b' = 0 := hb'
      obtain rfl : a = a' := congrArg Subtype.val e
      rfl
    · rintro ⟨a, ha⟩
      refine ⟨⟨⟨(a, 0), ?_⟩, rfl⟩, rfl⟩
      simp [coneMap_apply, mem_ker.1 ha]
  rw [hr, hk] at h1
  omega

/-- **The comparison of two cones.** -/
theorem exists_coneMap_eq_zero_notMem_range {e : V} {p : V →ₗ[K] K} (hp : p e = 1)
    (hsq : ∀ x, coneMap S M U (coneMap S M U x) = 0)
    (hsq' : ∀ x, coneMap S' M' U (coneMap S' M' U x) = 0)
    (hS : ∀ v, p v = 0 → S' v - S v ∈ span K {e}) (hS'e : S' e = 0) (hM'e : M' e ∈ span K {e})
    (hUe : U e = 0) (he : e ∉ range U)
    (hex : ∀ x, coneMap S' M' U x = 0 → x ∈ range (coneMap S' M' U))
    (hne : ∃ x, coneMap S M U x = 0 ∧ x ∉ range (coneMap S M U)) :
    ∃ a b, coneMap S M U (a, b) = 0 ∧ b ∉ range U := by
  by_contra! h
  have hker := finrank_ker_coneMap hsq h
  have hker' := finrank_ker_coneMap hsq' fun a b hx => by
    obtain ⟨y, hy⟩ := hex _ hx
    exact ⟨y.2, congrArg Prod.snd hy⟩
  have hn := finrank_range_add_finrank_ker (coneMap S M U)
  have hn' := finrank_range_add_finrank_ker (coneMap S' M' U)
  have hnS := finrank_range_add_finrank_ker S
  have hnS' := finrank_range_add_finrank_ker S'
  have hprod : finrank K (V × V) = finrank K V + finrank K V := finrank_prod
  have hrk' : range (coneMap S' M' U) = ker (coneMap S' M' U) :=
    le_antisymm (by rintro _ ⟨x, rfl⟩; exact hsq' x) fun x hx => hex x hx
  rw [hrk'] at hn'
  -- the vector `e` is no value of `S'`
  have heS : e ∉ range S' := fun ⟨v, hv⟩ => by
    obtain ⟨l, hl⟩ := mem_span_singleton.1 hM'e
    obtain ⟨y, hy⟩ := hex (-(l • v), e) (by
      rw [coneMap_apply, hUe, map_neg, map_smul, hv, hl, neg_add_cancel]; rfl)
    exact he ⟨y.2, congrArg Prod.snd hy⟩
  -- so `S'` has at most the rank of `S`
  have hrank : finrank K (range S') ≤ finrank K (range S) := by
    have hinj : finrank K ((range S').map (span K {e}).mkQ) = finrank K (range S') := by
      rw [← range_domRestrict]
      refine finrank_range_of_inj ((injective_iff_map_eq_zero _).2 ?_)
      rintro ⟨x, hx⟩ h0
      obtain ⟨l, rfl⟩ := mem_span_singleton.1 ((Submodule.Quotient.mk_eq_zero _).1 h0)
      rcases eq_or_ne l 0 with rfl | hl
      · simp
      · exact absurd ((Submodule.smul_mem_iff _ hl).1 hx) heS
    rw [← hinj]
    refine (Submodule.finrank_mono (t := (range S).map (span K {e}).mkQ) ?_).trans
      (Submodule.finrank_map_le _ _)
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    refine ⟨S (v - p v • e), ⟨_, rfl⟩, ?_⟩
    have h1 := hS (v - p v • e) (by simp [hp])
    rw [map_sub S', map_smul, hS'e, smul_zero, sub_zero] at h1
    exact ((Submodule.Quotient.eq _).2 h1).symm
  have hle : range (coneMap S M U) ≤ ker (coneMap S M U) := by
    rintro _ ⟨x, rfl⟩
    exact hsq x
  have heq := Submodule.eq_of_le_of_finrank_le hle (by omega)
  obtain ⟨x, hx, hx'⟩ := hne
  exact hx' (heq ▸ hx)

end FurtherProofs.ContactClass
