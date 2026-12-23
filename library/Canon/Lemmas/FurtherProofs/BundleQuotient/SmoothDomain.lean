/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Convolution.Reduced.ArcDomain

/-!
# Smooth algebras with joined points

A smooth algebra over an algebraically closed field is a domain as soon as any two of its points are
members of one family over an integral base.

## Main results

* `Algebra.isDomain_of_smooth_of_joined`: smooth algebras with joined points are domains.
-/

universe u

/-- **A smooth algebra with joined points is a domain**: any two points are values of one map to a
domain. -/
theorem Algebra.isDomain_of_smooth_of_joined (k : Type u) [Field k] [IsAlgClosed k] {B : Type u}
    [CommRing B] [Algebra k B] [Algebra.Smooth k B] [Nontrivial B]
    (h : ∀ x y : B →ₐ[k] k, ∃ (T : Type u) (_ : CommRing T) (_ : IsDomain T) (_ : Algebra k T)
      (f : B →ₐ[k] T) (s t : T →ₐ[k] k), s.comp f = x ∧ t.comp f = y) : IsDomain B := by
  have key : ∀ e : B, IsIdempotentElem e → ∀ x : B →ₐ[k] k, x e = 0 → e = 0 := fun e he x hx =>
    HopfPoint.eq_zero_of_forall_algHom_eq_zero_of_smooth (K := k) fun y => by
      obtain ⟨T, _, _, _, f, s, t, rfl, rfl⟩ := h x y
      rcases IsIdempotentElem.iff_eq_zero_or_one.1 (he.map f) with h0 | h1
      · simp [h0]
      · simp [h1] at hx
  refine Algebra.isDomain_of_smooth_of_isIdempotentElem k fun e he => ?_
  by_contra! hn
  have h0 : ∀ x : B →ₐ[k] k, x e ≠ 0 := fun x hx => hn.1 (key e he x hx)
  have h1 : ∀ x : B →ₐ[k] k, x (1 - e) = 0 := fun x => by
    have := IsIdempotentElem.iff_eq_zero_or_one.1 (he.map x)
    simp [this.resolve_left (h0 x)]
  exact hn.2 (sub_eq_zero.1 (HopfPoint.eq_zero_of_forall_algHom_eq_zero_of_smooth h1)).symm
