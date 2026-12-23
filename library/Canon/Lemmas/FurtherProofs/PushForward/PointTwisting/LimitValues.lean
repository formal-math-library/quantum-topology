/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.CompactOperators

/-!
# Values on the group of a limit that are taken once

## Main results

* `KTheory.AlgAction.IsLimitCone.existsUnique_eq`: a criterion for two homomorphisms.
-/

namespace KTheory.AlgAction

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {A A' : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [CompleteSpace A] [NonUnitalNormedRing A'] [NormedSpace ℂ A']
  [IsScalarTower ℂ A' A'] [SMulCommClass ℂ A' A'] {α : AlgAction G A} {α' : AlgAction G A'}
  {ι : Type*} [Preorder ι] [Nonempty ι] {Bs : ι → Type*} [∀ i, NonUnitalNormedRing (Bs i)]
  [∀ i, NormedSpace ℂ (Bs i)] [∀ i, IsScalarTower ℂ (Bs i) (Bs i)]
  [∀ i, SMulCommClass ℂ (Bs i) (Bs i)] [∀ i, CompleteSpace (Bs i)] {βs : ∀ i, AlgAction G (Bs i)}
  {t : ∀ {i j}, i ≤ j → Bs i →ₙₐ[ℂ] Bs j} {s : ∀ i, Bs i →ₙₐ[ℂ] A}

/-- A homomorphism `P` takes each value of an injective homomorphism `Q` on the group of a limit
once, when there are maps back from the groups of the system that fit `P` and `Q` and reach every
element from a late part of the system. -/
theorem IsLimitCone.existsUnique_eq (hL : IsLimitCone Bs α βs t s) {M : Type*} [AddCommGroup M]
    (P : α'.k0 →+ M) (Q : α.k0 →+ M) (hQ : ∀ z, Q z = 0 → z = 0) (F : ∀ i, (βs i).k0 →+ α'.k0)
    (hPQ : ∀ i y, P (F i y) = Q (k0Map (s i) (hL.equivariant_cone i) y))
    (hF : ∀ x, ∃ i, ∃ y : (βs i).k0, ∀ j (h : i ≤ j),
      F j (k0Map (t h) (hL.equivariant_map h) y) = x) (z : α.k0) : ∃! x, P x = Q z := by
  obtain ⟨i, y, rfl⟩ := hL.exists_k0Map_eq z
  refine ⟨F i y, hPQ i y, fun x hx => ?_⟩
  obtain ⟨i', y', hy'⟩ := hF (x - F i y)
  have h0 : k0Map (s i') (hL.equivariant_cone i') y' = 0 := hQ _ (by
    have h := hPQ i' (k0Map (t le_rfl) (hL.equivariant_map le_rfl) y')
    rw [hy', map_sub, hx, hPQ, sub_self, k0Map_k0Map, k0Map_congr _ (hL.equivariant_cone i')
      (hL.cone_map le_rfl)] at h
    exact h.symm)
  obtain ⟨j, h, hj⟩ := hL.exists_k0Map_eq_zero y' h0
  have h1 := hy' j h
  rw [hj, map_zero] at h1
  exact sub_eq_zero.1 h1.symm

end KTheory.AlgAction
