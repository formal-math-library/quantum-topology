/-
The duals of a Lagrangian in a covering of a spin 4-manifold can be chosen isotropic.
-/
import Canon.Lemmas.Knot.Solvable.SelfNumber

/-!
# Isotropic duals

Let `E → W` be a regular covering of a compact spin 4-manifold, with the Wall form `λ`, and let
`ℓ₁, …, ℓ_k` be classes of degree 2 of `E` with `λ(ℓ_i, ℓ_j) = 0` that have duals `d₁, …, d_k`.
Subtracting suitable combinations of the `ℓ_i` from the duals makes `λ(d_i, d_j) = 0` too.

## Main results

* `Supplements.exists_isotropic_duals`
-/

open AlgebraicTopology CategoryTheory Set Topology TopManifold MixedLemmas
  MixedLemmas.HalfSolvable FurtherNotions.Wall

noncomputable section

namespace Supplements

variable {E W : Type} [TopologicalSpace E] [TopologicalSpace W] {o : Orientation (2 + 2) E}
  {p : C(E, W)} {e₀ : E} {N : Subgroup (FundamentalGroup.Concat W (p e₀))} [N.Normal]

/-- **Isotropic duals.**  In a regular covering of a compact spin 4-manifold, the duals of a family
of classes on which the Wall form vanishes can be chosen such that the form vanishes on them,
too. -/
theorem exists_isotropic_duals (hW : IsSpinFourManifold W) {k : ℕ} {l d : Fin k → H₂ E}
    (hll : ∀ i j, FurtherNotions.Wall.IsIntersectionNumber o p N (l i) (l j) 0)
    (hld : ∀ i j, FurtherNotions.Wall.IsIntersectionNumber o p N (l i) (d j) (if i = j then 1 else 0)) :
    ∃ d' : Fin k → H₂ E,
      (∀ i j, FurtherNotions.Wall.IsIntersectionNumber o p N (l i) (d' j) (if i = j then 1 else 0)) ∧
      ∀ i j, FurtherNotions.Wall.IsIntersectionNumber o p N (d' i) (d' j) 0 := by
  obtain rfl | hk := Nat.eq_zero_or_pos k
  · exact ⟨d, hld, fun i => i.elim0⟩
  have := hW.2.1
  have := hW.1.2.1
  obtain ⟨hp, hs, _, ho, hN, -⟩ := hll ⟨0, hk⟩ ⟨0, hk⟩
  have hE : IsTopologicalManifold (2 + 2) E :=
    isTopologicalManifold_of_isCoveringMap hW.1 hp.isCoveringMap
  obtain ⟨Λ, hΛ, hsymm, hdeck⟩ := exists_wallForm (N := N) hE hW.1 hp hs ho hN
  obtain ⟨φ, hφ⟩ := exists_deckMulEquiv hp hN
  -- the action of the group ring
  have hact (x : H₂ E) (c : MonoidAlgebra ℤ (FundamentalGroup.Concat W (p e₀) ⧸ N)) :
      ∃ z, ∀ y, Λ z y = c * Λ x y := by
    induction c using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, fun y => by simp⟩
    | add a b ha hb =>
      obtain ⟨z, hz⟩ := ha
      obtain ⟨w, hw⟩ := hb
      exact ⟨z + w, fun y => by rw [map_add, AddMonoidHom.add_apply, hz, hw, add_mul]⟩
    | single a n =>
      obtain ⟨τ, rfl⟩ := φ.surjective a
      refine ⟨n • push₂ (τ.1 : C(E, E)) x, fun y => ?_⟩
      rw [map_zsmul, AddMonoidHom.coe_smul, Pi.smul_apply,
        hdeck τ (PathConnectedSpace.somePath _ _), ← hφ, ← smul_mul_assoc,
        MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  choose A hA using hact
  have hll' (i j) : Λ (l i) (l j) = 0 := ((hΛ _ _ _).1 (hll i j)).symm
  have hld' (i j) : Λ (l i) (d j) = if i = j then 1 else 0 := ((hΛ _ _ _).1 (hld i j)).symm
  choose f hf using fun i => exists_selfNumber hW ((hΛ (d i) (d i) _).2 rfl)
  let c (i j : Fin k) := if i = j then f i else if i < j then Λ (d i) (d j) else 0
  let L (i : Fin k) : H₂ E := ∑ j, A (l j) (c i j)
  have hL (i y) : Λ (L i) y = ∑ j, c i j * Λ (l j) y := by
    rw [map_sum, AddMonoidHom.finsetSum_apply]
    exact Finset.sum_congr rfl fun j _ => hA _ _ _
  have hLl (i j) : Λ (L i) (l j) = 0 := by simp [hL, hll']
  have hLd (i j) : Λ (L i) (d j) = c i j := by simp [hL, hld']
  have hlL (i j) : Λ (l i) (L j) = 0 := by
    ext a
    rw [hsymm, hLl]
    rfl
  have hLL (i j) : Λ (L i) (L j) = 0 := by simp [hL, hlL]
  refine ⟨fun i => d i - L i, fun i j => (hΛ _ _ _).2 ?_, fun i j => (hΛ _ _ _).2 ?_⟩
  · rw [map_sub, hlL, sub_zero, hld']
  · ext a
    rw [map_sub, map_sub, AddMonoidHom.sub_apply, AddMonoidHom.sub_apply, hLL, hLd, sub_zero,
      MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, Finsupp.sub_apply,
      hsymm (L j), hLd]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [c, h, h.ne, h.ne', h.not_gt]
    · simp [c, hf]
    · simp [c, h, h.ne, h.ne', h.not_gt, hsymm (d j) (d i)]

end Supplements
