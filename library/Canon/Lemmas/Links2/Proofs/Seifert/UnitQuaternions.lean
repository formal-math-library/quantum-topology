/-
Tuples of unit quaternions with the relations of a Seifert group.
-/
import Canon.Lemmas.Gauge.SeifertRigid.Reduction
import Canon.Published2.Seifert.FundamentalGroup

/-!
# Representations of a Seifert group in the unit quaternions

`Quaternion.IsSeifertTuple L b H Xs` says that the unit quaternions `H` and `Xs` satisfy the
relations of the fundamental group of the Seifert manifold over the sphere with the invariants `b`
and `L`.  These are the relations `Published2.Seifert.SatisfiesRelations` in the group of unit
quaternions, for a base of genus `0`.

## Main results

* `Published2.Links.Seifert.isSeifertTuple_iff`: the two conditions agree.
-/

open scoped Quaternion

namespace Published2.Links.Seifert

/-- A quaternion is unitary exactly when its norm is one. -/
theorem mem_unitary_iff_normSq {X : ℍ[ℝ]} : X ∈ unitary ℍ[ℝ] ↔ Quaternion.normSq X = 1 := by
  rw [Unitary.mem_iff, Quaternion.star_mul_self, Quaternion.self_mul_star, and_self]
  rw [← Quaternion.coe_one, Quaternion.coe_inj]

/-- **Representations in the unit quaternions.**  Quaternions `H` and `Xs` are a tuple of unit
quaternions with the relations of the Seifert group exactly when they are elements of the group of
unit quaternions that satisfy these relations. -/
theorem isSeifertTuple_iff (L : List (ℕ × ℤ)) (b : ℤ) (H : ℍ[ℝ]) (Xs : List ℍ[ℝ]) :
    Quaternion.IsSeifertTuple L b H Xs ↔
      ∃ (h : unitary ℍ[ℝ]) (a : Fin L.length → unitary ℍ[ℝ]), (h : ℍ[ℝ]) = H ∧
        List.ofFn (fun i => (a i : ℍ[ℝ])) = Xs ∧
          Published2.Seifert.SatisfiesRelations b L.get a Fin.elim0 Fin.elim0 h := by
  have hprod : ∀ {r : ℕ} (a : Fin r → unitary ℍ[ℝ]),
      (List.ofFn fun i => (a i : ℍ[ℝ])).prod = ((List.ofFn a).prod : unitary ℍ[ℝ]) := fun a => by
    rw [Submonoid.coe_list_prod, List.map_ofFn]
    rfl
  constructor
  · rintro ⟨hH, hX, hp⟩
    obtain ⟨hlen, hX⟩ := List.forall₂_iff_get.1 hX
    have hget : ∀ i : Fin L.length, _ := fun i => hX i (hlen.symm ▸ i.2) i.2
    have hXs : List.ofFn (fun i : Fin L.length => Xs.get ⟨i, hlen.symm ▸ i.2⟩) = Xs :=
      List.ext_get (by simp [hlen]) fun i h1 h2 => by simp
    refine ⟨⟨H, mem_unitary_iff_normSq.2 hH⟩,
      fun i => ⟨_, mem_unitary_iff_normSq.2 (hget i).1⟩, rfl, hXs, ?_⟩
    refine ⟨fun i => Subtype.ext (hget i).2.1, fun i => i.elim0, fun i => i.elim0,
      fun i => Subtype.ext ?_, Subtype.ext ?_⟩
    · simpa [Unitary.coe_zpow] using (hget i).2.2
    · rw [List.ofFn_zero, List.prod_nil, mul_one, ← hprod, Unitary.coe_zpow]
      exact (congrArg List.prod hXs).trans hp
  · rintro ⟨h, a, rfl, rfl, hS⟩
    refine ⟨mem_unitary_iff_normSq.1 h.2, List.forall₂_iff_get.2 ⟨by simp, fun i h1 h2 => ?_⟩, ?_⟩
    · have h3 := congrArg Subtype.val (hS.pow_mul_zpow ⟨i, h2⟩)
      rw [List.get_ofFn]
      exact ⟨mem_unitary_iff_normSq.1 (a _).2, congrArg Subtype.val (hS.commute_a ⟨i, h2⟩),
        by simpa [Unitary.coe_zpow] using h3⟩
    · have h3 := hS.prod_mul_prod
      rw [List.ofFn_zero, List.prod_nil, mul_one] at h3
      rw [hprod, h3, Unitary.coe_zpow]

end Published2.Links.Seifert
