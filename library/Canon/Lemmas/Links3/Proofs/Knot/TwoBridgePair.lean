import Canon.Lemmas.Links3.Proofs.Knot.TwoBridgeRelation
import Canon.Other.Proofs.Lemmas.CharacterVariety.TwoBridge.Pair
import Canon.Published3.Knot.TwoBridgePair

/-!
# Pairs of meridians of a two-bridge knot

In the proofs a two-bridge pair `a`, `b` for the continued fraction `l` generates a group, is
conjugate up to inversion, and satisfies the relation of the rational tangle of `l` in the universal
way. Officially the group has the presentation `⟨a, b | w a = b w⟩` for a word `w`.

## Main results

* `Published3.Links.TwoBridge.isTwoBridgePair_iff_exists_lift`: the universal property of the
  official pairs.
* `Published3.Links.TwoBridge.exists_isTwoBridgePair_iff`: for every continued fraction that has a
  pair at all, the pairs of the proofs are the official ones, of a word that depends only on the
  continued fraction, with the second element or its inverse in the first place.
-/

open Canon Canon.UnorientedVirtualTangleDiagram

namespace Published3.Links.TwoBridge

/-- The relator of a word vanishes on two elements exactly when they satisfy its relation. -/
theorem lift_relator_eq_one_iff {H : Type*} [Group H] (w : FreeGroup (Fin 2)) (x y : H) :
    FreeGroup.lift ![x, y] (w * .of 0 * (.of 1 * w)⁻¹) = 1 ↔
      Published3.TwoBridgeRelation w x y := by
  rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul, Published3.TwoBridgeRelation]
  simp

/-- Two elements are generators exactly when every element is a word in them. -/
theorem lift_surjective_iff {G : Type*} [Group G] (a b : G) :
    Function.Surjective (FreeGroup.lift ![a, b]) ↔ Subgroup.closure {a, b} = ⊤ := by
  rw [FreeGroup.lift_surjective_iff_closure_range_eq_top, Matrix.range_cons, Matrix.range_cons,
    Matrix.range_empty, Set.union_empty, Set.singleton_union]

/-- **The official pairs by a universal property**: they generate the group, satisfy the relation,
and every two elements that satisfy it are their images under a homomorphism. -/
theorem isTwoBridgePair_iff_exists_lift {G : Type} [Group G] {w : FreeGroup (Fin 2)} {a b : G} :
    IsTwoBridgePair w a b ↔ Subgroup.closure {a, b} = ⊤ ∧ Published3.TwoBridgeRelation w a b ∧
      ∀ (H : Type) [Group H] (u v : H), Published3.TwoBridgeRelation w u v →
        ∃ φ : G →* H, φ a = u ∧ φ b = v := by
  rw [IsTwoBridgePair, lift_surjective_iff]
  refine and_congr_right fun hs => ⟨fun h => ⟨?_, fun H _ u v huv => ?_⟩, fun h => ?_⟩
  · rw [← lift_relator_eq_one_iff, ← MonoidHom.mem_ker, h]
    exact Subgroup.subset_normalClosure rfl
  · have hs' := (lift_surjective_iff a b).2 hs
    have hk : (FreeGroup.lift ![a, b]).ker ≤ (FreeGroup.lift ![u, v]).ker := by
      rw [h]
      exact Subgroup.normalClosure_le_normal
        (Set.singleton_subset_iff.2 ((lift_relator_eq_one_iff w u v).2 huv))
    have hφ := MonoidHom.liftOfRightInverse_comp_apply _ _ (Function.rightInverse_surjInv hs')
      ⟨_, hk⟩
    exact ⟨_, by simpa using hφ (.of 0), by simpa using hφ (.of 1)⟩
  · refine le_antisymm ?_ (Subgroup.normalClosure_le_normal
      (Set.singleton_subset_iff.2 ((lift_relator_eq_one_iff w a b).2 h.1)))
    set N := Subgroup.normalClosure {w * .of 0 * (.of 1 * w)⁻¹}
    have hN : FreeGroup.lift ![(QuotientGroup.mk' N) (.of 0), (QuotientGroup.mk' N) (.of 1)] =
        QuotientGroup.mk' N := FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp
    obtain ⟨φ, ha, hb⟩ := h.2 _ (QuotientGroup.mk' N (.of 0)) (QuotientGroup.mk' N (.of 1))
      ((lift_relator_eq_one_iff w _ _).1 (by
        rw [hN, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
        exact Subgroup.subset_normalClosure rfl))
    have hφ : φ.comp (FreeGroup.lift ![a, b]) = QuotientGroup.mk' N :=
      FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp [ha, hb]
    intro g hg
    rw [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker, ← hφ, MonoidHom.comp_apply,
      MonoidHom.mem_ker.1 hg, map_one]

/-- A power with exponent `1` or `-1` is undone by the same power. -/
theorem zpow_units_zpow_units {G : Type*} [Group G] (x : G) (ε : ℤˣ) :
    (x ^ (ε : ℤ)) ^ (ε : ℤ) = x := by
  rw [← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]

/-- **Pairs of meridians.** If some group has a two-bridge pair of the proofs for the continued
fraction `l`, then these pairs `a`, `b` are, in every group, the official pairs `b`, `a` or
`b⁻¹`, `a` of one word. -/
theorem exists_isTwoBridgePair_iff {l : List ℤ} {G₀ : Type} [Group G₀] {a₀ b₀ : G₀}
    (h₀ : CharacterVariety.IsTwoBridgePair l a₀ b₀) :
    ∃ (w : FreeGroup (Fin 2)) (ε : ℤˣ), ∀ (G : Type) [Group G] (a b : G),
      CharacterVariety.IsTwoBridgePair l a b ↔ IsTwoBridgePair w (b ^ (ε : ℤ)) a := by
  obtain ⟨g, j, ε, h⟩ := exists_pairEnds_eq l
  have hj : j = 1 := by
    by_contra hj
    obtain rfl : j = 0 := by omega
    obtain ⟨φ, ha, hb⟩ := h₀.exists_lift (Multiplicative ℤ) 1 (.ofAdd 1)
      ((relation_iff h _ _).2 (by simp))
    have h1 := h₀.apply_eq_or_eq_inv φ
    rw [ha, hb, inv_one, or_self] at h1
    exact one_ne_zero (α := ℤ) (Multiplicative.ofAdd.injective h1)
  subst hj
  let w : FreeGroup (Fin 2) := FreeGroup.lift ![FreeGroup.of 1, FreeGroup.of 0 ^ (ε : ℤ)] g
  have key : ∀ (G : Type) [Group G] (x y : G), UnorientedVirtualTangleDiagram.TwoBridgeRelation l
      (x, y) ↔ Published3.TwoBridgeRelation w (y ^ (ε : ℤ)) x := fun G _ x y => by
    have e : (FreeGroup.lift ![y ^ (ε : ℤ), x]).comp
        (FreeGroup.lift ![FreeGroup.of 1, FreeGroup.of 0 ^ (ε : ℤ)]) = FreeGroup.lift ![x, y] :=
      FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp [zpow_units_zpow_units]
    rw [relation_iff h, Published3.TwoBridgeRelation, ← e]
    rfl
  refine ⟨w, ε, fun G _ a b => ?_⟩
  have hcl : Subgroup.closure {b ^ (ε : ℤ), a} = Subgroup.closure {a, b} := by
    have hb := zpow_mem (K := Subgroup.closure {b ^ (ε : ℤ), a})
      (Subgroup.subset_closure (Set.mem_insert _ _)) (ε : ℤ)
    rw [zpow_units_zpow_units] at hb
    refine le_antisymm ((Subgroup.closure_le _).2 (Set.pair_subset ?_ ?_))
      ((Subgroup.closure_le _).2 (Set.pair_subset ?_ hb))
    exacts [zpow_mem (Subgroup.subset_closure (by simp)) _, Subgroup.subset_closure (by simp),
      Subgroup.subset_closure (by simp)]
  rw [isTwoBridgePair_iff_exists_lift, hcl, ← key]
  refine ⟨fun h' => ⟨h'.closure_eq_top, h'.relation, fun H _ u v huv => ?_⟩, fun h' =>
    ⟨h'.1, h'.2.1, ?_, fun H _ u v huv => ?_⟩⟩
  · obtain ⟨φ, ha, hb⟩ := h'.exists_lift H v (u ^ (ε : ℤ))
      ((key H _ _).2 (by rwa [zpow_units_zpow_units]))
    exact ⟨φ, by rw [map_zpow, hb, zpow_units_zpow_units], ha⟩
  · have hc : IsConj (b ^ (ε : ℤ)) a :=
      isConj_iff.2 ⟨_, mul_inv_eq_iff_eq_mul.2 ((key G a b).1 h'.2.1)⟩
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact .inl (by simpa using hc)
    · obtain ⟨c, hc⟩ := isConj_iff.1 hc
      exact .inr (isConj_iff.2 ⟨c, by simp [← hc, mul_assoc]⟩)
  · obtain ⟨φ, hb, ha⟩ := h'.2.2 H (v ^ (ε : ℤ)) u ((key H _ _).1 huv)
    rw [map_zpow] at hb
    exact ⟨φ, ha, by rw [← zpow_units_zpow_units (φ b) ε, hb, zpow_units_zpow_units]⟩

end Published3.Links.TwoBridge
