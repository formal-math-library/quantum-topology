/-
The topology of homotopy quotients and of vector bundles over orbifolds.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Slice
import Canon.FurtherNotions.ChernClass

/-!
# Hausdorff homotopy quotients and vector bundles

The homotopy quotient of a Hausdorff space by the multiplicative group is Hausdorff, and so is the
total space of a complex vector bundle over an orbifold with a Hausdorff coarse space.  The numbers
act on the total space continuously.

## Main results

* `GromovWitten.t2Space_homotopyQuotient`.
* `IsComplexOrbibundle.t2Space`, `IsComplexOrbibundle.continuousSMul`.
-/

universe u

open Set Topology StableMappingClass.Recon

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

variable {P : Type} [TopologicalSpace P] [MulAction (Unit → ℂˣ) P] [ContinuousSMul (Unit → ℂˣ) P]

/-- A point whose sequence does not vanish at a place lies in the slice. -/
theorem mem_range_sliceMap {k : ℕ} {p : P × (Unit → NonzeroSeq)} (h : (p.2 ()).1 k ≠ 0) :
    toHomotopyQuotient p ∈ range (sliceMap P k) :=
  ⟨_, sliceMap_toSlice ⟨p, h⟩⟩

/-- **The homotopy quotient of a Hausdorff space** is Hausdorff. -/
instance t2Space_homotopyQuotient [T2Space P] : T2Space (HomotopyQuotient Unit P) := by
  refine ⟨fun z z' hne => ?_⟩
  by_cases h : ∃ k, z ∈ range (sliceMap P k) ∧ z' ∈ range (sliceMap P k)
  · obtain ⟨k, ⟨q, rfl⟩, ⟨q', rfl⟩⟩ := h
    exact separated_by_isOpenEmbedding (.of_continuous_injective_isOpenMap (sliceMap P k).continuous
      (injective_sliceMap k) (isOpenMap_sliceMap k)) (ne_of_apply_ne _ hne)
  · let O (a b : ℕ) : Set (P × (Unit → NonzeroSeq)) := {q | ‖(q.2 ()).1 b‖ < ‖(q.2 ()).1 a‖}
    have hO (a b : ℕ) : IsOpen (toHomotopyQuotient '' O a b) := by
      have hc (k : ℕ) : Continuous fun q : P × (Unit → NonzeroSeq) => ‖(q.2 ()).1 k‖ :=
        ((continuous_eval_const k).comp (continuous_subtype_val.comp ((continuous_apply ()).comp
          continuous_snd))).norm
      exact (isOpenQuotientMap_toOrbitSpace (⊤ : Subgroup (Unit → ℂˣ))).isOpenMap _
        (isOpen_lt (hc b) (hc a))
    obtain ⟨k, p, hz⟩ := exists_sliceMap z
    obtain ⟨k', p', hz'⟩ := exists_sliceMap z'
    have h1 : (hyperplaneSeq p.2).1 k' = 0 := by
      by_contra h1
      exact h ⟨k', hz ▸ mem_range_sliceMap h1, p', hz'⟩
    have h1' : (hyperplaneSeq p'.2).1 k = 0 := by
      by_contra h1
      exact h ⟨k, ⟨p, hz⟩, hz' ▸ mem_range_sliceMap h1⟩
    refine ⟨_, _, hO k k', hO k' k, ⟨_, ?_, hz⟩, ⟨_, ?_, hz'⟩, disjoint_left.2 ?_⟩
    · change ‖(hyperplaneSeq p.2).1 k'‖ < ‖(hyperplaneSeq p.2).1 k‖
      rw [h1, hyperplaneSeq_self, norm_zero, norm_one]
      exact one_pos
    · change ‖(hyperplaneSeq p'.2).1 k‖ < ‖(hyperplaneSeq p'.2).1 k'‖
      rw [h1', hyperplaneSeq_self, norm_zero, norm_one]
      exact one_pos
    · rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', h2⟩
      obtain ⟨t, rfl⟩ := toOrbitSpace_eq_iff.1 h2
      change ‖(t.1 () : ℂ) * (q.2 ()).1 k‖ < ‖(t.1 () : ℂ) * (q.2 ()).1 k'‖ at hq'
      rw [norm_mul, norm_mul] at hq'
      exact lt_asymm hq (lt_of_mul_lt_mul_left hq' (norm_nonneg _))

end GromovWitten

namespace IsComplexOrbibundle

variable {V B : Type u} [TopologicalSpace V] [TopologicalSpace B] [MulAction ℂ V] {p : C(V, B)}
  {r : ℕ}

/-- **The total space of a complex vector bundle** over an orbifold with a Hausdorff coarse space is
Hausdorff. -/
theorem t2Space [T2Space B] (hp : IsComplexOrbibundle p r) : T2Space V := by
  obtain ⟨U, _, φ, ψ, h, -⟩ := hp
  refine ⟨fun x y hne => ?_⟩
  by_cases hxy : p x = p y
  · obtain ⟨_, hb, -, hψ, hr, -, -, G, _, _, _, _, ρ, -, hV⟩ := h (p x)
    have hq : IsOpenQuotientMap (rangeFactorization (ψ (p x))) :=
      ⟨rangeFactorization_surjective, (ψ (p x)).continuous.subtype_mk _,
        hψ.subtype_mk _⟩
    have : T2Space (range (ψ (p x))) := (t2Space_iff_of_isOpenQuotientMap hq).2 (by
      have h1 : {q : (U (p x) × (Fin r → ℂ)) × (U (p x) × (Fin r → ℂ)) |
          rangeFactorization (ψ (p x)) q.1 = rangeFactorization (ψ (p x)) q.2} =
          ⋃ g : G, {q | (g • q.1.1, ρ g q.1.2) = q.2} := by
        ext q
        rw [mem_iUnion]
        exact Subtype.ext_iff.trans ((hV _ _ _ _).trans
          (exists_congr fun g => (Prod.ext_iff (x := (g • q.1.1, ρ g q.1.2)) (y := q.2)).symm))
      rw [h1]
      refine isClosed_iUnion_of_finite fun g => isClosed_eq ?_ continuous_snd
      exact ((continuous_const_smul g).comp continuous_fst.fst).prodMk
        ((ρ g).continuous_of_finiteDimensional.comp continuous_fst.snd))
    exact separated_by_isOpenEmbedding hψ.isOpen_range.isOpenEmbedding_subtypeVal
      (x := ⟨x, hr.symm.subset hb⟩) (y := ⟨y, hr.symm.subset (mem_preimage.2 (hxy ▸ hb))⟩)
      (Subtype.coe_ne_coe.1 hne)
  · obtain ⟨O, O', hO, hO', hx, hy, hd⟩ := t2_separation hxy
    exact ⟨_, _, hO.preimage p.continuous, hO'.preimage p.continuous, hx, hy, hd.preimage _⟩

/-- **The numbers act continuously** on the total space. -/
theorem continuousSMul (hp : IsComplexOrbibundle p r) : ContinuousSMul ℂ V := by
  obtain ⟨U, _, φ, ψ, h, -⟩ := hp
  refine ⟨continuous_iff_continuousAt.2 fun ⟨a, x⟩ => ?_⟩
  obtain ⟨-, hb, -, hψ, hr, -, hs, -⟩ := h (p x)
  obtain ⟨⟨u, y⟩, hx⟩ := hr.symm.subset hb
  have h1 : Continuous fun q : ℂ × U (p x) × (Fin r → ℂ) => q.1 • ψ (p x) q.2 :=
    ((ψ (p x)).continuous.comp (by fun_prop : Continuous fun q : ℂ × U (p x) × (Fin r → ℂ) =>
      (q.2.1, q.1 • q.2.2))).congr fun q => hs _ _ _
  rw [← hx]
  exact (Filter.tendsto_map'_iff.2 (h1.tendsto (a, u, y))).mono_left
    ((IsOpenMap.id.prodMap hψ).nhds_le (a, u, y))

end IsComplexOrbibundle
