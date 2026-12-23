/-
The residues at the marks of converging differentials.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.PoleLimit

/-!
# Residues of converging differentials

On converging stable curves, the residues at the marks of converging differentials with simple poles
converge.

## Main results

* `GromovWitten.FixedMaps.markResidue_poleSum`: the residues of a differential in terms of its
  coordinates.
* `GromovWitten.FixedMaps.tendsto_markResidue`: the residues converge.
-/

open Filter Set Topology StableMappingClass.Moduli RiemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

variable {g n : ℕ} {S : Finset (Fin n)} {C : StableNodalCurve g n}

/-- The coordinates of a differential with poles are its residues at the marks but the first, and
there the residue is minus their sum. -/
theorem markResidue_poleSum (v : regularOneForms C.node × (laterMarks S → ℂ)) (i : S) :
    markResidue S C i (poleSum S C v) =
      if h : i.1 ∈ laterMarks S then v.2 ⟨i, h⟩ else -∑ k, v.2 k := by
  classical
  have hS : ∀ k : laterMarks S, k.1 ∈ S := fun k => (Finset.mem_filter.1 k.2).1
  have h1 : ∀ k : laterMarks S, markResidue S C ⟨k, hS k⟩ (poleSum S C v) = v.2 k := fun k => by
    rw [← v.eta, poleSum_apply, map_add, markResidue_toPoleForms, zero_add, map_sum,
      Finset.sum_eq_single k]
    · rw [map_smul, markResidue_poleBasis, Pi.single_eq_same, smul_eq_mul, mul_one]
    · intro j _ hj
      rw [map_smul, markResidue_poleBasis, Pi.single_eq_of_ne hj.symm, smul_zero]
    · exact fun h => absurd (Finset.mem_univ k) h
  split_ifs with hi
  · exact h1 ⟨i, hi⟩
  have h2 := sum_residue_marks
    (r := fun k => if h : k ∈ S then markResidue S C ⟨k, h⟩ (poleSum S C v) else 0)
    (poleSum S C v).2 fun k hk => by
      rw [dif_pos hk]
      exact hasSimpleResidue_markResidue _ ⟨k, hk⟩
  have h3 : S = insert i.1 (laterMarks S) := by
    refine Finset.ext fun k => ⟨fun hk => Finset.mem_insert.2 <| or_iff_not_imp_right.2 fun h => ?_,
      fun hk => (Finset.mem_insert.1 hk).elim (fun h => h ▸ i.2) fun h => hS ⟨k, h⟩⟩
    exact le_antisymm (not_lt.1 fun hlt => h (Finset.mem_filter.2 ⟨hk, i, i.2, hlt⟩))
      (not_lt.1 fun hlt => hi (Finset.mem_filter.2 ⟨i.2, k, hk, hlt⟩))
  have h4 := (Finset.sum_congr h3 fun _ _ => rfl).symm.trans h2
  rw [Finset.sum_insert hi, dif_pos i.2, ← Finset.sum_coe_sort] at h4
  rw [eq_neg_iff_add_eq_zero, ← h4]
  exact congrArg _ (Finset.sum_congr rfl fun k _ => by rw [dif_pos (hS k), h1])

/-- **The residues** at the marks of converging differentials with poles converge. -/
theorem tendsto_markResidue {D : ℕ → StableNodalCurve g n} {h : ∀ k, C.carrier → (D k).carrier}
    (H : IsNearLimit C D h) {θ : ∀ k, poleForms (D k).node ((D k).mark '' S)}
    {θ₀ : poleForms C.node (C.mark '' S)} (hθ : (poleBundle g S).TendsToVector h θ θ₀) (i : S) :
    Tendsto (fun k => markResidue S (D k) i (θ k)) atTop (𝓝 (markResidue S C i θ₀)) := by
  obtain ⟨v, rfl⟩ : ∃ v : ∀ k, regularOneForms (D k).node × (laterMarks S → ℂ),
      (fun k => poleSum S (D k) (v k)) = θ :=
    ⟨fun k => (poleSum S (D k)).symm (θ k), funext fun k => LinearEquiv.apply_symm_apply _ _⟩
  obtain ⟨v₀, rfl⟩ := (poleSum S C).surjective θ₀
  have h1 := tendsto_pi_nhds.1 ((tendsToVector_poleSum_iff H).1 hθ).2
  simp only [markResidue_poleSum]
  split_ifs with hi
  · exact h1 ⟨i, hi⟩
  · exact (tendsto_finsetSum _ fun k _ => h1 k).neg

end GromovWitten.FixedMaps
