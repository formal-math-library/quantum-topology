/-
The signed curves of a tree of pieces in two bases of its boundary torus.
-/
import Canon.BorderedFloer.ImmersedCurve.Proofs.Assembly
import Canon.Lemmas.FurtherProofs.GraphManifold.MovedCurves
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.CodeCurves

/-!
# Curves in two bases

The curves of a bordered manifold in one basis of the boundary torus are those of all.  So curves in
two bases are carried to each other by the linear change from one basis to the other.

## Main results

* `FurtherProofs.GraphManifold.SignedCurves.exists_isParallel`: the words of given curves.
* `FurtherProofs.GraphManifold.Code.HasCurves.exists_isParallel`: the words in two bases.
* `FurtherProofs.GraphManifold.Code.HasCurves.isTurning_or`: straight curves in two bases.
-/

open scoped Manifold ContDiff Real MatrixGroups
open BorderedFloer BorderedFloer.PuncturedTorus BorderedFloer.CurveUniqueness HeegaardFloer
  FloerTheory.BorderedUniqueness FurtherProofs.ImmersedCurves.FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs.GraphManifold

/-- A linear change from one basis to another. -/
theorem exists_isTorusChange_torusPoint (g₀ g : SL(2, ℤ)) : ∃ K : ℝ × ℝ ≃ₜ ℝ × ℝ,
    IsTorusChange K ∧ torusPoint g₀ ∘ K = torusPoint g ∧ ∀ x, K.symm x =
      (((g⁻¹ * g₀).1 0 0 : ℝ) * x.1 + (g⁻¹ * g₀).1 0 1 * x.2,
        ((g⁻¹ * g₀).1 1 0 : ℝ) * x.1 + (g⁻¹ * g₀).1 1 1 * x.2) := by
  set m := g⁻¹ * g₀ with hm
  obtain ⟨L, hL, hLx⟩ := exists_isTorusChange_latticePoint (a := m.1 0 0) (b := m.1 0 1)
    (c := m.1 1 0) (d := m.1 1 1) ((Matrix.det_fin_two m.1).symm.trans m.2)
  refine ⟨L.symm, isTorusChange_symm hL, ?_, fun x => by rw [Homeomorph.symm_symm, hLx]⟩
  ext1 x
  obtain ⟨y, rfl⟩ := L.surjective x
  rw [Function.comp_apply, L.symm_apply_apply, torusPoint_eq, torusPoint_eq g, hLx]
  have h : g * m = g₀ := by rw [hm, mul_inv_cancel_left]
  rw [← h]
  congr 1
  ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The words of signed curves are those of the curves with their type D structure. -/
theorem SignedCurves.exists_isParallel (W : SignedCurves) {r : ℕ} {C : Fin r → DecoratedCurve}
    (hper : ∀ c, ¬ (C c).IsProperPower)
    (hne : Pairwise fun a b => ¬ IsParallel (C a).curve (C b).curve) {H : ℝ × ℝ ≃ₜ ℝ × ℝ}
    {G : Type*} [Fintype G] [DecidableEq G] {N : TypeD G} (h : IsTypeDOfCurves N C H)
    (hN : N.IsHomotopyEquivalent W.typeD) : ∃ σ : Fin W.card ≃ Fin r, ∀ c,
      W.rank c = (C (σ c)).rank ∧
        IsParallel (wordCurve (W.word c)) fun t => H.symm ((C (σ c)).curve t) := by
  obtain ⟨hH, k, w, N', hw, hidem, hδ, heq⟩ := h
  obtain ⟨σ, hσ⟩ := exists_equiv_of_isHomotopyEquivalent W.word W.system W.typeD w
    (fun c => (hw c).1) (fun c => (C c).monodromy) N' hidem hδ W.isSimpleFamily
    (isSimpleFamily_of_collection hH hper hne hw) W.rank_pos (fun c => (C c).rank_pos)
    (fun _ => rfl) rfl W.isReducedWord
    (CurveExistence.isHomotopyEquivalent_trans (CurveExistence.isHomotopyEquivalent_symm hN) heq)
  refine ⟨σ, fun c => ?_⟩
  obtain ⟨hk, i, Λ, h⟩ := hσ c
  refine ⟨by simpa using Λ.finrank_eq, ?_⟩
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl (isFreelyHomotopic_trans (isFreelyHomotopic_of_iterate_eq hk.symm h)
      (isFreelyHomotopic_symm (hw _).2))
  · exact Or.inr (isFreelyHomotopic_trans (isFreelyHomotopic_of_iterate_eq_sub hk.symm h)
      (isFreelyHomotopic_reverse (isFreelyHomotopic_symm (hw _).2)))

/-- **The curves of a tree in two bases** are carried to each other by the change of the basis. -/
theorem Code.HasCurves.exists_isParallel {c : Code} {g g' : SL(2, ℤ)} {W W' : SignedCurves}
    (h : c.HasCurves g W) (h' : c.HasCurves g' W') : ∃ K : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange K ∧
      (∀ x, K x = (((g'⁻¹ * g).1 0 0 : ℝ) * x.1 + (g'⁻¹ * g).1 0 1 * x.2,
        ((g'⁻¹ * g).1 1 0 : ℝ) * x.1 + (g'⁻¹ * g).1 1 1 * x.2)) ∧
      ∀ j, ∃ i, IsParallel (wordCurve (W'.word j)) fun t => K (wordCurve (W.word i) t) := by
  obtain ⟨M, _, _, _, _, φ, ho, hM, hφ, hW⟩ := h
  obtain ⟨M', _, _, _, _, φ', -, hM', -, hW'⟩ := h'
  obtain ⟨e, he⟩ := hM'.exists_homeomorph hM
  obtain ⟨K, hK, hKφ, hKx⟩ := exists_isTorusChange_torusPoint g g'
  obtain ⟨r, C, hred, him, hall, -⟩ := exists_reducedInvariant ho hφ
  have hper := CurvePosition.not_isProperPower_of_isReducedCollection hred fun c => (him c).1
  have hne := pairwise_not_isParallel hred fun c => (him c).1
  obtain ⟨n, N, hN, hNW⟩ := hW.exists_isCFD
  obtain ⟨n', N', hN', hNW'⟩ := hW'.exists_isCFD
  have hφK : IsBorderedStructure ((𝓡∂ 3).boundary M) ((φ ∘ torusPoint g) ∘ K) := by
    have h := parametrisation_comp_torusChange hK ⟨hφ.continuous, hφ.range_eq, hφ.apply_eq_iff⟩
    exact { hφ with continuous := h.1, range_eq := h.2.1, apply_eq_iff := h.2.2 }
  obtain ⟨σ, hσ⟩ := W.exists_isParallel hper hne (hall (.refl _)
    ⟨rfl, 1, 0, 0, 1, by norm_num, by simp⟩ n N hN) hNW
  obtain ⟨σ', hσ'⟩ := W'.exists_isParallel hper hne (hall K hK n' N'
    (DiagramTransport.isCFD_of_homeomorph e hφK (fun x => by
      rw [Function.comp_assoc, hKφ]
      exact he _) hN')) hNW'
  refine ⟨K.symm, isTorusChange_symm hK, hKx, fun j => ⟨σ.symm (σ' j), (hσ' j).2.trans ?_⟩⟩
  have h1 := (hσ (σ.symm (σ' j))).2.symm
  rw [σ.apply_symm_apply] at h1
  exact h1.imp (isFreelyHomotopic_torusChange (isTorusChange_symm hK))
    (isFreelyHomotopic_torusChange (isTorusChange_symm hK))

/-- Whether all curves that do not turn round the puncture are straight does not depend on the basis
of the boundary torus. -/
theorem Code.HasCurves.isTurning_or {c : Code} {g g' : SL(2, ℤ)} {W W' : SignedCurves}
    (h : c.HasCurves g W) (h' : c.HasCurves g' W')
    (hW : ∀ i, Words.IsTurning (Words.line (W.word i)) ∨
      ∃ v, Words.IsStraight v (Words.line (W.word i))) (j) :
    Words.IsTurning (Words.line (W'.word j)) ∨
      ∃ v, Words.IsStraight v (Words.line (W'.word j)) := by
  obtain ⟨K, hK, hKx, h⟩ := h.exists_isParallel h'
  obtain ⟨i, hi⟩ := h j
  refine (hW i).imp (fun ht => ?_) fun ⟨v, hv⟩ => ?_
  · exact Words.isTurning_line_iff.2 (Words.isTurning_of_isParallel hK (W.isReducedWord i)
      (W'.isReducedWord j) hi (Words.isTurning_line_iff.1 ht))
  · exact Words.exists_isStraight_of_isParallel hK
      ((Matrix.det_fin_two (g'⁻¹ * g).1).symm.trans (g'⁻¹ * g).2) hKx (W.isReducedWord i)
      (W'.isReducedWord j) (fun p hp => (eq_of_heq (Sigma.mk.inj
        (W.isSimpleFamily.1 ⟨i, 0⟩ ⟨i, p⟩ hp)).2).symm) hi hv

end FurtherProofs.GraphManifold
