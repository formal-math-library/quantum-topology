/-
Strips over short chords along paths of thin knots.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Approximations
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.SteepStrips
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.StrandPaths
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.TameFamilies

/-!
# Strips along paths of wavy strands

When the strands of a thin knot move and stay wavy, the coefficients of single chords in the
differentials of short chords stay the same, up to units.

## Main result

* `KnotContact.Thin.eventually_associated_wordCoeff_of_isWavy`
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace KnotContact.Thin

variable {n m : ℕ} {ρ : Equiv.Perm (Fin n)}

/-- **Strips over short chords along paths of wavy strands.** -/
theorem eventually_associated_wordCoeff_of_isWavy (hm : 0 < m) (hρ : ∀ i j, ρ.SameCycle i j)
    {r z : Fin n → ℝ × ℝ → ℝ} (hr : ∀ i, ContDiff ℝ ∞ (r i)) (hz : ∀ i, ContDiff ℝ ∞ (z i))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, IsWavy m ρ (fun i θ => r i (t, θ)) fun i θ => z i (t, θ)) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (i₀ : Fin n) (K K' : SpaceKnot),
      (∀ a, K 0 a = point (fun i θ => r i (0, θ)) (fun i θ => z i (0, θ)) ε i₀ (n * a)) →
      (∀ a, K' 0 a = point (fun i θ => r i (1, θ)) (fun i θ => z i (1, θ)) ε i₀ (n * a)) →
      ∀ (σ : ZMod (2 * m) → Equiv.Perm (Fin n)) (N : SlicedChord n m → ReebChord K)
        (N' : SlicedChord n m → ReebChord K'),
      IsNaming (fun i θ => r i (0, θ)) (fun i θ => z i (0, θ)) ε σ N →
      IsNaming (fun i θ => r i (1, θ)) (fun i θ => z i (1, θ)) ε σ N' →
      ∀ (R : ℝ) (J J' : ℕ → Phase → Phase →L[ℝ] Phase), StructureTendsto R J modelStructure →
      StructureTendsto R J' modelStructure →
      ∀ (d : ℕ → ReebChord K → FreeAlgebra Coefficient (ReebChord K))
        (d' : ℕ → ReebChord K' → FreeAlgebra Coefficient (ReebChord K')),
      (∀ j, IsFramedDifferential K (J j) (d j)) → (∀ j, IsFramedDifferential K' (J' j) (d' j)) →
      ∀ x y, ¬ x.IsLong → ∀ᶠ j in atTop,
        Associated (wordCoeff [N y] (d j (N x))) (wordCoeff [N' y] (d' j (N' x))) := by
  obtain ⟨C, hC⟩ := (eventually_forall_isSteep hm isCompact_Icc hr hz h).exists
  have h0 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε * C ≤ 1 / 8 :=
    ((continuous_id.mul continuous_const).tendsto' (0 : ℝ) 0 (by simp) |>.mono_left
      nhdsWithin_le_nhds).eventually_le_const (by norm_num)
  filter_upwards [self_mem_nhdsWithin, h0, IsSteep.eventually_isDirect (n := n) hm C,
    IsSteep.eventually_exists_isNaming (n := n) hm C,
    IsSteep.eventually_exists_chords (n := n) hm C] with ε (hε : 0 < ε) hεC hdir hname hchord i₀ K
      K' hK hK' σ N N' hN hN' R J J' hJ hJ' d d' hd hd' x y hx
  refine eventually_associated_wordCoeff_of_strands (w := [y]) hr hz hε hρ
    (fun t ht => (h t ht).toIsConfLoop) isAdmissible_modelStructure le_rfl (fun t ht L hL => ?_)
    hK hK' hN hN' hJ hJ' hd hd'
  obtain ⟨M, hM⟩ := hname (hC t ht) hρ σ L hL
  refine ⟨(hchord (hC t ht) hρ L hL).1, M, hM, hdir (hC t ht) L hL _ _ ?_ le_rfl⟩
  have h1 : (M x).length = dist (M x).finish.1 (M x).start.1 := by
    obtain ⟨-, -, h2, -⟩ := (M x).start_mem
    rw [ReebChord.finish, reebFlow, dist_eq_norm, add_sub_cancel_left, norm_smul, h2, mul_one,
      Real.norm_of_nonneg (M x).length_pos.le]
  rw [h1, hM.start, hM.finish]
  obtain ⟨s, p⟩ | ⟨s, p⟩ | _ | _ := x
  · exact (hC t ht).dist_point_lt hε hεC _ _ _
  · exact (hC t ht).dist_point_lt hε hεC _ _ _
  · exact absurd trivial hx
  · exact absurd trivial hx

end KnotContact.Thin

end
