/-
The differential of a slice as a sum of signs of trajectories.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Orbits
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.VelocitySigns
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.KeptDifferential

/-!
# The differential as a sum over trajectories

The differential of a slice counts the trajectories of index one which start at a given critical
connection, up to translation in time.  Their signs are those of the limits.

## Main result

* `FurtherProofs.Orbifold.FloerSlice.Symmetry.exists_differential_eq`: **the differential.**
-/

open scoped Quaternion
open Module Set
open FurtherProofs.InstantonKnot (lineSign pathForm)

noncomputable section

namespace FurtherProofs.Orbifold.FloerSlice.Symmetry

open SliceDatum

variable {N : FloerSlice} (S : N.Symmetry)

/-- **The differential is a sum of signs of trajectories.** -/
theorem exists_differential_eq (X : {B // N.datum.term.IsCritical B}) :
    ∃ σ : Set (ℝ → N.Space → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) → ℤ,
      (∀ (Y : {B // N.datum.term.IsCritical B}) (a : _), N.datum.term.IsTrajectory X.1 Y.1 a →
        (N.datum.operator (pathForm a)).toLinearMap.index = 1 →
          ∀ K R, N.datum.IsVelocityOperator a K R →
            σ (range fun c r => a (r + c)) = S.signs.signs (.inl Y) (.inl X) R) ∧
      ∀ t, (N.datum.orbits X t).Finite ∧
        -lineSign * N.differential ⟦X⟧ t = ∑ᶠ O ∈ N.datum.orbits X t, σ O := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hN := N.isRegularUpTo.mono (d' := 1) (by norm_num)
  have hM := N.isMorse
  obtain ⟨e, he⟩ : ∃ e : _ → Set (ℝ → N.Space → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]),
    N.datum.IsOrbitMap e := ⟨_, isOrbitMap N.datum⟩
  obtain ⟨ε, h1, h2, h3⟩ := he.exists_isCount hE hN
    (fun t => (N.exists_isSmoothTerm_isClock t).imp fun _ h => h.2) N.hasParity_cylinder
      N.isCoherent.isInvariant
  -- the orbit of a trajectory is that of its translates
  have h4 {t a} (ha : a ∈ N.datum.rigidTrajectories X t) :
      ⋃ b ∈ range fun (c : ℝ) r => a (r + c), e b = e a := by
    rw [biUnion_range]
    exact (iUnion_congr fun c => ((he.apply_eq_iff hM ha
      (mem_rigidTrajectories_translate hE hM ha c)).2 ⟨c, rfl⟩).symm).trans (iUnion_const _)
  have h5 (t : N.Generator) : InjOn (fun O => ⋃ b ∈ O, e b) (N.datum.orbits X t) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩ h
    obtain ⟨τ, rfl⟩ := (he.apply_eq_iff hM ha ha').1 ((h4 ha).symm.trans (h.trans (h4 ha')))
    refine ((Equiv.addRight τ).surjective.range_comp fun c r => a (r + c)).symm.trans
      (congrArg range (funext fun c => funext fun r => ?_))
    exact congrArg a (add_assoc r c τ).symm
  have h6 (t : N.Generator) : (fun O => ⋃ b ∈ O, e b) '' N.datum.orbits X t =
      e '' N.datum.isolatedTrajectories ⟦X⟧ t := by
    rw [he.image_isolatedTrajectories hE hM, orbits, image_image]
    exact image_congr fun a ha => h4 ha
  have h7 (t : N.Generator) : (N.datum.orbits X t).Finite :=
    ((h6 t).symm ▸ h1 ⟦X⟧ t).of_finite_image (h5 t)
  have h0 : -lineSign * -lineSign = 1 := by
    rcases InstantonKnot.lineSign_eq_one_or with h | h <;> simp [h]
  refine ⟨fun O => -lineSign * ε (⋃ b ∈ O, e b), fun Y a ha hi K R hR => ?_, fun t => ⟨h7 t, ?_⟩⟩
  · have ha' : a ∈ N.datum.rigidTrajectories X ⟦Y⟧ := ⟨hi, Y, rfl, ha⟩
    obtain ⟨σ, hσ⟩ := exists_isVelocitySign_of_mem hE hN ha' N.signs
    dsimp only
    rw [h4 ha', h2 _ _ a ⟨hi, X, Y, rfl, rfl, ha⟩ σ hσ, ← mul_assoc, h0, one_mul]
    have h8 := hσ 0
    simp only [add_zero] at h8
    obtain ⟨K', R', hR', hK, rfl⟩ := h8
    obtain rfl : K' = K := Subtype.ext (hR'.isJet.eq hR.isJet)
    exact (S.sign_eq ha hK hR'.corner_eq hR'.isInvertible).2.trans (hR.signs_eq hE ha S.signs
      N.isRegular hR'.isInvertible (hR'.corner_eq.trans hR.corner_eq.symm) hR'.pos)
  · refine Eq.trans (congrArg (-lineSign * ·) ?_) (mul_finsum_mem _ _)
    by_cases hX : ⟦X⟧ = t
    · subst hX
      rw [N.differential_self, orbits, rigidTrajectories_self hE hM, image_empty, finsum_mem_empty]
    · rw [eq_of_isCount h3 hX, ← h6, finsum_mem_image (h5 t)]

end FurtherProofs.Orbifold.FloerSlice.Symmetry
