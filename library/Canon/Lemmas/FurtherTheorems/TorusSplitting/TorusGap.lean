/-
The lowest levels of perturbed topologically ordered models on tori, above a uniform gap.
-/
import Canon.Lemmas.LatticeDynamics.TorusGroundDim
import Canon.Lemmas.LatticeDynamics.TorusStability

/-!
# The gap above the lowest levels of a perturbed model on a torus

* `FurtherTheorems.TorusSplitting.exists_torus_gap`: a uniform gap for small decaying perturbations.
* `FurtherTheorems.TorusSplitting.spectrum_inter_Ioo_eq_empty`: the gap as one of the spectrum.
-/

open LatticeDynamics Finset Quantum Module

namespace FurtherTheorems.TorusSplitting

section Levels

variable {ι : Type*} [Fintype ι] {H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}

/-- The energy levels increase. -/
theorem energyLevel_mono (H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
    Monotone (energyLevel H) := fun i j hij => by
  by_cases hH : IsSelfAdjoint H
  · rw [energyLevel, dif_pos hH]
    exact hH.isSymmetric.eigenvalues_antitone _ (Fin.rev_le_rev.2 hij)
  · rw [energyLevel, dif_neg hH]
    rfl

/-- A real spectral value of a Hamiltonian is an energy level. -/
theorem exists_energyLevel_eq (hH : IsSelfAdjoint H) {x : ℝ} (hx : x ∈ spectrum ℝ H) :
    ∃ i, energyLevel H i = x := by
  obtain ⟨i, hi⟩ := exists_eigenvalues_eq_of_mem_spectrum hH.isSymmetric finrank_euclideanSpace hx
  exact ⟨i.rev, by rw [energyLevel, dif_pos hH, Fin.rev_rev, hi]⟩

/-- Every energy level has an eigenvector of norm one. -/
theorem exists_eigenvector_energyLevel (hH : IsSelfAdjoint H) (i : Fin (Fintype.card ι)) :
    ∃ v, ‖v‖ = 1 ∧ H v = (energyLevel H i : ℂ) • v := by
  refine ⟨hH.isSymmetric.eigenvectorBasis finrank_euclideanSpace i.rev,
    (hH.isSymmetric.eigenvectorBasis _).orthonormal.1 _, ?_⟩
  rw [energyLevel, dif_pos hH]
  exact hH.isSymmetric.apply_eigenvectorBasis _ _

/-- A gap above the lowest `k` levels is a gap of the spectrum above the last of them. -/
theorem spectrum_inter_Ioo_eq_empty (hH : IsSelfAdjoint H) {k : ℕ} {γ : ℝ}
    {top : Fin (Fintype.card ι)} (htop : (top : ℕ) + 1 = k)
    (h : ∀ i j : Fin (Fintype.card ι), (i : ℕ) < k → k ≤ (j : ℕ) →
      γ ≤ energyLevel H j - energyLevel H i) :
    spectrum ℝ H ∩ Set.Ioo (energyLevel H top) (energyLevel H top + γ) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun x ⟨hx, hx₁, hx₂⟩ => ?_
  obtain ⟨j, rfl⟩ := exists_energyLevel_eq hH hx
  rcases lt_or_ge (j : ℕ) k with hj | hj
  · exact not_le.2 hx₁ (energyLevel_mono H (Fin.le_def.2 (by omega)))
  · linarith [h top j (by omega) hj]

end Levels

/-- **A uniform gap.** Small decaying perturbations of a model with topological order up to a length
proportional to the size keep a gap of one half above the lowest levels. -/
theorem exists_torus_gap (D r : ℕ) {μ c : ℝ} (hμ : 0 < μ) (hc : 0 < c) :
    ∃ η > (0 : ℝ), η ≤ 1 ∧ ∀ (L d : ℕ) [NeZero L] (Q : (Fin D → ZMod L) →
        EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
          EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d)),
      IsCommutingLocalProjectors (torusBall · r) Q →
      localGroundSpace (torusBall · r) Q univ ≠ ⊥ →
      finrank ℂ (localGroundSpace (torusBall · r) Q univ) <
        Fintype.card ((Fin D → ZMod L) → Fin d) →
      8 * (r : ℝ) + 4 ≤ c * L → ∀ Lstar : ℝ, c * L ≤ Lstar →
      IsTopologicallyOrdered r Q Lstar (torusBall · r) →
      ∀ (N : ℕ) (w : (Fin D → ZMod L) → ℕ → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
          EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d)),
      (∀ u, ∀ n < N, IsSelfAdjoint (w u n) ∧
        w u n ∈ operatorNet _ (fun _ => Fin d) (torusBall u n) ∧
        ‖w u n‖ ≤ η * Real.exp (-(μ * n))) →
      ∀ i j : Fin (Fintype.card ((Fin D → ZMod L) → Fin d)),
        (i : ℕ) < finrank ℂ (localGroundSpace (torusBall · r) Q univ) →
        finrank ℂ (localGroundSpace (torusBall · r) Q univ) ≤ (j : ℕ) →
        1 / 2 ≤ energyLevel ((∑ u, Q u) + ∑ u, ∑ n ∈ range N, w u n) j -
          energyLevel ((∑ u, Q u) + ∑ u, ∑ n ∈ range N, w u n) i := by
  obtain ⟨B, CE, hB, hbd⟩ := exists_torus_energyLevel_bounds D r hμ
  set C := |CE D| * (4 / c) ^ D with hC
  have hC0 : 0 ≤ C := by positivity
  set η := min 1 (1 / (4 * (B + 2 * C + 1))) with hη
  have hη0 : 0 < η := by positivity
  have hηB : η * B + 2 * (η * C) < 1 / 2 := by
    have h1 : η ≤ 1 / (4 * (B + 2 * C + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  refine ⟨η, hη0, min_le_left _ _, ?_⟩
  intro L d _ Q h hne hkn hL Lstar hLs hT N w hw i j hi hj
  have hr := Nat.cast_nonneg (α := ℝ) r
  have h1 := Nat.floor_le (show (0 : ℝ) ≤ c * L / 4 by linarith)
  have h2 := Nat.lt_floor_add_one (c * L / 4)
  set M := ⌊c * L / 4⌋₊
  have hrem : (L : ℝ) ^ D * (η * CE D) / (1 + M : ℝ) ^ D ≤ η * C := by
    have h3 : (L : ℝ) / (1 + M) ≤ 4 / c := by
      rw [div_le_div_iff₀ (by positivity) hc]
      linarith
    calc (L : ℝ) ^ D * (η * CE D) / (1 + M : ℝ) ^ D = η * CE D * ((L : ℝ) / (1 + M)) ^ D := by
          rw [div_pow]
          ring
      _ ≤ η * |CE D| * (4 / c) ^ D := by
          gcongr
          exact le_abs_self _
      _ = η * C := by rw [hC]; ring
  have h4 := (hbd L d Q h hne hkn Lstar hT M (Nat.le_floor (by push_cast; linarith))
    (le_trans (by push_cast; linarith) hLs) N w η hη0.le (min_le_left _ _) hw (η * C)
    (by positivity) (fun x hx => (hx D).trans hrem) hηB _ rfl i j hi).2 hj
  linarith

end FurtherTheorems.TorusSplitting
