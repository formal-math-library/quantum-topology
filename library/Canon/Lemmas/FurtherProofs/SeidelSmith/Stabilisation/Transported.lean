import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.Joined
import Canon.Lemmas.FurtherProofs.SeidelSmith.TransverseIsotopy

/-!
# Transport of graded Lagrangian submanifolds

A graded exact Lagrangian submanifold of the fibre over the first points of a motion is joined over
the motion to such a submanifold of the fibre over the last points.  The latter may be taken
transverse to any other exact Lagrangian submanifold.

## Main results

* `SeidelSmith.exists_areJoined`
* `SeidelSmith.exists_areJoined_transverse`
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Function FurtherProofs.SeidelSmith
  SeidelSmith.Transport Set SymplecticKhovanov
open scoped ContDiff

namespace SeidelSmith

variable {m : ℕ} {c : ℝ → Fin (2 * m) → ℂ} {L : Set (Slice m)} {a : Slice m → ℝ}

/-- A graded exact Lagrangian submanifold is joined to the end of each path that begins with it. -/
theorem areJoined_image_of_isExactPath (hm : 1 ≤ m) (hi : ∀ r ∈ Icc (0 : ℝ) 1, Injective (c r))
    {f : ℝ → Slice m → Slice m} (hf : IsExactPath (2 * m) (fun r => fibre m (c r)) L f)
    (ha : IsGrading (fibreVolume m) L a) :
    ∃ a', AreJoined (fibreVolume m) (fun r => fibre m (c r)) L a (f 1 '' L) a' := by
  simp only [← level_fibreEquation hm] at hf ⊢
  obtain ⟨θ, hθ, h0⟩ := hf.exists_isGradedPath (isTameFamily_fibreEquation hm)
    (isVolumeFamily_fibreEquation hm) hi ha
  obtain ⟨ρ, -, hρ⟩ := hf.exists_leftInverse (right_mem_Icc.2 zero_le_one)
  exact ⟨fun z => θ (ρ z) 1, f, θ, hθ, h0, rfl, fun y hy => congrArg (θ · 1) (hρ y hy)⟩

/-- A motion of the points carries exact Lagrangian submanifolds along. -/
theorem exists_isExactPath_of_motion (hm : 1 ≤ m) (hc : ContDiff ℝ ∞ c)
    (hi : ∀ r ∈ Icc (0 : ℝ) 1, Injective (c r))
    (hL : IsExactPath (2 * m) (fun _ => fibre m (c 0)) L fun _ => id) :
    ∃ f, IsExactPath (2 * m) (fun r => fibre m (c r)) L f := by
  simp only [← level_fibreEquation hm] at hL ⊢
  have hG := isTameFamily_fibreEquation hm
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨φ, hφ⟩ := hG.exists_isEvolution (isCompact_Icc.image hc.continuous)
    (image_subset_iff.2 hi) (b := fun p : ℝ × ℝ => c p.2) (hc.comp contDiff_snd)
    (σ := fun _ => 0) contDiff_const (S := univ) (ordConnected_Icc (a := (0 : ℝ)) (b := 1))
    fun _ _ s hs => mem_image_of_mem c hs
  have h := hL.evolution (b := fun p => c p.2) (p := fun _ => 0) (q := fun r => r) hG
    contDiff_const (subset_univ _) ordConnected_Icc hφ contDiff_const contDiff_id (fun _ _ => h0)
    (fun _ hr => hr) fun _ _ => hi 0 h0
  simp only [hφ.self, image_id'] at h
  exact ⟨_, h⟩

/-- **Transport exists.** -/
theorem exists_areJoined (hm : 1 ≤ m) (hc : ContDiff ℝ ∞ c)
    (hi : ∀ r ∈ Icc (0 : ℝ) 1, Injective (c r))
    (hL : IsExactPath (2 * m) (fun _ => fibre m (c 0)) L fun _ => id)
    (ha : IsGrading (fibreVolume m) L a) :
    ∃ L' a', AreJoined (fibreVolume m) (fun r => fibre m (c r)) L a L' a' := by
  obtain ⟨f, hf⟩ := exists_isExactPath_of_motion hm hc hi hL
  exact ⟨_, areJoined_image_of_isExactPath hm hi hf ha⟩

/-- **Transport exists, with an end transverse to a given submanifold.** -/
theorem exists_areJoined_transverse (hm : 1 ≤ m) (hc : ContDiff ℝ ∞ c)
    (hi : ∀ r ∈ Icc (0 : ℝ) 1, Injective (c r))
    (hL : IsExactPath (2 * m) (fun _ => fibre m (c 0)) L fun _ => id)
    (ha : IsGrading (fibreVolume m) L a) {A : Set (Slice m)}
    (hA : IsExactPath (2 * m) (fun _ => fibre m (c 1)) A fun _ => id) :
    ∃ L' a', AreJoined (fibreVolume m) (fun r => fibre m (c r)) L a L' a' ∧
      ∀ y ∈ A ∩ L', tangent A y ⊓ tangent L' y = ⊥ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hY := isRegularFibre_fibre hm (hi 1 h1)
  obtain ⟨f, hf⟩ := exists_isExactPath_of_motion hm hc hi hL
  have hf1 := hf.member h1
  obtain ⟨H, Φ, hΦ, -, -, -, ht, -⟩ := hY.exists_transverse_isotopy (finrank_slice_eq_add m)
    hA.isSubmanifold hf1.isSubmanifold hA.isCompact hf1.isCompact (hA.mapsTo 0 h0)
  obtain ⟨k, hk, hθ⟩ := hf1.exists_primitive
  have h2 : AreExactIsotopic (2 * m) (fibre m (c 1)) (f 1 '' L) (Φ 1 '' (f 1 '' L)) :=
    hY.exists_isExactPath hf1.isCompact hf1.isSubmanifold hk hθ ⟨hf1.mapsTo 0 h0, _, _, hΦ, rfl⟩
  simp only [← level_fibreEquation hm] at hf hL h2
  obtain ⟨g, hg, hgL⟩ := exists_isExactPath_of_isotopic (isTameFamily_fibreEquation hm) hc hi hf
    ⟨_, hL, image_id L⟩ h2
  simp only [level_fibreEquation hm] at hg
  obtain ⟨a', ha'⟩ := areJoined_image_of_isExactPath hm hi hg ha
  exact ⟨_, a', hgL ▸ ha', ht⟩

end SeidelSmith
