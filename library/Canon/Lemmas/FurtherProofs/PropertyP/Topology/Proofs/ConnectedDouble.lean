/-
The double of a side outside which a map to the circle turns is connected.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Double.Connected
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Lines
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.MappedCopy
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.SmallerSide

/-!
# Connected doubles

Let a map `E` to the circle turn outside a side whose components are copies of pieces with sutures,
and let the points outside with `E = -1` be connected.  Each point outside is joined to one of these
or to the side by a path along which the angle of `E` from `-1` falls.  So the region where this
angle is at most `r` is connected, and so is its double.

## Main results

* `FurtherProofs.PropertyP.TurnsOutside.exists_path`
* `FurtherProofs.PropertyP.TurnsOutside.connectedSpace_double`
-/

noncomputable section

open Set Filter Function Topology Complex Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {h : N → ℝ} {E : N → ℂ}

/-- From each point outside the side a path along which the angle from `-1` falls at unit speed
leads to the level `-1` or to the edge. -/
theorem TurnsOutside.exists_path (T : TurnsOutside h E) {y : N} (hy : h y ≤ 0) :
    ∃ γ : ℝ → N, Continuous γ ∧ γ 0 = y ∧ ∃ c ∈ Icc 0 |arg (-E y)|,
      (∀ s ∈ Icc 0 c, h (γ s) ≤ 0 ∧ |arg (-E (γ s))| = |arg (-E y)| - s) ∧
        (c = |arg (-E y)| ∨ h (γ c) = 0) := by
  obtain ⟨V, d, hd, hV, hVr⟩ := T.exists_field
  obtain ⟨Θ, L, -⟩ := exists_hasLines hd T.isCompactSide.contMDiff T.contMDiff T.norm_eq_one
    (fun x hx => T.re_neg x hx.ge) hV (fun x => (hVr x).1) fun x => (hVr x).2
  set u := arg (-E y)
  obtain ⟨hu1, hu2⟩ : -Real.pi < u ∧ u ≤ Real.pi := ⟨neg_pi_lt_arg _, arg_le_pi _⟩
  have hEy : E y = -exp (u * I) := by
    have h1 := norm_mul_exp_arg_mul_I (-E y)
    rw [norm_neg, T.norm_eq_one, ofReal_one, one_mul] at h1
    rw [h1, neg_neg]
  obtain ⟨σ, hσ, hσu⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ s ∈ Icc 0 |u|,
      |u + σ * s| = |u| - s ∧ u + σ * s ∈ Ioc (-Real.pi) Real.pi := by
    rcases le_total 0 u with h0 | h0
    · rw [abs_of_nonneg h0]
      refine ⟨-1, .inr rfl, fun s hs => ⟨?_, by linarith [hs.2], by linarith [hs.1]⟩⟩
      rw [abs_of_nonneg (by linarith [hs.2])]
      ring
    · rw [abs_of_nonpos h0]
      refine ⟨1, .inl rfl, fun s hs => ⟨?_, by linarith [hs.1], by linarith [hs.2, Real.pi_pos]⟩⟩
      rw [abs_of_nonpos (by linarith [hs.2])]
      ring
  let γ : ℝ → N := fun s => Θ (σ * s) y
  have hγ : Continuous γ :=
    L.continuous.comp ((continuous_const.mul continuous_id).prodMk continuous_const)
  have hf : Continuous fun s => h (γ s) := T.isCompactSide.contMDiff.continuous.comp hγ
  have hγ0 : γ 0 = y := by simp only [γ, mul_zero, L.zero]
  -- along the path the map turns at unit speed
  have hE : ∀ s, 0 ≤ s → (∀ q ∈ Icc 0 s, h (γ q) ≤ 0) → E (γ s) = exp (σ * s * I) * E y := by
    intro s hs hq
    rcases hσ with rfl | rfl
    · simpa [γ] using L.turn y s hs (by simpa [γ] using hq)
    · have h1 := L.turn (Θ (-s) y) s hs fun q h1 => by
        have := hq (s - q) ⟨by linarith [h1.2], by linarith [h1.1]⟩
        rw [← L.add, show q + -s = -1 * (s - q) by ring]
        exact this
      rw [← L.add, add_neg_cancel, L.zero] at h1
      simp only [γ]
      rw [h1, ← mul_assoc, ← exp_add]
      simp
  -- the first point on the edge
  obtain ⟨c, hc, hc0, hc1⟩ : ∃ c ∈ Icc 0 |u|, (∀ s ∈ Icc 0 c, h (γ s) ≤ 0) ∧
      (c = |u| ∨ h (γ c) = 0) := by
    by_cases hS : (Icc 0 |u| ∩ {s | 0 ≤ h (γ s)}).Nonempty
    · obtain ⟨c, ⟨h1, h2⟩, h3⟩ :=
        (isCompact_Icc.inter_right (isClosed_le continuous_const hf)).exists_isLeast hS
      have h4 : h (γ c) = 0 := by
        obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc h1.1 hf.continuousOn
          (show (0 : ℝ) ∈ Icc (h (γ 0)) (h (γ c)) from ⟨hγ0.symm ▸ hy, h2⟩)
        rwa [← (h3 ⟨⟨hs.1, hs.2.trans h1.2⟩, hs0.ge⟩).antisymm hs.2] at hs0
      refine ⟨c, h1, fun s hs => ?_, .inr h4⟩
      by_contra! h5
      have h6 := hs.2.antisymm (h3 ⟨⟨hs.1, hs.2.trans h1.2⟩, h5.le⟩)
      exact h5.ne' (h6 ▸ h4)
    · exact ⟨|u|, right_mem_Icc.2 (abs_nonneg u), fun s hs => by
        by_contra! h1
        exact hS ⟨s, hs, h1.le⟩, .inl rfl⟩
  refine ⟨γ, hγ, hγ0, c, hc, fun s hs => ⟨hc0 s hs, ?_⟩, hc1⟩
  obtain ⟨h1, h2⟩ := hσu s ⟨hs.1, hs.2.trans hc.2⟩
  rw [hE s hs.1 fun q hq => hc0 q ⟨hq.1, hq.2.trans hs.2⟩, hEy, mul_neg, neg_neg, ← exp_add,
    ← add_mul, add_comm, ← ofReal_mul, ← ofReal_add, arg_exp_mul_I,
    (toIocMod_eq_self _).2 ⟨h2.1, by linarith [h2.2]⟩, h1]

/-- **The double of a side is connected**, and so is the level `-1` outside the side, if that level
is preconnected, some point is over `1` and all pieces have sutures. -/
theorem TurnsOutside.connectedSpace_double (T : TurnsOutside h E)
    (hA : IsPreconnected {x | h x < 0 ∧ E x = -1}) {S : Set PlacedPiece}
    (hS : ∀ P ∈ S, P.piece.sutures.Nonempty) (hc : HasCopiesOf S h E) {r : ℝ} (H : IsFold 3 E r)
    (hr : Real.pi ≤ √2 * r) (hE : ∃ x, E x = 1) :
    {x | h x < 0 ∧ E x = -1}.Nonempty ∧ ConnectedSpace H.Double := by
  have hr2 : Real.pi / 2 < r := by
    have h1 : √2 < 2 := by
      rw [Real.sqrt_lt' two_pos]
      norm_num
    nlinarith [H.mem_Ioo.1]
  have hside : ∀ x, 0 ≤ h x → |arg (-E x)| < r := fun x hx =>
    (abs_arg_lt_pi_div_two_iff.2 (.inl (by simpa using T.re_neg x hx))).trans hr2
  have hlevel : ∀ x, |arg (-E x)| = 0 → E x = -1 := fun x hx => by
    have h1 := (cos_arg_neg (T.norm_eq_one x)).symm
    have h2 := (sin_arg_neg (T.norm_eq_one x)).symm
    rw [abs_eq_zero.1 hx] at h1 h2
    exact Complex.ext (by simpa [neg_eq_iff_eq_neg] using h1) (by simpa using h2)
  -- the level with its points on the edge
  set B : Set N := {x | h x ≤ 0 ∧ E x = -1}
  have hBA : B ⊆ closure {x | h x < 0 ∧ E x = -1} := fun x hx =>
    hx.1.lt_or_eq.elim (fun h1 => subset_closure ⟨h1, hx.2⟩) fun h1 => T.mem_closure_level h1 hx.2
  have hBc : IsPreconnected B := hA.subset_closure (fun x hx => ⟨hx.1.le, hx.2⟩) hBA
  -- each component of the side meets it
  have hcopy : ∀ x, 0 ≤ h x → ∃ C ⊆ {y | 0 ≤ h y}, IsPreconnected C ∧ x ∈ C ∧ (C ∩ B).Nonempty := by
    intro x hx
    obtain ⟨P, hP, W, j, a, Hj, hxj⟩ := hc x hx
    obtain ⟨w, hw⟩ := hS P hP
    have hwe : w ∈ P.piece.edge := hw.1
    have hwW : w ∈ W := Hj.side_subset hwe.ge
    have h0 : h (j ⟨w, hwW⟩) = 0 := Hj.height_eq_zero T.isCompactSide.contMDiff.continuous hwe
    exact ⟨_, inter_subset_left, Hj.connectedComponentIn_eq hx hxj ▸
      isPreconnected_connectedComponentIn, ⟨hx, hxj⟩, j ⟨w, hwW⟩,
      ⟨h0.ge, mem_range_self _⟩, h0.le, (eq_neg_one_iff (T.norm_eq_one _) (T.re_neg _ h0.ge)).2
        ((Hj.sign_iff ⟨w, hwW⟩ hwe).2.1 hw.2)⟩
  -- a path from a point over `1`
  obtain ⟨y, hy⟩ := hE
  have hy0 : h y < 0 := by
    by_contra! h1
    have := T.re_neg y h1
    rw [hy, one_re] at this
    linarith
  obtain ⟨γ, -, -, c, hc0, hγ, hγc⟩ := T.exists_path hy0.le
  rw [hy, arg_neg_one, abs_of_pos Real.pi_pos] at hc0 hγ hγc
  have hcm := hγ c ⟨hc0.1, le_rfl⟩
  have hne : {x | h x < 0 ∧ E x = -1}.Nonempty := by
    refine closure_nonempty_iff.1 (Nonempty.mono hBA ?_)
    rcases hγc with rfl | h1
    · exact ⟨γ Real.pi, hcm.1, hlevel _ (hcm.2.trans (sub_self _))⟩
    · obtain ⟨C, -, -, -, h2⟩ := hcopy _ h1.ge
      exact h2.mono inter_subset_right
  obtain ⟨x₀, hx₀⟩ := hne
  have hBr : ∀ x, E x = -1 → |arg (-E x)| ≤ r := fun x hx => by simpa [hx] using H.mem_Ioo.1.le
  refine ⟨⟨x₀, hx₀⟩, H.connectedSpace ⟨⟨x₀, hBr _ hx₀.2⟩, ?_⟩ ⟨γ (Real.pi - r), ?_⟩⟩
  · -- the component of the level holds the side and the paths that lead to them
    set D : Set N := {x | |arg (-E x)| ≤ r}
    have hBD : B ⊆ connectedComponentIn D x₀ :=
      hBc.subset_connectedComponentIn ⟨hx₀.1.le, hx₀.2⟩ fun x hx => hBr x hx.2
    have hjoin : ∀ C ⊆ D, IsPreconnected C → (C ∩ connectedComponentIn D x₀).Nonempty →
        C ⊆ connectedComponentIn D x₀ := fun C hC hCp ⟨z, hz, hzx⟩ =>
      connectedComponentIn_eq hzx ▸ hCp.subset_connectedComponentIn hz hC
    have hup : ∀ x, 0 ≤ h x → x ∈ connectedComponentIn D x₀ := fun x hx => by
      obtain ⟨C, hC, hCp, hxC, hCB⟩ := hcopy x hx
      exact hjoin C (fun y hy => (hside y (hC hy)).le) hCp
        (hCB.mono (inter_subset_inter_right _ hBD)) hxC
    suffices hD : D ⊆ connectedComponentIn D x₀ from
      (hD.antisymm (connectedComponentIn_subset _ _)) ▸ isPreconnected_connectedComponentIn
    intro x hx
    rcases le_total 0 (h x) with h0 | h0
    · exact hup x h0
    obtain ⟨γ, hγ, hγ0, c, hc0, hγu, hγc⟩ := T.exists_path h0
    refine hjoin (γ '' Icc 0 c) ?_ (isPreconnected_Icc.image γ hγ.continuousOn)
      ⟨γ c, mem_image_of_mem γ ⟨hc0.1, le_rfl⟩, ?_⟩ ⟨0, ⟨le_rfl, hc0.1⟩, hγ0⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact (hγu s hs).2.trans_le ((sub_le_self _ hs.1).trans hx)
    · obtain ⟨h1, h2⟩ := hγu c ⟨hc0.1, le_rfl⟩
      exact hγc.elim (fun h3 => hBD ⟨h1, hlevel _ (h2.trans (sub_eq_zero.2 h3.symm))⟩)
        fun h3 => hup _ h3.ge
  · have h1 : Real.pi - r ≤ c := by
      rcases hγc with rfl | h1
      · linarith [H.mem_Ioo.1]
      · have := hside _ h1.ge
        linarith [hcm.2]
    rw [(hγ _ ⟨by linarith [H.mem_Ioo.2], h1⟩).2, sub_sub_cancel]

end FurtherProofs.PropertyP
