/-
Lifts of families of short normals to a branched double cover of the ball.
-/
import Canon.Lemmas.GordonLitherland.Branched.Frame

/-!
# Lifts of families of normal points

A point `ρ σ(q + u n)` over a short normal `u n` at the point `q` of the surface lifts to the point
of the cover at which the odd direction is `n`: on the sheet `0` for `u > 0`, on the sheet `1` for
`u < 0`, and between the two on the cut.  These lifts depend continuously on the data.

## Main results

* `Knot.GordonLitherland.BranchFrame.normal_add_notMem`: short normals end off the surface.
* `Knot.GordonLitherland.BranchFrame.exists_normalLift`: the lift.
-/

open scoped Topology InnerProductSpace
open Set Metric Filter

noncomputable section

namespace Knot.GordonLitherland.BranchFrame

variable {M : Type} [TopologicalSpace M] {F C : Set E3} {f : E3 → ℝ}
  {π : M → EuclideanSpace ℝ (Fin 4)} (D : BranchFrame F C f π)

include D in
/-- A short nonzero normal ends off the surface. -/
theorem normal_add_notMem {q n : E3} (hq : q ∈ F) (hn : ‖n‖ = 1)
    (hperp : ∀ w ∈ tangentConeAt ℝ F q, ⟪n, w⟫_ℝ = 0) {u : ℝ} (hu : |u| < D.δ) (hu0 : u ≠ 0) :
    q + u • n ∉ F := fun hF => by
  have hp : D.p (q + u • n) = q := D.retraction.eq_of_normal hq
    (by rwa [dist_eq_norm, add_sub_cancel_left, norm_smul, hn, mul_one, Real.norm_eq_abs])
    fun w hw => by rw [add_sub_cancel_left, real_inner_smul_left, hperp w hw, mul_zero]
  rw [D.retraction.apply_self hF, add_eq_left, smul_eq_zero] at hp
  exact hp.elim hu0 fun h => by simp [h] at hn

/-- **The lift of a family of normal points**: continuous, with odd direction the normal, on the
sheet of the sign of the offset, on both sheets at the pushed surface. -/
theorem exists_normalLift [CompactSpace M] {Z : Type} [TopologicalSpace Z] (q n : C(Z, E3))
    (u ρ : C(Z, ℝ)) (hq : ∀ z, q z ∈ F \ C) (hn : ∀ z, ‖n z‖ = 1)
    (hperp : ∀ z, ∀ w ∈ tangentConeAt ℝ F (q z), ⟪n z, w⟫_ℝ = 0) (hu : ∀ z, |u z| < D.δ)
    (hlo : ∀ z, 1 - f (q z) ≤ ρ z) (hup : ∀ z, ρ z ≤ 1)
    (hzero : ∀ z, ρ z = 1 - f (q z) → u z = 0) :
    ∃ g : C(Z, M), (∀ z, π (g z) = ρ z • (stereoInv (q z + u z • n z) : EuclideanSpace ℝ (Fin 4))) ∧
      (∀ z, 0 < u z ∨ ρ z = 1 - f (q z) →
        g z = D.s 0 (ρ z • (stereoInv (q z + u z • n z) : EuclideanSpace ℝ (Fin 4)))) ∧
      ∀ z, u z < 0 ∨ ρ z = 1 - f (q z) →
        g z = D.s 1 (ρ z • (stereoInv (q z + u z • n z) : EuclideanSpace ℝ (Fin 4))) := by
  set P : Z → EuclideanSpace ℝ (Fin 4) := fun z =>
    ρ z • (stereoInv (q z + u z • n z) : EuclideanSpace ℝ (Fin 4)) with hP
  have hPc : Continuous P := ρ.continuous.smul (continuous_subtype_val.comp
    (continuous_stereoInv.comp (q.continuous.add (u.continuous.smul n.continuous))))
  have hB : ∀ z, ρ z = 1 - f (q z) → P z ∈ branchSet F f := fun z h => by
    refine ⟨q z, (hq z).1, ?_⟩
    simp only [hP]
    rw [h, hzero z h, zero_smul, add_zero]
  have hS : ∀ z, 1 - f (q z) < ρ z → P z ∈ sideRegion F f D.δ D.p :=
    fun z h => (D.retraction.normal_point D.depth (hq z).1 (hn z) (hperp z) (hu z) h (hup z)).1
  -- on the sheets the direction is the normal
  have hdir : ∀ z (s : ℝ), |s| < D.δ → 1 - f (q z) < ρ z → ∀ i : Fin 2,
      (if i = 0 then 0 < s else s < 0) →
      ρ z • (stereoInv (q z + s • n z) : EuclideanSpace ℝ (Fin 4)) ∈
          cutBall F f ∩ sideRegion F f D.δ D.p ∧
        D.e (D.s i (ρ z • (stereoInv (q z + s • n z) : EuclideanSpace ℝ (Fin 4)))) = n z := by
    intro z s hs h i hi
    obtain ⟨hside, -, hcut, hdisp⟩ :=
      D.retraction.normal_point D.depth (hq z).1 (hn z) (hperp z) hs h (hup z)
    have hs0 : s ≠ 0 := by fin_cases i <;> simp at hi <;> linarith
    refine ⟨⟨hcut.2 hs0, hside⟩, ?_⟩
    rw [D.odd.eq_smul i _ ⟨hcut.2 hs0, hside⟩, hdisp, smul_smul]
    fin_cases i <;> simp at hi
    · simp [abs_of_pos hi, hs0]
    · simp [abs_of_neg hi, hs0]
  have hex : ∀ z, ∃ x, π x = P z ∧ (1 - f (q z) < ρ z → D.e x = n z) := by
    intro z
    rcases (hlo z).eq_or_lt with h | h
    · obtain ⟨x, hx⟩ := D.cover.exists_eq (D.depth.branchSet_subset_closedBall (hB z h.symm))
      exact ⟨x, hx, fun h' => absurd h (ne_of_lt h')⟩
    rcases lt_trichotomy (u z) 0 with h0 | h0 | h0
    · obtain ⟨hm, he⟩ := hdir z (u z) (hu z) h 1 (by simpa using h0)
      exact ⟨_, D.sheets.proj 1 _ (Or.inl hm.1), fun _ => he⟩
    · -- a limit of lifts on the first sheet
      set G : ℝ → M := fun s =>
        D.s 0 (ρ z • (stereoInv (q z + s • n z) : EuclideanSpace ℝ (Fin 4))) with hG
      obtain ⟨x, hx⟩ := exists_clusterPt_of_compactSpace (map G (𝓝[>] (0 : ℝ)))
      obtain ⟨U, hU, hUx⟩ := mapClusterPt_iff_ultrafilter.1 hx
      have hnear : ∀ᶠ s in (U : Filter ℝ),
          π (G s) = ρ z • (stereoInv (q z + s • n z) : EuclideanSpace ℝ (Fin 4)) ∧
          π (G s) ∈ sideRegion F f D.δ D.p ∧ D.e (G s) = n z := by
        refine hU ?_
        filter_upwards [Ioo_mem_nhdsGT D.retraction.pos] with s hs
        obtain ⟨hm, he⟩ := hdir z s (by rw [abs_of_pos hs.1]; exact hs.2) h 0 (by simpa using hs.1)
        have hp := D.sheets.proj 0 _ (Or.inl hm.1)
        exact ⟨hp, hp.symm ▸ hm.2, he⟩
      have hlim : Tendsto (fun s : ℝ =>
          ρ z • (stereoInv (q z + s • n z) : EuclideanSpace ℝ (Fin 4))) (U : Filter ℝ)
          (𝓝 (P z)) := by
        have hc : Continuous fun s : ℝ =>
            ρ z • (stereoInv (q z + s • n z) : EuclideanSpace ℝ (Fin 4)) :=
          (continuous_subtype_val.comp (continuous_stereoInv.comp
            (by fun_prop : Continuous fun s : ℝ => q z + s • n z))).const_smul (ρ z)
        have := (hc.tendsto 0).mono_left (hU.trans nhdsWithin_le_nhds)
        simpa [hP, h0] using this
      have hπx : π x = P z := tendsto_nhds_unique
        (((D.cover.continuous.tendsto x).comp hUx).congr' (hnear.mono fun s hs => hs.1)) hlim
      refine ⟨x, hπx, fun _ => ?_⟩
      have h1 : Tendsto (fun s => D.e (G s)) (U : Filter ℝ) (𝓝 (D.e x)) :=
        (D.odd.continuousOn x (show π x ∈ _ from hπx.symm ▸ hS z h)).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨hUx, hnear.mono fun s hs => hs.2.1⟩)
      exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (hnear.mono fun s hs => hs.2.2.symm))
    · obtain ⟨hm, he⟩ := hdir z (u z) (hu z) h 0 (by simpa using h0)
      exact ⟨_, D.sheets.proj 0 _ (Or.inl hm.1), fun _ => he⟩
  choose g hg hge using hex
  have huniq : ∀ z x, π x = P z → (1 - f (q z) < ρ z → D.e x = n z) → g z = x := by
    intro z x hx hxe
    rcases (hlo z).eq_or_lt with h | h
    · exact D.cover.eq_of_mem x (g z) (hx.symm ▸ hB z h.symm) ((hg z).trans hx.symm)
    by_contra hne
    have h2 := D.odd.eq_neg x (g z) (hx.symm ▸ hS z h) ((hg z).trans hx.symm) hne
    rw [hge z h, hxe h, eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero] at h2
    have := hn z
    simp [h2.resolve_left two_ne_zero] at this
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun z => by
    have hπg : Tendsto (π ∘ g) (𝓝 z) (𝓝 (π (g z))) := by
      rw [show π ∘ g = P from funext hg, hg z]
      exact hPc.tendsto z
    rcases (hlo z).eq_or_lt with h | h
    · exact D.cover.tendsto_lift_of_mem ((hg z).symm ▸ hB z h.symm) hπg
    have hev : ∀ᶠ w in 𝓝 z, 1 - f (q w) < ρ w :=
      (isOpen_lt (continuous_const.sub (D.depth.continuous.comp q.continuous))
        ρ.continuous).mem_nhds h
    refine D.odd.tendsto_lift D.cover ((hg z).symm ▸ hS z h) hπg
      (hev.mono fun w hw => (hg w).symm ▸ hS w hw) ?_
    rw [hge z h]
    exact (n.continuous.tendsto z).congr' (hev.mono fun w hw => (hge w hw).symm)
  have hsheet : ∀ z (i : Fin 2), ρ z = 1 - f (q z) ∨ (if i = 0 then 0 < u z else u z < 0) →
      g z = D.s i (P z) := fun z i hi => by
    rcases (hlo z).eq_or_lt with h | h
    · exact huniq z _ (D.sheets.proj i _ (Or.inr (hB z h.symm)))
        fun h' => absurd h (ne_of_lt h')
    obtain ⟨hm, he⟩ := hdir z (u z) (hu z) h i (hi.resolve_left h.ne')
    exact huniq z _ (D.sheets.proj i _ (Or.inl hm.1)) fun _ => he
  exact ⟨⟨g, hgc⟩, hg, fun z hz => hsheet z 0 (by simpa using hz.symm),
    fun z hz => hsheet z 1 (by simpa using hz.symm)⟩

end Knot.GordonLitherland.BranchFrame
