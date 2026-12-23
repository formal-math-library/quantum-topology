import Canon.Lemmas.EulerStructure.RegionReplace
import Canon.Lemmas.FurtherTheory.ChargeChern.TwistLaws
import Canon.Lemmas.Knot.TubeScale

/-!
# Twists inside a region are undone

A relative vector field on a region, twisted along a knot inside the region and twisted again along
the knot run backwards, is homologous to the first field.

## Main results

* `FurtherTheorems.SurgeryNumber.exists_isTwistOn_reverse`
-/

open FurtherTheory.IsEulerChernClass Manifold3.IsChargeStructure Manifold3.ZeroSurgery Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherTheorems.SurgeryNumber

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {C : Set (ℝ × ℝ × ℝ → M)} {R : Set M}
  {u v : ∀ x : M, TangentSpace (𝓡 3) x}

/-- **A twist inside a region is undone**, up to homotopy, by the twist along the knot run
backwards. -/
theorem exists_isTwistOn_reverse {l : Knot.Link (𝓡 3) M 1} {W : Knot.Tube l}
    (hC : ∀ c ∈ C, ∀ q : ℝ × ℝ × ℝ, q.2.2 = 0 → c q ∉ interior R) (hu : IsRelativeOn C R u)
    (hv : IsRelativeOn C R v) (h : IsTwistOn R W u v) :
    ∃ (u' v' : ∀ x : M, TangentSpace (𝓡 3) x) (W' : Knot.Tube l.reverse),
      HomologousOn C R v u' ∧ HomologousOn C R u v' ∧ IsTwistOn R W' u' v' := by
  obtain ⟨hW, hin, hoff⟩ := h
  have hWR : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → W 0 p ∈ interior R := fun p hp =>
    hW (W.apply_mem_closedTube_iff.2 hp)
  have hcu : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → W.coords 0 u p = (-1, 0) := fun p hp =>
    W.coords_of_eq 0 (hin p.1 p.2 hp).1
  have hcv : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → W.coords 0 v p = twistCoords p.2 := fun p hp =>
    W.coords_of_eq 0 (by rw [twistCoords_eq]; exact (hin p.1 p.2 hp).2)
  obtain ⟨g₁, g₂, hg₁, hg₂, h0, hne, hhalf, hout⟩ := exists_backCoords
  have hbd : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → ¬∃ c ∈ C, ∃ q : ℝ × ℝ × ℝ, q.2.2 = 0 ∧ c q = W 0 p :=
    fun p hp ⟨c, hc, q, hq, e⟩ => hC c hc q hq (e ▸ hWR p hp)
  obtain ⟨u', hhom₁, hin₁, hoff₁⟩ := W.exists_homologousOn 1 (g := fun q => g₁ (q.1, q.2.2)) hv
    (hg₁.comp (by fun_prop)).continuousOn (fun _ _ _ => rfl)
    (fun p _ hp => by rw [hcv p hp, (h0 0 p.2 (Or.inr ⟨rfl, hp⟩)).1])
    (fun s _ p _ hp => by rw [hcv p hp.le, (h0 s p.2 (Or.inl hp)).1])
    (fun s _ p _ hp hc => absurd hc (hbd p hp)) fun s hs p _ hp => (hne s hs p.2 hp).1
  obtain ⟨v', hhom₂, hin₂, hoff₂⟩ := W.exists_homologousOn 1 (g := fun q => g₂ (q.1, q.2.2)) hu
    (hg₂.comp (by fun_prop)).continuousOn (fun _ _ _ => rfl)
    (fun p _ hp => by rw [hcu p hp, (h0 0 p.2 (Or.inr ⟨rfl, hp⟩)).2])
    (fun s _ p _ hp => by rw [hcu p hp.le, (h0 s p.2 (Or.inl hp)).2])
    (fun s _ p _ hp hc => absurd hc (hbd p hp)) fun s hs p _ hp => (hne s hs p.2 hp).2
  -- the tube of the knot run backwards
  let W' : Knot.Tube l.reverse := (W.scale (1 / 2) (by norm_num)).rev
  have hW' : ∀ t w, W' 0 (t, w) = W 0 (-t, (1 / 2 : ℝ) • starRingEnd ℂ w) := fun t w =>
    congrArg (fun z => W 0 (-t, z)) (Complex.real_smul (x := 1 / 2) (z := starRingEnd ℂ w)).symm
  have hd : ∀ t w (a : ℝ × ℂ), (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (W' 0) (t, w) a :
      EuclideanSpace ℝ (Fin 3)) = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (W 0)
        (-t, (1 / 2 : ℝ) • starRingEnd ℂ w) (-a.1, (1 / 2 : ℝ) • starRingEnd ℂ a.2) :=
    fun t w a => by
      rw [Complex.real_smul, Complex.real_smul]
      exact (Knot.SphereTube.mfderiv_rev _ 0 (t, w) a).trans (Knot.Tube.mfderiv_scale _ _ _ 0 _ _)
  have hle : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖(1 / 2 : ℝ) • starRingEnd ℂ w‖ ≤ 1 := fun w hw => by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), RCLike.norm_conj]
    linarith
  refine ⟨u', v', W', hhom₁, hhom₂, ?_, fun t w hw => ?_, fun x hx hx' => ?_⟩
  · intro x hx
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
    rw [Subsingleton.elim i 0, hW']
    exact hWR _ (hle w (mem_closedBall_zero_iff.1 hw))
  · have hc : ‖starRingEnd ℂ w‖ ≤ 1 := by rwa [RCLike.norm_conj]
    have hR := interior_subset (hWR (-t, (1 / 2 : ℝ) • starRingEnd ℂ w) (hle w hw))
    have h1 := hin₁ _ hR (hle w hw)
    have h2 := hin₂ _ hR (hle w hw)
    simp only [(hhalf _ hc).1] at h1
    simp only [(hhalf _ hc).2] at h2
    rw [← hW'] at h1 h2
    refine ⟨h1.trans (Eq.trans (congrArg _ ?_) (hd t w _).symm),
      h2.trans (Eq.trans (congrArg _ ?_) (hd t w _).symm)⟩
    · simp
    · rw [twistCoords_eq, RCLike.norm_conj, map_mul, Complex.conj_ofReal]
  · by_cases hxW : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → W 0 p ≠ x
    · rw [hoff₂ x hx hxW, hoff₁ x hx hxW, hoff x hx fun h => ?_]
      obtain ⟨i, p, ⟨-, hp⟩, e⟩ := mem_iUnion.1 h
      rw [Subsingleton.elim i 0] at e
      exact hxW p (mem_closedBall_zero_iff.1 hp) e
    · push Not at hxW
      obtain ⟨p, hp, rfl⟩ := hxW
      have hlt : 1 / 2 ≤ ‖p.2‖ := by
        by_contra! hlt
        refine hx' (mem_iUnion.2 ⟨0, (-p.1, (2 : ℝ) • starRingEnd ℂ p.2),
          ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩, (hW' _ _).trans (congrArg (W 0) ?_)⟩)
        · show ‖(2 : ℝ) • starRingEnd ℂ p.2‖ ≤ 1
          rw [norm_smul, Real.norm_two, RCLike.norm_conj]
          linarith
        · refine Prod.ext (neg_neg _) ?_
          show (1 / 2 : ℝ) • starRingEnd ℂ ((2 : ℝ) • starRingEnd ℂ p.2) = p.2
          rw [Complex.real_smul (x := 2), map_mul, Complex.conj_ofReal, Complex.conj_conj,
            ← Complex.real_smul, smul_smul]
          norm_num
      rw [hin₂ p hx hp, hin₁ p hx hp]
      simp only [hout p.2 hlt]

end FurtherTheorems.SurgeryNumber
