/-
Bands about the lower circles along whose edges the transition of two fields does not turn.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.SideExtension

/-!
# Bands with edges

Two gradient-like fields with one handlebody, level and circles have bands about the circles, in
given open sets, with compact sets below the level about their edges.  For lifts of the fields on
these sets the factor, transported along segments, does not turn along the edges.

## Main results

* `FloerAnalysis.SpinClass.LowerFlow.exists_band_edges`
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Function PoleDegree EulerVect

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerFlow

open _root_.FloerAnalysis.SpinClass _root_.FloerAnalysis.SpinClass.LowerFlow
open FurtherProofs.RationalSurgery

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w w' : ∀ q : M, TangentSpace (𝓡 3) q}

/-- **Bands with edges.**  Bands about the circles, compact sets holding their caps and edges, and
no turns along the edges. -/
theorem exists_band_edges (F : LowerFlow w g) (F' : LowerFlow w' g) (hb : F.below = F'.below)
    (hl : F.level = F'.level) (hci : ∀ i, F.circle i = F'.circle i)
    (hC : ∀ i, IsCompact (F.circle i)) (hne : ∀ i, (F.circle i).Nonempty)
    (L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ)
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))
    {V : Fin g → Set M} (hV : ∀ i, IsOpen (V i)) (hCV : ∀ i, F.circle i ⊆ V i) :
    ∃ (R ε : Fin g → ℝ) (K K' : Fin g → Set M), ∀ i,
      F.IsRadius i (R i) ∧ 0 < ε i ∧ ε i ≤ R i / 2 ∧
      (∀ δ θ, |δ| ≤ ε i → F.cyl i (R i) (δ, θ) ∈ F.crossing) ∧
      (∀ δ θ δ' θ', |δ| ≤ ε i → |δ'| ≤ ε i →
        F.annulus i (R i) (δ, θ) = F.annulus i (R i) (δ', θ') →
          cylPoint (R i) δ θ = cylPoint (R i) δ' θ') ∧
      F.band i (R i) (ε i) ⊆ V i ∧ IsCompact (K i) ∧ IsCompact (K' i) ∧
      (∀ q ∈ K i, q ∈ F.below ∧ w q ≠ 0 ∧ (q ∈ F.crossing → F.exit q ∈ V i \ F.circle i)) ∧
      (∀ q ∈ K' i, q ∈ F'.below ∧ w' q ≠ 0 ∧ (q ∈ F'.crossing → F'.exit q ∈ V i \ F.circle i)) ∧
      (∀ δ, |δ| = ε i → F.capSet i (R i) (sideLoop (R i) δ) ⊆ K i) ∧
      (∀ δ, |δ| = ε i → ∀ θ, F.annulus i (R i) (δ, θ) ∈ F.band i (R i) (ε i) \ F.circle i) ∧
      ∀ δ, |δ| = ε i → ∀ {P : Set M}, (∀ θ, F.annulus i (R i) (δ, θ) ∈ P) → P ⊆ F.level →
        ∀ {s t : M → ℂ × ℂ} {S : ℝ × M → ℂ × ℂ}, ContinuousOn s (K i) →
          (∀ q ∈ K i, IsSpinor (L q (w q)) (s q) ∧ s q ≠ 0) → ContinuousOn t (K' i ∪ P) →
          (∀ q ∈ K' i ∪ P, IsSpinor (L q (w' q)) (t q) ∧ t q ≠ 0) →
          ContinuousOn S (Icc 0 1 ×ˢ P) →
          (∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ P,
            IsSpinor (segmentAt τ (L q (w q)) (L q (w' q))) (S (τ, q)) ∧ S (τ, q) ≠ 0) →
          (∀ q ∈ P, S (0, q) = s q) →
          Winds (fun θ => spinorFactor (t (F.annulus i (R i) (δ, θ)))
            (S (1, F.annulus i (R i) (δ, θ)))) 0 := by
  classical
  have key : ∀ i, ∃ (R ε : ℝ) (K K' : Set M),
      F.IsRadius i R ∧ 0 < ε ∧ ε ≤ R / 2 ∧ (∀ δ θ, |δ| ≤ ε → F.cyl i R (δ, θ) ∈ F.crossing) ∧
      (∀ δ θ δ' θ', |δ| ≤ ε → |δ'| ≤ ε → F.annulus i R (δ, θ) = F.annulus i R (δ', θ') →
        cylPoint R δ θ = cylPoint R δ' θ') ∧
      F.band i R ε ⊆ V i ∧ IsCompact K ∧ IsCompact K' ∧
      (∀ q ∈ K, q ∈ F.below ∧ w q ≠ 0 ∧ (q ∈ F.crossing → F.exit q ∈ V i \ F.circle i)) ∧
      (∀ q ∈ K', q ∈ F'.below ∧ w' q ≠ 0 ∧ (q ∈ F'.crossing → F'.exit q ∈ V i \ F.circle i)) ∧
      (∀ δ, |δ| = ε → F.capSet i R (sideLoop R δ) ⊆ K) ∧
      (∀ δ, |δ| = ε → ∀ θ, F.annulus i R (δ, θ) ∈ F.band i R ε \ F.circle i) ∧
      ∀ δ, |δ| = ε → ∀ {P : Set M}, (∀ θ, F.annulus i R (δ, θ) ∈ P) → P ⊆ F.level →
        ∀ {s t : M → ℂ × ℂ} {S : ℝ × M → ℂ × ℂ}, ContinuousOn s K →
          (∀ q ∈ K, IsSpinor (L q (w q)) (s q) ∧ s q ≠ 0) → ContinuousOn t (K' ∪ P) →
          (∀ q ∈ K' ∪ P, IsSpinor (L q (w' q)) (t q) ∧ t q ≠ 0) →
          ContinuousOn S (Icc 0 1 ×ˢ P) →
          (∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ P,
            IsSpinor (segmentAt τ (L q (w q)) (L q (w' q))) (S (τ, q)) ∧ S (τ, q) ≠ 0) →
          (∀ q ∈ P, S (0, q) = s q) →
          Winds (fun θ => spinorFactor (t (F.annulus i R (δ, θ)))
            (S (1, F.annulus i R (δ, θ)))) 0 := by
    intro i
    obtain ⟨R, hR⟩ := F.exists_isRadius i
    obtain ⟨ε₁, hε₁0, hε₁, hcr, hinj⟩ := exists_annulus hR (hC i) (hne i)
    obtain ⟨ε₂, hε₂0, hε₂, hV₂⟩ :=
      F.exists_band_subset i hε₁0 hR (hC i) (hne i) (hV i) (hCV i)
    obtain ⟨ε₀, hε₀0, hε₀, hsides⟩ := F.exists_sides F' i i L hb hl (hci i) (hC i) (hne i) hR
      hε₁0 hε₁ hcr hinj hLc hLi (hV i) (hCV i)
    set ε := min ε₀ ε₂
    have hε0 : 0 < ε := lt_min hε₀0 hε₂0
    have hεle : ε ≤ ε₁ := (min_le_right _ _).trans hε₂
    have hcr' : ∀ δ θ, |δ| ≤ ε → F.cyl i R (δ, θ) ∈ F.crossing := fun δ θ h =>
      hcr δ θ (h.trans hεle)
    have hinj' : ∀ δ θ δ' θ', |δ| ≤ ε → |δ'| ≤ ε → F.annulus i R (δ, θ) = F.annulus i R (δ', θ') →
        cylPoint R δ θ = cylPoint R δ' θ' := fun δ θ δ' θ' a b =>
      hinj δ θ δ' θ' (a.trans hεle) (b.trans hεle)
    have hband : F.band i R ε ⊆ V i := by
      rintro _ ⟨⟨δ, θ⟩, ⟨hδ, -⟩, rfl⟩
      exact hV₂ δ θ ((abs_le.2 hδ).trans (min_le_right _ _))
    have hne' : ∀ b : Bool, (bif b then ε else -ε) ≠ 0 := fun b => by
      cases b <;> simp [hε0.ne']
    have habs : ∀ b : Bool, |bif b then ε else -ε| = ε := fun b => by
      cases b <;> simp [abs_of_pos hε0]
    choose K K' Y m hKc hK'c hK hK' hYc hYp hYn hηK hW hW' using fun b : Bool =>
      hsides (bif b then ε else -ε) (hne' b) ((habs b).trans_le (min_le_left _ _))
    have hcap : ∀ b : Bool, IsCompact (F.capSet i R (sideLoop R (bif b then ε else -ε))) ∧
        ∀ q ∈ F.capSet i R (sideLoop R (bif b then ε else -ε)),
          q ∈ F.below ∧ w q ≠ 0 ∧ (q ∈ F.crossing → F.exit q ∈ V i \ F.circle i) := fun b =>
      capSet_spec hR (hεle.trans hε₁) hcr'
        ((continuous_sideLoop R).comp (continuous_const.prodMk continuous_id))
        (z := sideLoop R (bif b then ε else -ε))
        (fun θ => congrArg Prod.fst (periodic_sideLoop R _ θ)) (fun θ => hne' b)
        (fun θ => (habs b).le)
        (fun θ => by simp [sideLoop, abs_of_pos hR.1, Complex.norm_exp_ofReal_mul_I])
        (fun θ => mul_ne_zero (Complex.ofReal_ne_zero.2 hR.1.ne') (Complex.exp_ne_zero _))
        hinj' (hC i) (hne i) fun δ θ h => hband ⟨(δ, θ), ⟨abs_le.1 h, mem_univ _⟩, rfl⟩
    have hbool : ∀ δ, |δ| = ε → ∃ b : Bool, (bif b then ε else -ε) = δ := fun δ h => by
      rcases abs_choice δ with e | e <;> rw [e] at h
      exacts [⟨true, h.symm⟩, ⟨false, by simp only [cond_false]; linarith⟩]
    have hbp : ∀ δ, |δ| = ε → ∀ θ, F.annulus i R (δ, θ) ∈ F.band i R ε \ F.circle i :=
      fun δ hδ θ => ⟨⟨(δ, θ), ⟨abs_le.1 hδ.le, mem_univ _⟩, rfl⟩, fun hc => by
        obtain ⟨θ', e⟩ := (mem_circle_iff hR (hC i) (hne i)).1 hc
        have h0 : δ = 0 := (congrArg (fun v : R3 => v 0)
          (hinj' 0 θ' δ θ (by simpa using hε0.le) hδ.le e)).symm
        rw [h0, abs_zero] at hδ
        exact hε0.ne hδ⟩
    refine ⟨R, ε, ⋃ b, (K b ∪ F.capSet i R (sideLoop R (bif b then ε else -ε))), ⋃ b, K' b,
      hR, hε0, hεle.trans hε₁, hcr', hinj', hband, isCompact_iUnion fun b =>
        (hKc b).union (hcap b).1,
      isCompact_iUnion hK'c, fun q hq => ?_, fun q hq => ?_, fun δ hδ => ?_, hbp, ?_⟩
    · obtain ⟨b, hb' | hb'⟩ := mem_iUnion.1 hq
      exacts [hK b q hb', (hcap b).2 q hb']
    · obtain ⟨b, hb'⟩ := mem_iUnion.1 hq
      exact hK' b q hb'
    · obtain ⟨b, rfl⟩ := hbool δ hδ
      exact subset_iUnion_of_subset b subset_union_right
    intro δ hδ P hP hPl s t S hs hsp ht htp hS hSp hS0
    obtain ⟨b, rfl⟩ := hbool δ hδ
    set δ := bif b then ε else -ε
    have hAc : Continuous fun θ => F.annulus i R (δ, θ) :=
      (exists_band_disc F i hR hε0 (hεle.trans hε₁) hcr' hinj' (θ₀ := 0) one_pos
        (by linarith [Real.pi_gt_three])).2.2.2.2.2.2.2.2.1 δ hδ.le
    have hsK : K b ⊆ ⋃ b, (K b ∪ F.capSet i R (sideLoop R (bif b then ε else -ε))) :=
      subset_iUnion_of_subset b subset_union_left
    refine winds_factor_zero (a := fun q => L q (w q)) (b := fun q => L q (w' q)) (m := m b)
      (fun τ hτ q hq => F.segmentAt_ne_zero F' L hb hl hLi hτ (hPl hq)) hAc
      (fun θ => by simpa using F.annulus_add_int i δ θ (1 : ℤ)) hP (hYc b) (hYp b)
      (fun θ τ hτ r => ?_) hS hSp (ht.mono subset_union_right)
      (fun q hq => htp q (Or.inr hq)) ?_ ?_
    · have := hYn b θ (1 - τ) τ r (by linarith [hτ.2]) hτ.1 (by ring)
      rw [map_add, map_smul, map_smul] at this
      exact this
    · simpa only [hS0 _ (hP _)] using hW b s (hs.mono hsK) fun q hq => hsp q (hsK hq)
    · exact hW' b t (ht.mono ((subset_iUnion K' b).trans subset_union_left))
        fun q hq => htp q (Or.inl (mem_iUnion.2 ⟨b, hq⟩))
  choose R ε K K' h using key
  exact ⟨R, ε, K, K', h⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerFlow
