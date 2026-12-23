/-
A lift that leaves out points of the circles moved to leave out other points.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.Bands
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LogBeside

/-!
# Moved lifts

A lift of the field on the level off rectangles in inner bands about points of the circles is
turned inside the bands, rigidly in the inner bands, to leave out other points of the circles.
The homotopy back lifts, so the field has a lift leaving out those points which is the given one
off the bands.

## Main results

* `FloerAnalysis.SpinClass.LowerFlow.Bands.exists_moved_lift`
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function PoleDegree EulerVect

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerFlow.Bands

open _root_.FloerAnalysis.SpinClass
open FurtherProofs.RationalSurgery

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q}
  {F : LowerFlow w g} {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} (B : Bands F L)

/-- The turn at a height: full in the inner band, none on the edges. -/
def innerRamp (ε ε₀ δ : ℝ) : ℝ := max 0 (min 1 ((ε - |δ|) / (ε - ε₀)))

theorem continuous_innerRamp (ε ε₀ : ℝ) : Continuous (innerRamp ε ε₀) := by
  unfold innerRamp
  fun_prop

theorem innerRamp_edge {ε ε₀ δ : ℝ} (h : |δ| = ε) : innerRamp ε ε₀ δ = 0 := by
  simp [innerRamp, h]

theorem innerRamp_inner {ε ε₀ δ : ℝ} (h0 : ε₀ < ε) (h : |δ| ≤ ε₀) : innerRamp ε ε₀ δ = 1 := by
  have h1 : 1 ≤ (ε - |δ|) / (ε - ε₀) := by rw [one_le_div (by linarith)]; linarith
  simp [innerRamp, min_eq_left h1]

/-- **The moved lift.** -/
theorem exists_moved_lift (hwc : Continuous fun q => L q (w q)) (hLi : ∀ q, Injective (L q))
    {O : Set M} (hO : ∃ U, IsOpen U ∧ O = U ∩ F.level) (hOb : ∀ i, Disjoint O (B.band i))
    {ε₀ : Fin g → ℝ} (hε₀ : ∀ i, 0 < ε₀ i) (hε₀ε : ∀ i, ε₀ i < B.ε i)
    {η : ℝ} (hη0 : 0 < η) (hη : η < π) (a b : Fin g → ℝ) {s : M → ℂ × ℂ}
    (hs : ContinuousOn s (F.level \ (O ∪ ⋃ i, F.openRect i (B.R i) (ε₀ i) (a i) η)))
    (hsp : ∀ q ∈ F.level \ (O ∪ ⋃ i, F.openRect i (B.R i) (ε₀ i) (a i) η),
      IsSpinor (L q (w q)) (s q) ∧ s q ≠ 0) :
    ∃ r : M → ℂ × ℂ, ContinuousOn r (F.level \ (O ∪ ⋃ i, F.openRect i (B.R i) (ε₀ i) (b i) η)) ∧
      (∀ q ∈ F.level \ (O ∪ ⋃ i, F.openRect i (B.R i) (ε₀ i) (b i) η),
        IsSpinor (L q (w q)) (r q) ∧ r q ≠ 0) ∧
      ∀ q ∈ F.level \ (O ∪ ⋃ i, F.openRect i (B.R i) (ε₀ i) (b i) η),
        (∀ i, q ∉ F.openBand i (B.R i) (B.ε i)) → r q = s q := by
  classical
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact R3 M
  let : PseudoMetricSpace M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric M
  set K := F.level \ (O ∪ ⋃ i, F.openRect i (B.R i) (ε₀ i) (b i) η)
  have hrect : ∀ i θ, ∃ U, IsOpen U ∧ F.openRect i (B.R i) (ε₀ i) θ η = U ∩ F.level := fun i θ =>
    (F.exists_band_disc i (B.isRadius i) (hε₀ i) ((hε₀ε i).le.trans (B.ε_le i))
      (fun δ θ h => B.crossing i δ θ (h.trans (hε₀ε i).le))
      (fun δ θ δ' θ' h h' => B.inj i δ θ δ' θ' (h.trans (hε₀ε i).le) (h'.trans (hε₀ε i).le))
      (θ₀ := θ) hη0 hη).2.2.2.2.2.1
  have hopen : ∀ i, ∃ U, IsOpen U ∧ F.openBand i (B.R i) (B.ε i) = U ∩ F.level := fun i =>
    (F.exists_band_disc i (B.isRadius i) (B.ε_pos i) (B.ε_le i) (B.crossing i) (B.inj i)
      (θ₀ := 0) hη0 hη).2.2.1
  choose W hW hWe using hopen
  have hbc : ∀ i, IsCompact (B.band i) ∧ B.band i ⊆ F.level := fun i =>
    let h := F.exists_band_disc i (B.isRadius i) (B.ε_pos i) (B.ε_le i) (B.crossing i) (B.inj i)
      (θ₀ := 0) hη0 hη
    ⟨h.1, h.2.1⟩
  have hKc : IsCompact K := by
    obtain ⟨U, hU, hUe⟩ := hO
    choose V hV hVe using fun i => hrect i (b i)
    rw [show K = F.level \ (U ∪ ⋃ i, V i) by
      ext q
      constructor <;> rintro ⟨hq, h⟩ <;> refine ⟨hq, ?_⟩ <;> simpa [hUe, hVe, hq] using h]
    exact (F.isClosed_level.sdiff (hU.union (isOpen_iUnion hV))).isCompact
  -- turning inside the bands
  set Ψ : ℝ → M → M := fun t q => if h : ∃ i, q ∈ B.band i then
    haveI : Nonempty M := ⟨q⟩
    B.descend h.choose (fun p => B.param h.choose
      (p.1, p.2 + t * innerRamp (B.ε h.choose) (ε₀ h.choose) p.1 * (a h.choose - b h.choose))) q
    else q with hΨ
  have hΨb : ∀ (t : ℝ) i, ∀ p ∈ B.strip i, Ψ t (B.param i p) =
      B.param i (p.1, p.2 + t * innerRamp (B.ε i) (ε₀ i) p.1 * (a i - b i)) := fun t i p hp => by
    have h : ∃ j, B.param i p ∈ B.band j := ⟨i, mem_image_of_mem _ hp⟩
    have e : h.choose = i := not_ne_iff.1 fun e =>
      disjoint_left.1 (B.disjoint e) h.choose_spec (mem_image_of_mem _ hp)
    have : Nonempty M := ⟨B.param i p⟩
    simp only [hΨ, dif_pos h]
    rw [e]
    exact B.descend_param i (fun δ θ => by
      show B.param i (δ, θ + 2 * π + t * innerRamp (B.ε i) (ε₀ i) δ * (a i - b i)) = _
      rw [add_right_comm]
      simpa using B.param_add_int i δ (θ + t * innerRamp (B.ε i) (ε₀ i) δ * (a i - b i)) 1) hp
  have hΨo : ∀ (t : ℝ) q, (∀ i, q ∉ F.openBand i (B.R i) (B.ε i)) → Ψ t q = q := fun t q hq => by
    by_cases h : ∃ i, q ∈ B.band i
    · obtain ⟨i, p, hp, rfl⟩ := h
      have he : |p.1| = B.ε i := by
        by_contra he
        exact hq i ⟨p, ⟨abs_lt.1 (lt_of_le_of_ne (abs_le.2 hp.1) he), mem_univ _⟩, rfl⟩
      show Ψ t (B.param i p) = B.param i p
      rw [hΨb t i p hp, innerRamp_edge he]
      simp
    · simp only [hΨ, dif_neg h]
  -- continuity
  have hΨc : ContinuousOn (uncurry Ψ) (Icc 0 1 ×ˢ F.level) := by
    have hband : ∀ i, ContinuousOn (uncurry Ψ) (Icc 0 1 ×ˢ B.band i) := fun i => by
      set K₀ : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ (Icc (-B.ε i) (B.ε i) ×ˢ Icc 0 (2 * π))
      set j : ℝ × ℝ × ℝ → ℝ × M := fun z => (z.1, B.param i z.2)
      have hj : ContinuousOn j K₀ := continuousOn_fst.prodMk ((B.continuousOn_param i).comp
        continuousOn_snd fun z hz => ⟨hz.2.1, mem_univ _⟩)
      have him : j '' K₀ = Icc 0 1 ×ˢ B.band i := by
        refine Subset.antisymm ?_ ?_
        · rintro _ ⟨z, hz, rfl⟩
          exact ⟨hz.1, mem_image_of_mem _ ⟨hz.2.1, mem_univ _⟩⟩
        · rintro ⟨t, q⟩ ⟨ht, hq⟩
          obtain ⟨p, hp, hp2, rfl⟩ := B.exists_param_Ico i hq 0
          exact ⟨(t, p), ⟨ht, hp.1, hp2.1, by linarith [hp2.2]⟩, rfl⟩
      rw [← him]
      refine continuousOn_image_of_comp (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) hj
        (ContinuousOn.congr ?_ fun z hz => hΨb z.1 i z.2 ⟨hz.2.1, mem_univ _⟩)
      exact (B.continuousOn_param i).comp (f := fun z : ℝ × ℝ × ℝ =>
        (z.2.1, z.2.2 + z.1 * innerRamp (B.ε i) (ε₀ i) z.2.1 * (a i - b i)))
        (((continuous_fst.comp continuous_snd).prodMk ((continuous_snd.comp continuous_snd).add
          ((continuous_fst.mul ((continuous_innerRamp _ _).comp
            (continuous_fst.comp continuous_snd))).mul continuous_const))).continuousOn)
        fun z hz => ⟨hz.2.1, mem_univ _⟩
    have hcl : IsClosed (Icc (0 : ℝ) 1 ×ˢ (F.level \ ⋃ i, W i)) :=
      isClosed_Icc.prod (F.isClosed_level.sdiff (isOpen_iUnion hW))
    have hout : ContinuousOn (uncurry Ψ) (Icc 0 1 ×ˢ (F.level \ ⋃ i, W i)) :=
      continuousOn_snd.congr fun z hz => hΨo z.1 z.2 fun i hi =>
        hz.2.2 (mem_iUnion.2 ⟨i, ((hWe i).le hi).1⟩)
    refine ((locallyFinite_of_finite fun o : Option (Fin g) => o.elim
      (Icc (0 : ℝ) 1 ×ˢ (F.level \ ⋃ i, W i)) fun i => Icc (0 : ℝ) 1 ×ˢ B.band
        i).continuousOn_iUnion
        (fun o => o.rec hcl fun i => isClosed_Icc.prod (hbc i).1.isClosed)
        fun o => o.rec hout hband).mono ?_
    rintro ⟨t, q⟩ ⟨ht, hq⟩
    by_cases h : q ∈ ⋃ i, W i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨some i, ht,
        image_mono (Set.prod_mono Ioo_subset_Icc_self le_rfl) ((hWe i).ge ⟨hi, hq⟩)⟩
    · exact mem_iUnion.2 ⟨none, ht, hq, h⟩
  have hΨlev : ∀ (t : ℝ) q, q ∈ F.level → Ψ t q ∈ F.level := fun t q hq => by
    by_cases h : ∃ i, q ∈ B.band i
    · obtain ⟨i, p, hp, rfl⟩ := h
      show Ψ t (B.param i p) ∈ _
      rw [hΨb t i p hp]
      exact F.exit_mem_level (B.crossing i _ _ (abs_le.2 hp.1))
    · exact (hΨo t q fun i hi =>
        h ⟨i, image_mono (Set.prod_mono Ioo_subset_Icc_self le_rfl) hi⟩).symm ▸ hq
  have hΨK : ∀ q ∈ K, Ψ 1 q ∈ F.level \ (O ∪ ⋃ i, F.openRect i (B.R i) (ε₀ i) (a i) η) := by
    intro q hq
    refine ⟨hΨlev 1 q hq.1, fun h => ?_⟩
    by_cases hb : ∃ i, q ∈ B.band i
    · obtain ⟨i, p, hp, rfl⟩ := hb
      change Ψ 1 (B.param i p) ∈ _ at h
      rw [hΨb 1 i p hp, one_mul] at h
      have hp' : ((p.1, p.2 + innerRamp (B.ε i) (ε₀ i) p.1 * (a i - b i)) : ℝ × ℝ) ∈ B.strip i :=
        ⟨hp.1, mem_univ _⟩
      rcases h with h | h
      · exact disjoint_left.1 (hOb i) h (mem_image_of_mem _ hp')
      obtain ⟨j, ⟨δ, θ⟩, ⟨hδ, hθ⟩, e⟩ := mem_iUnion.1 h
      have hδj : ((δ, θ) : ℝ × ℝ) ∈ B.strip j :=
        ⟨⟨by linarith [hδ.1, hε₀ε j], by linarith [hδ.2, hε₀ε j]⟩, mem_univ _⟩
      obtain rfl : j = i := not_ne_iff.1 fun hne => disjoint_left.1 (B.disjoint hne)
        (mem_image_of_mem _ hδj) (e ▸ mem_image_of_mem _ hp')
      obtain ⟨e1, n, hn⟩ := B.eq_of_param j hδj hp' e
      simp only at e1 hn
      rw [innerRamp_inner (hε₀ε j) ((abs_lt.2 (e1 ▸ hδ)).le), one_mul] at hn
      refine hq.2 (Or.inr (mem_iUnion.2 ⟨j, (δ, θ - (a j - b j)),
        ⟨hδ, by linarith [hθ.1], by linarith [hθ.2]⟩, ?_⟩))
      show B.param j (δ, θ - (a j - b j)) = B.param j p
      conv_rhs => rw [show p = (δ, θ - (a j - b j) + n * (2 * π)) from
        Prod.ext e1.symm (by linarith)]
      exact (B.param_add_int j _ _ n).symm
    · rw [hΨo 1 q fun i hi => hb ⟨i, image_mono (Set.prod_mono Ioo_subset_Icc_self le_rfl) hi⟩]
        at h
      rcases h with h | h
      · exact hq.2 (Or.inl h)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact hb ⟨i, image_mono (Set.prod_mono (Ioo_subset_Icc_self.trans
          (Icc_subset_Icc (by linarith [hε₀ε i]) (hε₀ε i).le)) (subset_univ _)) hi⟩
  set f : ℝ × M → ℝ × ℂ := fun z => L (Ψ z.1 z.2) (w (Ψ z.1 z.2))
  obtain ⟨r, hr, hrp, hrel⟩ := exists_lift_rel hKc (f := f)
    (hwc.comp_continuousOn (hΨc.mono (Set.prod_mono le_rfl sdiff_subset)))
    (fun z hz e => F.ne_zero_of_level (hΨlev z.1 z.2 hz.2.1) (hLi _ (e.trans (map_zero _).symm)))
    (s₁ := fun q => s (Ψ 1 q))
    (hs.comp (hΨc.comp (f := fun q : M => ((1 : ℝ), q))
      (continuous_const.prodMk continuous_id).continuousOn
        fun q hq => ⟨right_mem_Icc.2 zero_le_one, hq.1⟩) hΨK)
    fun q hq => hsp _ (hΨK q hq)
  have hΨ0 : ∀ q, Ψ 0 q = q := fun q => by
    by_cases h : ∃ i, q ∈ B.band i
    · obtain ⟨i, p, hp, rfl⟩ := h
      show Ψ 0 (B.param i p) = B.param i p
      rw [hΨb 0 i p hp]
      simp
    · simp only [hΨ, dif_neg h]
  refine ⟨r, hr, fun q hq => ?_, fun q hq hqb => ?_⟩
  · have h := hrp q hq
    show IsSpinor (L q (w q)) (r q) ∧ r q ≠ 0
    have e : f (0, q) = L q (w q) := congrArg (fun x => L x (w x)) (hΨ0 q)
    exact e ▸ h
  · rw [hrel q hq fun t _ => congrArg (fun x => L x (w x)) ((hΨo t q hqb).trans (hΨo 1 q hqb).symm)]
    simp only [hΨo _ q hqb]

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerFlow.Bands
