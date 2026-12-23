/-
A crossing in a state of a sweep.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.DownCrossing
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.SweepStates

/-!
# A crossing in a state of a sweep

A tube of a state which crosses an ascending circle is, followed down, slid over a lower tube, so
moves of the tubes in the level of a state keep its node up to moves.

## Main results

* `HandleCalculus.Cerf.IsStateNode.crossing_iff`, `levelMove`: moves in the level of a state.
-/

noncomputable section

open Set Filter Function Metric Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {S : Set M} {m k n : ℕ} {K : Fin k → ℝ × ℂ → M}
  {T T' : Fin n → ℝ × ℂ → M}

omit [IsManifold (𝓡 4) ∞ M] in
/-- Squeezed tubes are tubes. -/
theorem IsTubeSystem.comp_squeeze (hT : IsTubeSystem S T) :
    IsTubeSystem S fun i p => T i (p.1, squeeze p.2) :=
  hT.comp_normal
    (contDiff_squeezeMix.comp ((contDiff_const (c := ((0 : ℝ), (1 : ℝ)))).prodMk contDiff_id))
    (injective_squeezeMix (c := 0) (d := 1) le_rfl zero_le_one (by norm_num))
    (injective_fderiv_squeezeMix (c := 0) (d := 1) le_rfl zero_le_one (by norm_num))

omit [IsManifold (𝓡 4) ∞ M] in
/-- A crossing is one of the squeezed tubes. -/
theorem IsCrossingTubes.comp_squeeze (h : IsCrossingTubes S K T T') :
    IsCrossingTubes S K (fun i p => T i (p.1, squeeze p.2))
      fun i p => T' i (p.1, squeeze p.2) := by
  obtain ⟨hT, hT', i, j, t₀, μ, c, σ, hμ, hμ1, hc, hσ, hkeep, hdis, hwin, hform, hout⟩ := h
  refine ⟨hT.comp_squeeze, hT'.comp_squeeze, i, j, t₀, μ, c, σ, hμ, hμ1, hc, hσ,
    fun l hl => by simp only [hkeep l hl], fun l hl => ?_, fun s w hw hmem => ?_,
    fun x w hx hw => ?_, fun s w hw hs => ?_⟩
  · have e : (fun p : ℝ × ℂ => T l (p.1, squeeze p.2)) '' (univ ×ˢ closedBall (0 : ℂ) 1) =
        T l '' (univ ×ˢ closedBall (0 : ℂ) 1) :=
      image_congr fun p hp => by rw [squeeze_of_norm_le (mem_closedBall_zero_iff.1 hp.2)]
    exact e ▸ hdis l hl
  all_goals simp only [squeeze_of_norm_le hw] at *
  exacts [hwin s w hw hmem, hform x w hx hw, hout s w hw hs]

variable [T2Space M] {g : M → ℝ} {a v : ℝ}
  {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {c : Fin m → ℂ × ℂ → M} {N : Node M}
  {hk : k ≤ m}

/-- A crossing of an ascending circle keeps, both ways, the node of a state. -/
theorem IsStateNode.crossing_iff (D : IsSweepData g a X φ c) (L : IsSweepLevel g a c v k)
    (hcr : IsCrossingTubes {y | g y - v = 0} (lowerAxes φ (fun y => g y - v) c hk) T T') :
    IsStateNode N φ (fun y => g y - a) c hk T ↔ IsStateNode N φ (fun y => g y - a) c hk T' := by
  have hset := D.setOf_sdiff_tubeCores L hk
  have hT : IsTubeSystem ({y | g y - v = 0} ∩ IsFlowCut.crossed φ fun y => g y - a) T :=
    hset ▸ hcr.1
  have hT' : IsTubeSystem ({y | g y - v = 0} ∩ IsFlowCut.crossed φ fun y => g y - a) T' :=
    hset ▸ hcr.2.1
  obtain ⟨δ₀, hδ₀, hδ₀2, hr₀⟩ := D.exists_isRegular_squeezed L hk hT
  obtain ⟨δ₁, hδ₁, -, hr₁⟩ := D.exists_isRegular_squeezed L hk hT'
  set δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (hδ₀2.trans (by norm_num))
  have hg₀ := hr₀ (fun _ => δ) fun _ => ⟨hδ, min_le_left _ _⟩
  have hg₁ := hr₁ (fun _ => δ) fun _ => ⟨hδ, min_le_right _ _⟩
  have hmove := eqvGen_isKeptMove_extend_of_crossing (r := 1)
    (N := ⟨fun y => g y - a, k,
      shrinkTubes (fun _ => δ) (lowerSides φ (fun y => g y - a) c hk)⟩)
    (c := fun j => c (Fin.castLE hk j)) (D.isFlowCut D.regular) (D.isFlowCut L.regular) D.isFlow
    (fun _ => D.isFlowBox _) one_pos le_rfl
    (by simp only [one_smul]; exact D.isTubeSystem_lowerSides hk)
    (by simp only [one_smul]; exact D.isTubeSystem_lowerAxes L hk) hδ hδ1
    (fun j s w => by simp only [one_smul]; rfl)
    (by simp only [one_smul]; exact hcr.comp_squeeze) hg₀ hg₁
  -- the squeezed tubes, narrowed further, are those of the two states
  set l : Fin (k + n) → ℝ := Fin.append (fun _ => δ * (1 / 2)) fun _ => 1 / 2
  have hl : ∀ i, l i ∈ Ioc (0 : ℝ) 1 :=
    Fin.addCases (fun j => by
      simp only [l, Fin.append_left]
      exact ⟨by positivity, by linarith⟩) fun i => by
        simp only [l, Fin.append_right]
        exact ⟨by norm_num, by norm_num⟩
  have hhalf : ∀ U : Fin n → ℝ × ℂ → M, shrinkTubes (fun _ => 1 / 2)
      (Fin.append (shrinkTubes (fun _ => δ) (lowerSides φ (fun y => g y - a) c hk))
        (fun i p => crossPoint φ (fun y => g y - a) (U i (p.1, squeeze p.2)))) =
      shrinkTubes l (stateTubes φ (fun y => g y - a) c hk U) := fun U => by
    have hh : ∀ _ : Fin n, (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) (1 / 2) := fun _ => ⟨by norm_num, le_rfl⟩
    rw [shrinkTubes_stateTubes, ← shrinkTubes_squeeze hh U]
    refine funext (Fin.addCases (fun j => ?_) fun i => ?_) <;> funext p
    · simp only [shrinkTubes, Fin.append_left]
      rw [shrinkDisc_shrinkDisc hδ hδ1 (by norm_num) (by norm_num)]
    · simp only [shrinkTubes, Fin.append_right]
  have hjoin : ∀ U : Fin n → ℝ × ℂ → M, Node.IsRegular (⟨fun y => g y - a, k + n,
      Fin.append (shrinkTubes (fun _ => δ) (lowerSides φ (fun y => g y - a) c hk))
        (fun i p => crossPoint φ (fun y => g y - a) (U i (p.1, squeeze p.2)))⟩ : Node M) →
      Node.IsRegular (⟨fun y => g y - a, k + n,
        shrinkTubes l (stateTubes φ (fun y => g y - a) c hk U)⟩ : Node M) ∧
      Relation.EqvGen Node.IsKeptMove (⟨fun y => g y - a, k + n,
        Fin.append (shrinkTubes (fun _ => δ) (lowerSides φ (fun y => g y - a) c hk))
          (fun i p => crossPoint φ (fun y => g y - a) (U i (p.1, squeeze p.2)))⟩ : Node M)
        ⟨fun y => g y - a, k + n, shrinkTubes l (stateTubes φ (fun y => g y - a) c hk U)⟩ := by
    intro U hU
    rw [← hhalf]
    exact ⟨⟨hU.contMDiff_cut, hU.mfderiv_ne_zero, hU.isTubeSystem.shrinkTubes fun _ =>
      ⟨by norm_num, by norm_num⟩⟩, eqvGen_isKeptMove_shrinkTubes_self hU fun _ =>
        ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨hR, hj₀⟩ := hjoin T hg₀
  obtain ⟨hR', hj₁⟩ := hjoin T' hg₁
  have hj := (hj₀.symm _ _).trans _ _ _ (hmove.trans _ _ _ hj₁)
  exact ⟨fun hs => ⟨l, hl, hR', (hs.joined hl hR).trans _ _ _ hj⟩,
    fun hs => ⟨l, hl, hR, (hs.joined hl hR').trans _ _ _ (hj.symm _ _)⟩⟩

/-- Moves of the tubes in the level of a state off the ascending circles keep the node. -/
theorem IsStateNode.levelMove (hs : IsStateNode N φ (fun y => g y - a) c hk T)
    (D : IsSweepData g a X φ c) (L : IsSweepLevel g a c v k)
    (h : Relation.EqvGen (IsLevelMove {y | g y - v = 0} (lowerAxes φ (fun y => g y - v) c hk))
      T T') : IsStateNode N φ (fun y => g y - a) c hk T' := by
  suffices key : ∀ {U U' : Fin n → ℝ × ℂ → M},
      Relation.EqvGen (IsLevelMove {y | g y - v = 0} (lowerAxes φ (fun y => g y - v) c hk)) U U' →
      (IsStateNode N φ (fun y => g y - a) c hk U ↔ IsStateNode N φ (fun y => g y - a) c hk U') from
    (key h).1 hs
  intro U U' hUU'
  induction hUU' with
  | rel U U' h =>
    rcases h with h | h
    · rw [D.setOf_sdiff_tubeCores L hk] at h
      exact ⟨fun hU => hU.isotopy D L h, fun hU => hU.isotopy D L h.symm⟩
    · exact crossing_iff D L h
  | refl U => exact Iff.rfl
  | symm U U' _ ih => exact ih.symm
  | trans U U' U'' _ _ ih ih' => exact ih.trans ih'

end HandleCalculus.Cerf

end
