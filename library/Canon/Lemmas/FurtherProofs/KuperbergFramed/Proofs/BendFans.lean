/-
The fans of the two handlebodies after a bend of the Heegaard surface.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Duality
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BendFrames
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BendTurn

/-!
# The fans of the two handlebodies after a bend

The framing which turns around a bend has fans up to homotopy on both handlebodies of the bent
surface. The symmetry of the bend carries the fan of the lower handlebody to the one of the upper
handlebody.

## Main results

* `HasLooseFan.bend_lower`, `HasLooseFan.bend_upper`: the two fans.
-/

open Set Filter Metric Kuperberg Manifold Manifold3.KKT
open Canon.BirthModel (Space flat)
open scoped Manifold ContDiff Topology Real

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {h h' : M → ℝ} {g : ℕ} {γ : Fin g → Circle → M} {χ : VecThree → M}
  {ψ : OpenPartialHomeomorph M Space} {d : ℝ}

/-- **The fan of the lower handlebody after a bend.** -/
theorem HasLooseFan.bend_lower (hF : HasLooseFan o h (-1) γ χ F) (hb : IsBentSurface h h' ψ)
    (hFψ : ∀ y ∈ closedBall (0 : Space) 128, ∀ v : VecThree,
      F (ψ.symm y) v = mfderiv (𝓡 3) (𝓡 3) ψ.symm y (!₂[v 2, v 0, v 1] : VecThree))
    (hχ : IsSurfaceChart o h χ) (hγc : ∀ j, Continuous (γ j))
    (hγψ : ∀ j, Disjoint ψ.source (range (γ j))) (hχψ : Disjoint ψ.source (χ '' closedBall 0 1))
    (hχγ : ∀ v, ‖v‖ ≤ 1 → ∀ j z, χ v ≠ γ j z)
    (hcomp : ψ.symm 0 ∈ connectedComponentIn ({p | h p = 0} \ ⋃ j, range (γ j)) (χ 0))
    (hd : d = 1 ∨ d = -1) :
    HasLooseFan o h' (-1) (Fin.cons (fun z => ψ.symm (bendOval d z)) γ) χ
      (lastTurnFrame F (chartAngle ψ bendAngle)) := by
  refine hF.bend_lastTurn hb (fun y hy => hFψ y (closedBall_subset_closedBall (by norm_num) hy))
    (fun y hy => ?_) hχ hγc hγψ hχψ hχγ hcomp
    (continuous_chartAngle hb.closedBall_subset continuous_bendAngle)
    (fun y => chartAngle_symm hb.closedBall_subset) (fun p => chartAngle_eq_zero) hd
  rw [hFψ y (closedBall_subset_closedBall (by norm_num) hy)]
  refine congrArg _ ?_
  ext i
  fin_cases i <;> simp

/-- **The fan of the upper handlebody after a bend.** -/
theorem HasLooseFan.bend_upper (hF : HasLooseFan o h 1 γ χ F) (hb : IsBentSurface h h' ψ)
    (hFψ : ∀ y ∈ closedBall (0 : Space) 128, ∀ v : VecThree,
      F (ψ.symm y) v = mfderiv (𝓡 3) (𝓡 3) ψ.symm y (!₂[v 2, v 0, v 1] : VecThree))
    (hχ : IsSurfaceChart o h χ) (hγc : ∀ j, Continuous (γ j))
    (hγψ : ∀ j, Disjoint ψ.source (range (γ j))) (hχψ : Disjoint ψ.source (χ '' closedBall 0 1))
    (hχγ : ∀ v, ‖v‖ ≤ 1 → ∀ j z, χ v ≠ γ j z)
    (hcomp : ψ.symm 0 ∈ connectedComponentIn ({p | h p = 0} \ ⋃ j, range (γ j)) (χ 0))
    (hd : d = 1 ∨ d = -1) :
    HasLooseFan o h' 1 (Fin.cons (fun z => ψ.symm (bendFlip (bendOval d z))) γ) χ
      (lastTurnFrame F (chartAngle ψ bendAngle)) := by
  set a := chartAngle ψ bendAngle
  set b := chartAngle ψ fun _ => π / 2
  have ha : Continuous a := continuous_chartAngle hb.closedBall_subset continuous_bendAngle
  have hb' : Continuous b := continuous_chartAngle hb.closedBall_subset continuous_const
  have hclosed : IsClosed (ψ.symm '' closedBall (0 : Space) 120) :=
    ((isCompact_closedBall (0 : Space) 120).image_of_continuousOn (ψ.continuousOn_symm.mono
      ((closedBall_subset_closedBall (by norm_num)).trans hb.closedBall_subset))).isClosed
  have hsource : ψ.symm '' closedBall (0 : Space) 120 ⊆ ψ.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact ψ.map_target (hb.closedBall_subset (closedBall_subset_closedBall (by norm_num) hy))
  -- a quarter turn around the flat surface
  have h1 : HasLooseFan o h 1 γ χ (lastTurnFrame F b) := by
    obtain ⟨hFr, δ, hδ, hp⟩ := hF.exists_isSidePinned
    refine hF.of_isSideHomotopic (isSideHomotopic_lastTurnFrame hFr hδ hp hγc hb' ?_ ?_)
    · filter_upwards [hclosed.isOpen_compl.mem_nhdsSet.2 (show sideZeros γ χ 1 ⊆ _ by
        rintro _ (⟨j, rfl⟩ | ⟨v, hv, rfl⟩) h2
        · exact disjoint_left.1 (hγψ j) (hsource h2) ⟨1, rfl⟩
        · exact disjoint_left.1 hχψ (hsource h2) (mem_image_of_mem χ
            (mem_closedBall_zero_iff.2 (norm_le_one_of_mem_startBall (.inl rfl) hv))))]
        with p hp using chartAngle_eq_zero hp
    · intro t _ p h0 hp0 h2 _ _
      obtain ⟨y, hy, rfl⟩ : p ∈ ψ.symm '' closedBall 0 120 := by_contra fun h3 =>
        hp0 (chartAngle_eq_zero h3)
      have hy1 : ‖y‖ < 128 := (mem_closedBall_zero_iff.1 hy).trans_lt (by norm_num)
      have hy2 : y ∈ closedBall (0 : Space) 128 := mem_closedBall_zero_iff.2 hy1.le
      have h3 : 0 < fderiv ℝ (flat 1 (-1)) y (EuclideanSpace.single 0 1) := by
        rw [← bendCut_zero, fderiv_bendCut, Real.smoothTransition.zero]
        simp
        positivity
      obtain ⟨r, hr, -, -, e⟩ := exists_frameGradient_chart hb.mem_maximalAtlas
        (hb.closedBall_subset hy2) (hFψ y hy2) (hb.contMDiff.mdifferentiableAt (by simp))
        (hb.regular _ h0) ((Canon.BirthModel.contDiff_flat 1 (-1)).differentiable (by simp) y)
        (fun h4 => by rw [h4] at h3; exact lt_irrefl _ h3)
        ((continuous_norm.continuousAt.eventually (gt_mem_nhds hy1)).mono fun z hz =>
          hb.sign_eq z (mem_closedBall_zero_iff.2 (le_of_lt hz)))
        (by rw [← sign_eq_zero_iff, ← hb.sign_eq y hy2, h0, sign_zero])
      rw [e] at h2
      exact absurd h2 (mul_pos hr h3).ne'
  -- the fan of the lower handlebody, with the two sides exchanged
  have h2 := h1.exchange.bend_lastTurn (h' := fun p => -h' p) (a := fun p => b p - a p) (d := d)
    hb.flip ?_ ?_ (isSurfaceChart_comp_halfTurn hχ) hγc hγψ ?_ ?_ ?_ (hb'.sub ha)
      ?_ ?_ hd
  · have h3 := h2.exchange
    have h4 : turnFrame (lastTurnFrame (turnFrame (lastTurnFrame F b)) fun p => b p - a p) =
        lastTurnFrame F a := by
      rw [turnFrame_lastTurnFrame, turnFrame_turnFrame, lastTurnFrame_lastTurnFrame]
      exact congrArg (lastTurnFrame F) (funext fun p => by ring)
    have h5 : (χ ∘ halfTurn) ∘ halfTurn = χ := funext fun v => congrArg χ (halfTurn_halfTurn v)
    simp only [h4, h5, neg_neg] at h3
    exact h3
  · intro y hy v
    have hy1 : ‖bendFlip y‖ ≤ 60 := by rw [bendFlip.norm_map]; exact mem_closedBall_zero_iff.1 hy
    have hy2 : bendFlip y ∈ closedBall (0 : Space) 128 := mem_closedBall_zero_iff.2 (by linarith)
    refine (turnFrame_lastTurnFrame_chart hb.mem_maximalAtlas (hb.closedBall_subset hy2)
      (hFψ _ hy2) v).trans (congrArg _ ?_)
    rw [show b (ψ.symm (bendFlip y)) = π / 2 from chartAngle_symm hb.closedBall_subset hy1]
    simp [bendTurn]
  · intro y hy
    have hy2 : bendFlip y ∈ closedBall (0 : Space) 128 := by
      rw [mem_closedBall_zero_iff, bendFlip.norm_map]
      exact (mem_closedBall_zero_iff.1 hy).trans (by norm_num)
    refine (turnFrame_lastTurnFrame_chart hb.mem_maximalAtlas (hb.closedBall_subset hy2)
      (hFψ _ hy2) _).trans (congrArg _ ?_)
    ext i
    fin_cases i <;> simp [bendTurn]
  · rwa [image_comp, halfTurn.image_closedBall, map_zero]
  · exact fun v hv => hχγ _ (by rwa [halfTurn.norm_map])
  · have h3 : (ψ.transHomeomorph bendFlip.toHomeomorph).symm 0 = ψ.symm 0 :=
      congrArg ψ.symm (map_zero bendFlip)
    simpa only [h3, neg_eq_zero, Function.comp_apply, map_zero] using hcomp
  · intro y hy
    have hy1 : ‖bendFlip y‖ ≤ 60 := by rwa [bendFlip.norm_map]
    refine (congrArg₂ (· - ·) (chartAngle_symm hb.closedBall_subset hy1)
      (chartAngle_symm hb.closedBall_subset hy1)).trans ?_
    rw [bendAngle_bendFlip, sub_sub_cancel]
  · intro p hp
    have hp' : p ∉ ψ.symm '' closedBall 0 120 := by
      rintro ⟨y, hy, rfl⟩
      exact hp ⟨bendFlip y, by rwa [mem_closedBall_zero_iff, bendFlip.norm_map,
        ← mem_closedBall_zero_iff], congrArg ψ.symm (bendFlip.symm_apply_apply y)⟩
    exact (congrArg₂ (· - ·) (chartAngle_eq_zero hp') (chartAngle_eq_zero hp')).trans (sub_self 0)

end FurtherProofs.KuperbergFramed
