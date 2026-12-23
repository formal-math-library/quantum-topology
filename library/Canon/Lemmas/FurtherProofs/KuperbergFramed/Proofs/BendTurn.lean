/-
The fan of the lower handlebody after a bend, for a framing which turns on the bent surface.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LastTurn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BendLower
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.BentDiagram.Diagram
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.KeptChart

/-!
# The turned framing of a bend

After a bend of a Heegaard surface the framing is turned about its third vector by an angle which
depends on the point. On the way it keeps its form on the lower side, so that the fan of the lower
handlebody stays.

## Main results

* `HasLooseFan.bend_lastTurn`: the fan.
-/

open Set Filter Metric Kuperberg Manifold Manifold3.KKT
open Canon.BirthModel (Space flat height cutoff)
open scoped Manifold ContDiff Topology

namespace FurtherProofs.KuperbergFramed

/-- Far from the centre the model of a bend grows along the first axis. -/
theorem fderiv_height_single_pos {y : Space} (hy : 46 ≤ ‖y‖) :
    0 < fderiv ℝ (height 1 (-1) 0) y (EuclideanSpace.single 0 1) := by
  rw [fderiv_height, cutoff_eq_zero_of_le_norm hy,
    deriv_smoothTransition_eq_zero (.inl (by nlinarith))]
  simp
  nlinarith [sq_nonneg (y 0)]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {h h' : M → ℝ} {ψ : OpenPartialHomeomorph M Space}

/-- The differential of the function of a bent surface in the chart of the bend. -/
theorem IsBentSurface.exists_mfderiv (hb : IsBentSurface h h' ψ) {y : Space} (hy : ‖y‖ < 128)
    (h0 : height 1 (-1) 0 y = 0) : ∃ r : ℝ, 0 < r ∧ ∀ v : VecThree,
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h' (ψ.symm y) (mfderiv (𝓡 3) (𝓡 3) ψ.symm y v) =
        r * fderiv ℝ (height 1 (-1) 0) y v := by
  have hy' : y ∈ closedBall (0 : Space) 128 := mem_closedBall_zero_iff.2 hy.le
  have hyt := hb.closedBall_subset hy'
  have hψd : MDifferentiableAt (𝓡 3) (𝓡 3) ψ.symm y :=
    (Manifold.isLocalDiffeomorphAt_chart_symm hb.mem_maximalAtlas hyt).mdifferentiableAt (by simp)
  have hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h' (ψ.symm y) :=
    hb.contMDiff_bent.mdifferentiableAt (by simp)
  have hd : DifferentiableAt ℝ (fun z => h' (ψ.symm z)) y := (hh.comp y hψd).differentiableAt
  have hreg : fderiv ℝ (height 1 (-1) 0) y ≠ 0 := by
    rcases le_or_gt ‖y‖ 60 with h1 | h1
    · exact fderiv_height_ne_zero h1 h0
    · intro h2
      have h3 := fderiv_height_single_pos (y := y) (by linarith)
      rw [h2] at h3
      exact lt_irrefl _ h3
  obtain ⟨r, hr, e⟩ := exists_pos_smul_mfderiv (M := Space)
    (contDiff_height.differentiable (by simp) y).mdifferentiableAt hd.mdifferentiableAt
    ((continuous_norm.continuousAt.eventually (gt_mem_nhds hy)).mono fun z hz =>
      hb.sign_bent z (mem_closedBall_zero_iff.2 (le_of_lt hz))) h0 (by rwa [mfderiv_eq_fderiv])
    fun h1 => hb.regular_bent _ (by rw [← sign_eq_zero_iff, hb.sign_bent y hy', h0, sign_zero])
      (mfderiv_eq_zero_of_chart hb.mem_maximalAtlas hyt hh (mfderiv_eq_fderiv.symm.trans h1))
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv] at e
  refine ⟨r, hr, fun v => ?_⟩
  rw [← fderiv_comp_chart_symm hb.mem_maximalAtlas hyt hh, e]
  rfl

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {h h' : M → ℝ} {g : ℕ} {γ : Fin g → Circle → M} {χ : VecThree → M}
  {ψ : OpenPartialHomeomorph M Space} {d : ℝ} {a : M → ℝ}

/-- **The fan of the lower handlebody after a bend**, for the framing which is turned on the bent
surface. -/
theorem HasLooseFan.bend_lastTurn (hF : HasLooseFan o h (-1) γ χ F) (hb : IsBentSurface h h' ψ)
    (hFψ : ∀ y ∈ closedBall (0 : Space) 60, ∀ v : VecThree,
      F (ψ.symm y) v = mfderiv (𝓡 3) (𝓡 3) ψ.symm y (!₂[v 2, v 0, v 1] : VecThree))
    (hF3 : ∀ y ∈ closedBall (0 : Space) 120, F (ψ.symm y) (EuclideanSpace.single 2 1) =
      mfderiv (𝓡 3) (𝓡 3) ψ.symm y (EuclideanSpace.single 0 1 : VecThree))
    (hχ : IsSurfaceChart o h χ) (hγc : ∀ j, Continuous (γ j))
    (hγψ : ∀ j, Disjoint ψ.source (range (γ j))) (hχψ : Disjoint ψ.source (χ '' closedBall 0 1))
    (hχγ : ∀ v, ‖v‖ ≤ 1 → ∀ j z, χ v ≠ γ j z)
    (hcomp : ψ.symm 0 ∈ connectedComponentIn ({p | h p = 0} \ ⋃ j, range (γ j)) (χ 0))
    (ha : Continuous a) (haψ : ∀ y, ‖y‖ ≤ 60 → a (ψ.symm y) = bendAngle y)
    (ha0 : ∀ p ∉ ψ.symm '' closedBall 0 120, a p = 0) (hd : d = 1 ∨ d = -1) :
    HasLooseFan o h' (-1) (Fin.cons (fun z => ψ.symm (bendOval d z)) γ) χ (lastTurnFrame F a) := by
  have hK : IsClosed (⋃ j, range (γ j)) :=
    isClosed_iUnion_of_finite fun j => (isCompact_range (hγc j)).isClosed
  obtain ⟨χ', hχ', hχχ, hχK, hψχ⟩ := exists_isSurfaceChart_eventuallyEq hχ hb.contMDiff hb.regular
    hb.mem_maximalAtlas hb.closedBall_subset hb.sign_eq hK
    (disjoint_iUnion_right.2 hγψ) (disjoint_left.2 (by
      rintro _ ⟨v, hv, rfl⟩ h1
      obtain ⟨j, z, hz⟩ := mem_iUnion.1 h1
      exact hχγ v (mem_closedBall_zero_iff.1 hv) j z hz.symm)) hχψ hcomp
  have hsource : ∀ r ≤ 128, ψ.symm '' closedBall (0 : Space) r ⊆ ψ.source := by
    rintro r hr _ ⟨y, hy, rfl⟩
    exact ψ.map_target (hb.closedBall_subset (closedBall_subset_closedBall hr hy))
  have h1 : HasLooseFan o h' (-1) (Fin.cons (fun z => ψ.symm (bendOval d z)) γ) χ F := by
    refine ((hF.congr_chart (.inr rfl) hχχ).bend hb hFψ hχ' hγc (fun v j z e => ?_) hψχ ?_
      hd).congr_chart (.inr rfl) (hχχ.mono fun v => Eq.symm)
    · exact disjoint_left.1 hχK ⟨v, rfl⟩ (mem_iUnion.2 ⟨j, z, e.symm⟩)
    · rw [image_congr fun v hv => hχχ.self_of_nhdsSet v hv]
      exact hχψ.mono_left (hsource 64 (by norm_num))
  obtain ⟨hFr, δ, hδ, hp⟩ := h1.exists_isSidePinned
  refine h1.of_isSideHomotopic (isSideHomotopic_lastTurnFrame hFr hδ hp (fun j => ?_) ha ?_ ?_)
  · cases j using Fin.cases with
    | zero =>
      refine ψ.continuousOn_symm.comp_continuous (continuous_bendOval hd) fun z => ?_
      rw [← Circle.exp_arg z]
      exact hb.closedBall_subset (mem_closedBall_zero_iff.2 (by
        linarith [norm_bendOval_lt hd (Complex.arg z)]))
    | succ j => exact hγc j
  · have hclosed : IsClosed (ψ.symm '' closedBall (0 : Space) 120) :=
      ((isCompact_closedBall (0 : Space) 120).image_of_continuousOn (ψ.continuousOn_symm.mono
        ((closedBall_subset_closedBall (by norm_num)).trans hb.closedBall_subset))).isClosed
    have hfar : ∀ p ∉ ψ.source, ∀ᶠ q in 𝓝 p, a q = 0 := fun p hp =>
      (hclosed.isOpen_compl.eventually_mem fun h2 => hp (hsource 120 (by norm_num) h2)).mono ha0
    rw [eventually_nhdsSet_iff_forall]
    rintro p (⟨j, rfl⟩ | ⟨v, hv, rfl⟩)
    · cases j using Fin.cases with
      | zero =>
        have hy0 : ‖bendOval d 1‖ < 60 := by
          linarith [Circle.exp_zero ▸ norm_bendOval_lt hd 0]
        have hy1 : bendOval d 1 ∈ ψ.target :=
          hb.closedBall_subset (mem_closedBall_zero_iff.2 (by linarith))
        have h3 : bendOval d 1 1 - bendOval d 1 2 < -(1 / 4) := by
          have : 1 / 4 < √(2 / 3) := Real.lt_sqrt_of_sq_lt (by norm_num)
          rw [bendOval_one]
          simpa using this
        have hc : Continuous fun y : Space => y 1 - y 2 := by fun_prop
        have h4 : ∀ᶠ y in 𝓝 (ψ (ψ.symm (bendOval d 1))), ‖y‖ < 60 ∧ y 1 - y 2 < -(1 / 4) := by
          rw [ψ.right_inv hy1]
          exact (continuous_norm.continuousAt.eventually (gt_mem_nhds hy0)).and
            (hc.continuousAt.eventually (gt_mem_nhds h3))
        filter_upwards [ψ.open_source.mem_nhds (ψ.map_target hy1),
          (ψ.continuousAt (ψ.map_target hy1)).eventually h4] with q hq hq'
        rw [← ψ.left_inv hq, haψ _ hq'.1.le, bendAngle,
          Real.smoothTransition.zero_of_nonpos (by linarith [hq'.2]), mul_zero]
      | succ j => exact hfar _ fun h2 => disjoint_left.1 (hγψ j) h2 ⟨1, rfl⟩
    · exact hfar _ fun h2 => disjoint_left.1 hχψ h2 (mem_image_of_mem χ
        (mem_closedBall_zero_iff.2 (norm_le_one_of_mem_startBall (.inr rfl) hv)))
  · intro t ht p h0 hp0 h2 h1 hpos
    obtain ⟨y, hy, rfl⟩ : p ∈ ψ.symm '' closedBall 0 120 := by_contra fun h3 => hp0 (ha0 p h3)
    have hy1 : ‖y‖ ≤ 120 := mem_closedBall_zero_iff.1 hy
    have hy0 : height 1 (-1) 0 y = 0 := by
      rw [← sign_eq_zero_iff, ← hb.sign_bent y (mem_closedBall_zero_iff.2 (by linarith)), h0,
        sign_zero]
    obtain ⟨r, hr, e⟩ := hb.exists_mfderiv (by linarith) hy0
    have e2 : frameGradient F h' (ψ.symm y) 2 =
        r * fderiv ℝ (height 1 (-1) 0) y (EuclideanSpace.single 0 1) := by
      rw [← e, ← hF3 y hy]
      rfl
    rw [e2] at h2
    have e3 := (mul_eq_zero.1 h2).resolve_left hr.ne'
    rcases lt_or_ge 60 ‖y‖ with h3 | h3
    · exact absurd e3 (fderiv_height_single_pos (by linarith)).ne'
    have e4 : ∀ i, frameGradient F h' (ψ.symm y) i =
        r * fderiv ℝ (height 1 (-1) 0) y (bendTurn 0 (EuclideanSpace.single i 1)) := fun i => by
      have h4 : ∀ v, bendTurn 0 v = !₂[v 2, v 0, v 1] := fun v => by simp [bendTurn]
      rw [h4, ← e, ← hFψ y (mem_closedBall_zero_iff.2 h3)]
      rfl
    rw [haψ y h3, e4, e4] at h1 hpos
    have e5 : bendTurn (t * bendAngle y) (EuclideanSpace.single 1 1) =
        Real.cos (t * bendAngle y) • bendTurn 0 (EuclideanSpace.single 1 1) -
          Real.sin (t * bendAngle y) • bendTurn 0 (EuclideanSpace.single 0 1) := by
      ext i
      fin_cases i <;> simp [bendTurn]
    have e6 : bendTurn (t * bendAngle y) (EuclideanSpace.single 0 1) =
        Real.cos (t * bendAngle y) • bendTurn 0 (EuclideanSpace.single 0 1) +
          Real.sin (t * bendAngle y) • bendTurn 0 (EuclideanSpace.single 1 1) := by
      ext i
      fin_cases i <;> simp [bendTurn]
    have h4 := eq_of_bendTurn hy0 ht e3 (by
      rw [e5, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      refine (mul_eq_zero.1 ?_).resolve_left hr.ne'
      linear_combination h1) (by
      rw [e6, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact lt_of_not_ge fun h5 => by linarith [mul_nonneg hr.le h5])
    exact .inl ⟨0, congrArg ψ.symm ((bendOval_one d).trans h4.symm)⟩

end FurtherProofs.KuperbergFramed
