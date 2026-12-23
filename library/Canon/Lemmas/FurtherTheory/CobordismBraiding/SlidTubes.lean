/-
The tubes of a tangle whose bottom arcs have been slid about near the floor.
-/
import Canon.Lemmas.FurtherTheory.CobordismBraiding.SlidFeet
import Canon.Lemmas.FurtherTheory.CobordismBraiding.TubeFloor
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurgeryWinding

/-!
# Slid tubes

Near the floor the tubes of the bottom components are straight.  There they may follow the feet
while these are slid about, and straightening the cube undoes this.
-/

open Set FiniteTypeFoundations
open scoped unitInterval ContDiff

noncomputable section

namespace FurtherTheory.FootSlide

variable {g f f' k : ℕ}

/-- The map of three-space that moves every point by the vector `c` at its height. -/
def heightShift (c : ℝ → Space) (q : Space) : Space :=
  q + c (q 2)

theorem contDiff_heightShift {c : ℝ → Space} (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ (heightShift c) :=
  contDiff_id.add (hc.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)

theorem fderiv_heightShift {c : ℝ → Space} (hc : ContDiff ℝ ∞ c) (q v : Space) :
    fderiv ℝ (heightShift c) q v = v + v 2 • deriv c (q 2) := by
  have h := (hasFDerivAt_id q).add
    ((hc.differentiable (by norm_num) _).hasFDerivAt.comp q
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt)
  refine (DFunLike.congr_fun h.fderiv v).trans (congrArg (v + ·) ?_)
  exact fderiv_eq_smul_deriv (f := c) (v 2)

/-- Moving horizontally has injective differentials. -/
theorem fderiv_heightShift_injective {c : ℝ → Space} (hc : ContDiff ℝ ∞ c) (h2 : ∀ z, c z 2 = 0)
    (q : Space) : Function.Injective (fderiv ℝ (heightShift c) q) := by
  have hd : deriv c (q 2) 2 = 0 := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt (q 2)
      (hc.differentiable (by norm_num) (q 2)).hasDerivAt
    have e : (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) ∘ c = fun _ => (0 : ℝ) := funext h2
    rw [e] at h
    exact h.unique (hasDerivAt_const _ _)
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [fderiv_heightShift hc] at hv
  have hv2 : v 2 = 0 := by
    have := congrArg (fun p : Space => p 2) hv
    simpa [hd] using this
  rwa [hv2, zero_smul, add_zero] at hv

/-- **Tubes go along** with a smooth map of three-space. -/
theorem isTubeAlong_comp {Ψ : Space → Space} (hΨ : ContDiff ℝ ∞ Ψ) {γ v : ℝ → Space}
    (hγ : ContDiff ℝ ∞ γ) {s : Set ℝ} {K : ℝ × ℂ → Space} (hK : IsTubeAlong γ v s K) :
    IsTubeAlong (Ψ ∘ γ) (fun t => fderiv ℝ Ψ (γ t) (v t)) s (Ψ ∘ K) := by
  refine ⟨hΨ.comp hK.1, fun t ht => ?_⟩
  obtain ⟨h0, c, d, hc, e⟩ := hK.2 t ht
  refine ⟨congrArg Ψ h0, c, d, hc, ?_⟩
  rw [fderiv_comp (t, (0 : ℂ)) (hΨ.differentiable (by norm_num) _)
      (hK.1.differentiable (by norm_num) _), ContinuousLinearMap.comp_apply, e, h0,
    map_add, map_smul, map_smul,
    fderiv_comp_deriv t (hΨ.differentiable (by norm_num) _) (hγ.differentiable (by norm_num) _)]

/-- The horizontal vector from the last place of the feet of a component to their place at the
height `z`, where the time is `μ z`. -/
def footShift (d : Fin f → I → ℝ × ℝ) (μ : ℝ → I) : ArcIndex g f → ℝ → Space
  | .inl _, _ => 0
  | .inr i, z => !₂[2 / ((f : ℝ) + 1) * ((d i (μ z)).1 - (d i 1).1), (d i (μ z)).2 - (d i 1).2, 0]

theorem footShift_two (d : Fin f → I → ℝ × ℝ) (μ : ℝ → I) (a : ArcIndex g f) (z : ℝ) :
    footShift d μ a z 2 = 0 := by
  rcases a with a | i <;> rfl

theorem footShift_of_eq_one (d : Fin f → I → ℝ × ℝ) {μ : ℝ → I} (a : ArcIndex g f) {z : ℝ}
    (hz : μ z = 1) : footShift d μ a z = 0 := by
  rcases a with a | i
  · rfl
  · refine space_ext ?_ ?_ rfl
    · show _ * ((d i (μ z)).1 - (d i 1).1) = 0
      rw [hz, sub_self, mul_zero]
    · show (d i (μ z)).2 - (d i 1).2 = 0
      rw [hz, sub_self]

theorem contDiff_footShift {d : Fin f → I → ℝ × ℝ} {μ : ℝ → I}
    (hμ : ∀ i, ContDiff ℝ ∞ fun z => d i (μ z)) (a : ArcIndex g f) :
    ContDiff ℝ ∞ (footShift d μ a) := by
  rcases a with a | i
  · exact contDiff_const
  · refine contDiff_euclidean.2 fun n => ?_
    fin_cases n
    · exact contDiff_const.mul ((contDiff_fst.comp (hμ i)).sub contDiff_const)
    · exact (contDiff_snd.comp (hμ i)).sub contDiff_const
    · exact contDiff_const

variable {Φ : C(I × (ℝ × ℝ), ℝ × ℝ)} {d : Fin f → I → ℝ × ℝ} {e : Fin f ≃ Fin f'}
  {S : FramedTangleB (g + f') k} {K : ArcIndex g f' → ℝ × ℂ → Space} {J : Fin k → ℝ × ℂ → Space}
  {ζ : ℝ} {μ : C(ℝ, I)}

/-- **Straightening undoes the slide** of the tubes. -/
theorem SlidesFeet.exists_straighten_tube (h : SlidesFeet Φ d e) (hT : AreTubesOf S K J)
    (hζ : HasStraightFloor K J ζ) (hμ : ∀ z, ζ - 1 ≤ z → μ z = 1) (a : ArcIndex g f) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    ∃ hq : heightShift (footShift d μ a) (K (renameBottom g e a) (t, w)) ∈ standardCube,
      (h.straighten μ ⟨_, hq⟩ : Space) = K (renameBottom g e a) (t, w) := by
  have hc := (hT.arc_mem_cubeExterior (renameBottom g e a) ht hw).1
  rcases le_or_gt (ζ - 1) (K (renameBottom g e a) (t, w) 2) with hz | hz
  · have e0 : heightShift (footShift d μ a) (K (renameBottom g e a) (t, w)) =
        K (renameBottom g e a) (t, w) := by
      rw [heightShift, footShift_of_eq_one d a (hμ _ hz), add_zero]
    rw [e0]
    exact ⟨hc, by rw [h.straighten_of_eq_one μ (q := ⟨_, hc⟩) (hμ _ hz)]⟩
  · obtain ⟨⟨i', ha⟩, ht'⟩ := hζ.arc _ t ht w hw hz
    rcases a with a | i
    · exact absurd ha Sum.inl_ne_inr
    obtain ⟨b, r, hb⟩ : ∃ b r, K (.inr (e i)) (t, w) =
        flatEnd (.inr (e i) : ArcIndex g f') b w + r • vertical := by
      rcases ht' with ht' | ht'
      · exact ⟨false, t, (hζ.straight (e i) w t ⟨ht'.1, ht'.2.le⟩).1⟩
      · have h2 := (hζ.straight (e i) w (1 - t) ⟨ht'.1, ht'.2.le⟩).2
        rw [sub_sub_cancel] at h2
        exact ⟨true, 1 - t, h2⟩
    set q : Space := K (.inr (e i)) (t, w) with hq
    let p : Space := flatEnd (.inr i : ArcIndex g f) b w
    have hq0 : q 0 = p 0 + 2 / ((f : ℝ) + 1) * (((e i : ℕ) : ℝ) - ((i : ℕ) : ℝ)) := by
      rw [hb, flatEnd_renameBottom]
      show _ + r * 0 = _
      rw [mul_zero, add_zero]
      rfl
    have hq1 : q 1 = p 1 := by
      rw [hb, flatEnd_renameBottom]
      show _ + r * 0 = _
      rw [mul_zero, add_zero]
      rfl
    have hp := flatEnd_mem_footRegion (g := g) i b hw
    have hr0 : heightShift (footShift d μ (.inr i : ArcIndex g f)) q 0 =
        p 0 + 2 / ((f : ℝ) + 1) * (d i (μ (q 2))).1 := by
      show q 0 + 2 / ((f : ℝ) + 1) * ((d i (μ (q 2))).1 - (d i 1).1) = _
      rw [hq0, h.last]
      ring
    have hr1 : heightShift (footShift d μ (.inr i : ArcIndex g f)) q 1 =
        p 1 + (d i (μ (q 2))).2 := by
      show q 1 + ((d i (μ (q 2))).2 - (d i 1).2) = _
      rw [hq1, h.last, sub_zero]
    have hr2 : heightShift (footShift d μ (.inr i : ArcIndex g f)) q 2 = q 2 := add_zero _
    have hpc : !₂[p 0, p 1, q 2] ∈ standardCube := by
      have hE := (mem_modelSurface_zero.1 (endPoint (.inr i : ArcIndex g f) b w).2).1
      rw [← flatEnd_eq _ _ (hw.trans (by norm_num))] at hE
      exact ⟨hE.1, hE.2.1, hc.2.2⟩
    have hr : heightShift (footShift d μ (.inr i : ArcIndex g f)) q =
        levelMove Φ μ !₂[p 0, p 1, q 2] := by
      refine space_ext ?_ ?_ hr2
      · rw [hr0]
        exact (congrArg Prod.fst (h.translates (μ (q 2)) i _ hp)).symm
      · rw [hr1]
        exact (congrArg Prod.snd (h.translates (μ (q 2)) i _ hp)).symm
    have hm : heightShift (footShift d μ (.inr i : ArcIndex g f)) q ∈ standardCube := by
      rw [hr]
      exact h.levelMove_mem μ hpc
    refine ⟨hm, (h.straighten_eq μ (q := ⟨_, hm⟩) hp ?_ ?_).trans (space_ext hq0.symm hq1.symm hr2)⟩
    · exact hr0.trans (by rw [← hr2])
    · exact hr1.trans (by rw [← hr2])

end FurtherTheory.FootSlide

end
