/-
Lemmas only: the frame of a thin slide on the glued surface, with pushed left circles.
-/
import Canon.Lemmas.FloerApplications.Signs.Slide.ThinCommon
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.Isotopy
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.WaveTop

/-!
# The glued frame of a thin slide

The bands of the left circles, sheared so that one wave becomes the middle line and another a
translate of it, extend the frame of a thin slide of the right circles to a frame on the glued
surface, off the basepoint and off the points that the thinned left bands miss.

## Main results

* `FloerTheory.BorderedUniqueness.Slide.exists_gluedFrame`: the frame.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis BorderedFloer
  BorderedFloer.Gluing
open FloerAnalysis.Isotopy (IsBandFamily bandCurve wave)
open FarFloer.Based.Isotopy (IsDiagramFamily)
open FarFloer.Signs (SlideFrame thinFamily thinFamilyAt IsThinParam)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness.Slide

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

/-- **The glued frame.**  Its cores are the cores with the left circles pushed by one slope and
its thin family the thin family with them pushed by the other. -/
theorem exists_gluedFrame {GB : Fin L.genus → ℝ × ℝ → GluedSurface L H}
    (hGL : IsLeftBands L H GB) {K Qw : Set (GluedSurface L H)} (hK : fixedSide L H ⊆ K)
    (hQK : Qw ⊆ K) {ρ : ℝ} (hρ : ρ ≤ 1) (hGQ : ∀ l (p : ℝ × ℝ), |p.2| < ρ → GB l p ∉ Qw)
    {B : SlideFrame (GluedSurface L H) H.genus K} {ν η : ℝ} (P : IsThinParam B ν η) {v v' : ℝ}
    (hv : |v| ≤ ρ / 2) (hne : v ≠ v') (hη : |v' - v| ≤ ρ / 2 * η)
    (hd : IsDiagramFamily (gluedBased L H) (pushedWith L H GB v B.coreCurve)) :
    ∃ B' : SlideFrame (GluedSurface L H) (gluedBased L H).d (range (gluedBased L H).w ∪ Qw),
      IsThinParam B' ν η ∧ B'.coreCurve = pushedWith L H GB v B.coreCurve ∧
        thinFamily B' ν η = pushedWith L H GB v' (thinFamily B ν η) := by
  classical
  have hη₀ := P.η_pos
  set k : ℝ := (v' - v) / η
  have hk : |k| ≤ ρ / 2 := by
    rw [abs_div, abs_of_pos hη₀, div_le_iff₀ hη₀]
    linarith
  have hρ0 : 0 ≤ ρ / 2 := (abs_nonneg k).trans hk
  have hlow : ∀ (u : ℝ) {y : ℝ}, |y| < 1 → |v * Real.sin u + k * y| < ρ := fun u y hy => by
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul, abs_mul]
    have h1 : |v| * |Real.sin u| ≤ ρ / 2 :=
      (mul_le_of_le_one_right (abs_nonneg v) (Real.abs_sin_le_one u)).trans hv
    rcases hρ0.eq_or_lt with h0 | h0
    · exfalso
      exact hne ((sub_eq_zero.1 (abs_nonpos_iff.1 (hη.trans (by nlinarith [hη₀])))).symm)
    have h2 : |k| * |y| < ρ / 2 :=
      (mul_le_mul_of_nonneg_right hk (abs_nonneg y)).trans_lt ((mul_lt_iff_lt_one_right h0).2 hy)
    linarith
  let G' : Fin L.genus → ℝ × ℝ → GluedSurface L H := fun l p =>
    GB l (p.1, v * Real.sin p.1 + k * p.2)
  have hG' : IsBandFamily (interior (leftCore L H))ᶜ G' :=
    FarFloer.Signs.isBandFamily_shear hGL.bands (f := fun _ u => v * Real.sin u)
      (g := fun _ _ => k) (fun _ => contDiff_const.mul Real.contDiff_sin)
      (fun _ => contDiff_const) (fun _ u => by simp [Real.sin_add_two_pi]) (fun _ _ => rfl)
      (fun _ _ => div_ne_zero (sub_ne_zero.2 hne.symm) hη₀.ne')
      fun _ u y hy => (hlow u hy).trans_le hρ
  have hwave : ∀ t : ℝ, bandCurve G' (t, 0) = bandCurve GB (v + t * k, 0) := fun t =>
    funext fun l => congrArg Manifold.circleDescent (funext fun u => congrArg (GB l)
      (Prod.ext rfl (by simp only [wave]; ring)))
  have hleft : ∀ {l : Fin L.genus} {p : ℝ × ℝ}, |p.2| < 1 → G' l p ∈ fixedSide L H :=
    fun hp => leftCore_subset_fixedSide (interior_subset (not_not.1 (hG'.notMem _ _ hp)))
  let ι := upperIndex L H
  let B' : SlideFrame (GluedSurface L H) (gluedBased L H).d (range (gluedBased L H).w ∪ Qw) :=
    { B with
      kept := ι.symm (.inr B.kept)
      slid := ι.symm (.inr B.slid)
      kept_ne := fun e => B.kept_ne (Sum.inr_injective (ι.symm.injective e))
      disjoint_avoid := B.disjoint_avoid.mono_right (union_subset (fun p hp => by
        obtain ⟨_, rfl⟩ := hp
        exact hK gluedBasepoint_mem_fixedSide) hQK)
      shell := fun j => Sum.elim G' B.shell (ι j)
      isBandFamily_shell := by
        refine ⟨fun j => ?_, fun i j p q hp hq h => ι.injective ?_, fun j p hp => ?_⟩
        · rcases ι j with l | l
          exacts [hG'.isBand l, B.isBandFamily_shell.isBand l]
        · revert h
          rcases ι i with l | l <;> rcases ι j with l' | l' <;> intro h
          · exact congrArg _ (hG'.eq_of_apply_eq l l' p q hp hq h)
          · change G' l p = B.shell l' q at h
            exact absurd (hK (h ▸ hleft hp)) (B.isBandFamily_shell.notMem l' q hq)
          · change B.shell l p = G' l' q at h
            exact absurd (hK (h ▸ hleft hq)) (B.isBandFamily_shell.notMem l p hp)
          · exact congrArg _ (B.isBandFamily_shell.eq_of_apply_eq l l' p q hp hq h)
        · rcases hj : ι j with l | l
          · rintro (⟨m, hm⟩ | hm)
            · change gluedBasepoint L H = G' l p at hm
              exact gluedBasepoint_notMem_leftCore
                (hm ▸ not_not.1 (hG'.notMem l p hp))
            · exact hGQ l _ (hlow p.1 hp) hm
          · rintro (⟨m, hm⟩ | hm)
            · change gluedBasepoint L H = B.shell l p at hm
              exact B.isBandFamily_shell.notMem l p hp (hm ▸ hK gluedBasepoint_mem_fixedSide)
            · exact B.isBandFamily_shell.notMem l p hp (hQK hm)
      shell_kept := by simpa [ι] using B.shell_kept
      shell_slid := by simpa [ι] using B.shell_slid
      shell_window := fun j h1 h2 p hp => by
        rcases hj : ι j with l | l <;> simp only [Sum.elim_inl, Sum.elim_inr]
        · exact fun hm => disjoint_left.1 B.disjoint_avoid hm (hK (hleft hp))
        · exact B.shell_window l (fun e => h1 (ι.eq_symm_apply.2 (hj.trans (congrArg _ e))))
            (fun e => h2 (ι.eq_symm_apply.2 (hj.trans (congrArg _ e)))) p hp
      coreCurve := pushedWith L H GB v B.coreCurve
      isSmoothEmbedding_coreCurve := hd.isSmoothEmbedding
      range_coreCurve := fun j => by
        show range (Sum.elim (bandCurve GB (v, 0)) B.coreCurve (ι j)) =
          range fun u => Sum.elim G' B.shell (ι j) (u, 0)
        rcases ι j with l | l
        · show range (bandCurve GB (v, 0) l) = _
          rw [show bandCurve GB (v, 0) = bandCurve G' (0, 0) by rw [hwave, zero_mul, add_zero],
            hG'.range_bandCurve]
          simp [wave]
        · exact B.range_coreCurve l }
  have P' : IsThinParam B' ν η :=
    ⟨P.ν_pos, P.ν_le, P.ν_unit, P.ν_height, P.η_pos, P.η_le, P.η_lt⟩
  have hthin : thinFamily B' ν η = pushedWith L H GB v' (thinFamily B ν η) := by
    funext j
    show thinFamilyAt B' ν η 1 j = Sum.elim (bandCurve GB (v', 0)) (thinFamilyAt B ν η 1) (ι j)
    obtain ⟨x, rfl⟩ := ι.symm.surjective j
    have he : ∀ y, ι.symm x = ι.symm (.inr y) ↔ x = .inr y := fun y =>
      ι.symm.injective.eq_iff
    unfold thinFamilyAt
    rw [Equiv.apply_symm_apply]
    refine (if_congr (he B.slid) rfl (if_congr (he B.kept) rfl rfl)).trans ?_
    have hsh : ∀ w, bandCurve B'.shell w (ι.symm x) =
        Manifold.circleDescent fun u => Sum.elim G' B.shell x (u, wave w u) := fun w =>
      congrArg Manifold.circleDescent (funext fun u => by
        show Sum.elim G' B.shell (ι (ι.symm x)) (u, wave w u) = _
        rw [Equiv.apply_symm_apply])
    rcases x with l | l
    · rw [if_neg Sum.inl_ne_inr, if_neg Sum.inl_ne_inr, hsh]
      show bandCurve G' (1 * η, 0) l = bandCurve GB (v', 0) l
      rw [one_mul, hwave, show v + η * k = v' by rw [mul_div_cancel₀ _ hη₀.ne']; ring]
    · simp only [Sum.inr.injEq, Sum.elim_inr, hsh]
      rfl
  exact ⟨B', P', rfl, hthin⟩

end FloerTheory.BorderedUniqueness.Slide

end
