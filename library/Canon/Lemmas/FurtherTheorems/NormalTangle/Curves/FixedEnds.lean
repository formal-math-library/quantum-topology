/-
Isotopies of framed tangles with fixed ends.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Mirror

/-!
# Isotopies with fixed ends

During an isotopy of framed tangles the ends may move in their rows.  This file shows that they can
be kept fixed if the two tangles have the same ends.

## Main statements

* `FurtherTheorems.FramedCurves.IsFamily.exists_runs_top`: the upper ends of a family can be fixed.
* `FurtherTheorems.FramedCurves.IsIsotopic.exists_runs`: the ends of an isotopy can be fixed.
-/

open Set Filter Topology HigherBord
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherTheorems.FramedCurves

variable {k : ℕ} {a b w : List Bool} {p : Fin w.length → ℝ} {s : Set ℝ}
  {S : Set (EuclideanSpace ℝ (Fin (k + 2)))}
  {g : EuclideanSpace ℝ (Fin (k + 2)) → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}
  {T : Set (EuclideanSpace ℝ (Fin (k + 2)) × ℝ)}
  {f : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}

/-- Vertical lines turned upside down. -/
theorem Runs.mirror (h : Runs S g s w p) : Runs {x | mapCoord height (1 - ·) x ∈ S}
    (fun x j => coordReflection height (g (mapCoord height (1 - ·) x) j)) ((1 - ·) ⁻¹' s) w p := by
  intro x hx
  set x' := mapCoord height (1 - ·) x with hx'
  have hrow : SameRow x' x := fun i => mapCoord_of_ne (Fin.castSucc_ne_last i) _
  obtain ⟨h1, h2⟩ := h x' (by rw [hx', mapCoord_self]; exact hx)
  refine ⟨h1.trans (exists_congr fun i => hrow.eq_place), fun i hi => funext fun j => ?_⟩
  change coordReflection height (g x' j) = _
  rw [h2 i (hrow.eq_place.2 hi), coordReflection_apply, signFrame_height, mul_zero, zero_smul,
    sub_zero]

/-- **The upper ends of a family can be fixed** if they are the same at the times `0` and `1`. -/
theorem IsFamily.exists_runs_top (h : IsFamily a b T f) {r : Fin b.length → ℝ} (hr : StrictMono r)
    (h01 : ∀ u ∈ ({0, 1} : Set ℝ), Runs {x | (x, u) ∈ T} (fun x => f (x, u)) (Ici 1) b r) :
    ∃ K m, IsFamily a b K m ∧ (∀ u, Runs {x | (x, u) ∈ K} (fun x => m (x, u)) (Ici 1) b r) ∧
      (∀ q : Fin a.length → ℝ, (∀ u, Runs {x | (x, u) ∈ T} (fun x => f (x, u)) (Iic 0) a q) →
        ∀ u, Runs {x | (x, u) ∈ K} (fun x => m (x, u)) (Iic 0) a q) ∧
      ∀ u ∈ ({0, 1} : Set ℝ), ∀ x, ((x, u) ∈ K ↔ (x, u) ∈ T) ∧
        ((x, u) ∈ K → m (x, u) = f (x, u)) := by
  obtain ⟨p, hp, hpm, hpT⟩ := h.exists_positions (s := Ici 1) h.top (t := 2) (by simp)
  have hpr : ∀ u ∈ ({0, 1} : Set ℝ), ∀ i, r i = p i u := fun u hu i =>
    congrFun ((h01 u hu).eq (p' := fun i => p i u) (hpT u) hr (hpm u) self_mem_Ici) i
  obtain ⟨J, j, hJ, hJr, hJT⟩ := exists_bend (r := fun i _ => r i) h hp hpm hpT
    (fun i => contDiff_const) (fun _ => hr) fun i _ => (h01 0 (.inl rfl)).mem_Ioo h self_mem_Ici i
  -- near the times `0` and `1` only the heights change
  set t := Real.smoothTransition
  have ht : ContDiff ℝ ∞ t := Real.smoothTransition.contDiff
  have ht0 : ∀ {u}, u ≤ 0 → t u = 0 := Real.smoothTransition.zero_of_nonpos
  have ht1 : ∀ {u}, 1 ≤ u → t u = 1 := Real.smoothTransition.one_of_one_le
  let σ : ℝ → ℝ := fun u => t (3 * u - 1)
  let μ : ℝ → ℝ := fun u => t (3 * u) * t (3 - 3 * u)
  have hσ : ContDiff ℝ ∞ σ := ht.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hμ : ContDiff ℝ ∞ μ := (ht.comp (contDiff_const.mul contDiff_id)).mul
    (ht.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  have hμ0 : ∀ u, 0 ≤ μ u := fun u =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hμ1 : ∀ u, μ u ≤ 1 := fun u =>
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)
  have hσμ : ∀ u, σ u ∈ ({0, 1} : Set ℝ) ∨ μ u = 1 := fun u => by
    rcases le_total u (1 / 3) with hu | hu
    · exact .inl (.inl (ht0 (by linarith)))
    rcases le_total (2 / 3) u with hu' | hu'
    · exact .inl (.inr (ht1 (by linarith)))
    · refine .inr ?_
      simp only [μ, ht1 (show 1 ≤ 3 * u by linarith), ht1 (show 1 ≤ 3 - 3 * u by linarith),
        mul_one]
  let ψ : ℝ × ℝ → ℝ := fun z => (1 - μ z.2) * (z.1 / 3) + μ z.2 * z.1
  have hψ : ContDiff ℝ ∞ ψ := ((contDiff_const.sub (hμ.comp contDiff_snd)).mul
    (contDiff_fst.div_const 3)).add ((hμ.comp contDiff_snd).mul contDiff_fst)
  have hψd : ∀ z : ℝ × ℝ, fderiv ℝ ψ z (1, 0) = (1 - μ z.2) * (1 / 3) + μ z.2 := fun z => by
    have h1 := fderiv_lerp (contDiff_id.div_const 3 : ContDiff ℝ ∞ fun h : ℝ => id h / 3)
      (contDiff_id : ContDiff ℝ ∞ fun h : ℝ => h) hμ z
    have h2 : deriv (fun h : ℝ => id h / 3) z.1 = 1 / 3 := by simp
    rwa [h2, deriv_id, mul_one] at h1
  have hψ0 : ∀ h ≤ 0, ∀ u, ψ (h, u) ≤ 0 := fun h hh u => by
    have := mul_nonneg (sub_nonneg.2 (hμ1 u)) (neg_nonneg.2 hh)
    have := mul_nonneg (hμ0 u) (neg_nonneg.2 hh)
    simp only [ψ]
    linarith
  have hψ1 : ∀ h ≥ 1, ∀ u, 1 / 3 ≤ ψ (h, u) := fun h hh u => by
    have := mul_le_mul_of_nonneg_left hh (sub_nonneg.2 (hμ1 u))
    have := mul_le_mul_of_nonneg_left hh (hμ0 u)
    have := hμ0 u
    simp only [ψ]
    linarith
  -- the upper ends
  have htop : ∀ u, Runs {x | (FramedCurves.raise ψ (x, u), σ u) ∈ J}
      (fun x => raiseFrame ψ (x, u) (j (FramedCurves.raise ψ (x, u), σ u))) (Ici 1) b r := by
    intro u
    rcases hσμ u with hu | hu
    · have h1 : Runs {x | (x, σ u) ∈ J} (fun x => j (x, σ u)) (Ici (1 / 3)) b r :=
        ((h01 _ hu).raise (ψ := lower) (u := σ u) fun t ht => by
          simp only [lower, mem_Ici] at ht ⊢
          linarith).congr fun x _ => by
            obtain ⟨h2, h3⟩ := hJT x (σ u) (.inr (hpr _ hu))
            exact ⟨h2, fun h4 => h3 (h2.2 h4)⟩
      exact h1.raise fun t ht => hψ1 t ht u
    · refine (hJr (σ u)).raise fun t ht => ?_
      have h1 : ψ (t, u) = t := by simp [ψ, hu]
      rw [h1]
      exact lt_of_lt_of_le (by norm_num : (5 / 9 : ℝ) < 1) ht
  refine ⟨{y | (FramedCurves.raise ψ y, σ y.2) ∈ J},
    fun y => raiseFrame ψ y (j (FramedCurves.raise ψ y, σ y.2)),
    ⟨?_, fun y hy i => by simpa using hJ.mem_Ioo _ hy i, fun y hy =>
      isFramedAt_raise hψ hσ (hJ.framed _ hy) fun h0 => ?_, fun u =>
      (hJ.bottom (σ u)).raise fun t ht => hψ0 t ht u, fun u => (htop u).isStandard hr⟩,
    htop, fun q hq u => ?_, fun u hu x => ?_⟩
  · exact hJ.isClosed.preimage
      ((contDiff_raise hψ).continuous.prodMk (hσ.continuous.comp continuous_snd))
  · rw [hψd] at h0
    have := hμ0 y.2
    have := hμ1 y.2
    linarith
  · have h1 : Runs {x | (x, σ u) ∈ J} (fun x => j (x, σ u)) (Iic 0) a q :=
      ((hq (σ u)).raise (ψ := lower) (u := σ u) fun t ht => by
        simp only [lower, mem_Iic] at ht ⊢
        linarith).congr fun x hx => by
          obtain ⟨h2, h3⟩ := hJT x (σ u) (.inl (le_trans hx (by norm_num)))
          exact ⟨h2, fun h4 => h3 (h2.2 h4)⟩
    exact h1.raise fun t ht => hψ0 t ht u
  · have hσu : σ u = u := by
      rcases hu with rfl | rfl
      · exact ht0 (by norm_num)
      · exact ht1 (by norm_num)
    have hμu : μ u = 0 := by
      rcases hu with rfl | rfl
      · simp only [μ, ht0 (show 3 * (0 : ℝ) ≤ 0 by norm_num), zero_mul]
      · simp only [μ, ht0 (show 3 - 3 * (1 : ℝ) ≤ 0 by norm_num), mul_zero]
    have hx : FramedCurves.raise lower (FramedCurves.raise ψ (x, u), u) = x := by
      refine PiLp.ext fun i => ?_
      induction i using Fin.lastCases with
      | last =>
        refine (raise_height _).trans ?_
        simp only [lower, raise_height, ψ, hμu]
        ring
      | cast i => simp
    obtain ⟨h2, h3⟩ := hJT (FramedCurves.raise ψ (x, u)) u (.inr (hpr u hu))
    rw [hx] at h2 h3
    change ((FramedCurves.raise ψ (x, u), σ u) ∈ J ↔ _) ∧ ((FramedCurves.raise ψ (x, u), σ u) ∈ J →
      raiseFrame ψ (x, u) (j (FramedCurves.raise ψ (x, u), σ u)) = _)
    rw [hσu]
    refine ⟨h2, fun h4 => funext fun i => ?_⟩
    rw [h3 h4]
    simp only [raiseFrame, hψd, hμu, fderiv_lower]
    simp only [up, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul]
    module

/-- **The ends of an isotopy can be fixed** if the two tangles have the same ends. -/
theorem IsIsotopic.exists_runs {M N : FramedCurves k a b} (h : M.IsIsotopic N)
    {q : Fin a.length → ℝ} {r : Fin b.length → ℝ} (hq : StrictMono q) (hr : StrictMono r)
    (hMq : Runs M.carrier M.frameAt (Iic 0) a q) (hMr : Runs M.carrier M.frameAt (Ici 1) b r)
    (hNq : Runs N.carrier N.frameAt (Iic 0) a q) (hNr : Runs N.carrier N.frameAt (Ici 1) b r) :
    ∃ T f, IsFamily a b T f ∧ Has T f 0 M ∧ Has T f 1 N ∧
      ∀ u, Runs {x | (x, u) ∈ T} (fun x => f (x, u)) (Iic 0) a q ∧
        Runs {x | (x, u) ∈ T} (fun x => f (x, u)) (Ici 1) b r := by
  obtain ⟨T, f, hT, hM, hN⟩ := h.exists_isFamily
  obtain ⟨K, m, hK, hKr, -, hKT⟩ := hT.exists_runs_top hr fun u hu => by
    rcases hu with rfl | rfl
    exacts [hM.runs hMr, hN.runs hNr]
  have hs : (1 - ·) ⁻¹' Iic (0 : ℝ) = Ici 1 := by
    ext t
    simp
  have hs' : (1 - ·) ⁻¹' Ici (1 : ℝ) = Iic 0 := by
    ext t
    simp
  obtain ⟨L, l, hL, hLq, hLr, hLK⟩ := hK.mirror.exists_runs_top hq fun u hu => by
    have h1 : Runs {x | (x, u) ∈ K} (fun x => m (x, u)) (Iic 0) a q := by
      have h2 : Runs {x | (x, u) ∈ T} (fun x => f (x, u)) (Iic 0) a q := by
        rcases hu with rfl | rfl
        exacts [hM.runs hMq, hN.runs hNq]
      exact h2.congr fun x _ => ⟨(hKT u hu x).1, fun h => (hKT u hu x).2 ((hKT u hu x).1.2 h)⟩
    exact hs ▸ h1.mirror
  have key : ∀ u ∈ ({0, 1} : Set ℝ), ∀ x, ((mapCoord height (1 - ·) x, u) ∈ L ↔ (x, u) ∈ T) ∧
      ((mapCoord height (1 - ·) x, u) ∈ L →
        (fun j => coordReflection height (l (mapCoord height (1 - ·) x, u) j)) = f (x, u)) :=
    fun u hu x => by
    obtain ⟨h1, h2⟩ := hLK u hu (mapCoord height (1 - ·) x)
    rw [Set.mem_ofPred_eq, mirror_mirror] at h1
    refine ⟨h1.trans (hKT u hu x).1, fun h3 => ?_⟩
    rw [← (hKT u hu x).2 (h1.1 h3)]
    funext j
    rw [h2 h3, mirror_mirror, coordReflection_coordReflection]
  refine ⟨_, _, hL.mirror, ⟨fun x => (key 0 (.inl rfl) x).1.trans (hM.1 x), fun x hx => ?_⟩,
    ⟨fun x => (key 1 (.inr rfl) x).1.trans (hN.1 x), fun x hx => ?_⟩, fun u => ⟨?_, ?_⟩⟩
  · exact ((key 0 (.inl rfl) x).2 ((key 0 (.inl rfl) x).1.2 ((hM.1 x).2 hx))).trans (hM.2 x hx)
  · exact ((key 1 (.inr rfl) x).2 ((key 1 (.inr rfl) x).1.2 ((hN.1 x).2 hx))).trans (hN.2 x hx)
  · exact hs' ▸ (hLq u).mirror
  · exact hs ▸ (hLr r (fun u => hs' ▸ (hKr u).mirror) u).mirror

end FurtherTheorems.FramedCurves
