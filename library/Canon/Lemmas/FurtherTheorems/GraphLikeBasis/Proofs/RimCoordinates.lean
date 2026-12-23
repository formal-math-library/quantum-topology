/-
The rim chart at a banded point.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorCoordinates
import Canon.Lemmas.Analysis.IncreasingExtend
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.RimChart
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.RimStrip

/-!
# The rim chart at a banded point

The strip which a bicollar sweeps out over a banded point is a chart of the surface at the rim.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsRimStrip.exists_rimChart`: the chart.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter BordismB WRT

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- An increasing function with given values at the points `-11/2 < -3/2 < 4`, with small values. -/
theorem exists_depthProfile {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    ∃ σ : ℝ → ℝ, ContDiff ℝ ∞ σ ∧ (∀ y, 0 < deriv σ y) ∧ σ 4 = 0 ∧ σ (-(3 / 2)) = -a ∧
      σ (-(11 / 2)) = -b ∧ ∀ y, |σ y| < c := by
  obtain ⟨f, hf, hf', hfid, hfI⟩ := GilmerMasbaum.exists_squash (A := -c) (a := -b) (b := 0)
    (B := c) (by linarith) (by linarith) (by linarith)
  have h1 : ∀ t, HasDerivAt (fun t : ℝ => -b + (t + 11 / 2)) 1 t := fun t =>
    ((hasDerivAt_id t).add_const _).const_add _
  have h2 : ∀ t, HasDerivAt (fun t : ℝ => a / (11 / 2) * (t - 4)) (a / (11 / 2)) t := fun t =>
    (((hasDerivAt_id t).sub_const 4).const_mul _).congr_deriv (mul_one _)
  obtain ⟨h, hh, hh', hl, hr⟩ := Real.exists_increasing_join (f := fun t => -b + (t + 11 / 2))
    (g := fun t => a / (11 / 2) * (t - 4)) (p := -6) (a₀ := -(11 / 2)) (a := -(11 / 2)) (q := -5)
    (p' := -2) (b := -(3 / 2)) (b₀ := 4) (q' := 5) (by fun_prop)
    (fun t _ => by rw [(h1 t).deriv]; exact one_pos) (by fun_prop)
    (fun t _ => by rw [(h2 t).deriv]; positivity) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by ring_nf; linarith)
  have e1 : h (-(11 / 2)) = -b := (hl _ ⟨le_rfl, le_rfl⟩).trans (by ring)
  have e2 : h (-(3 / 2)) = -a := (hr _ ⟨le_rfl, by norm_num⟩).trans (by ring)
  have e3 : h 4 = 0 := (hr _ ⟨by norm_num, le_rfl⟩).trans (by ring)
  refine ⟨f ∘ h, hf.comp hh, fun y => ?_, ?_, ?_, ?_, fun y => abs_lt.2 (hfI _)⟩
  · rw [deriv_comp y (hf.differentiable (by simp) _) (hh.differentiable (by simp) _)]
    exact mul_pos (hf' _) (hh' y)
  · rw [comp_apply, e3, hfid 0 ⟨by linarith, le_rfl⟩]
  · rw [comp_apply, e2, hfid (-a) ⟨by linarith, by linarith⟩]
  · rw [comp_apply, e1, hfid (-b) ⟨le_rfl, by linarith⟩]

/-- Increasing changes of both coordinates are a local diffeomorphism of the plane. -/
theorem isLocalDiffeomorph_coordinates {τ σ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    (hτ' : ∀ x, 0 < deriv τ x) (hσ : ContDiff ℝ ∞ σ) (hσ' : ∀ y, 0 < deriv σ y) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun q : ℝ × ℝ => (τ q.1, σ q.2) := fun q => by
  have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ => (τ q.1, σ q.2) :=
    (hτ.comp contDiff_fst).prodMk (hσ.comp contDiff_snd)
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun q => hs.contMDiff q) ?_
  have h : HasFDerivAt (fun q : ℝ × ℝ => (τ q.1, σ q.2)) _ q :=
    ((hτ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt q
      (hasFDerivAt_fst (𝕜 := ℝ))).prodMk
      ((hσ.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt q
        (hasFDerivAt_snd (𝕜 := ℝ)))
  rw [mfderiv_eq_fderiv, h.fderiv]
  exact ⟨fun v w e => Prod.ext (mul_left_cancel₀ (hτ' q.1).ne' (congrArg Prod.fst e))
      (mul_left_cancel₀ (hσ' q.2).ne' (congrArg Prod.snd e)),
    fun v => ⟨((deriv τ q.1)⁻¹ * v.1, (deriv σ q.2)⁻¹ * v.2),
      Prod.ext (mul_inv_cancel_left₀ (hτ' q.1).ne' v.1)
        (mul_inv_cancel_left₀ (hσ' q.2).ne' v.2)⟩⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {S : ExtendedSurface} {β : ℝ × S.surface.carrier → F × ℝ} {γ : ℝ → S.surface.carrier}
  {ρ : F → ℝ} {ε : ℝ}

/-- **The rim chart at a banded point.**  The strip over an arc contains a rim chart.  It is so thin
that `ρ` exceeds a given negative number in it, and the lines `y = -3/2` and `y = -11/2` bound a
small and a larger depth under the rim. -/
theorem IsRimStrip.exists_rimChart (hγ : IsRimStrip ρ β γ ε) (hρ : Continuous ρ)
    (hβi : InjOn β {p | |p.1| < ε}) {s₁ c₁ : ℝ} (hs₁ : 0 < s₁) (hc₁ : 0 < c₁) :
    ∃ (c : ℝ) (g : ℝ → S.surface.carrier) (σ : ℝ → ℝ), 0 < c ∧ c ≤ c₁ ∧
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ g ∧ Injective g ∧ (∀ x, ∃ t, |t| ≤ 1 + ε / 2 ∧ g x = γ t) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, g (3 + 3 / 2 * t) = γ t) ∧
      ContDiff ℝ ∞ σ ∧ (∀ y, 0 < deriv σ y) ∧ σ 4 = 0 ∧ (∀ y, |σ y| < s₁ ∧ |σ y| < ε) ∧
      IsRimChart ρ (fun q => (β (σ q.2, g q.1)).1) ∧
      (∀ x y, -c₁ < ρ (β (σ y, g x)).1) ∧
      (∀ x s, σ (-(3 / 2)) ≤ s → s < ε → -(c / 10) < ρ (β (s, g x)).1) ∧
      ∀ x s, -ε < s → s ≤ σ (-(11 / 2)) → ρ (β (s, g x)).1 < -c := by
  have hε := hγ.pos
  obtain ⟨f, hf, hf', hfid, hfI⟩ := GilmerMasbaum.exists_squash (A := -(1 + ε / 2)) (a := -1)
    (b := 1) (B := 1 + ε / 2) (by linarith) (by norm_num) (by linarith)
  set τ : ℝ → ℝ := fun x => f (2 / 3 * (x - 3)) with hτ
  have hτs : ContDiff ℝ ∞ τ := hf.comp (by fun_prop)
  have hτd : ∀ x, HasDerivAt τ (deriv f (2 / 3 * (x - 3)) * (2 / 3)) x := fun x =>
    ((hf.differentiable (by simp) _).hasDerivAt.comp x
      (((hasDerivAt_id x).sub_const 3).const_mul (2 / 3))).congr_deriv (by rw [mul_one]; rfl)
  have hτ' : ∀ x, 0 < deriv τ x := fun x => by
    rw [(hτd x).deriv]
    exact mul_pos (hf' _) (by norm_num)
  have hτI : ∀ x, |τ x| ≤ 1 + ε / 2 := fun x => abs_le.2 ⟨(hfI _).1.le, (hfI _).2.le⟩
  have hτε : ∀ x, |τ x| < 1 + ε := fun x => (hτI x).trans_lt (by linarith)
  set X : ℝ × ℝ → F := fun q => (β (q.2, γ q.1)).1 with hXd
  have hρX : ∀ t s, |t| < 1 + ε → |s| < ε → ContinuousAt (fun q => ρ (X q)) (t, s) :=
    fun t s ht hs => hρ.continuousAt.comp
      (hγ.isLocalDiffeomorphAt (t, s) ht hs).contMDiffAt.continuousAt
  have hmono : ∀ t, |t| < 1 + ε → StrictMonoOn (fun s => ρ (X (t, s))) (Ioo (-ε) ε) :=
    fun t ht => by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) (fun s hs => ?_) fun s hs => ?_
    · exact (ContinuousAt.comp (f := fun s => (t, s)) (hρX t s ht (abs_lt.2 hs))
        (Continuous.prodMk_right t).continuousAt).continuousWithinAt
    · rw [interior_Ioo] at hs
      exact hγ.deriv_pos (t, s) ht (abs_lt.2 hs)
  have hK : ∀ {t}, t ∈ Icc (-(1 + ε / 2)) (1 + ε / 2) → |t| < 1 + ε := fun ht =>
    (abs_le.2 ht).trans_lt (by linarith)
  -- small depths
  have hdepth : ∀ r > 0, ∃ a > 0, ∀ t ∈ Icc (-(1 + ε / 2)) (1 + ε / 2), ∀ s, |s| ≤ a →
      |s| < ε ∧ -r < ρ (X (t, s)) := fun r hr => by
    have hU : IsOpen {q : ℝ × ℝ | |q.1| < 1 + ε ∧ |q.2| < ε} :=
      (isOpen_lt continuous_fst.abs continuous_const).inter
        (isOpen_lt continuous_snd.abs continuous_const)
    obtain ⟨u, v, -, hv, hKu, h0v, huv⟩ := generalized_tube_lemma
      (s := Icc (-(1 + ε / 2)) (1 + ε / 2)) isCompact_Icc (t := {(0 : ℝ)}) isCompact_singleton
      (ContinuousOn.isOpen_inter_preimage (f := fun q => ρ (X q))
        (fun q hq => (hρX q.1 q.2 hq.1 hq.2).continuousWithinAt) hU (isOpen_Ioi (a := -r)))
      (by
        rintro ⟨t, s⟩ ⟨ht, rfl : s = 0⟩
        refine ⟨⟨hK ht, by simpa using hε⟩, ?_⟩
        show -r < ρ (X (t, 0))
        rw [show ρ (X (t, 0)) = 0 from hγ.eq_zero t (hK ht)]
        linarith)
    obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
    refine ⟨d / 2, half_pos hd, fun t ht s hs => ?_⟩
    have h1 : (t, s) ∈ _ := huv ⟨hKu ht, hball (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      exact hs.trans_lt (half_lt_self hd))⟩
    exact ⟨h1.1.2, h1.2⟩
  obtain ⟨b, hb, hbX⟩ := hdepth c₁ hc₁
  set b' := min b (s₁ / 2) with hb'
  have hb'0 : 0 < b' := lt_min hb (half_pos hs₁)
  have hb'ε : b' < ε := by
    have := (hbX 0 ⟨by linarith, by linarith⟩ b' (by rw [abs_of_pos hb'0]; exact min_le_left _ _)).1
    rwa [abs_of_pos hb'0] at this
  -- the depth of the far line
  obtain ⟨m, hm, hmX⟩ := (isCompact_Icc (a := -(1 + ε / 2)) (b := 1 + ε / 2)).exists_forall_le'
    (f := fun t => -ρ (X (t, -(b' / 2)))) (a := 0) (fun t ht => by
      refine (ContinuousAt.comp (f := fun t => (t, -(b' / 2))) (g := fun q => ρ (X q)) ?_
        (Continuous.prodMk_left _).continuousAt).neg.continuousWithinAt
      exact hρX t _ (hK ht) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith))
    fun t ht => by
      have h1 := hmono t (hK ht) (a := -(b' / 2)) (b := 0) ⟨by linarith, by linarith⟩
        ⟨by linarith, hε⟩ (by linarith)
      have h2 : ρ (X (t, 0)) = 0 := hγ.eq_zero t (hK ht)
      simp only [h2] at h1
      linarith
  set c := min c₁ (m / 2) with hc
  have hc0 : 0 < c := lt_min hc₁ (half_pos hm)
  -- the depth of the near line
  obtain ⟨a₀, ha₀, haX⟩ := hdepth (c / 10) (by positivity)
  set a := min a₀ (b' / 4) with ha'
  have ha : 0 < a := lt_min ha₀ (by positivity)
  have haa : a ≤ a₀ := min_le_left _ _
  have hab : a ≤ b' / 4 := min_le_right _ _
  obtain ⟨σ, hσ, hσ', hσ4, hσa, hσb, hσε⟩ := exists_depthProfile ha (b := b' / 2) (c := b')
    (by linarith) (by linarith)
  have hσm : StrictMono σ := strictMono_of_deriv_pos hσ'
  have hσε' : ∀ y, |σ y| < ε := fun y => (hσε y).trans hb'ε
  have hσI : ∀ y, σ y ∈ Ioo (-ε) ε := fun y => abs_lt.1 (hσε' y)
  have hglev : ∀ x s, |s| < ε → (β (s, γ (τ x))).2 = 0 := fun x s hs => hγ.level _ _ (hτε x) hs
  refine ⟨c, γ ∘ τ, σ, hc0, min_le_left _ _, hγ.contMDiff.comp hτs.contMDiff, fun x x' h => ?_,
    fun x => ⟨τ x, hτI x, rfl⟩, fun t ht => ?_, hσ, hσ', hσ4,
    fun y => ⟨(hσε y).trans_le ((min_le_right _ _).trans (by linarith)), hσε' y⟩, ?_,
    fun x y => ?_, fun x s hs hs' => ?_, fun x s hs hs' => ?_⟩
  · exact (strictMono_of_deriv_pos hτ').injective (hγ.injOn (hτε x) (hτε x') h)
  · rw [comp_apply]
    congr 1
    simp only [hτ]
    rw [show 2 / 3 * (3 + 3 / 2 * t - 3) = t by ring, hfid t ht]
  · refine ⟨fun q => ?_, fun q q' h => ?_, fun x => ?_, fun x y => ?_⟩
    · exact (isLocalDiffeomorph_coordinates hτs hτ' hσ hσ' q).comp _ _
        (hγ.isLocalDiffeomorphAt (τ q.1, σ q.2) (hτε _) (hσε' _))
    · have h2 : (σ q.2, γ (τ q.1)) = (σ q'.2, γ (τ q'.1)) := hβi (hσε' _) (hσε' _)
        (Prod.ext h ((hglev _ _ (hσε' _)).trans (hglev _ _ (hσε' _)).symm))
      exact Prod.ext ((strictMono_of_deriv_pos hτ').injective (hγ.injOn (hτε _) (hτε _)
        (congrArg Prod.snd h2))) (hσm.injective (congrArg Prod.fst h2))
    · show ρ (X (τ x, σ 4)) = 0
      rw [hσ4]
      exact hγ.eq_zero _ (hτε x)
    · have h1 := hγ.deriv_pos (τ x, σ y) (hτε _) (hσε' _)
      have h2 : HasDerivAt (fun y => ρ (β (σ y, γ (τ x))).1) _ y :=
        (differentiableAt_of_deriv_ne_zero h1.ne').hasDerivAt.comp y
          (hσ.differentiable (by simp) y).hasDerivAt
      exact (mul_pos h1 (hσ' y)).trans_eq h2.deriv.symm
  · exact (hbX (τ x) (abs_le.1 (hτI x)) (σ y) ((hσε y).le.trans (min_le_left _ _))).2
  · rw [hσa] at hs
    exact (haX (τ x) (abs_le.1 (hτI x)) (-a) (by rwa [abs_neg, abs_of_pos ha])).2.trans_le
      ((hmono (τ x) (hτε x)).monotoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, hs'⟩ hs)
  · rw [hσb] at hs'
    have h1 : m ≤ -ρ (X (τ x, -(b' / 2))) := hmX (τ x) (abs_le.1 (hτI x))
    have h2 : ρ (X (τ x, s)) ≤ ρ (X (τ x, -(b' / 2))) := (hmono (τ x) (hτε x)).monotoneOn
      ⟨hs, by linarith⟩ ⟨by linarith, by linarith⟩ hs'
    have h3 : c ≤ m / 2 := min_le_right _ _
    show ρ (X (τ x, s)) < -c
    linarith

end FurtherTheorems.GraphLikeBasis
