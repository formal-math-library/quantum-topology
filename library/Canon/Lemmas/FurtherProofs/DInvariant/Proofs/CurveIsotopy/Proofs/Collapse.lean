import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.CurveIsotopy.Proofs.Capping
import Canon.Lemmas.Surface.LoopHomotopic

/-!
# Curves homotopic to the core of a band

A surface maps to the surface cut along the core of a band and capped, with the core going to one
point.  So a curve off the band that is homotopic to the core is null-homotopic after capping.

## Main results

* `FurtherProofs.DInvariant.CurveIsotopy.Capping.loopHomotopic_const`
-/

noncomputable section

open Set Function Filter Topology Canon Surface

open scoped Manifold ContDiff

namespace FurtherProofs.DInvariant.CurveIsotopy

open FurtherProofs.DInvariant

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {e : ℝ × ℝ → F}

/-- Polar coordinates have period one in the angle. -/
theorem turnPolar_add_int (x s : ℝ) (m : ℤ) : turnPolar (x + m, s) = turnPolar (x, s) := by
  simp only [turnPolar]
  refine congrArg _ (congrArg _ (Complex.exp_eq_exp_iff_exists_int.2 ⟨m, ?_⟩))
  push_cast
  ring

/-- The surface maps to the capped one with the core going to one point, and nothing changes off
the band in the component of a given point. -/
theorem Capping.exists_collapse (K : Capping e) (he : IsAnnularBand (𝓡 2) e) (z : K.surface) :
    ∃ (ρ : F → K.surface) (y : K.surface), Continuous ρ ∧ (∀ t, ρ (e (t, 0)) = y) ∧
      ∀ x ∉ range e, K.toFun x ∈ pathComponent z → ρ x = K.toFun x := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) K.surface
  let r : K.surface → K.surface := fun x => if x ∈ pathComponent z then x else z
  have hr : Continuous r := Continuous.if (fun a ha => absurd ha (by
    rw [show {x | x ∈ pathComponent z} = pathComponent z from rfl,
      (IsClopen.pathComponent z).frontier_eq]
    exact notMem_empty a)) continuous_id continuous_const
  have hrz : ∀ x, Joined z (r x) := fun x => by
    by_cases h : x ∈ pathComponent z
    · simp only [r, if_pos h]
      exact mem_pathComponent_iff.1 h
    · simp only [r, if_neg h]
      exact .refl z
  let δ := ((hrz (K.disc false 0)).symm.trans (hrz (K.disc true 0))).somePath
  let κ : ℝ × ℝ → K.surface := fun q =>
    if 1 / 2 ≤ q.2 then r (K.disc true (turnPolar (q.1, min q.2 (2 * q.2 - 1))))
    else if q.2 ≤ -(1 / 2) then r (K.disc false (turnPolar (q.1, min (-q.2) (-2 * q.2 - 1))))
    else δ.extend (q.2 + 1 / 2)
  have hzero : ∀ x, turnPolar (x, 0) = 0 := fun x => norm_eq_zero.1 (by simp [norm_turnPolar])
  have hd : ∀ i, Continuous fun v => r (K.disc i (turnPolar v)) := fun i =>
    hr.comp ((K.isLocalDiffeomorph_disc i).contMDiff.continuous.comp
      contDiff_turnPolar.continuous)
  have hκ : Continuous κ := by
    refine Continuous.if_le ((hd true).comp (by fun_prop)) (Continuous.if_le
      ((hd false).comp (by fun_prop)) (δ.continuous_extend.comp (by fun_prop)) continuous_snd
      continuous_const fun q hq => ?_) continuous_const continuous_snd fun q hq => ?_
    · rw [hq]
      norm_num [hzero]
    · rw [← hq]
      norm_num [hzero]
  have hper : ∀ p q, e p = e q → κ p = κ q := fun p q h => by
    obtain ⟨h2, m, h1⟩ := he.injective_mod _ _ h
    simp only [κ, h1, h2, turnPolar_add_int]
  let ρ : F → K.surface := extend e κ fun x => r (K.toFun x)
  have hρe : ∀ q, ρ (e q) = κ q := fun q =>
    FactorsThrough.extend_apply (fun p q h => hper p q h) _ q
  have hρ : ∀ x ∉ range e, ρ x = r (K.toFun x) := fun x hx => extend_apply' _ _ _ hx
  refine ⟨ρ, δ.extend (0 + 1 / 2), continuous_iff_continuousAt.2 fun x => ?_, fun t => ?_,
    fun x hx hz => (hρ x hx).trans (if_pos hz)⟩
  · by_cases hx : x ∈ range e
    · obtain ⟨q, rfl⟩ := hx
      rw [ContinuousAt, ← (he.isLocalDiffeomorph q).map_nhds_eq', tendsto_map'_iff, hρe,
        show ρ ∘ e = κ from funext hρe]
      exact hκ.continuousAt
    · have hx1 : x ∉ e '' {q | |q.2| ≤ 1} := fun ⟨q, _, hq⟩ => hx ⟨q, hq⟩
      have hx0 : x ∉ core e := fun ⟨t, ht⟩ => hx ⟨_, ht⟩
      refine (hr.continuousAt.comp
        (K.isLocalDiffeomorphAt_toFun x hx0).contMDiffAt.continuousAt).congr ?_
      filter_upwards [(isClosed_image_strip he 1).isOpen_compl.mem_nhds hx1] with y hy
      by_cases hye : y ∈ range e
      · obtain ⟨⟨x, s⟩, rfl⟩ := hye
        have hs : 1 < |s| := not_le.1 fun h => hy ⟨(x, s), h, rfl⟩
        rw [hρe, comp_apply]
        rcases lt_abs.1 hs with h | h
        · simp only [κ]
          rw [if_pos (le_trans (by norm_num) h.le), min_eq_left (by linarith), K.toFun_pos x s
              (zero_le_one.trans_lt h)]
        · simp only [κ]
          rw [if_neg (by linarith), if_pos (le_neg.2 (le_trans (by norm_num) h.le)), min_eq_left
              (by linarith),
            ← K.toFun_neg x (-s) (zero_le_one.trans_lt h), neg_neg]
      · exact (hρ y hye).symm
  · rw [hρe]
    simp only [κ]
    rw [if_neg (by norm_num), if_neg (by norm_num)]

/-- A curve off the band that is homotopic to its core is null-homotopic in the capped surface. -/
theorem Capping.loopHomotopic_const (K : Capping e) (he : IsAnnularBand (𝓡 2) e) {c : ℝ → F}
    (hc : ∀ t, c t ∉ range e) {ε : ℝ} (h : LoopHomotopic c fun t => e (ε * t, 0)) :
    ∃ z, LoopHomotopic (fun t => K.toFun (c t)) fun _ => z := by
  obtain ⟨ρ, y, hρ, hcore, hoff⟩ := K.exists_collapse he (K.toFun (c 0))
  obtain ⟨H, hH, h0, h1, hp⟩ := h.comp hρ
  have hcc : Continuous c := by
    obtain ⟨G, hG, hG0, -⟩ := h
    exact (hG.comp (by fun_prop : Continuous fun t : ℝ => ((0 : ℝ), t))).congr hG0
  have hjc : Continuous fun t => K.toFun (c t) := continuous_iff_continuousAt.2 fun t =>
    (K.isLocalDiffeomorphAt_toFun _ fun ⟨s, hs⟩ => hc t ⟨_, hs⟩).contMDiffAt.continuousAt.comp
      hcc.continuousAt
  refine ⟨y, H, hH, fun t => (h0 t).trans (hoff _ (hc t) ?_), fun t => (h1 t).trans (hcore _), hp⟩
  exact (isPathConnected_univ.image hjc).subset_pathComponent ⟨0, trivial, rfl⟩ ⟨t, trivial, rfl⟩

end FurtherProofs.DInvariant.CurveIsotopy
