/-
Perturbations given by the loops in a strip of tori.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PathPerturbation
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.SlicedTerms
import Canon.Lemmas.FurtherProofs.PropertyP.Strip.Basic

/-!
# Terms in a strip of tori

The holonomies along the loops in a strip of tori give perturbations which vanish far from the axis
of the strip, and whose value at a point only depends on the connection on the torus through this
point.

## Main definitions

* `FurtherProofs.PropertyP.TorusStrip.column Φ J`: the points near the axis at the times in `J`.
* `FurtherProofs.PropertyP.Perturbation.IsStripTerm P Φ J`: the perturbations.

## Main results

* `FurtherProofs.PropertyP.TorusStrip.exists_isStripTerm`: the terms.
* `FurtherProofs.PropertyP.Perturbation.IsStripTerm.isSliced`: they satisfy the hypotheses of
  unique continuation.
-/

open scoped Manifold ContDiff ENNReal Quaternion Topology
open Set Metric Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {Φ : TorusStrip e G} {J J' : Set ℝ} {t r : ℝ}

namespace TorusStrip

variable (Φ) in
/-- The points of the strip with a translate near the axis, at the times in `J`. -/
def column (J : Set ℝ) : Set M :=
  {x | ∃ (g : G) (p : Fin 4 → ℝ), 0 < p 0 ∧ p 0 ∈ J ∧ |p 1| < 1 ∧ |p 2| < 1 / 8 ∧ |p 3| < 1 / 8 ∧
    g • x = Φ.coord p}

variable (Φ) in
/-- The points of the strip after the time `b`, and those far from the axis. -/
def region (b : ℝ) : Set M :=
  Φ.coord '' {p | 0 < p 0 ∧ (b < p 0 ∨ 1 < p 1)}

/-- The tori of the column do not meet the region after its last time. -/
theorem coord_notMem_region {b : ℝ} {p : Fin 4 → ℝ} (hp : 0 < p 0) (hb : p 0 ≤ b) (h1 : |p 1| < 1)
    (y z : ℝ) : Φ.coord ![p 0, p 1, y, z] ∉ Φ.region b := by
  rintro ⟨p', ⟨h0', hp'⟩, h⟩
  obtain ⟨m, n, rfl⟩ := Φ.exists_eq_add (p := ![p 0, p 1, y, z]) hp h0' h
  simp only [Pi.add_apply, ne_eq, Fin.reduceEq, not_false_eq_true, Pi.single_eq_of_ne, add_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hp'
  rcases hp' with h2 | h2
  · exact h2.not_ge hb
  · exact h2.not_gt (abs_lt.1 h1).2

/-- The points of the column in coordinates. -/
theorem exists_coord_eq_of_mem_column {x : M} (hx : x ∈ Φ.column J) :
    ∃ p : Fin 4 → ℝ, 0 < p 0 ∧ p 0 ∈ J ∧ |p 1| < 1 ∧ Φ.coord p = x := by
  obtain ⟨g, p, h0, hJ, h1, -, -, h⟩ := hx
  obtain ⟨m, n, hg⟩ := Φ.exists_smul_eq g⁻¹
  refine ⟨p + Pi.single 2 (m : ℝ) + Pi.single 3 (n : ℝ), ?_, ?_, ?_, ?_⟩
  · simpa using h0
  · simpa using hJ
  · simpa using h1
  · rw [← hg p h0, ← h, inv_smul_smul]

end TorusStrip

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] {P Q : Perturbation (I := I) e q}

/-- The perturbation vanishes far from the axis of the strip and off the times in `J`, and its value
at a point only depends on the connection on the torus through this point. -/
structure Perturbation.IsStripTerm (P : Perturbation (I := I) e q) (Φ : TorusStrip e G)
    (J : Set ℝ) : Prop where
  hasCompactDomain : P.HasCompactDomain
  support_subset : P.support ⊆ Φ.column J
  majorant_eq_zero (f : M → ℝ≥0∞) (x : M) : x ∉ Φ.column J → P.majorant.toFun f x = 0
  majorant_eq (f h : M → ℝ≥0∞) (p : Fin 4 → ℝ) : 0 < p 0 →
    (∀ y z, f (Φ.coord ![p 0, p 1, y, z]) = h (Φ.coord ![p 0, p 1, y, z])) →
      P.majorant.toFun f (Φ.coord p) = P.majorant.toFun h (Φ.coord p)

namespace Perturbation.IsStripTerm

theorem mono (hP : P.IsStripTerm Φ J) (hJ : J ⊆ J') : P.IsStripTerm Φ J' := by
  have h : Φ.column J ⊆ Φ.column J' := fun x ⟨g, p, h0, h1, h2⟩ => ⟨g, p, h0, hJ h1, h2⟩
  exact ⟨hP.hasCompactDomain, hP.support_subset.trans h,
    fun f x hx => hP.majorant_eq_zero f x fun hx' => hx (h hx'), hP.majorant_eq⟩

/-- **Terms in the strip satisfy the hypotheses of unique continuation.** -/
theorem isSliced {κ : Type*} (hP : P.IsStripTerm Φ J) {he : IsLocalFrameOn I E ∞ e univ} {Ω : Set M}
    {t : κ → M → ℝ} {N : κ → Set M} {T : κ → Set ℝ} (hS : IsNeckSystem G he Ω t N T) {k : κ}
    (hk : ∀ p : Fin 4 → ℝ, 0 < p 0 → Φ.coord p ∈ N k ∧ t k (Φ.coord p) = p 0)
    (hΩ : Disjoint Ω (Φ.column J)) : P.IsSliced Ω t N := by
  refine isSliced_of_majorant hS (fun f x hx => hP.majorant_eq_zero f x (disjoint_left.1 hΩ hx))
    fun l f h x hx hfh => ?_
  by_cases hxJ : x ∈ Φ.column J
  · obtain ⟨p, hp, -, -, rfl⟩ := TorusStrip.exists_coord_eq_of_mem_column hxJ
    obtain rfl := hS.eq_of_mem k l _ (hk p hp).1 hx
    refine hP.majorant_eq f h p hp fun y z => ?_
    have h1 := hk ![p 0, p 1, y, z] hp
    exact hfh _ h1.1 (h1.2.trans (hk p hp).2.symm)
  · rw [hP.majorant_eq_zero f x hxJ, hP.majorant_eq_zero h x hxJ]

/-- Terms in the strip do not depend on the connection after the last time and far from the
axis. -/
theorem isQuietOn (hP : P.IsStripTerm Φ J) {b : ℝ} (hJ : J ⊆ Iic b) :
    P.IsQuietOn (Φ.region b) := fun A a hA ha h0 => by
  refine funext₂ fun i x => deriv_eq_zero_of_majorant hA ha ?_ i
  by_cases hxJ : x ∈ Φ.column J
  · obtain ⟨p, hp, hpJ, hp1, rfl⟩ := TorusStrip.exists_coord_eq_of_mem_column hxJ
    rw [hP.majorant_eq _ 0 p hp fun y z => ?_, P.majorant.toFun_zero, Pi.zero_apply]
    have h1 := TorusStrip.coord_notMem_region (Φ := Φ) hp (hJ hpJ) hp1 y z
    simp [formSize, h0 _ _ h1]
  · exact hP.majorant_eq_zero _ x hxJ

/-- The support has finite volume. -/
theorem support_ne_top [T2Space M] [Finite G] {a b : ℝ} (hP : P.IsStripTerm Φ (Icc a b))
    (ha : 0 < a) (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ) :
    frameVolume e P.support ≠ ⊤ := by
  have := isLocallyFiniteMeasure_frameVolume he
  set K : Set (Fin 4 → ℝ) := univ.pi ![Icc a b, Icc (-1) 1, Icc (-1) 1, Icc (-1) 1] with hK
  have hKc : IsCompact K := isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc
  have h0 : ∀ p ∈ K, 0 < p 0 := fun p hp => ha.trans_le (hp 0 (mem_univ _)).1
  have h1 : IsCompact (⋃ g : G, (fun x : M => g • x) '' (Φ.coord '' K)) := isCompact_iUnion fun g =>
    (hKc.image_of_continuousOn (Φ.contMDiffOn_coord.continuousOn.mono h0)).image
      (ht.contMDiff_smul g).continuous
  refine ((measure_mono (hP.support_subset.trans ?_)).trans_lt h1.measure_lt_top).ne
  rintro x ⟨g, p, -, hpJ, hp1, hp2, hp3, h⟩
  have h2 : ∀ {s : ℝ}, |s| < 1 / 8 → s ∈ Icc (-1 : ℝ) 1 := fun hs =>
    ⟨by linarith [(abs_lt.1 hs).1], by linarith [(abs_lt.1 hs).2]⟩
  refine mem_iUnion.2 ⟨g⁻¹, _, ⟨p, fun i _ => ?_, rfl⟩, ?_⟩
  · fin_cases i
    · exact hpJ
    · exact abs_le.1 hp1.le
    · exact h2 hp2
    · exact h2 hp3
  · show g⁻¹ • Φ.coord p = x
    rw [← h, inv_smul_smul]

end Perturbation.IsStripTerm

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G]

/-- **The holonomies along the loops** give terms in the strip. -/
theorem TorusStrip.exists_isStripTerm (Φ : TorusStrip e G) (ht : IsTwist e q)
    (he : IsLocalFrameOn I E ∞ e univ) (m : Fin 3) {x : ℝ} (hx : |x| < 1 / 2) (h2 : 2 ≤ t)
    (hr : r ≤ 1 / 8) {w : Fin 3 → (Fin 4 → ℝ) → ℝ}
    (hw : ∀ i, (Φ.loops m x h2 hr).IsBoxFunction (w i)) :
    ∃ P : Perturbation (I := I) e q, P.IsStripTerm Φ (Icc (t - 1) (t + 1)) ∧
      ∀ A, P.toFun A = (Φ.loops m x h2 hr).term q w ((Φ.loops m x h2 hr).holonomy q A) := by
  set γ := Φ.loops m x h2 hr with hγ
  obtain ⟨P, h1, -, h3, h4, K, hK⟩ := γ.exists_perturbation_majorant ht he hw
  have hbox : ∀ p ∈ γ.box, 1 < p 0 ∧ p 0 ∈ Icc (t - 1) (t + 1) ∧ |p 1| < 1 ∧ |p 2| < 1 / 8 ∧
      |p 3| < 1 / 8 := fun p hp => by
    have h5 : ∀ i, |p i - ![t, x, 0, 0] i| < r := fun i => by
      rw [← Real.dist_eq]
      exact (dist_le_pi_dist p _ i).trans_lt (mem_ball.1 hp)
    have h6 : |p 0 - t| < r := h5 0
    have h7 : |p 1 - x| < r := h5 1
    have h8 : |p 2 - 0| < r := h5 2
    have h9 : |p 3 - 0| < r := h5 3
    rw [sub_zero] at h8 h9
    refine ⟨TorusStrip.one_lt_of_mem_closure_cube h2 hr (subset_closure hp), ?_, ?_,
      h8.trans_le hr, h9.trans_le hr⟩
    · constructor <;> linarith [(abs_lt.1 h6).1, (abs_lt.1 h6).2]
    · linarith [abs_sub_abs_le_abs_sub (p 1) x]
  have hsub : ∀ (x : M) (g : G), g • x ∈ γ.coord '' γ.box → x ∈ Φ.column (Icc (t - 1) (t + 1)) := by
    rintro x g ⟨p, hp, hpx⟩
    obtain ⟨b0, bJ, b1, b2, b3⟩ := hbox p hp
    exact ⟨g, p, one_pos.trans b0, bJ, b1, b2, b3, hpx.symm.trans (extendTime_of_one_le b0.le)⟩
  refine ⟨P, ⟨h4, ?_, fun f x hx => ?_, fun f h p hp hfh => ?_⟩, h1⟩
  · rw [h3]
    rintro x ⟨g, hg⟩
    exact hsub x g hg
  · rw [hK]
    exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun g _ =>
      γ.sweep_eq_zero _ fun hgx => hx (hsub x g hgx))
  · rw [hK]
    refine congrArg ((K : ℝ≥0∞) * ·) (Finset.sum_congr rfl fun g _ => ?_)
    by_cases hx : g • Φ.coord p ∈ γ.coord '' γ.box
    · obtain ⟨p', hp', hpx⟩ := hx
      rw [← hpx, γ.sweep_coord _ hp', γ.sweep_coord _ hp']
      have hp0 := (hbox p' hp').1
      obtain ⟨i, j, hg⟩ := Φ.exists_smul_eq g
      have h5 : 0 < (p + Pi.single 2 (i : ℝ) + Pi.single 3 (j : ℝ) : Fin 4 → ℝ) 0 := by simpa
      obtain ⟨i', j', h6⟩ := Φ.exists_eq_add h5 (one_pos.trans hp0)
        ((extendTime_of_one_le hp0.le).symm.trans (hpx.trans (hg p hp)))
      refine setLIntegral_congr_fun measurableSet_Icc fun s _ => ?_
      set y := p' + s • TorusStrip.direction m with hy
      have h7 : y = ![p 0, p 1, y 2, y 3] := by
        ext k
        fin_cases k
        · simp [hy, h6, TorusStrip.direction_apply_zero]
        · simp [hy, h6, TorusStrip.direction_apply_one]
        · rfl
        · rfl
      have h8 : p' 0 = y 0 := by simp [hy, TorusStrip.direction_apply_zero]
      have h9 : γ.point (s, p') = Φ.coord ![p 0, p 1, y 2, y 3] :=
        (extendTime_of_one_le (hp0.le.trans_eq h8)).trans (congrArg Φ.coord h7)
      rw [h9]
      exact hfh _ _
    · rw [γ.sweep_eq_zero _ hx, γ.sweep_eq_zero _ hx]

end FurtherProofs.PropertyP
