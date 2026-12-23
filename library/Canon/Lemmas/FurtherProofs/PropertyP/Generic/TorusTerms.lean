/-
Perturbations along the slices of a torus end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.EndNecks
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.EndPaths
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PathPerturbation
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.SlicedTerms

/-!
# Terms on torus ends

The holonomies along the segments on a torus end give perturbations which vanish off a slab of this
end, and whose values only depend on the connection on the slices.

## Main definitions

* `FurtherProofs.PropertyP.TorusEnd.column Φ`: the points with a translate near the axis.
* `FurtherProofs.PropertyP.Perturbation.IsTorusTerm P Φ J`: perturbations along the slices of a
  torus end at the times in `J`.

## Main results

* `FurtherProofs.PropertyP.TorusEnd.exists_isTorusTerm`: the terms.
* `FurtherProofs.PropertyP.Perturbation.IsTorusTerm.isSliced`: they satisfy the hypotheses of
  unique continuation.
-/

open scoped Manifold ContDiff ENNReal Quaternion Topology
open Set Manifold MeasureTheory Gauge.CurvatureEstimates

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {P Q : Perturbation (I := I) e q} {Φ : TorusEnd e G} {J J' : Set ℝ}

/-- The points of a torus end with a translate near the axis. -/
def TorusEnd.column (Φ : TorusEnd e G) : Set M :=
  {x | ∃ (g : G) (t : ℝ) (v : Fin 3 → ℝ), 0 < t ∧ (∀ i, |v i| < 1 / 8) ∧ g • x = Φ.toFun (t, v)}

/-- The perturbation vanishes off the slab of the torus end with the times in `J` and far from the
axis, and its values only depend on the connection on the slices. -/
structure Perturbation.IsTorusTerm (P : Perturbation (I := I) e q) (Φ : TorusEnd e G) (J : Set ℝ) :
    Prop where
  hasCompactDomain : P.HasCompactDomain
  support_subset : P.support ⊆ Φ.coord '' slab J
  support_subset_column : P.support ⊆ Φ.column
  majorant_eq_zero (f : M → ℝ≥0∞) (x : M) : x ∉ Φ.coord '' slab J → P.majorant.toFun f x = 0
  majorant_eq (f h : M → ℝ≥0∞) (y : Space 4) : y 0 ∈ J →
    (∀ z : Space 4, z 0 = y 0 → f (Φ.coord z) = h (Φ.coord z)) →
      P.majorant.toFun f (Φ.coord y) = P.majorant.toFun h (Φ.coord y)

namespace Perturbation.IsTorusTerm

variable {κ ν : Type*} {τ : M → ℝ} {Φ : κ → TorusEnd e G} {k : κ}

/-- The support has finite volume. -/
theorem support_ne_top [T2Space M] (hP : P.IsTorusTerm (Φ k) J) (h : IsTorusTime τ Φ)
    (he : IsLocalFrameOn I E ∞ e univ) {K : Set ℝ} (hK : IsCompact K) (hK0 : K ⊆ Ioi 0)
    (hJ : J ⊆ K) : frameVolume e P.support ≠ ⊤ := by
  have := isLocallyFiniteMeasure_frameVolume he
  refine ((measure_mono fun x hx => ?_).trans_lt (h.isCompact_inter k hK hK0).measure_lt_top).ne
  obtain ⟨y, hy, rfl⟩ := hP.support_subset hx
  refine ⟨⟨y, hK0 (hJ hy), rfl⟩, ?_⟩
  show τ _ ∈ K
  rw [h.apply_coord k (hK0 (hJ hy))]
  exact hJ hy

/-- **Terms on torus ends satisfy the hypotheses of unique continuation.** -/
theorem isSliced [BoundarylessManifold I M] (hP : P.IsTorusTerm (Φ k) J) (h : IsTorusTime τ Φ)
    {he : IsLocalFrameOn I E ∞ e univ} {Ω : Set M} {t : ν → M → ℝ} {N : ν → Set M} {T : ν → Set ℝ}
    (hS : IsNeckSystem G he Ω t N T) {O : Set ℝ} (hO : IsOpen O) (hOc : O.OrdConnected)
    (hO0 : O ⊆ Ioi 0) (hN : ∀ l, ∀ x ∈ N l, τ x ∉ O) {B : Set ℝ} (hB : IsClosed B) (hBO : B ⊆ O)
    (hJ : J ⊆ B) : P.IsSliced (Ω ∩ {x | τ x ∉ B}) (Sum.elim t fun _ => τ)
      (Sum.elim N fun k => (Φ k).coord '' slab O) := by
  have h1 : ∀ x, τ x ∉ J → x ∉ (Φ k).coord '' slab J := by
    rintro _ hx ⟨y, hy, rfl⟩
    rw [h.apply_coord k (hO0 (hBO (hJ hy)))] at hx
    exact hx hy
  have h2 : ∀ x, x ∉ (Φ k).coord '' slab J → ∀ f h, P.majorant.toFun f x = P.majorant.toFun h x :=
    fun x hx f h => (hP.majorant_eq_zero f x hx).trans (hP.majorant_eq_zero h x hx).symm
  have hS' := h.isNeckSystem he hO hOc hO0 hS hN hB hBO
  refine isSliced_of_majorant hS' (fun f x hx => hP.majorant_eq_zero f x (h1 x fun hx' =>
    hx.2 (hJ hx'))) ?_
  rintro (l | k') f g x hx hfg
  · exact h2 x (h1 x fun hx' => hN l x hx (hBO (hJ hx'))) f g
  · by_cases hxJ : x ∈ (Φ k).coord '' slab J
    · obtain ⟨y, hy, rfl⟩ := hxJ
      have hyO : y 0 ∈ O := hBO (hJ hy)
      obtain rfl : k' = k := Sum.inr_injective (hS'.eq_of_mem (.inr k') (.inr k) _ hx ⟨y, hyO, rfl⟩)
      refine hP.majorant_eq f g y hy fun z hz => ?_
      have hzO : z 0 ∈ O := hz.symm ▸ hyO
      exact hfg _ ⟨z, hzO, rfl⟩ ((h.apply_coord k' (hO0 hzO)).trans
        (hz.trans (h.apply_coord k' (hO0 hyO)).symm))
    · exact h2 x hxJ f g

end Perturbation.IsTorusTerm

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G]

/-- **The holonomies along the segments** give terms on the torus end. -/
theorem TorusEnd.exists_isTorusTerm (Φ : TorusEnd e G) (ht : IsTwist e q)
    (he : IsLocalFrameOn I E ∞ e univ) {t : ℝ} (h2 : 2 ≤ t) {g : G} (hg : Φ.step g ≠ 0)
    {w : Fin 3 → (Fin 4 → ℝ) → ℝ} (hw : ∀ i, (Φ.segments h2 hg).IsBoxFunction (w i)) :
    ∃ P : Perturbation (I := I) e q, P.IsTorusTerm Φ (Icc (t - 1) (t + 1)) ∧
      ∀ A, P.toFun A = (Φ.segments h2 hg).term q w ((Φ.segments h2 hg).holonomy q A) := by
  set γ := Φ.segments h2 hg with hγ
  obtain ⟨P, h1, -, h3, h4, K, hK⟩ := γ.exists_perturbation_majorant ht he hw
  have hJ0 : Icc (t - 1) (t + 1) ⊆ Ioi 0 := fun s hs => by
    show 0 < s
    linarith [hs.1]
  have hs : ∀ g : G, Φ.step g 0 = 0 := fun g => torusPoint_apply_zero _
  have h0 : ∀ (g : G) (y : Space 4), (y + Φ.step g) 0 = y 0 := fun g y => by simp [hs]
  have hbox : ∀ p ∈ γ.box, WithLp.toLp 2 p ∈ slab (Icc (t - 1) (t + 1)) ∧
      γ.coord p = Φ.coord (WithLp.toLp 2 p) := fun p hp => by
    have h5 := Φ.one_lt_of_mem_closure_cube h2 (subset_closure hp)
    have h6 := (dist_le_pi_dist p _ 0).trans_lt (Metric.mem_ball.1 hp)
    rw [Pi.single_eq_same, Real.dist_eq, abs_lt] at h6
    refine ⟨?_, Φ.globalCoord_of_one_le h5.le⟩
    have h7 := Φ.two_mul_radius_le_one
    have h8 := Φ.radius_pos
    exact ⟨by linarith [h6.1], by linarith [h6.2]⟩
  have hsub : ∀ (x : M) (g : G), g • x ∈ γ.coord '' γ.box →
      x ∈ Φ.coord '' slab (Icc (t - 1) (t + 1)) := by
    rintro x g ⟨p, hp, hpx⟩
    have h5 := Φ.smul_mem_image_coord g⁻¹ hJ0 (x := g • x)
      ⟨_, (hbox p hp).1, (hbox p hp).2.symm.trans hpx⟩
    rwa [inv_smul_smul] at h5
  refine ⟨P, ⟨h4, ?_, ?_, fun f x hx => ?_, fun f h y hy hfh => ?_⟩, h1⟩
  · rw [h3]
    rintro x ⟨g, hg⟩
    exact hsub x g hg
  · rw [h3]
    rintro x ⟨g, p, hp, hpx⟩
    refine ⟨g, p 0, fun i => (Φ.length i)⁻¹ * p i.succ, hJ0 (hbox p hp).1, fun i => ?_,
      hpx.symm.trans (hbox p hp).2⟩
    have h5 := (dist_le_pi_dist p _ i.succ).trans_lt (Metric.mem_ball.1 hp)
    rw [Pi.single_eq_of_ne (Fin.succ_ne_zero i), dist_zero_right, Real.norm_eq_abs] at h5
    rw [abs_mul, abs_inv, abs_of_pos (Φ.length_pos i), inv_mul_lt_iff₀ (Φ.length_pos i)]
    linarith [Φ.eight_mul_radius_le i]
  · rw [hK]
    exact mul_eq_zero_of_right _ (Finset.sum_eq_zero fun g _ =>
      γ.sweep_eq_zero _ fun hgx => hx (hsub x g hgx))
  · rw [hK]
    refine congrArg ((K : ℝ≥0∞) * ·) (Finset.sum_congr rfl fun g' _ => ?_)
    by_cases hx : g' • Φ.coord y ∈ γ.coord '' γ.box
    · obtain ⟨p, hp, hpx⟩ := hx
      rw [← hpx, γ.sweep_coord _ hp, γ.sweep_coord _ hp]
      have h5 : p 0 = y 0 := by
        have h6 := hpx
        rw [(hbox p hp).2, ← Φ.coord_add g' (hJ0 hy)] at h6
        refine ((Φ.toFun_eq_iff _ _ _ _ (hJ0 (hbox p hp).1) ?_).1 h6).1.trans (h0 g' y)
        exact (hJ0 hy).trans_eq (h0 g' y).symm
      refine setLIntegral_congr_fun measurableSet_Icc fun s _ => ?_
      have h6 : (p + s • (Φ.step g).ofLp) 0 = y 0 := by
        simp [hs, h5]
      have h7 : γ.point (s, p) = Φ.coord (WithLp.toLp 2 (p + s • (Φ.step g).ofLp)) :=
        Φ.globalCoord_of_one_le ((Φ.one_lt_of_mem_closure_cube h2 (subset_closure hp)).le.trans_eq
          (h5.trans h6.symm))
      rw [h7]
      exact hfh _ h6
    · rw [γ.sweep_eq_zero _ hx, γ.sweep_eq_zero _ hx]

end FurtherProofs.PropertyP
