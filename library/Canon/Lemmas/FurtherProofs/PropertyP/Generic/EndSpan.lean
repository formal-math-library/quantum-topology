/-
The holonomies along the translations of a torus end span the imaginary quaternions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.EndDecay
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.EndGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.Anticommutator
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.EndPaths
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PathHolonomy

/-!
# Holonomies on torus ends

The group of the twist acts on a torus end by translations.  If the twist has no invariants there
are three of them with anticommuting quaternions.  Where the curvature of a connection is small the
holonomies along them nearly anticommute, so their imaginary parts are linearly independent.

## Main results

* `FurtherProofs.PropertyP.IsTorusTime.exists_linearIndependent_holonomy`: anti-self-dual
  connections of small energy near a time.
* `FurtherProofs.PropertyP.IsTorusTime.exists_forall_linearIndependent_holonomy`: connections of
  finite energy at late times.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Metric Manifold MeasureTheory Gauge.CurvatureEstimates

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]}

namespace TorusEnd

variable (Φ : TorusEnd e G) [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  {he : IsLocalFrameOn I E ∞ e univ} {A : Fin 4 → M → ℍ[ℝ]} {g : G} {t : ℝ}

/-- A form along the segments. -/
theorem along_segments (ht : 2 ≤ t) (hg : Φ.step g ≠ 0) {p : Fin 4 → ℝ} (hp : 1 < p 0) (s : ℝ) :
    (Φ.segments ht hg).along A (s, p) =
      along (Φ.step g) (Φ.form he A) (WithLp.toLp 2 p + s • Φ.step g) := by
  have h0 : Φ.step g 0 = 0 := torusPoint_apply_zero _
  have h1 : (WithLp.toLp 2 p + s • Φ.step g : Space 4) 0 = p 0 := by
    show p 0 + s * Φ.step g 0 = p 0
    rw [h0, mul_zero, add_zero]
  have h2 : 1 < (p + s • (Φ.step g).ofLp) 0 := hp.trans_eq h1.symm
  have h3 : deriv (fun s : ℝ => s • (Φ.step g).ofLp) s = (Φ.step g).ofLp := by
    have h : HasDerivAt (fun s : ℝ => s • (Φ.step g).ofLp) ((1 : ℝ) • (Φ.step g).ofLp) s :=
      (hasDerivAt_id s).smul_const _
    rw [h.deriv, one_smul]
  have h4 : (Φ.segments ht hg).point (s, p) = Φ.coord (WithLp.toLp 2 p + s • Φ.step g) :=
    Φ.globalCoord_of_one_le h2.le
  have h5 : ∀ j, (Φ.segments ht hg).velocity j (s, p) =
      ∑ i, Φ.step g i * Φ.turn (torusCoord Φ.length (WithLp.toLp 2 p + s • Φ.step g)).2 i j :=
    fun j => Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·) (congrFun h3 i) rfl
  have h6 : 0 < (WithLp.toLp 2 p + s • Φ.step g : Space 4) 0 := (one_pos.trans hp).trans_eq h1.symm
  simp only [PathFamily.along, h4, h5, along, Φ.form_apply (he := he) (A := A) h6, Finset.sum_smul,
    Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

variable [BoundarylessManifold I M]

/-- **The holonomies along the segments.** -/
theorem exists_isHolonomy_segments (ht : IsTwist e q) (hA : IsConnection I q A)
    (hg : Φ.step g ≠ 0) : ∃ c, IsHolonomy (Ioi 1) (Φ.form he A) (Φ.step g) (q g) c ∧
      ∀ {t : ℝ} (h2 : 2 ≤ t), ∀ p ∈ Φ.cube t,
        (Φ.segments h2 hg).holonomy q A p = c (WithLp.toLp 2 p) := by
  have hJ : Ioi (1 : ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  have hJo : IsOpen (Ioi (1 : ℝ)) := isOpen_Ioi
  have htr : IsTwistedTranslation (Ioi 1) (Φ.form he A) (Φ.step g) (q g) :=
    Φ.isTwistedTranslation_form ht hA hJ g
  have hsm : ∀ i, ContDiffOn ℝ ∞ (Φ.form he A i) (slab (Ioi 1)) := fun i =>
    (Φ.contDiffOn_form (fun i => (hA i).1) i).mono fun _ hy => hJ hy
  have hre : ∀ i y, (Φ.form he A i y).re = 0 := fun i y => Φ.re_form (fun i => (hA i).2.1) i y
  obtain ⟨u, hu, hu1, hd⟩ := exists_axialGauge hJo hsm (fun i y _ => hre i y) htr.apply_zero hg
  refine ⟨_, htr.isHolonomy hJo hsm hu hu1 hd, fun {t} h2 p hp => ?_⟩
  have hp1 : 1 < p 0 := Φ.one_lt_of_mem_closure_cube h2 (subset_closure hp)
  set x : Space 4 := WithLp.toLp 2 p
  have hx : ∀ s : ℝ, x + s • Φ.step g ∈ slab (Ioi 1) := fun s =>
    add_smul_mem_slab htr.apply_zero hp1 s
  have hb := (Φ.segments h2 hg).isImaginaryFamily_along (fun j => (hA j).1) fun j => (hA j).2.1
  have h3 := (hb.path p).eq_transport_mul (u := fun s => u (x + s • Φ.step g)) (fun s => by
    have h4 : HasDerivAt (fun s : ℝ => x + s • Φ.step g) (Φ.step g) s := by
      simpa using ((hasDerivAt_id s).smul_const (Φ.step g)).const_add x
    refine ((differentiableAt_of_contDiffOn (isOpen_slab hJo) hu
      (hx s)).hasFDerivAt.comp_hasDerivAt s h4).congr_deriv ?_
    rw [hd _ (hx s)]
    exact congrArg (fun z => -(z * _)) (Φ.along_segments h2 hg hp1 s).symm) 1
  simp only [one_smul, zero_smul, add_zero] at h3
  have h4 := (Unitary.mem_iff.1 (mem_unitary_of_norm (hu1 x hp1))).2
  rw [h3, ← mul_assoc, mul_assoc _ (u x), h4, mul_one, ← star_eq_inv_of_norm (ht.norm_eq_one g)]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] in
include Φ in
/-- A twist without invariants has three quaternions which anticommute. -/
theorem exists_three_anticommute (ht : IsTwist e q) (hq : HasNoInvariants q) :
    ∃ g : Fin 3 → G, ∀ i j, i ≠ j → q (g i) * q (g j) = -(q (g j) * q (g i)) := by
  obtain ⟨a, b, hab⟩ := Φ.exists_anticommute ht hq
  exact ⟨_, ht.anticommute hab⟩

/-- **The holonomies along anticommuting translations** nearly anticommute. -/
theorem norm_anticommutator_segments_le (ht : IsTwist e q) (hA : IsConnection I q A) {g g' : G}
    (hgg' : q g * q g' = -(q g' * q g)) (hg : Φ.step g ≠ 0) (hg' : Φ.step g' ≠ 0) {L m : ℝ}
    (hL : ∑ i, |Φ.step g i| ≤ L) (hL' : ∑ i, |Φ.step g' i| ≤ L) (hm : 0 ≤ m) (h2 : 2 ≤ t)
    {p : Fin 4 → ℝ} (hp : p ∈ Φ.cube t)
    (hF : ∀ y : Space 4, y 0 = p 0 → ∀ i j, ‖curv quaternionBracket (Φ.form he A) i j y‖ ≤ m) :
    ‖(Φ.segments h2 hg).holonomy q A p * (Φ.segments h2 hg').holonomy q A p +
      (Φ.segments h2 hg').holonomy q A p * (Φ.segments h2 hg).holonomy q A p‖ ≤ L * (L * m) := by
  obtain ⟨c, hc, hcp⟩ := Φ.exists_isHolonomy_segments (he := he) ht hA hg
  obtain ⟨c', hc', hcp'⟩ := Φ.exists_isHolonomy_segments (he := he) ht hA hg'
  rw [hcp h2 p hp, hcp' h2 p hp]
  exact (Φ.isTwistedPair_form (he := he) (J := Ioi 1) ht hA (Ioi_subset_Ioi zero_le_one)
    hgg').norm_anticommutator_le (c := ![c, c']) (Fin.forall_fin_two.2 ⟨hc, hc'⟩)
      (Fin.forall_fin_two.2 ⟨hL, hL'⟩) hm (x := WithLp.toLp 2 p)
      (Φ.one_lt_of_mem_closure_cube h2 (subset_closure hp)) hF

end TorusEnd

namespace IsTorusTime

variable {κ : Type*} {τ : M → ℝ} {Φ : κ → TorusEnd e G}

/-- **The segments run in the slices.** -/
theorem apply_point_segments (h : IsTorusTime τ Φ) (k : κ) {t : ℝ} (h2 : 2 ≤ t) {g : G}
    (hg : (Φ k).step g ≠ 0) {p : Fin 4 → ℝ} (hp : p ∈ (Φ k).cube t) (s : ℝ) :
    τ (((Φ k).segments h2 hg).point (s, p)) = p 0 := by
  have h0 : (Φ k).step g 0 = 0 := torusPoint_apply_zero _
  have h1 := (Φ k).one_lt_of_mem_closure_cube h2 (subset_closure hp)
  have h3 : (p + s • ((Φ k).step g).ofLp) 0 = p 0 := by
    show p 0 + s * (Φ k).step g 0 = p 0
    rw [h0, mul_zero, add_zero]
  have h4 := (Φ k).globalCoord_of_one_le (h1.le.trans_eq h3.symm)
  refine (congrArg τ h4).trans ((h.apply_coord k ?_).trans h3)
  exact (one_pos.trans h1).trans_eq h3.symm

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [Finite κ]

/-- **The holonomies span.**  On a torus end there are three translations such that the imaginary
parts of the holonomies along them of every anti-self-dual connection with small energy near the
time `t` are linearly independent at this time. -/
theorem exists_linearIndependent_holonomy (h : IsTorusTime τ Φ) (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) (hq : HasNoInvariants q) (k : κ) :
    ∃ (g : Fin 3 → G) (hg : ∀ j, (Φ k).step (g j) ≠ 0), ∃ ε > 0, ∀ (A : Fin 4 → M → ℍ[ℝ]) (t : ℝ)
      (h2 : 2 ≤ t), IsConnection I q A → 5 < t →
      (∀ x, τ x ∈ Icc (t - 5) (t + 5) → ∀ i, selfDualCurvature he A i x = 0) →
      (∀ s ∈ Icc (t - 3) (t + 3), ∫ x in {x | τ x ∈ Icc (s - 1) (s + 1)},
        energyDensity he A x ∂frameVolume e ≤ ε) →
      ∀ p ∈ (Φ k).cube t,
        LinearIndependent ℝ fun j => (((Φ k).segments h2 (hg j)).holonomy q A p).im := by
  obtain ⟨g, hg⟩ := (Φ k).exists_three_anticommute ht hq
  have hg0 : ∀ j, (Φ k).step (g j) ≠ 0 := fun j =>
    (Φ k).step_ne_zero ht (hg j (j + 1) (by fin_cases j <;> decide))
  set L : ℝ := ∑ j, ∑ i, |(Φ k).step (g j) i| with hL
  have hLj : ∀ j, ∑ i, |(Φ k).step (g j) i| ≤ L := fun j =>
    Finset.single_le_sum (f := fun j => ∑ i, |(Φ k).step (g j) i|)
      (fun j _ => Finset.sum_nonneg fun i _ => abs_nonneg _) (Finset.mem_univ j)
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => abs_nonneg _
  set δ : ℝ := (4 * (L ^ 2 + 1))⁻¹ with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨ε, hε, _, _, _, hε'⟩ := h.exists_energyDensity_coord_le he ht hq hδ0 k
  refine ⟨g, hg0, ε, hε, fun A t h2 hA h5 hsd hen p hp => ?_⟩
  have hp1 : 1 < p 0 := (Φ k).one_lt_of_mem_closure_cube h2 (subset_closure hp)
  have hpt : p 0 ∈ Icc (t - 1) (t + 1) := by
    have h3 := (dist_le_pi_dist p _ 0).trans_lt (mem_ball.1 hp)
    rw [Pi.single_eq_same, Real.dist_eq, abs_lt] at h3
    have h4 := (Φ k).two_mul_radius_le_one
    constructor <;> linarith [h3.1, h3.2]
  have hF : ∀ y : Space 4, y 0 = p 0 → ∀ i j,
      ‖curv quaternionBracket ((Φ k).form he A) i j y‖ ≤ 2 * δ := fun y hy =>
    (Φ k).norm_curv_form_le hA (by rw [hy]; linarith) (hε' A (t - 1) (t + 1) hA (by linarith)
      (fun x hx => hsd x (by constructor <;> linarith [hx.1, hx.2])) (fun s hs => hen s (by
        constructor <;> linarith [hs.1, hs.2])) y (hy ▸ hpt)).1
  refine linearIndependent_im_of_anticommutator (c := fun j =>
    ((Φ k).segments h2 (hg0 j)).holonomy q A p) (fun j => ?_) fun i j hij => ?_
  · exact PathFamily.norm_holonomy (ht.norm_eq_one _) hA p
  · refine ((Φ k).norm_anticommutator_segments_le ht hA (hg i j hij) (hg0 i) (hg0 j) (hLj i) (hLj j)
      (by positivity) h2 hp hF).trans ?_
    have h4 : L ^ 2 * (4 * (L ^ 2 + 1))⁻¹ ≤ 1 / 4 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    rw [← hδ] at h4
    linarith

/-- **The holonomies of a connection of finite energy** which is anti-self-dual on the ends span at
all late times. -/
theorem exists_forall_linearIndependent_holonomy (h : IsTorusTime τ Φ)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (hq : HasNoInvariants q) (k : κ) :
    ∃ (g : Fin 3 → G) (hg : ∀ j, (Φ k).step (g j) ≠ 0), ∀ A : Fin 4 → M → ℍ[ℝ],
      IsConnection I q A → Integrable (energyDensity he A) (frameVolume e) → ∀ T : ℝ,
      (∀ x, T ≤ τ x → ∀ i, selfDualCurvature he A i x = 0) → ∃ t₀, ∀ (t : ℝ) (h2 : 2 ≤ t), t₀ ≤ t →
        ∀ p ∈ (Φ k).cube t,
          LinearIndependent ℝ fun j => (((Φ k).segments h2 (hg j)).holonomy q A p).im := by
  obtain ⟨g, hg, ε, hε, h1⟩ := h.exists_linearIndependent_holonomy he ht hq k
  refine ⟨g, hg, fun A hA hE T hT => ?_⟩
  have hm : ∀ s : ℝ, MeasurableSet {x | s ≤ τ x} := fun s =>
    (isClosed_Ici.preimage h.contMDiff.continuous).measurableSet
  have h3 := tendsto_setIntegral_of_antitone (f := energyDensity he A) (μ := frameVolume e) hm
    (fun s s' hs x hx => hs.trans hx) ⟨0, hE.integrableOn⟩
  have h4 : ⋂ s : ℝ, {x | s ≤ τ x} = ∅ := eq_empty_of_forall_notMem fun x hx =>
    not_le.2 (lt_add_one (τ x)) (mem_iInter.1 hx (τ x + 1))
  rw [h4, Measure.restrict_empty, integral_zero_measure] at h3
  obtain ⟨s₀, hs₀⟩ := (h3.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  refine ⟨max (max 6 (T + 5)) (s₀ + 4), fun t h2 ht₀ p hp => ?_⟩
  have h5 := (le_max_left _ _).trans ((le_max_left _ _).trans ht₀)
  have h6 := (le_max_right _ _).trans ((le_max_left _ _).trans ht₀)
  have h7 := (le_max_right _ _).trans ht₀
  refine h1 A t h2 hA (by linarith) (fun x hx => hT x (by linarith [hx.1])) (fun s hs => ?_) p hp
  refine le_trans (setIntegral_mono_set hE.integrableOn (ae_of_all _ fun x =>
    energyDensity_nonneg he A x) (ae_of_all _ fun x hx => ?_)) (hs₀ s₀ le_rfl).le
  show s₀ ≤ τ x
  have h8 : τ x ∈ Icc (s - 1) (s + 1) := hx
  linarith [h8.1, hs.1]

end IsTorusTime

end FurtherProofs.PropertyP
