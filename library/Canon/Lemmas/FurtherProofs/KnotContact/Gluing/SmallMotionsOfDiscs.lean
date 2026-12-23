/-
Discs that converge on compact sets are near their limit after small motions.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.AllPoints
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.BoundedDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.CurveEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MarkedDisc
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MotionFamilies.Fields
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Neck

/-!
# Near discs after a small motion

Discs with given ends that converge on compact sets of the open half plane converge at all points.
Small motions of the half plane carry the punctures of the limit to theirs; with suitable dilations
about the punctures and near infinity the discs have the limits of their limit at the ends.

## Main results

* `KnotContact.Gluing.MarkedDisc.exists_motion`: the motions.
-/

open Set Filter Topology Bornology Asymptotics

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsSetting IsEndDisc TendstoTarget relDist)

section Motions

variable {k : ℕ} {x a : Fin k → ℝ} {ρ d' : ℝ} {d : Fin k → ℝ} {z : ℂ}

/-- The parameters of the motion that carries the points `x i` to `a i`, with the dilations `d i`
about them and `d'` near infinity. -/
def motionTo (x : Fin k → ℝ) (ρ : ℝ) (a d : Fin k → ℝ) (d' : ℝ) : Fin k × Fin 2 ⊕ Unit → ℝ :=
  Sum.elim (fun j => if j.2 = 0 then (a j.1 - x j.1) / ρ else d j.1 - 1) fun _ => d' - 1

theorem map_motionTo (hρ : 0 < ρ) (hx : ∀ i j, i ≠ j → 4 * ρ < |x i - x j|)
    (hxR : ∀ i, |x i| + 2 * ρ < ρ⁻¹) (i : Fin k) (hz : ‖z - x i‖ ≤ ρ) :
    (discMotion x ρ ρ⁻¹).map (motionTo x ρ a d d') z = a i + d i * (z - x i) := by
  have h1 : ‖z - (0 : ℝ)‖ ≤ ρ⁻¹ := by
    have h2 := norm_add_le (z - x i) (x i)
    rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h2
    rw [Complex.ofReal_zero, sub_zero]
    linarith [hxR i]
  rw [discMotion_map_eq, endMotion_map_eq hρ hx _ hz, bump_eq_one (inv_pos.2 hρ) h1]
  have h2 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  simp only [motionTo, Sum.elim_inl, Sum.elim_inr, if_pos, one_ne_zero, if_false]
  push_cast
  field_simp
  ring

theorem map_motionTo_top (hρ : 0 < ρ) (hxR : ∀ i, |x i| + 2 * ρ < ρ⁻¹) (hz : 2 * ρ⁻¹ ≤ ‖z‖) :
    (discMotion x ρ ρ⁻¹).map (motionTo x ρ a d d') z = d' * z := by
  have h1 (i : Fin k) : 2 * ρ ≤ ‖z - x i‖ := by
    have h2 := norm_sub_norm_le z (x i)
    rw [Complex.norm_real, Real.norm_eq_abs] at h2
    have := inv_pos.2 hρ
    linarith [hxR i]
  rw [discMotion_map_eq, endMotion_map_of_le hρ _ h1,
    bump_eq_zero (inv_pos.2 hρ) (by simpa using hz)]
  simp only [motionTo, Sum.elim_inr]
  push_cast
  ring

end Motions

variable {𝒯 : Set Target} {L : Set Phase} {ι : Type*} {R : ℝ} {V : Cylinders ι}

/-- **Near discs after a small motion.**  Let discs with given ends, for converging targets,
converge on compact sets of the open half plane.  After small motions of the ends they are near the
limit at all points and have its limits at the ends. -/
theorem MarkedDisc.exists_motion (h : IsSetting 𝒯 L R V) {δ₀ : ℝ}
    (hV : HasRate 𝒯 L R V δ₀) {k n : ℕ} {D : MarkedDisc k n} (hT : D.target ∈ 𝒯) (hD : D.IsSpread)
    (hmono : StrictMono D.point) {c : ι} {e : Fin k → ι}
    (hdisc : IsEndDisc D.target L R V D.point c e D.map) {T : ℕ → Target} (hTn : ∀ m, T m ∈ 𝒯)
    (hlim : TendstoTarget T D.target) {a : ℕ → Fin k → ℝ} (ha : ∀ m, StrictMono (a m))
    {w : ℕ → ℂ → Phase} (hw : ∀ m, IsEndDisc (T m) L R V (a m) c e (w m))
    (hconv : TendstoLocallyUniformlyOn w D.map atTop {z | 0 < z.im}) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m in atTop, ∃ q : Fin k × Fin 2 ⊕ Unit → ℝ, let φ := D.closedPiece.motion.map q
      ‖q‖ ≤ η ∧ (∀ i, φ (D.point i) = a m i) ∧
      (∀ z ∈ upperHalf \ D.marks, relDist (w m (φ z)) (D.map z) ≤ η) ∧
      (∀ i, (fun z => jetDist ‖z - D.point i‖ D.map (fun y => w m (φ y)) z)
        =O[𝓝[upperHalf \ D.marks] (D.point i : ℂ)] fun z => ‖z - D.point i‖ ^ δ₀) ∧
      (fun z => jetDist ‖z‖ D.map (fun y => w m (φ y)) z) =O[cobounded ℂ ⊓ 𝓟 upperHalf]
        fun z => ‖z‖ ^ (-δ₀) := by
  have hρ := hD.radius_pos
  have hlim' := h.tendstoDisc (fun m => ⟨hTn m, hw m⟩) ⟨hT, hdisc⟩ hlim
    (fun m i j hij => ha m (hmono.lt_iff_lt.1 hij)) hconv
  -- the dilations at the ends
  choose d hd hrate using fun i => hlim'.exists_rate h hV i (i := e i) (.of_forall fun m => by
    have h1 : ∀ᶠ z : ℂ in 𝓝[upperHalf \ {(a m i : ℂ)}] (a m i : ℂ), ∀ j, j ≠ i → z ≠ a m j :=
      eventually_all.2 fun j => by
        by_cases hj : j = i
        · exact .of_forall fun _ h => absurd hj h
        · exact mem_nhdsWithin_of_mem_nhds ((eventually_ne_nhds (by
            exact_mod_cast (ha m).injective.ne (Ne.symm hj))).mono fun z hz _ => hz)
    filter_upwards [h1, self_mem_nhdsWithin] with z hz hz'
    exact ⟨hz'.1, fun j hj => if hij : j = i then hz'.2 (hij ▸ hj) else hz j hij hj⟩)
      (fun m => (hw m).hasCylinderAt (hTn m) i) (hdisc.hasCylinderAt hT i)
  obtain ⟨d', hd', hrate'⟩ := hlim'.exists_rate_top h hV (i := c) (.of_forall fun m => by
    filter_upwards [mem_inf_of_right (mem_principal_self upperHalf), mem_inf_of_left
      (eventually_all.2 fun j => eventually_ne_cobounded (a m j : ℂ))] with z hz hz'
    exact ⟨hz, hz'⟩) (fun m => (hw m).hasCylinderAtTop (hTn m)) (hdisc.hasCylinderAtTop hT)
  -- the motions
  set q : ℕ → Fin k × Fin 2 ⊕ Unit → ℝ := fun m =>
    motionTo D.point D.radius (a m) (fun i => d i m) (d' m)
  have hq : Tendsto q atTop (𝓝 0) := by
    refine tendsto_pi_nhds.2 (Sum.rec (fun j => ?_) fun _ => ?_)
    · have h1 := ((hlim'.tendsto_point j.1).sub_const (D.point j.1)).div_const D.radius
      have h2 := (hd j.1).sub_const 1
      rw [sub_self, zero_div] at h1
      rw [sub_self] at h2
      by_cases hj : j.2 = 0
      · simpa [q, motionTo, hj] using h1
      · simpa [q, motionTo, hj] using h2
    · simpa [q, motionTo] using hd'.sub_const 1
  obtain ⟨l, hl, hφl⟩ := exists_norm_discMotion_le (x := D.point) hρ (inv_pos.2 hρ)
  set φ : ℕ → ℂ → ℂ := fun m => (discMotion D.point D.radius D.radius⁻¹).map (q m)
  have hφe (m : ℕ) (i : Fin k) {z : ℂ} (hz : ‖z - D.point i‖ ≤ D.radius) :
      φ m z = a m i + d i m * (z - D.point i) := map_motionTo hρ hD.apart hD.abs_lt i hz
  have hφp (m : ℕ) (i : Fin k) : φ m (D.point i) = a m i := by
    simpa using hφe m i (z := D.point i) (by simpa using hρ.le)
  set θ : ℕ → ℝ := fun m => l * ‖q m‖ + 2 * D.radius * ∑ j, |q m (.inl j)|
  have hθ : Tendsto θ atTop (𝓝 0) := by
    have h1 := (hq.norm.const_mul l).add ((tendsto_finsetSum Finset.univ fun j _ =>
      (tendsto_pi_nhds.1 hq (.inl j)).abs).const_mul (2 * D.radius))
    simpa using h1
  have hφθ (m : ℕ) (z w : ℂ) : ‖φ m z - φ m w - (z - w)‖ ≤ θ m * ‖z - w‖ :=
    (hφl (q m) z w).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (norm_nonneg _))
  have hφ0 (m : ℕ) : ‖φ m 0‖ ≤ θ m := by
    have h1 := norm_endMotion_map_sub_le (x := D.point) hρ (fun j => q m (.inl j)) 0
    rw [sub_zero] at h1
    have h2 : φ m 0 = (endMotion D.point D.radius).map (fun j => q m (.inl j)) 0 := by
      simp only [φ, discMotion_map_eq, mul_zero, add_zero]
    rw [h2]
    exact h1.trans (le_add_of_nonneg_left (by positivity))
  obtain ⟨C, hC⟩ := hdisc.exists_isBoundedMap h hT
  have hX : ∀ x ∈ D.marks, x.im < 0 ∨ ∃ i, x = D.point i := fun x hx => by
    obtain rfl | hx := Finset.mem_insert.1 hx
    · simp
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact .inr ⟨i, rfl⟩
  filter_upwards [hlim'.eventually_relDist_le hdisc.1 (fun m z hz => hz.1)
    (Finset.insert_nonempty _ _) hX hC hθ hφθ hφ0 hφp hη, hθ.eventually_le_const one_half_pos,
    hq.norm.eventually_le_const (norm_zero.trans_lt hη)] with m h1 h2 h3
  have hbij : BijOn (φ m) upperHalf upperHalf := by
    have h4 := bijOn_add_upperHalf (g := fun z => φ m z - z) (fun z w => ?_) fun s => ?_
    · simpa using h4
    · rw [show φ m z - z - (φ m w - w) = φ m z - φ m w - (z - w) by ring]
      exact (hφθ m z w).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    · change (s + ∑ j, q m j • _ - s : ℂ).im = 0
      rw [add_sub_cancel_left, Complex.im_sum]
      refine Finset.sum_eq_zero (Sum.rec (fun j _ => ?_) fun _ _ => ?_) <;> simp [im_endField]
  have hmem (i : Fin k) : (D.point i : ℂ) ∈ D.marks :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  refine ⟨q m, h3, hφp m, fun z hz => h1 z hz ⟨hbij.mapsTo hz.1, fun i hi => hz.2 ?_⟩,
    fun i => ?_, ?_⟩
  · rw [hbij.injOn hz.1 (by simp [upperHalf]) (hi.trans (hφp m i).symm)]
    exact hmem i
  · refine IsBigO.mono ?_ (nhdsWithin_mono _ (sdiff_subset_sdiff_right
      (singleton_subset_iff.2 (Finset.mem_coe.2 (hmem i)))))
    refine (hrate i m).2.congr' ?_ .rfl
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (D.point i : ℂ) hρ)] with z hz hz'
    refine jetDist_congr hz.1 (eventually_of_mem (mem_nhdsWithin_of_mem_nhds
      (Metric.isOpen_ball.mem_nhds hz')) fun y hy => ?_) .rfl
    exact congrArg (w m) (hφe m i (mem_ball_iff_norm.1 hy).le).symm
  · refine (hrate' m).2.congr' ?_ .rfl
    filter_upwards [mem_inf_of_right (mem_principal_self upperHalf), mem_inf_of_left
      (eventually_cobounded_le_norm (2 * D.radius⁻¹ + 1))] with z hz hz'
    refine jetDist_congr hz (eventually_of_mem (mem_nhdsWithin_of_mem_nhds
      (continuous_norm.continuousAt.eventually_const_le (by linarith : 2 * D.radius⁻¹ < ‖z‖)))
        fun y hy => ?_) .rfl
    exact congrArg (w m) (map_motionTo_top hρ hD.abs_lt hy).symm

end KnotContact.Gluing

end
