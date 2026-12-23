/-
The scales at which discs near a building with a middle disc see its discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylinderWindow
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.BranchLevels
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.BranchParts

/-!
# Scales near a branch

A map that is near two discs on the neck between them sees them at units of length whose quotient
depends on the factor of the covectors alone.  So discs near a branch see its discs at the scales of
the maps that are joined from these discs.

## Main results

* `KnotContact.Gluing.HasNecks.tendsto_div`: units of length on a neck.
* `KnotContact.Gluing.TendstoLevels.tendsto_div_scale`: the scales of the discs of a branch.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders TendstoDisc norm_snd_sub_le relDist relDist_nonneg)

/-- Covectors near others have nearly the same length. -/
theorem tendsto_norm_div_norm {α : Type*} {l : Filter α} {x y : α → Phase}
    (hy : ∀ᶠ m in l, (y m).2 ≠ 0) (h : Tendsto (fun m => relDist (x m) (y m)) l (𝓝 0)) :
    Tendsto (fun m => ‖(x m).2‖ / ‖(y m).2‖) l (𝓝 1) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (hy.mono fun m hm => ?_) h)
  have h1 := norm_pos_iff.2 hm
  rw [Real.dist_eq, div_sub_one h1.ne', abs_div, abs_norm, div_le_iff₀ h1]
  exact (abs_norm_sub_norm_le _ _).trans (norm_snd_sub_le hm _)

/-- **Units of length on a neck.**  The points `v m` are near the outer piece at the distance `ρ m`
from the puncture and, with the covectors multiplied by `c m`, near the inner piece at the distance
`ρ' m` from the origin. -/
theorem HasNecks.tendsto_div {ι U Q : Type*} {U' Q' : ι → Type*} {P₀ : Piece U Q}
    {P : ∀ i, Piece (U' i) (Q' i)} {x : ι → ℝ} {V : ι → ℂ → Phase} {a a' : ι → ℝ} {r C ε : ℝ}
    (h : HasNecks P₀ P x V a a' r C ε) (hr : 0 < r) (hε : 0 < ε) {i : ι} {L : Set Phase} {κ : ℝ}
    (hV : IsConicMap L (V i) κ) (hκ : κ ≠ 0) {v : ℕ → Phase} {ρ ρ' c lam : ℕ → ℝ}
    (hρ : Tendsto ρ atTop (𝓝[>] 0)) (hρ' : Tendsto ρ' atTop atTop)
    (hv : Tendsto (fun m => relDist (v m) (P₀.map (x i + ρ m * Complex.I))) atTop (𝓝 0))
    (hv' : Tendsto (fun m => relDist (scaleFibre (c m) (v m)) ((P i).map (ρ' m * Complex.I))) atTop
      (𝓝 0))
    (hc : ∀ m, 0 < c m ∧ 0 < lam m ∧ (c m)⁻¹ = a i / a' i * lam m ^ κ) :
    Tendsto (fun m => ρ m / ρ' m / lam m) atTop (𝓝 1) := by
  obtain ⟨ha, ha'⟩ := h.pos i
  obtain ⟨hρ0, hρ1⟩ := tendsto_nhdsWithin_iff.1 hρ
  have hI : Complex.I ∈ upperHalf := by simp [upperHalf]
  have hW := norm_pos_iff.2 (hV.fibre_ne_zero _ hI Complex.I_ne_zero)
  set W := V i Complex.I
  have hn {b : ℝ} (hb : 0 < b) : ‖(b : ℂ) * Complex.I‖ = b := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg hb.le]
  have hI' {b : ℝ} (hb : 0 < b) : (b : ℂ) * Complex.I ∈ upperHalf := by
    simpa [upperHalf] using hb.le
  have hmul {b d : ℝ} (hb : 0 < b) :
      scaleFibre d (V i (b * Complex.I)) = scaleFibre (d * b ^ κ) W := by
    rw [hV.map_mul _ hb _ hI Complex.I_ne_zero, scaleFibre_scaleFibre]
  have hnorm {d : ℝ} (hd : 0 < d) : ‖(scaleFibre d W).2‖ = d * ‖W.2‖ := by
    rw [scaleFibre, norm_smul, Real.norm_of_nonneg hd.le]
  -- two points near a translate of the cylinder
  have key {x y : ℕ → Phase} {d : ℕ → ℝ} (hd : ∀ᶠ m in atTop, 0 < d m)
      (h1 : Tendsto (fun m => relDist (x m) (y m)) atTop (𝓝 0))
      (h2 : Tendsto (fun m => relDist (y m) (scaleFibre (d m) W)) atTop (𝓝 0)) :
      Tendsto (fun m => ‖(x m).2‖ / (d m * ‖W.2‖)) atTop (𝓝 1) := by
    have h3 : ∀ᶠ m in atTop, (scaleFibre (d m) W).2 ≠ 0 :=
      hd.mono fun m hm => smul_ne_zero hm.ne' (norm_pos_iff.1 hW)
    have h4 : ∀ᶠ m in atTop, (y m).2 ≠ 0 := by
      filter_upwards [h3, h2.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)] with m h3 h4
        using snd_ne_zero_of_relDist_le h3 h4
    have h5 := (tendsto_norm_div_norm h4 h1).mul (tendsto_norm_div_norm h3 h2)
    rw [one_mul] at h5
    refine h5.congr' ?_
    filter_upwards [hd, h4] with m hd h4
    rw [div_mul_div_cancel₀ (norm_ne_zero_iff.2 h4), hnorm hd]
  have h1 := key (hρ1.mono fun m hm => mul_pos ha (Real.rpow_pos_of_pos hm κ)) hv <| by
    have h1 : Tendsto (fun m => C * ρ m ^ ε) atTop (𝓝 0) := by
      simpa [hε.ne'] using (hρ0.rpow_const (.inr hε.le)).const_mul C
    refine squeeze_zero' (.of_forall fun m => relDist_nonneg _ _) ?_ h1
    filter_upwards [hρ1, hρ0.eventually_lt_const hr] with m hm hm'
    replace hm : 0 < ρ m := hm
    have h2 := (relDist_le_jetDist (norm_nonneg _)).trans
      (h.outer i (x i + ρ m * Complex.I) ?_ ?_ ?_)
    · rwa [add_sub_cancel_left, hn hm, hmul hm] at h2
    · simpa [upperHalf] using hm.le
    · simp [hm.ne']
    · rwa [add_sub_cancel_left, hn hm]
  have h2 := key ((hρ'.eventually_gt_atTop 0).mono fun m hm =>
      mul_pos ha' (Real.rpow_pos_of_pos hm κ)) hv' <| by
    have h1 : Tendsto (fun m => C * ρ' m ^ (-ε)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hε).comp hρ').const_mul C
    refine squeeze_zero' (.of_forall fun m => relDist_nonneg _ _) ?_ h1
    filter_upwards [hρ'.eventually_gt_atTop 0, hρ'.eventually_gt_atTop C] with m hm hm'
    have h2 := (relDist_le_jetDist (norm_nonneg _)).trans
      (h.inner i (ρ' m * Complex.I) (hI' hm) (by rwa [hn hm]))
    rwa [hn hm, hmul hm] at h2
  have h3 := (h2.div h1 one_ne_zero).rpow_const (p := κ⁻¹) (.inl (by simp))
  rw [div_one, Real.one_rpow] at h3
  refine h3.congr' ?_
  filter_upwards [hρ1, hρ'.eventually_gt_atTop 0, h1.eventually_ne one_ne_zero] with m h4 h5 h6
  replace h4 : 0 < ρ m := h4
  obtain ⟨hc, hl, hcl⟩ := hc m
  have h7 : ‖(v m).2‖ ≠ 0 := fun h => h6 (by rw [h, zero_div])
  have h8 := Real.rpow_pos_of_pos h4 κ
  have h9 := Real.rpow_pos_of_pos h5 κ
  have h10 := Real.rpow_pos_of_pos hl κ
  have h11 : c m = a' i / (a i * lam m ^ κ) := by
    rw [← inv_inj, hcl]
    field_simp
  have h12 : ‖(scaleFibre (c m) (v m)).2‖ = c m * ‖(v m).2‖ := by
    rw [scaleFibre, norm_smul, Real.norm_of_nonneg hc.le]
  have h13 : ‖(scaleFibre (c m) (v m)).2‖ / (a' i * ρ' m ^ κ * ‖W.2‖) /
      (‖(v m).2‖ / (a i * ρ m ^ κ * ‖W.2‖)) = (ρ m / ρ' m / lam m) ^ κ := by
    rw [h12, h11, Real.div_rpow (div_pos h4 h5).le hl.le, Real.div_rpow h4.le h5.le]
    field_simp
  simp only [Pi.div_apply]
  rw [h13, ← Real.rpow_mul (by positivity), mul_inv_cancel₀ hκ, Real.rpow_one]

variable {ι ν : Type} [Fintype ι] [DecidableEq ι] {k₀ k₁ n₀ n₁ : ℕ} {k' n' : ι → ℕ}
  {D₀ : MarkedDisc k₀ n₀} {D₁ : MarkedDisc k₁ n₁} {E : ∀ i, MarkedDisc (k' i) (n' i)} {p₀ : Fin k₀}
  {p : ι → Fin k₁} {σ : ℝ} {s : ℕ → ℝ} {y : ℕ → BranchIndex p₀ p k' → ℝ} {u : ℕ → ℂ → Phase}
  {x t : ℕ → ℝ} {x' t' : ℕ → ι → ℝ} {q₀ : ℕ → Fin k₀ → ℝ} {q₁ : ℕ → Fin k₁ → ℝ}
  {q' : ∀ i, ℕ → Fin (k' i) → ℝ} {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase}
  {V : Cylinders ν} {δ δ₀ : ℝ} {e₀ : Fin k₀ → ν} {e₁ : Fin k₁ → ν} {T : Target}

/-- **The scales of the discs of a branch.**  Discs near a branch see its discs at the scales of the
maps that are joined from them. -/
theorem TendstoLevels.tendsto_div_scale [Subsingleton ι]
    (h : TendstoLevels D₀ D₁ E p₀ p σ s y u x t x' t' q₀ q₁ q')
    (M : BranchMap 𝒯 L N V δ δ₀ D₀ D₁ E p₀ p e₀ e₁ σ T) (hδ₀ : 0 < δ₀) :
    Tendsto (fun m => t m / M.scale (s m)) atTop (𝓝 1) ∧
      ∀ i, Tendsto (fun m => t' m i / t m / M.scale' (s m) i) atTop (𝓝 1) := by
  obtain ⟨hκ, hV⟩ := M.isConicMap
  have hsqrt {f : ℕ → ℝ} (hf : ∀ m, 0 < f m) (hf0 : Tendsto f atTop (𝓝 0)) :
      Tendsto (fun m => √(f m)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using hf0.sqrt, .of_forall fun m => Real.sqrt_pos.2 (hf m)⟩
  have ht m := (h.pos m).1
  have ht' m i := div_pos ((h.pos m).2 i) (ht m)
  have h1 := hsqrt ht h.tendsto_unit.1
  have h2 i := hsqrt (fun m => ht' m i) (h.tendsto_unit.2 i)
  have hI (a : ℝ) {b : ℝ} (hb : 0 < b) : (a + b * Complex.I : ℂ) ∈ upperHalf ∧
      b ≤ ‖(a + b * Complex.I : ℂ)‖ := by
    have h3 := Complex.abs_im_le_norm (a + b * Complex.I : ℂ)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
      zero_add, abs_of_pos hb] at h3
    exact ⟨by simpa [upperHalf] using hb.le, h3⟩
  have hn {b : ℝ} (hb : 0 < b) : ‖(b : ℂ) * Complex.I‖ = b := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_of_nonneg hb.le]
  have hne (a a' : ℝ) {b : ℝ} (hb : 0 < b) : (a + b * Complex.I : ℂ) ≠ a' := fun h3 => by
    simpa [hb.ne'] using congrArg Complex.im h3
  have hfar {b : ℝ} (hb : 0 < b) (a : ℝ) : b ≤ ‖(b * Complex.I - a : ℂ)‖ := by
    have h3 := (hI (-a) hb).2
    rwa [Complex.ofReal_neg, neg_add_eq_sub] at h3
  have hpt {f q : ℕ → ℝ} {a : ℝ} (hf : Tendsto f atTop (𝓝[>] 0)) (hq : Tendsto q atTop (𝓝 a)) :
      Tendsto (fun m => (q m + f m * Complex.I : ℂ)) atTop (𝓝 (a : ℂ)) := by
    have h3 := ((Complex.continuous_ofReal.tendsto _).comp hq).add
      (((Complex.continuous_ofReal.tendsto _).comp (hf.mono_right nhdsWithin_le_nhds)).mul_const
        Complex.I)
    simpa using h3
  refine ⟨?_, fun i => ?_⟩
  · have h3 m := Real.sqrt_pos.2 (ht m)
    have h3' := h1.inv_tendsto_nhdsGT_zero
    have h4 := M.hasNecks.tendsto_div (i := ()) (c := fun m => Real.exp (σ * s m))
      (v := fun m => u m (x m + √(t m) * Complex.I)) (lam := fun m => M.scale (s m))
      M.radius_pos.1 hδ₀ hV (right_ne_zero_of_mul hκ.ne') h1 h3' ?_ ?_
      fun m => ⟨Real.exp_pos _, (M.scale_pos _).1, by rw [← Real.exp_neg, M.exp_eq]⟩
    · refine h4.congr fun m => ?_
      simp only [Pi.inv_apply, div_inv_eq_mul, Real.mul_self_sqrt (ht m).le]
    · refine ((h.first 1 le_rfl).tendsto_relDist_point le_rfl (i := p₀)
        (hpt h1 (((h.first 1 le_rfl).tendsto_point p₀).congr fun m => (h.joint m).1))
        (.of_forall fun m => ⟨(hI _ (h3 m)).1, fun j => hne _ _ (h3 m), ?_⟩)).congr fun m => ?_
      · rw [add_sub_cancel_left, hn (h3 m), one_mul]
      · rw [(h.joint m).1, add_sub_cancel_left, add_comm (_ * Complex.I) (D₀.point p₀ : ℂ)]
        rfl
    · refine ((h.middle 1 le_rfl).tendsto_relDist le_rfl
        (z := fun m => ((√(t m))⁻¹ : ℝ) * Complex.I) (fun i => ⟨1, one_pos, ?_⟩) ?_).congr
          fun m => ?_
      · exact (h3'.eventually_ge_atTop 1).mono fun m hm => hm.trans (hfar (inv_pos.2 (h3 m)) _)
      · filter_upwards [h3'.eventually_ge_atTop 1, eventually_all.2 fun i =>
          ((h2 i).mono_right nhdsWithin_le_nhds).eventually_le_const one_pos] with m hm hm'
        refine ⟨by simpa using (hI 0 (inv_pos.2 (h3 m))).1, fun j h5 => ?_, ?_, fun i => ?_⟩
        · have h5 := congrArg Complex.im h5
          simp [(ht m).ne', (h3 m).ne'] at h5
        · rw [hn (inv_pos.2 (h3 m)), mul_inv_cancel₀ (h3 m).ne']
        · rw [one_mul]
          exact (hm' i).trans (hm.trans (hfar (inv_pos.2 (h3 m)) _))
      · have h5 : t m * (√(t m))⁻¹ = √(t m) := by
          rw [← div_eq_mul_inv, Real.div_sqrt]
        rw [← mul_assoc, ← Complex.ofReal_mul, h5]
        rfl
  · have h3 m := Real.sqrt_pos.2 (ht' m i)
    have h3' := (h2 i).inv_tendsto_nhdsGT_zero
    obtain ⟨hκ, hV⟩ := M.isConicMap_middle i
    have hq := (h.middle 1 le_rfl).tendsto_point (p i)
    have h4 := M.hasNecks_middle.tendsto_div (i := i) (c := fun m => Real.exp (-(σ * s m)))
      (v := fun m => scaleFibre (Real.exp (σ * s m))
        (u m (x m + t m * (q₁ m (p i) + √(t' m i / t m) * Complex.I))))
      (lam := fun m => M.scale' (s m) i)
      M.radius_pos.1 hδ₀ hV (right_ne_zero_of_mul hκ.ne) (h2 i) h3' ?_ ?_
      fun m => ⟨Real.exp_pos _, (M.scale_pos _).2 i, by
        rw [← Real.exp_neg, neg_neg, M.exp_eq_middle]⟩
    · refine h4.congr fun m => ?_
      simp only [Pi.inv_apply, div_inv_eq_mul, Real.mul_self_sqrt (ht' m i).le]
    · refine ((h.middle 1 le_rfl).tendsto_relDist_point le_rfl (i := p i) (hpt (h2 i) hq)
        ?_).congr fun m => ?_
      · have h5 : Tendsto (fun m => √(t m) * ‖(q₁ m (p i) + √(t' m i / t m) * Complex.I : ℂ)‖) atTop
            (𝓝 0) := by
          simpa using (h1.mono_right nhdsWithin_le_nhds).mul (hpt (h2 i) hq).norm
        filter_upwards [h5.eventually_le_const one_pos] with m hm
        refine ⟨(hI _ (h3 m)).1, fun j h6 => ?_, hm, fun j => ?_⟩
        · have h6 := congrArg Complex.im h6
          simp [(ht m).ne', (h3 m).ne'] at h6
        · rw [Subsingleton.elim j i, add_sub_cancel_left, hn (h3 m), one_mul]
      · rw [add_sub_cancel_left, add_comm (_ * Complex.I) (D₁.point (p i) : ℂ)]
        rfl
    · refine ((h.last 1 le_rfl i).tendsto_relDist le_rfl
        (z := fun m => ((√(t' m i / t m))⁻¹ : ℝ) * Complex.I) (fun i => ⟨1, one_pos, ?_⟩)
          (.of_forall fun m => ⟨?_, fun j h5 => ?_, ?_⟩)).congr fun m => ?_
      · exact (h3'.eventually_ge_atTop 1).mono fun m hm => hm.trans (hfar (inv_pos.2 (h3 m)) _)
      · simpa using (hI 0 (inv_pos.2 (h3 m))).1
      · have h5 := congrArg Complex.im h5
        simp [((h.pos m).2 i).ne', (h3 m).ne'] at h5
      · rw [hn (inv_pos.2 (h3 m)), mul_inv_cancel₀ (h3 m).ne']
      · have h5 : t' m i * (√(t' m i / t m))⁻¹ = t m * √(t' m i / t m) := by
          rw [← div_eq_mul_inv, div_eq_iff (h3 m).ne', mul_assoc, Real.mul_self_sqrt (ht' m i).le,
            mul_div_cancel₀ _ (ht m).ne']
        rw [scaleFibre_scaleFibre, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ← (h.joint m).2 i,
          ← mul_assoc, ← Complex.ofReal_mul, h5]
        rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc, add_assoc,
          ← mul_add]
        simp only [scaleFibre, one_smul]
        rfl

end KnotContact.Gluing

end
