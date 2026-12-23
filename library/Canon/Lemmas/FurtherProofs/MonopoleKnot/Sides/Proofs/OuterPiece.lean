/-
The part of an opened closure outside the sutured manifold is taut.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.OuterSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.Shell
import Canon.Lemmas.FurtherProofs.PropertyP.Flipped.Proofs.PlanarSlab
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.TautPieces
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The outer children of an opened closure

A closure that is cut open along its surface is cut again along annuli.  What lies outside of them
is the product of the planar auxiliary surface and an interval, with three parallel sutures on each
annulus.  So it is taut.

## Main results

* `MonopoleKnot.Sides.IsOpened.exists_isThickPlanar`
* `MonopoleKnot.Sides.IsOpened.passesOver_outer`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff Real
open Sutured (SuturedManifold)
open Canon.Sutured (Piece)
open GaugeAnalysis.Closure

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

open PropertyP

section Angles

variable {a r : ℝ}

/-- The denominator of the map to the circle. -/
private theorem denom_pos (ha : 0 < a) (θ : ℝ) :
    0 < a ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2 := by
  rcases (sq_nonneg (Real.sin θ)).eq_or_lt with h | h
  · rw [← h, Real.cos_sq', ← h]
    positivity
  · positivity

/-- The real part grows with the square of the cosine. -/
private theorem re_wind_lt (ha : 0 < a) {θ θ' : ℝ} (h : Real.cos θ' ^ 2 < Real.cos θ ^ 2) :
    (wind a θ').re < (wind a θ).re := by
  have h1 := mul_pos (pow_pos ha 2) (sub_pos.2 h)
  rw [re_wind, re_wind, div_lt_div_iff₀ (denom_pos ha θ') (denom_pos ha θ), Real.sin_sq,
    Real.sin_sq]
  linarith

/-- The real part is continuous. -/
private theorem continuous_re_wind (ha : 0 < a) : Continuous fun θ => (wind a θ).re := by
  simp only [re_wind]
  exact (by fun_prop : Continuous fun θ => a ^ 2 * Real.cos θ ^ 2 - Real.sin θ ^ 2).div
    (by fun_prop) fun θ => (denom_pos ha θ).ne'

/-- The height grows up to the middle. -/
private theorem strictMonoOn_height (ha : 0 < a) :
    StrictMonoOn (fun θ => Real.cos r - (wind a θ).re) (Icc 0 (π / 2)) := fun θ hθ θ' hθ' h => by
  refine sub_lt_sub_left (re_wind_lt ha (pow_lt_pow_left₀ ?_ ?_ two_ne_zero)) _
  · exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two hθ.1 hθ'.2 h
  · exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ'.1, Real.pi_pos], hθ'.2⟩

/-- Up to the middle the imaginary part is not positive. -/
private theorem im_wind_nonpos (ha : 0 < a) {θ : ℝ} (hθ : θ ∈ Ioc 0 (π / 2)) :
    (wind a θ).im ≤ 0 ∧ (θ < π / 2 → (wind a θ).im < 0) := by
  have h1 := Real.sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans_lt (half_lt_self Real.pi_pos))
  rw [im_wind, neg_div, neg_nonpos, neg_lt_zero]
  refine ⟨?_, fun h => ?_⟩
  · have h2 := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    positivity
  · have h2 := Real.cos_pos_of_mem_Ioo ⟨neg_lt.2 ((neg_le_self hθ.1.le).trans_lt h), h⟩
    positivity

/-- The values are on the unit circle. -/
private theorem im_wind_sq (ha : 0 < a) (θ : ℝ) : (wind a θ).im ^ 2 = 1 - (wind a θ).re ^ 2 := by
  have h := Complex.sq_norm (wind a θ)
  rw [wind, norm_cutMap ha (Complex.norm_exp_ofReal_mul_I _), ← wind, Complex.normSq_apply] at h
  linarith

/-- The two halves are symmetric. -/
private theorem wind_pi_sub (θ : ℝ) : (wind a (π - θ)).re = (wind a θ).re ∧
    (wind a (π - θ)).im = -(wind a θ).im := by
  simp only [re_wind, im_wind, Real.cos_pi_sub, Real.sin_pi_sub, neg_sq, true_and]
  ring

/-- The angles between which the rounded cut has points, and those where its sign changes on the
annuli. -/
private theorem exists_angles (ha : 0 < a) (hr : r ∈ Ioo 0 (π / 2)) {C : ℝ} (hC : 0 < C) :
    ∃ ε > 0, ∀ w ∈ Ioo 0 ε, ∃ (α β : ℝ) (τ : Fin 3 → ℝ), 0 < α ∧ α < β ∧ β < π ∧
      (wind a α).im < 0 ∧ 0 < (wind a β).im ∧ StrictMono τ ∧ (∀ m, τ m ∈ Icc α β) ∧
      ∀ θ ∈ Ioo 0 π, (w / 4 ≤ Real.cos r - (wind a θ).re ↔ θ ∈ Icc α β) ∧
        (w / 4 = Real.cos r - (wind a θ).re ↔ θ = α ∨ θ = β) ∧
        (θ ∈ Icc α β → ∀ h, h = Real.cos r - (wind a θ).re → ∀ S ≥ 0,
          4 * h ^ 2 * S ^ 2 = w * (4 * h - w) →
          (0 < S * (h ^ 2 - w * C) - w * C * (wind a θ).im ↔ θ < τ 0 ∨ θ ∈ Ioo (τ 1) (τ 2)) ∧
          (S * (h ^ 2 - w * C) - w * C * (wind a θ).im = 0 ↔ θ ∈ range τ)) := by
  have hπ := Real.pi_pos
  have hc : Real.cos r ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [hr.1], hr.2⟩, by
      simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [hr.2]) hr.1⟩
  obtain ⟨ε, hε, H⟩ := exists_edge_signs hC hc
  have hm := strictMonoOn_height (r := r) ha
  have h0 : Real.cos r - (wind a 0).re = Real.cos r - 1 := by simp [re_wind, ha.ne']
  have h1 : Real.cos r - (wind a (π / 2)).re = 1 + Real.cos r := by
    simp [re_wind]
    ring
  have hcont : Continuous fun θ => Real.cos r - (wind a θ).re :=
    continuous_const.sub (continuous_re_wind ha)
  have hex : ∀ v ∈ Ioo 0 (1 + Real.cos r), ∃ θ ∈ Ioo 0 (π / 2), Real.cos r - (wind a θ).re = v :=
    fun v hv => intermediate_value_Ioo (by linarith) hcont.continuousOn
      ⟨by simp only [h0]; linarith [hv.1, hc.2], by simp only [h1]; exact hv.2⟩
  refine ⟨ε, hε, fun w hw => ?_⟩
  obtain ⟨x₀, x₁, x₂, hx0, hx01, hx1, hx2, hx2c, H'⟩ := H w hw
  have hw0 := hw.1
  obtain ⟨α, hα, hαw⟩ := hex (w / 4) ⟨by linarith, by linarith⟩
  obtain ⟨t₀, ht₀, htx₀⟩ := hex x₀ ⟨by linarith, by linarith⟩
  obtain ⟨t₁, ht₁, htx₁⟩ := hex x₁ ⟨by linarith, by linarith⟩
  obtain ⟨t₂, ht₂, htx₂⟩ := hex x₂ ⟨by linarith, by linarith⟩
  have hle : ∀ {v s θ : ℝ}, s ∈ Ioo 0 (π / 2) → Real.cos r - (wind a s).re = v →
      θ ∈ Icc 0 (π / 2) → (v < Real.cos r - (wind a θ).re ↔ s < θ) ∧
        (Real.cos r - (wind a θ).re < v ↔ θ < s) ∧ (v = Real.cos r - (wind a θ).re ↔ s = θ) := by
    rintro v s θ hs rfl hθ
    exact ⟨hm.lt_iff_lt (Ioo_subset_Icc_self hs) hθ, hm.lt_iff_lt hθ (Ioo_subset_Icc_self hs),
      hm.eq_iff_eq (Ioo_subset_Icc_self hs) hθ⟩
  have h01 : t₀ < t₁ := (hle ht₀ htx₀ (Ioo_subset_Icc_self ht₁)).1.1 (htx₁ ▸ hx01)
  have hα0 : α < t₀ := (hle hα hαw (Ioo_subset_Icc_self ht₀)).1.1 (htx₀ ▸ hx0)
  have hα2 : α < t₂ := (hle hα hαw (Ioo_subset_Icc_self ht₂)).1.1 (htx₂ ▸ hx2)
  have hrange : ∀ θ, θ ∈ range ![t₀, t₁, π - t₂] ↔ θ = t₀ ∨ θ = t₁ ∨ θ = π - t₂ := fun θ => by
    simp only [Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union, mem_insert_iff,
      mem_singleton_iff]
  have hα1 := hα.1
  have hα3 := hα.2
  refine ⟨α, π - α, ![t₀, t₁, π - t₂], hα1, by linarith, by linarith,
    (im_wind_nonpos ha (Ioo_subset_Ioc_self hα)).2 hα3, ?_, ?_, ?_,
    fun θ hθ => ?_⟩
  · rw [(wind_pi_sub α).2]
    exact neg_pos.2 ((im_wind_nonpos ha (Ioo_subset_Ioc_self hα)).2 hα3)
  · have : t₁ < π - t₂ := by linarith [ht₁.2, ht₂.2]
    simpa [strictMono_vecCons] using ⟨h01, this⟩
  · have h2 := ht₁.2
    have h3 := ht₂.2
    simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun m => m.elim0⟩ <;> linarith
  · rw [hrange]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have H'' : ∀ h S, w / 4 ≤ h → h = Real.cos r - (wind a θ).re → S ≥ 0 →
        4 * h ^ 2 * S ^ 2 = w * (4 * h - w) → _ := fun h S h2 h3 hS hSh =>
      H' h ⟨h2, by nlinarith [im_wind_sq ha θ, sq_nonneg (wind a θ).im]⟩ S (wind a θ).im hS hSh (by
        rw [im_wind_sq ha, h3, sub_sub_cancel])
    rcases le_total θ (π / 2) with h2 | h2
    · have h3 : θ ∈ Icc 0 (π / 2) := ⟨hθ.1.le, h2⟩
      have h4 := hle hα hαw h3
      refine ⟨?_, ?_, fun h5 h h6 S hS hSh => ?_⟩
      · rw [le_iff_lt_or_eq, h4.1, h4.2.2, ← le_iff_lt_or_eq]
        exact ⟨fun h5 => ⟨h5, by linarith⟩, fun h5 => h5.1⟩
      · rw [h4.2.2, eq_comm]
        exact ⟨.inl, fun h5 => h5.resolve_right (by linarith)⟩
      · have h7 := (H'' h S (by
          rw [h6, le_iff_lt_or_eq, h4.1, h4.2.2, ← le_iff_lt_or_eq]
          exact h5.1) h6 hS hSh).1 (im_wind_nonpos ha ⟨hθ.1, h2⟩).1
        have h8 := hle ht₀ htx₀ h3
        have h9 := hle ht₁ htx₁ h3
        have h10 : θ < π - t₂ := by linarith [ht₂.2]
        rw [h7.1, h7.2, h6, h8.2.1, h9.1, eq_comm, h8.2.2, eq_comm (b := x₁), h9.2.2,
          eq_comm (a := t₀), eq_comm (a := t₁), or_iff_left h10.ne]
        exact ⟨or_congr_right ⟨fun h11 => ⟨h11, h10⟩, fun h11 => h11.1⟩, Iff.rfl⟩
    · have h3 : π - θ ∈ Icc 0 (π / 2) := ⟨by linarith [hθ.2], by linarith⟩
      obtain ⟨hre, him⟩ := wind_pi_sub (a := a) θ
      have h4 := hle hα hαw h3
      rw [hre] at h4
      have h5 : w / 4 ≤ Real.cos r - (wind a θ).re ↔ θ ∈ Icc α (π - α) := by
        rw [le_iff_lt_or_eq, h4.1, h4.2.2, ← le_iff_lt_or_eq, le_sub_comm]
        exact ⟨fun h5 => ⟨by linarith, h5⟩, fun h5 => h5.2⟩
      refine ⟨h5, ?_, fun h6 h h7 S hS hSh => ?_⟩
      · rw [h4.2.2, or_iff_right (by linarith : α < θ).ne', eq_sub_iff_add_eq, eq_sub_iff_add_eq,
          add_comm]
      · have h8 := (H'' h S (h7 ▸ h5.2 h6) h7 hS hSh).2 (by
          have := (im_wind_nonpos ha (θ := π - θ) ⟨by linarith [hθ.2], h3.2⟩).1
          linarith)
        have h9 := hle ht₂ htx₂ h3
        rw [hre] at h9
        have h10 : t₁ < θ := by linarith [ht₁.2]
        rw [h8.1, h8.2, h7, h9.1, eq_comm, h9.2.2, or_iff_right (h01.trans h10).not_gt,
          or_iff_right (h01.trans h10).ne', or_iff_right h10.ne', lt_sub_comm, eq_sub_iff_add_eq,
          eq_sub_iff_add_eq, add_comm t₂]
        exact ⟨⟨fun h11 => ⟨h10, h11⟩, fun h11 => h11.2⟩, Iff.rfl⟩

end Angles

section Depth

/-- The level is zero at the depth `1`. -/
private theorem sideLevel_one : sideLevel 1 = 0 := by
  rw [sideLevel_of_mem (by norm_num)]
  norm_num

/-- Up to this depth the level is between `-1` and `0`. -/
private theorem sideLevel_mem {t : ℝ} (ht : t ≤ 1) : sideLevel t ∈ Icc (-1) 0 := by
  refine ⟨?_, (monotone_sideLevel ht).trans_eq sideLevel_one⟩
  have := monotone_sideLevel (min_le_left t (1 / 2))
  rwa [sideLevel_of_le (min_le_right _ _)] at this

/-- The depth down to which the sheet has at least a given distance. -/
private theorem exists_depth : ∃ m : ℝ → ℝ, Continuous m ∧ (∀ s, m s ∈ Ioc 0 1) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ 1, (s ≤ Real.sin (π * sideLevel t / 2) ^ 2 ↔ t ≤ m s) ∧
      (s < 1 → (Real.sin (π * sideLevel t / 2) ^ 2 = s ↔ t = m s)) := by
  have hπ := Real.pi_pos
  have hc : Continuous sideLevel := contDiff_sideLevel.continuous
  -- the depth where the level begins to grow
  obtain ⟨a, ⟨ha, ha1⟩, ha2⟩ : ∃ a, IsGreatest {t | t ∈ Icc (1 / 2 : ℝ) 1 ∧ sideLevel t = -1} a :=
    (isCompact_Icc.inter_right (isClosed_eq hc continuous_const)).exists_isGreatest
      ⟨1 / 2, by norm_num, sideLevel_of_le le_rfl⟩
  have hmono : StrictMonoOn sideLevel (Icc a 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a 1) hc.continuousOn fun t ht => ?_
    rw [interior_Icc] at ht
    obtain ⟨D, -, hD, h1⟩ := hasDerivAt_sideLevel t
    have h2 := sideLevel_mem ht.2.le
    rw [hD.deriv]
    exact h1 ⟨h2.1.lt_of_ne fun h3 => ht.1.not_ge (ha2 ⟨⟨ha.1.trans ht.1.le, ht.2.le⟩,
      h3.symm⟩), h2.2.trans_lt zero_lt_one⟩
  let g : ℝ → ℝ := fun t => Real.sin (π * sideLevel t / 2) ^ 2
  have hg : Continuous g := by fun_prop
  have hanti : StrictAntiOn g (Icc a 1) := fun s hs t ht hst => by
    have h1 := sideLevel_mem hs.2
    have h2 := sideLevel_mem ht.2
    have h3 := Real.strictMonoOn_sin (a := π * sideLevel s / 2) (b := π * sideLevel t / 2)
      ⟨by nlinarith [h1.1], by nlinarith [h1.2]⟩ ⟨by nlinarith [h2.1], by nlinarith [h2.2]⟩
      (by nlinarith [hmono hs ht hst])
    have h4 : Real.sin (π * sideLevel t / 2) ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le
      (by nlinarith [h2.2]) (by nlinarith [h2.1])
    simp only [g]
    nlinarith
  have hlow : ∀ t ≤ a, g t = 1 := fun t ht => by
    have h1 : sideLevel t = -1 := ((monotone_sideLevel ht).trans_eq ha1).antisymm
      (sideLevel_mem (ht.trans ha.2)).1
    simp only [g]
    rw [h1, mul_neg_one, neg_div, Real.sin_neg, Real.sin_pi_div_two]
    norm_num
  let f : Icc a 1 → Icc (0 : ℝ) 1 := fun t => ⟨g t, sq_nonneg _, Real.sin_sq_le_one _⟩
  have hf : Continuous f := by fun_prop
  have hb : Bijective f := by
    refine ⟨fun s t h => Subtype.ext (hanti.injOn s.2 t.2 (congrArg Subtype.val h)), fun s => ?_⟩
    obtain ⟨t, ht, hts⟩ := intermediate_value_Icc' ha.2 hg.continuousOn (show (s : ℝ) ∈ _ from
      ⟨by simp [g, sideLevel_one, s.2.1], (hlow a le_rfl).symm ▸ s.2.2⟩)
    exact ⟨⟨t, ht⟩, Subtype.ext hts⟩
  let e : Icc a 1 ≃ₜ Icc (0 : ℝ) 1 :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb) hf
  refine ⟨fun s => e.symm (projIcc 0 1 zero_le_one s), by fun_prop, fun s => ?_,
    fun s hs t ht => ?_⟩
  · have := (e.symm (projIcc 0 1 zero_le_one s)).2
    exact ⟨(lt_of_lt_of_le (by norm_num) ha.1).trans_le this.1, this.2⟩
  · obtain ⟨u, hu⟩ : ∃ u, u = e.symm (projIcc 0 1 zero_le_one s) := ⟨_, rfl⟩
    have h1 : g u = s := by
      rw [hu, projIcc_of_mem zero_le_one hs]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨s, hs⟩)
    change (s ≤ g t ↔ t ≤ e.symm _) ∧ (s < 1 → (g t = s ↔ t = e.symm _))
    rw [← hu, ← h1]
    rcases le_or_gt a t with h2 | h2
    · exact ⟨hanti.le_iff_ge u.2 ⟨h2, ht⟩, fun _ => hanti.injOn.eq_iff ⟨h2, ht⟩ u.2⟩
    · rw [hlow t h2.le]
      exact ⟨iff_of_true (h1 ▸ hs.2) (h2.le.trans u.2.1), fun h3 =>
        iff_of_false h3.ne' (h2.trans_le u.2.1).ne⟩

end Depth

section Piece

attribute [local instance] Sutured.boundaryCharts Sutured.isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {g : ℕ} {d : Discs g γ.numAnnuli} {K : BoundaryCollar M} {B : Bulk K γ d}
  {E : EndSurface γ 1 γ.rPlus d} {E' : EndSurface γ (-1) γ.rMinus d}
  {h : E.S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.S} {S : Seam B E E' h} {k κ : S.Y → ℝ} {F : S.Y → ℂ} {δ r η C : ℝ}
  {P : Piece S.Y}

/-- The radius of the disc of the points up to the depth `v`. -/
private def depthRadius (η v θ : ℝ) : ℝ := 1 - 2 * Real.arsinh (η * v / Real.sin θ)

/-- On the product piece the function of the depth is given by the radius in the discs. -/
private theorem exists_level (A : IsShell S F δ r η κ) {q : Surface.standard g}
    (hq : q ∈ d.punctured) {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : ∃ t, κ (S.jW (B.jB (q, θ))) = sideLevel t ∧
      ∀ v > 0, ((∀ i u, d.disc i u = q → depthRadius η v θ ≤ ‖u‖) ↔ t ≤ v) ∧
        ((∃ i u, d.disc i u = q ∧ ‖u‖ = depthRadius η v θ) ↔ t = v) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hη := A.pos
  rcases d.mem_body_or_band hq with hb | ⟨i, ⟨z, ρ⟩, hρ, rfl⟩
  · refine ⟨0, by rw [A.apply_body hb hθ, sideLevel_of_le (by norm_num)], fun v hv => ?_⟩
    have h1 : depthRadius η v θ < 1 := by
      have : 0 < Real.arsinh (η * v / Real.sin θ) := Real.arsinh_pos_iff.2 (by positivity)
      unfold depthRadius
      linarith
    exact ⟨iff_of_true (fun i u hu => h1.le.trans (d.mem_body.1 hb i u hu)) hv.le,
      iff_of_false (fun ⟨i, u, hu, h2⟩ => (h2.trans_lt h1).not_ge (d.mem_body.1 hb i u hu)) hv.ne⟩
  · refine ⟨_, A.apply_band i z hρ hθ, fun v hv => ?_⟩
    have hρ2 := hρ.2
    have h1 : ‖bandPolar (z, ρ)‖ = 1 - 2 * ρ := by
      rw [norm_bandPolar, abs_of_pos (by linarith)]
    have h2 : (depthRadius η v θ ≤ ‖bandPolar (z, ρ)‖ ↔ Real.sinh ρ * Real.sin θ / η ≤ v) ∧
        (‖bandPolar (z, ρ)‖ = depthRadius η v θ ↔ Real.sinh ρ * Real.sin θ / η = v) := by
      rw [h1, depthRadius, sub_le_sub_iff_left, sub_right_inj, mul_le_mul_iff_right₀ two_pos,
        mul_right_inj' two_ne_zero, ← Real.sinh_le_sinh, ← Real.sinh_inj, Real.sinh_arsinh,
        le_div_iff₀ hs, eq_div_iff hs.ne', div_le_iff₀ hη, div_eq_iff hη.ne', mul_comm η]
      exact ⟨Iff.rfl, Iff.rfl⟩
    refine ⟨⟨fun h3 => h2.1.1 (h3 i _ rfl), fun h3 j u hu => ?_⟩, fun ⟨j, u, hu, h3⟩ => ?_,
      fun h3 => ⟨i, _, rfl, h2.2.2 h3⟩⟩
    · obtain ⟨rfl, rfl⟩ := d.eq_of_disc_eq hu
      exact h2.1.2 h3
    · obtain ⟨rfl, rfl⟩ := d.eq_of_disc_eq hu
      exact h2.2.1 h3

/-- The rounded cut at a point of the product piece. -/
private theorem cut_eq (hP : IsOpened P F κ r C) {y : S.Y} {t θ a : ℝ} (hy : κ y = sideLevel t)
    (hF : F y = wind a θ) (w : ℝ) :
    P.cutHeight (sheetMap κ) w y =
      4 * Real.sin (π * sideLevel t / 2) ^ 2 * (Real.cos r - (wind a θ).re) - w ∧
    P.cutSign (sheetMap κ) y = 4 * Real.sin (π * sideLevel t / 2) ^ 2 *
      (C * (Real.sin (π * sideLevel t) - (wind a θ).im)) -
        (Real.cos r - (wind a θ).re) * Real.sin (π * sideLevel t) := by
  have h1 : Piece.cutGauge (sheetMap κ) y = 4 * Real.sin (π * sideLevel t / 2) ^ 2 := by
    rw [Piece.cutGauge, sheetMap, hy, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im]
    have h2 := Real.sin_sq_add_cos_sq (π * sideLevel t)
    have h3 := Real.cos_sq' (π * sideLevel t / 2)
    rw [Real.cos_sq, mul_div_cancel₀ _ two_ne_zero] at h3
    linarith
  rw [Piece.cutHeight, Piece.cutSign, h1, hP.height_eq, hP.sign_eq, hF, hy, sheetMap, hy,
    Complex.exp_ofReal_mul_I_im]
  exact ⟨rfl, rfl⟩

/-- The signs of the rounded cut on its edge. -/
private theorem cutSign_eq {h w σ y : ℝ} (hh : 0 < h) (hσ : σ ∈ Icc (-1) 0) :
    (Real.sin (π * σ / 2) ^ 2 = 1 → 4 * Real.sin (π * σ / 2) ^ 2 * (C * (Real.sin (π * σ) - y)) -
      h * Real.sin (π * σ) = -(4 * C * y)) ∧ (Real.sin (π * σ / 2) ^ 2 = w / (4 * h) →
      ∃ S ≥ 0, 4 * h ^ 2 * S ^ 2 = w * (4 * h - w) ∧ 4 * Real.sin (π * σ / 2) ^ 2 *
        (C * (Real.sin (π * σ) - y)) - h * Real.sin (π * σ) =
          (S * (h ^ 2 - w * C) - w * C * y) / h) := by
  have hπ := Real.pi_pos
  have h1 : Real.sin (π * σ) = 2 * Real.sin (π * σ / 2) * Real.cos (π * σ / 2) := by
    rw [← Real.sin_two_mul, mul_div_cancel₀ _ two_ne_zero]
  have h2 := Real.sin_sq_add_cos_sq (π * σ / 2)
  refine ⟨fun h3 => ?_, fun h3 => ⟨-Real.sin (π * σ), ?_, ?_, ?_⟩⟩
  · have h4 : Real.cos (π * σ / 2) = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    rw [h1, h3, h4]
    ring
  · exact neg_nonneg.2 (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [hσ.2])
      (by nlinarith [hσ.1]))
  · have h4 : Real.cos (π * σ / 2) ^ 2 = 1 - w / (4 * h) := by linarith
    rw [neg_sq, h1, mul_pow, mul_pow, h3, h4]
    field_simp
    ring
  · rw [h3]
    field_simp
    ring

/-- **The outer children are thick planar surfaces** with three parallel sutures on each annulus. -/
theorem IsOpened.exists_isThickPlanar {d : Discs 0 γ.numAnnuli} {B : Bulk K γ d}
    {E : EndSurface γ 1 γ.rPlus d} {E' : EndSurface γ (-1) γ.rMinus d}
    {h : E.S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.S} {S : Seam B E E' h} {k κ : S.Y → ℝ} {F : S.Y → ℂ}
    {P : Piece S.Y} (hP : IsOpened P F κ r C) (A : IsShell S F δ r η κ) (H : IsSide S k F δ)
    (hT : γ.tori = ∅) (hn : 0 < γ.numAnnuli) (hr : r < π / 2) : ∃ ε > 0, ∀ w ∈ Ioo 0 ε, ∀ Q,
      P.IsChildOfWidth (sheetMap κ) w Q → (∀ y ∈ Q.side, κ y < 0) →
        ∃ f t, IsThickPlanar Q d f t := by
  have hη := A.pos
  have hr0 := A.mem_Ioo.1
  have hC : 0 < C := by
    have h1 := Real.sin_pos_of_pos_of_lt_pi hr0 A.mem_Ioo.2
    by_contra! h2
    nlinarith [hP.one_lt_mul_sin]
  obtain ⟨a, ha, hF⟩ := H.exists_map_eq
  obtain ⟨m, hm, hm1, hmL⟩ := exists_depth
  obtain ⟨ε, hε, Hε⟩ := exists_angles ha ⟨hr0, hr⟩ hC
  refine ⟨ε, hε, fun w hw Q hQ' hκ => ?_⟩
  obtain ⟨-, ⟨x₀, hx₀, hQ⟩, ⟨U, hU, hQU, hheight⟩, hsign, -⟩ := hQ'
  obtain ⟨α, β, τ, hα, hαβ, hβ, hα', hβ', hτ, hτm, Hθ⟩ := Hε w hw
  have hw0 := hw.1
  have hI : Icc α β ⊆ Ioo 0 π := fun θ hθ => ⟨hα.trans_le hθ.1, hθ.2.trans_lt hβ⟩
  let l : ℝ → ℝ := fun θ => Real.cos r - (wind a θ).re
  let s : ℝ → ℝ := fun θ => w / (4 * l θ)
  let R : ℝ → ℝ := fun θ => depthRadius η (m (s θ)) θ
  have hl : ∀ θ ∈ Icc α β, 0 < l θ := fun θ hθ =>
    (by positivity : 0 < w / 4).trans_le ((Hθ θ (hI hθ)).1.2 hθ)
  have hs : ∀ θ ∈ Icc α β, s θ ∈ Ioc 0 1 := fun θ hθ => by
    have h1 := hl θ hθ
    have h2 := (Hθ θ (hI hθ)).1.2 hθ
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  let J : Surface.standard 0 × ℝ → S.Y := fun p => S.jW (B.jB p)
  have hJF : ∀ q ∈ d.punctured, ∀ θ ∈ Ioo 0 π, κ (J (q, θ)) < 1 → F (J (q, θ)) = wind a θ :=
    fun q hq θ hθ h1 => hF q hq θ hθ (A.neg_of_lt_one H h1)
  have hlc : Continuous l := continuous_const.sub (continuous_re_wind ha)
  have hR : ContinuousOn R (Icc α β) := by
    have h1 : ContinuousOn s (Icc α β) := continuousOn_const.div
      (continuous_const.mul hlc).continuousOn fun θ hθ => (mul_pos four_pos (hl θ hθ)).ne'
    have h2 : ContinuousOn (fun θ => η * m (s θ) / Real.sin θ) (Icc α β) :=
      (continuousOn_const.mul (hm.comp_continuousOn h1)).div Real.continuous_sin.continuousOn
        fun θ hθ => (Real.sin_pos_of_pos_of_lt_pi (hI hθ).1 (hI hθ).2).ne'
    exact continuousOn_const.sub
      (continuousOn_const.mul (Real.continuous_arsinh.comp_continuousOn h2))
  have hR1 : ∀ θ ∈ Icc α β, R θ ∈ Ioc (0 : ℝ) 1 := fun θ hθ => by
    have h1 := Real.sin_pos_of_pos_of_lt_pi (hI hθ).1 (hI hθ).2
    obtain ⟨h2, h3⟩ := hm1 (s θ)
    have h4 := d.band_zero_mem_body ⟨0, hn⟩ 1
    have h5 := A.lt_sinh_mul_sin H h4 ⟨0, hn⟩ (hI hθ) (by
      rw [hJF _ (d.body_subset_punctured h4) θ (hI hθ) (by rw [A.apply_body h4 (hI hθ)]; norm_num)]
      exact (sub_pos.1 (hl θ hθ)).le)
    have h6 : Real.arsinh (η * m (s θ) / Real.sin θ) < 1 / 2 := by
      rw [← Real.sinh_lt_sinh, Real.sinh_arsinh, div_lt_iff₀ h1]
      nlinarith
    have h7 : 0 ≤ Real.arsinh (η * m (s θ) / Real.sin θ) := Real.arsinh_nonneg_iff.2 (by positivity)
    simp only [R, depthRadius]
    exact ⟨by linarith, sub_le_self _ (mul_nonneg zero_le_two h7)⟩
  have hW : thickPart d α β R ⊆ d.slab := fun p hp => ⟨d.mem_punctured.2 fun i h1 =>
    (hR1 _ hp.1).1.not_ge (by simpa using hp.2 i 0 h1), hI hp.1⟩
  have hJc : ContinuousOn J (thickPart d α β R) := fun p hp =>
    ((S.isLocalDiffeomorph_jW _).contMDiffAt.continuousAt.comp
      (B.isLocalDiffeomorphAt_jB p (hW hp)).contMDiffAt.continuousAt).continuousWithinAt
  have hJi : InjOn J (thickPart d α β R) := fun p hp q hq h1 =>
    B.injOn_jB (hW hp) (hW hq) (S.isOpenEmbedding_jW.injective h1)
  -- the values at a point of the product piece
  have hpt : ∀ p ∈ thickPart d α β R, ∃ t ≤ 1, κ (J p) = sideLevel t ∧
      (p ∈ thickRim d R ↔ t = m (s p.2)) ∧ s p.2 ≤ Real.sin (π * sideLevel t / 2) ^ 2 ∧
      P.cutHeight (sheetMap κ) w (J p) =
        4 * Real.sin (π * sideLevel t / 2) ^ 2 * l p.2 - w ∧
      P.cutSign (sheetMap κ) (J p) = 4 * Real.sin (π * sideLevel t / 2) ^ 2 *
        (C * (Real.sin (π * sideLevel t) - (wind a p.2).im)) -
          l p.2 * Real.sin (π * sideLevel t) := fun p hp => by
    obtain ⟨t, ht, h2⟩ := exists_level A (hW hp).1 (hI hp.1)
    have h3 := h2 _ (hm1 (s p.2)).1
    have h4 := h3.1.1 hp.2
    have h5 := h4.trans (hm1 (s p.2)).2
    exact ⟨t, h5, ht, h3.2, (hmL _ (Ioc_subset_Icc_self (hs _ hp.1)) t h5).1.2 h4,
      cut_eq hP ht (hJF p.1 (hW hp).1 p.2 (hI hp.1)
        (ht.trans_lt ((sideLevel_mem h5).2.trans_lt one_pos))) w⟩
  -- the side
  have hsub : Q.side ⊆ J '' thickPart d α β R := fun y hy => by
    have h1 : y ∈ {x | 0 ≤ P.cutHeight (sheetMap κ) w x} :=
      connectedComponentIn_subset _ _ (hQ ▸ hy)
    rw [mem_ofPred_eq] at h1
    have h2 : (F y).re ≤ Real.cos r := by
      have h3 : 0 < Piece.cutGauge (sheetMap κ) y * P.height y := by
        rw [Piece.cutHeight] at h1
        linarith
      have h4 := pos_of_mul_pos_right h3 (Complex.normSq_nonneg _)
      rw [hP.height_eq] at h4
      exact sub_nonneg.1 h4.le
    have h3 : κ y < 0 := hκ y hy
    obtain ⟨q, hq, θ, hθ, rfl⟩ := A.exists_slab H hT (h3.trans one_pos) h2
    obtain ⟨t, ht, h4⟩ := exists_level A hq hθ
    have h5 : t ≤ 1 := not_lt.1 fun h5 => ((sideLevel_sign t).2 h5).not_gt (ht ▸ h3)
    rw [(cut_eq hP ht (hJF q hq θ hθ (h3.trans one_pos)) w).1] at h1
    have h6 : 0 < l θ := pos_of_mul_pos_right (show 0 < 4 * Real.sin (π * sideLevel t / 2) ^ 2 * l θ
      from hw0.trans_le (sub_nonneg.1 h1)) (by positivity)
    have h7 := mul_le_mul_of_nonneg_right (Real.sin_sq_le_one (π * sideLevel t / 2)) h6.le
    have h8 : θ ∈ Icc α β := (Hθ θ hθ).1.1 (show w / 4 ≤ l θ by linarith)
    have h9 : s θ ≤ Real.sin (π * sideLevel t / 2) ^ 2 :=
      (div_le_iff₀ (by positivity)).2 (by linarith)
    exact ⟨(q, θ), ⟨h8, (h4 _ (hm1 _).1).1.2
      ((hmL _ (Ioc_subset_Icc_self (hs θ h8)) t h5).1.1 h9)⟩, rfl⟩
  have hside : Q.side = J '' thickPart d α β R := by
    refine hsub.antisymm ?_
    rw [hQ]
    have h1 := (isConnected_thickPart d hαβ hR hR1).image J hJc
    refine h1.isPreconnected.subset_connectedComponentIn
      (hsub (hQ ▸ mem_connectedComponentIn hx₀)) ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨t, -, -, -, h1, h2, -⟩ := hpt p hp
    have h3 := hl _ hp.1
    have h4 := (div_le_iff₀ (by positivity)).1 h1
    rw [mem_ofPred_eq, h2]
    linarith
  -- the edge and the signs
  have hs1 : ∀ θ ∈ Icc α β, s θ = 1 ↔ θ = α ∨ θ = β := fun θ hθ => by
    rw [← (Hθ θ (hI hθ)).2.1, div_eq_one_iff_eq (mul_pos four_pos (hl θ hθ)).ne',
      div_eq_iff four_ne_zero, mul_comm]
  have hedge : ∀ p ∈ thickPart d α β R,
      (Q.height (J p) = 0 ↔ p.2 = α ∨ p.2 = β ∨ p ∈ thickRim d R) ∧
      (Q.height (J p) = 0 → ∃ σ ∈ Icc (-1 : ℝ) 0, Real.sin (π * σ / 2) ^ 2 = s p.2 ∧
        (0 < Q.sign (J p) ↔ 0 < 4 * Real.sin (π * σ / 2) ^ 2 *
          (C * (Real.sin (π * σ) - (wind a p.2).im)) - l p.2 * Real.sin (π * σ)) ∧
        (Q.sign (J p) = 0 ↔ 4 * Real.sin (π * σ / 2) ^ 2 *
          (C * (Real.sin (π * σ) - (wind a p.2).im)) - l p.2 * Real.sin (π * σ) = 0)) := by
    intro p hp
    obtain ⟨t, ht1, -, h1, h2, h3, h4⟩ := hpt p hp
    have h5 : Q.height (J p) = 0 ↔ Real.sin (π * sideLevel t / 2) ^ 2 = s p.2 := by
      rw [hheight (hQU (hside ▸ mem_image_of_mem J hp)), h3, sub_eq_zero,
        eq_div_iff (mul_pos four_pos (hl _ hp.1)).ne']
      ring_nf
    refine ⟨?_, fun h6 => ⟨sideLevel t, sideLevel_mem ht1, h5.1 h6, h4 ▸ hsign (J p) h6⟩⟩
    rw [h5, ← or_assoc, ← hs1 _ hp.1, h1]
    rcases (hs _ hp.1).2.lt_or_eq with h6 | h6
    · rw [or_iff_right h6.ne, (hmL _ (Ioc_subset_Icc_self (hs _ hp.1)) t ht1).2 h6]
    · exact iff_of_true (((Real.sin_sq_le_one _).trans_eq h6.symm).antisymm h2) (.inl h6)
  refine PropertyP.exists_isThickPlanar hαβ hR hR1 hJc hJi hside (fun p hp => (hedge p hp).1)
    (fun q hq => ?_) (fun q hq => ?_) hτ hτm fun p hp hpI => ?_
  · obtain ⟨σ, hσ, h1, h2, -⟩ := (hedge _ hq).2 ((hedge _ hq).1.2 (.inl rfl))
    rw [h2, (cutSign_eq (w := w) (hl _ hq.1) hσ).1 (h1.trans ((hs1 _ hq.1).2 (.inl rfl)))]
    exact neg_pos.2 (mul_neg_of_pos_of_neg (by positivity) hα')
  · obtain ⟨σ, hσ, h1, h2, h3⟩ := (hedge _ hq).2 ((hedge _ hq).1.2 (.inr (.inl rfl)))
    rw [(cutSign_eq (w := w) (hl _ hq.1) hσ).1 (h1.trans ((hs1 _ hq.1).2 (.inr rfl)))] at h2 h3
    have h4 : -(4 * C * (wind a β).im) < 0 := neg_lt_zero.2 (by positivity)
    exact lt_of_le_of_ne (not_lt.1 (mt h2.1 h4.not_gt)) (mt h3.1 h4.ne)
  · have hp' : p ∈ thickPart d α β R := by
      obtain ⟨i, u, hu, hR⟩ := hp
      refine ⟨hpI, fun j v hv => ?_⟩
      obtain ⟨-, rfl⟩ := d.eq_of_disc_eq (hu.trans hv.symm)
      exact hR.ge
    obtain ⟨σ, hσ, h1, h2, h3⟩ := (hedge p hp').2 ((hedge p hp').1.2 (.inr (.inr hp)))
    obtain ⟨x, hx, h4, h5⟩ := (cutSign_eq (C := C) (y := (wind a p.2).im) (hl _ hpI) hσ).2 h1
    rw [h2, h3, h5, div_pos_iff_of_pos_right (hl _ hpI), div_eq_zero_iff,
      or_iff_left (hl _ hpI).ne']
    exact (Hθ p.2 (hI hpI)).2.2 hpI _ rfl x hx h4

/-- **The property passes over the outer children.** -/
theorem IsOpened.passesOver_outer {V : ∀ (N : Type) [TopologicalSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N], (N → ℂ) → (N → ℂ) → (N → ℂ) → Prop}
    {d : Discs 0 γ.numAnnuli} {B : Bulk K γ d}
    {E : EndSurface γ 1 γ.rPlus d} {E' : EndSurface γ (-1) γ.rMinus d}
    {h : E.S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ E'.S} {S : Seam B E E' h} [CompactSpace S.Y] {k κ : S.Y → ℝ}
    {F : S.Y → ℂ} {P : Piece S.Y} (hP : IsOpened P F κ r C) (A : IsShell S F δ r η κ)
    (H : IsSide S k F δ) (hT : γ.tori = ∅) (hn : 2 ≤ γ.numAnnuli) (hr : r < π / 2)
    (hV : IsVisibility V) : ∃ ε > 0, ∀ w ∈ Ioo 0 ε, ∀ Q, P.IsChildOfWidth (sheetMap κ) w Q →
      (∀ y ∈ Q.side, κ y < 0) → PassesOver V ⟨S.Y, Q⟩ := by
  obtain ⟨ε, hε, h1⟩ := hP.exists_isThickPlanar A H hT (by omega) hr
  refine ⟨ε, hε, fun w hw Q hQ hκ => ?_⟩
  obtain ⟨f, t, h2⟩ := h1 w hw Q hQ hκ
  have h3 := h2.hasEdgeSutures (by omega)
  exact hV.passesOver S.orientation (h2.isTaut S.orientation hn) h3.1 h3.2

end Piece

end FurtherProofs.MonopoleKnot.Sides
