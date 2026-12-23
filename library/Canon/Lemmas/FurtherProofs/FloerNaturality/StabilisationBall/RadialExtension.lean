/-
A surface which is a plane outside a ball, parametrised by a compact piece and an end.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.StabilisationBall.CapFunction
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Parametrising a surface which is a plane outside a ball

Let a space be the union of a closed set and an end, the set of complex numbers of norm at least
one, which meet in the unit circle.  An embedding of the closed set onto the part of a surface in the
unit ball extends radially over the end when the surface is a plane outside the ball.  So the cap of
the surface is the space with one point added.

## Main results

* `FurtherProofs.StabilisationBall.exists_radial_extension`: the parametrisation.
* `FurtherProofs.StabilisationBall.nonempty_homeomorph_cap`: the cap.
-/

noncomputable section

open Set Metric Filter Function Topology

namespace FurtherProofs.StabilisationBall

private abbrev Space := EuclideanSpace ℝ (Fin 3)

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The end `B` of the space `Y`, by the coordinate `q` with the inverse `p` over the circle. -/
structure IsEnd {Y : Type*} [TopologicalSpace Y] (A B : Set Y) (q : Y → ℂ) (p : ℂ → Y) : Prop where
  isClosed_left : IsClosed A
  isClosed_right : IsClosed B
  union_eq : A ∪ B = univ
  continuousOn : ContinuousOn q B
  injOn : InjOn q B
  exists_eq : ∀ z : ℂ, 1 ≤ ‖z‖ → ∃ y ∈ B, q y = z
  one_le : ∀ y ∈ B, 1 ≤ ‖q y‖
  mem_iff : ∀ y ∈ B, y ∈ A ↔ ‖q y‖ = 1
  continuousOn_circle : ContinuousOn p (sphere 0 1)
  mem_circle : ∀ z ∈ sphere (0 : ℂ) 1, p z ∈ B ∧ q (p z) = z

variable {Y : Type*} [TopologicalSpace Y] {A B : Set Y} {q : Y → ℂ} {p : ℂ → Y}

/-- An embedding of the compact piece onto the part of `Z` in the ball extends radially. -/
theorem exists_radial_extension (h : IsEnd A B q p) {e : Y → Space} {Z : Set Space}
    (he : ContinuousOn e A) (hinj : InjOn e A) (him : e '' A = Z ∩ closedBall 0 1)
    (hnorm : ∀ y ∈ A, ‖e y‖ = 1 ↔ y ∈ B) (hZ : ∀ x : Space, 1 ≤ ‖x‖ → (x ∈ Z ↔ x 2 = 0)) :
    ∃ E : Y → Space, Continuous E ∧ Injective E ∧ range E = Z ∧ EqOn E e A ∧
      ∀ y ∈ B, ‖E y‖ = ‖q y‖ := by
  classical
  -- the radial part
  let u : ℂ → ℂ := fun z => ((‖z‖⁻¹ : ℝ) : ℂ) * z
  let r : Y → Space := fun y => ‖q y‖ • e (p (u (q y)))
  have hu : ∀ z : ℂ, 1 ≤ ‖z‖ → u z ∈ sphere (0 : ℂ) 1 := fun z hz => by
    have : ‖z‖ ≠ 0 := by positivity
    rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ this]
  have hpA : ∀ z ∈ sphere (0 : ℂ) 1, p z ∈ A := fun z hz =>
    (h.mem_iff _ (h.mem_circle z hz).1).2 (by
      rw [(h.mem_circle z hz).2, mem_sphere_zero_iff_norm.1 hz])
  have hep : ∀ z ∈ sphere (0 : ℂ) 1, ‖e (p z)‖ = 1 := fun z hz =>
    (hnorm _ (hpA z hz)).2 (h.mem_circle z hz).1
  have hrn : ∀ y ∈ B, ‖r y‖ = ‖q y‖ := fun y hy => by
    rw [norm_smul, hep _ (hu _ (h.one_le y hy)), mul_one, norm_norm]
  have hrA : ∀ y ∈ A, y ∈ B → r y = e y := fun y hyA hyB => by
    have h1 : ‖q y‖ = 1 := (h.mem_iff y hyB).1 hyA
    have h2 : u (q y) = q y := by simp [u, h1]
    have h3 : q y ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 h1
    have h4 : p (q y) = y := h.injOn (h.mem_circle _ h3).1 hyB (h.mem_circle _ h3).2
    simp only [r, h1, h2, h4, one_smul]
  have hrc : ContinuousOn r B := by
    have hq0 : ∀ y ∈ B, ‖q y‖ ≠ 0 := fun y hy => by
      have := h.one_le y hy
      positivity
    have h1 : ContinuousOn (fun y => u (q y)) B :=
      (Complex.continuous_ofReal.comp_continuousOn
        (h.continuousOn.norm.inv₀ hq0)).mul h.continuousOn
    refine h.continuousOn.norm.smul (he.comp (h.continuousOn_circle.comp h1 fun y hy =>
      hu _ (h.one_le y hy)) fun y hy => hpA _ (hu _ (h.one_le y hy)))
  have hcase : ∀ y, y ∉ A → y ∈ B := fun y hy =>
    (h.union_eq ▸ mem_univ y : y ∈ A ∪ B).resolve_left hy
  let E : Y → Space := fun y => if y ∈ A then e y else r y
  have hEA : EqOn E e A := fun y hy => if_pos hy
  have hEB : EqOn E r B := fun y hy => by
    by_cases hyA : y ∈ A
    · rw [hEA hyA, hrA y hyA hy]
    · exact if_neg hyA
  have hEn : ∀ y ∈ B, ‖E y‖ = ‖q y‖ := fun y hy => by rw [hEB hy, hrn y hy]
  have hle : ∀ y ∈ A, ‖e y‖ ≤ 1 := fun y hy =>
    mem_closedBall_zero_iff.1 (him ▸ mem_image_of_mem e hy : e y ∈ Z ∩ closedBall 0 1).2
  have hcirc : ∀ z ∈ sphere (0 : ℂ) 1, (e (p z)) 2 = 0 := fun z hz =>
    (hZ _ (hep z hz).ge).1 (him ▸ mem_image_of_mem e (hpA z hz) : e (p z) ∈ Z ∩ closedBall 0 1).1
  refine ⟨E, ?_, ?_, ?_, hEA, hEn⟩
  · rw [← continuousOn_univ, ← h.union_eq]
    exact (he.congr hEA).union_of_isClosed (hrc.congr hEB) h.isClosed_left h.isClosed_right
  · -- equal values have equal norms
    have key : ∀ y ∈ B, ∀ y' ∈ B, E y = E y' → y = y' := fun y hy y' hy' heq => by
      have h1 : ‖q y‖ = ‖q y'‖ := by rw [← hEn y hy, ← hEn y' hy', heq]
      have hq0 : ‖q y'‖ ≠ 0 := by
        have := h.one_le y' hy'
        positivity
      rw [hEB hy, hEB hy'] at heq
      simp only [r, h1] at heq
      have h2 := smul_right_injective Space hq0 heq
      have h3 := hinj (hpA _ (hu _ (h.one_le y hy))) (hpA _ (hu _ (h.one_le y' hy'))) h2
      have h4 : u (q y) = u (q y') := by
        rw [← (h.mem_circle _ (hu _ (h.one_le y hy))).2, h3,
          (h.mem_circle _ (hu _ (h.one_le y' hy'))).2]
      refine h.injOn hy hy' ?_
      simp only [u, h1] at h4
      exact mul_left_cancel₀ (by exact_mod_cast inv_ne_zero hq0) h4
    have mixed : ∀ y ∈ A, ∀ y' ∈ B, E y = E y' → y ∈ B := fun y hy y' hy' heq => by
      refine (hnorm y hy).1 (le_antisymm (hle y hy) ?_)
      rw [← hEA hy, heq, hEn y' hy']
      exact h.one_le y' hy'
    intro y y' heq
    by_cases hy : y ∈ B
    · by_cases hy' : y' ∈ B
      · exact key y hy y' hy' heq
      · have hyA' : y' ∈ A := by_contra fun h' => hy' (hcase y' h')
        exact absurd (mixed y' hyA' y hy heq.symm) hy'
    · have hyA : y ∈ A := by_contra fun h' => hy (hcase y h')
      by_cases hy' : y' ∈ B
      · exact absurd (mixed y hyA y' hy' heq) hy
      · have hyA' : y' ∈ A := by_contra fun h' => hy' (hcase y' h')
        rw [hEA hyA, hEA hyA'] at heq
        exact hinj hyA hyA' heq
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      by_cases hy : y ∈ A
      · rw [hEA hy]
        exact (him ▸ mem_image_of_mem e hy : e y ∈ Z ∩ closedBall 0 1).1
      · have hyB := hcase y hy
        rw [hZ _ (by rw [hEn y hyB]; exact h.one_le y hyB), hEB hyB]
        simp only [r, PiLp.smul_apply, hcirc _ (hu _ (h.one_le y hyB)), smul_zero]
    · intro hx
      by_cases hx1 : ‖x‖ ≤ 1
      · obtain ⟨y, hy, rfl⟩ : x ∈ e '' A := him ▸ ⟨hx, mem_closedBall_zero_iff.2 hx1⟩
        exact ⟨y, hEA hy⟩
      · -- the point of the circle on the ray of `x`
        have hx1' := (not_le.1 hx1).le
        have hx0 : ‖x‖ ≠ 0 := by positivity
        have hv : ‖‖x‖⁻¹ • x‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0]
        have hvZ : ‖x‖⁻¹ • x ∈ Z := (hZ _ hv.ge).2 (by simp [(hZ x hx1').1 hx])
        obtain ⟨a, ha, hae⟩ : ‖x‖⁻¹ • x ∈ e '' A :=
          him ▸ ⟨hvZ, mem_closedBall_zero_iff.2 hv.le⟩
        have haB : a ∈ B := (hnorm a ha).1 (hae ▸ hv)
        have hqa : ‖q a‖ = 1 := (h.mem_iff a haB).1 ha
        obtain ⟨y, hy, hyq⟩ := h.exists_eq (((‖x‖ : ℝ) : ℂ) * q a) (by
          rw [norm_mul, hqa, mul_one, Complex.norm_real, norm_norm]
          exact hx1')
        have hyn : ‖q y‖ = ‖x‖ := by
          rw [hyq, norm_mul, hqa, mul_one, Complex.norm_real, norm_norm]
        have huy : u (q y) = q a := by
          rw [show u (q y) = ((‖q y‖⁻¹ : ℝ) : ℂ) * q y from rfl, hyn, hyq, ← mul_assoc,
            ← Complex.ofReal_mul, inv_mul_cancel₀ hx0, Complex.ofReal_one, one_mul]
        have hpa : p (q a) = a :=
          h.injOn (h.mem_circle _ (mem_sphere_zero_iff_norm.2 hqa)).1 haB
            (h.mem_circle _ (mem_sphere_zero_iff_norm.2 hqa)).2
        refine ⟨y, ?_⟩
        rw [hEB hy]
        simp only [r, huy, hpa, hae, hyn]
        rw [smul_smul, mul_inv_cancel₀ hx0, one_smul]

/-- Far away the image points are near the pole. -/
theorem tendsto_stereoInv {y : S3} (hy : y.1 3 = 1) :
    Tendsto Knot.stereoInv (cocompact Space) (𝓝 y) := by
  refine (nhds_basis_opens y).tendsto_right_iff.2 fun V hV => ?_
  have hc : IsCompact (Knot.stereoInv ⁻¹' Vᶜ) :=
    Knot.isOpenEmbedding_stereoInv.isInducing.isCompact_preimage'
      hV.2.isClosed_compl.isCompact fun z hz => exists_stereoInv_eq fun h3 => hz <| by
        rw [eq_of_apply_three h3 hy]
        exact hV.1
  filter_upwards [hc.compl_mem_cocompact] with x hx
  exact not_not.1 hx

/-- If a compact space without a point parametrises the zeros of `κ` and goes to infinity near the
point, the space is the cap of the zeros. -/
theorem nonempty_homeomorph_cap {T : Type*} [TopologicalSpace T] [CompactSpace T] [T1Space T]
    {κ : Space → ℝ} {t₀ : T} {j : T → Space} (hj : ContinuousOn j {t₀}ᶜ) (hinj : InjOn j {t₀}ᶜ)
    (him : j '' {t₀}ᶜ = {x | κ x = 0}) (hlim : Tendsto j (𝓝[≠] t₀) (cocompact Space)) :
    Nonempty (T ≃ₜ {y : S3 // cap κ y = 0}) := by
  classical
  have hzero : ∀ t, t ≠ t₀ → κ (j t) = 0 := fun t ht =>
    (him ▸ mem_image_of_mem j ht : j t ∈ {x | κ x = 0})
  let f : T → S3 := fun t => if t = t₀ then pole else Knot.stereoInv (j t)
  have hf0 : f t₀ = pole := if_pos rfl
  have hf1 : ∀ t, t ≠ t₀ → f t = Knot.stereoInv (j t) := fun t ht => if_neg ht
  have hfz : ∀ t, cap κ (f t) = 0 := fun t => by
    by_cases ht : t = t₀
    · rw [ht, hf0, cap_of_pole pole_apply]
    · rw [hf1 t ht, cap_stereoInv_eq_zero_iff, hzero t ht]
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => by
    by_cases ht : t = t₀
    · subst ht
      rw [continuousAt_iff_punctured_nhds, hf0]
      refine ((tendsto_stereoInv pole_apply).comp hlim).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hf1 t ht).symm
    · refine (Knot.continuous_stereoInv.continuousAt.comp
        (hj.continuousAt (isOpen_compl_singleton.mem_nhds ht))).congr ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds ht] with t ht
      exact (hf1 t ht).symm
  let F : T → {y : S3 // cap κ y = 0} := fun t => ⟨f t, hfz t⟩
  have hF : Continuous F := hfc.subtype_mk hfz
  have hbij : Bijective F := by
    refine ⟨fun t t' h => ?_, fun y => ?_⟩
    · replace h : f t = f t' := congrArg Subtype.val h
      by_cases ht : t = t₀ <;> by_cases ht' : t' = t₀
      · rw [ht, ht']
      · rw [ht, hf0, hf1 t' ht'] at h
        exact absurd (h ▸ pole_apply) (Knot.stereoInv_apply_three_ne_one _)
      · rw [ht', hf0, hf1 t ht] at h
        exact absurd (h ▸ pole_apply) (Knot.stereoInv_apply_three_ne_one _)
      · rw [hf1 t ht, hf1 t' ht'] at h
        exact hinj ht ht' (Knot.stereoInv_injective h)
    · by_cases h3 : y.1.1 3 = 1
      · exact ⟨t₀, Subtype.ext (hf0.trans (eq_of_apply_three pole_apply h3))⟩
      · obtain ⟨x, hx⟩ := exists_stereoInv_eq h3
        obtain ⟨t, ht, rfl⟩ : x ∈ j '' {t₀}ᶜ :=
          him ▸ (cap_stereoInv_eq_zero_iff x).1 (hx ▸ y.2)
        exact ⟨t, Subtype.ext ((hf1 t ht).trans hx)⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hbij) hF⟩

end FurtherProofs.StabilisationBall

end
