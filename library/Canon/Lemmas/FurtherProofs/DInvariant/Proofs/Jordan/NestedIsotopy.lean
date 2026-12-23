import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Jordan.TorusCoordinates
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.CurveSchoenflies

/-!
# Isotopy between nested Jordan curves

Let `J₀` and `J₁` be Jordan curves of the plane with `J₀` inside `J₁`.  The closed region between
them is `cell J₁ \ inside J₀`.  This file proves that `J₁` is carried onto `J₀` by an isotopy of
the plane that fixes every point outside a compact subset of any given open neighbourhood of that
region.

* `Jordan.IsotopicIn E S T`: some isotopy of the plane, fixing every point outside a compact subset
  of `E`, carries `S` onto `T`.
* `FurtherProofs.DInvariant.Jordan.IsotopicIn.of_image`: the relation may be checked after a
  homeomorphism of the plane.
* `FurtherProofs.DInvariant.Jordan.isotopicIn_of_subset_inside`: the statement above.

The proof makes both curves round and concentric by a homeomorphism of the plane (two applications
of `FurtherProofs.DInvariant.Surface.exists_isotopy_sphere_of_isJordanCurve`), where a radial
isotopy does the work.

This file contains lemmas only; the definition is an auxiliary notion for them.
-/

open Set Metric Topology

namespace FurtherProofs.DInvariant.Jordan

open _root_.Jordan

open FurtherProofs.DInvariant

/-- `IsotopicIn E S T`: there is an isotopy of the plane, starting at the identity and fixing
every point outside a compact subset of `E`, whose last map carries `S` onto `T`. -/
def IsotopicIn (E S T : Set ℂ) : Prop :=
  ∃ K : unitInterval → ℂ ≃ₜ ℂ, Continuous (fun p : unitInterval × ℂ => K p.1 p.2) ∧
    K 0 = Homeomorph.refl ℂ ∧ K 1 '' S = T ∧
    ∃ A : Set ℂ, IsCompact A ∧ A ⊆ E ∧ ∀ t z, z ∉ A → K t z = z

/-- The relation `IsotopicIn` may be checked after a homeomorphism of the plane. -/
theorem IsotopicIn.of_image (e : ℂ ≃ₜ ℂ) {E S T : Set ℂ}
    (h : IsotopicIn (e '' E) (e '' S) (e '' T)) : IsotopicIn E S T := by
  obtain ⟨K, hK, h0, h1, A, hA, hAE, hfix⟩ := h
  refine ⟨fun t => e.trans ((K t).trans e.symm), ?_, ?_, ?_, e.symm '' A, ?_, ?_, ?_⟩
  · exact e.symm.continuous.comp
      (hK.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
  · ext z
    simp [h0]
  · show (fun z => e.symm (K 1 (e z))) '' S = T
    rw [← image_image (fun w => e.symm (K 1 w)) e, ← image_image e.symm (K 1), h1,
      image_image]
    simp
  · exact hA.image e.symm.continuous
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hAE hw
    simpa using hz
  · intro t z hz
    show e.symm (K t (e z)) = z
    have : e z ∉ A := fun h' => hz ⟨e z, h', e.symm_apply_apply z⟩
    rw [hfix t _ this, e.symm_apply_apply]

/-- A compact subset of an open disc about the origin lies in a smaller concentric disc. -/
theorem exists_lt_subset_ball {S : Set ℂ} (hS : IsCompact S) {r : ℝ} (hr : 0 < r)
    (h : S ⊆ ball 0 r) : ∃ b, 0 < b ∧ b < r ∧ S ⊆ ball 0 b := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨r / 2, half_pos hr, half_lt_self hr, empty_subset _⟩
  · obtain ⟨z, hz, hmax⟩ := hS.exists_isMaxOn hne continuous_norm.continuousOn
    have hzr : ‖z‖ < r := mem_ball_zero_iff.1 (h hz)
    refine ⟨(‖z‖ + r) / 2, by positivity, by linarith, fun w hw => ?_⟩
    have : ‖w‖ ≤ ‖z‖ := hmax hw
    rw [mem_ball_zero_iff]
    linarith

/-- A round closed annulus about the origin that lies in an open set lies in it together with a
slightly thicker annulus. -/
theorem exists_annulus_subset {E : Set ℂ} (hE : IsOpen E) {r₀ r₁ : ℝ} (hr₀ : 0 < r₀)
    (h01 : r₀ ≤ r₁) (h : closedBall (0 : ℂ) r₁ \ ball 0 r₀ ⊆ E) :
    ∃ δ, 0 < δ ∧ δ < r₀ ∧ closedBall (0 : ℂ) (r₁ + δ) \ ball 0 (r₀ - δ) ⊆ E := by
  have hcomp : IsCompact (closedBall (0 : ℂ) r₁ \ ball 0 r₀) :=
    (isCompact_closedBall 0 r₁).diff isOpen_ball
  obtain ⟨δ, hδ, hsub⟩ := hcomp.exists_cthickening_subset_open hE h
  refine ⟨min δ (r₀ / 2), lt_min hδ (half_pos hr₀), (min_le_right _ _).trans_lt (half_lt_self hr₀),
    fun z hz => hsub ?_⟩
  have hδ' : min δ (r₀ / 2) ≤ δ := min_le_left _ _
  have hδ'' : min δ (r₀ / 2) ≤ r₀ / 2 := min_le_right _ _
  obtain ⟨hz1, hz2⟩ := hz
  rw [mem_closedBall_zero_iff] at hz1
  rw [mem_ball_zero_iff, not_lt] at hz2
  have hz0 : 0 < ‖z‖ := by linarith
  by_cases h1 : ‖z‖ ≤ r₁
  · by_cases h0 : r₀ ≤ ‖z‖
    · exact self_subset_cthickening _ ⟨mem_closedBall_zero_iff.2 h1, by
        rw [mem_ball_zero_iff, not_lt]; exact h0⟩
    · -- the point lies a little inside the inner circle: compare with its radial projection
      have hn : ‖((r₀ / ‖z‖ : ℝ) : ℂ) * z‖ = r₀ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ hz0.ne']
      refine mem_cthickening_of_dist_le z (((r₀ / ‖z‖ : ℝ) : ℂ) * z) δ _
        ⟨mem_closedBall_zero_iff.2 (hn.le.trans h01), by
          rw [mem_ball_zero_iff, not_lt, hn]⟩ ?_
      have hd : z - ((r₀ / ‖z‖ : ℝ) : ℂ) * z = ((1 - r₀ / ‖z‖ : ℝ) : ℂ) * z := by
        push_cast; ring
      rw [dist_eq_norm, hd, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h2 : 1 - r₀ / ‖z‖ = -((r₀ - ‖z‖) / ‖z‖) := by field_simp; ring
      rw [h2, abs_neg, abs_of_nonneg (by apply div_nonneg <;> linarith),
        div_mul_cancel₀ _ hz0.ne']
      linarith
  · -- the point lies a little outside the outer circle
    have hr₁ : 0 < r₁ := hr₀.trans_le h01
    have hn : ‖((r₁ / ‖z‖ : ℝ) : ℂ) * z‖ = r₁ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hz0.ne']
    refine mem_cthickening_of_dist_le z (((r₁ / ‖z‖ : ℝ) : ℂ) * z) δ _
      ⟨mem_closedBall_zero_iff.2 hn.le, by
        rw [mem_ball_zero_iff, not_lt, hn]; exact h01⟩ ?_
    have hd : z - ((r₁ / ‖z‖ : ℝ) : ℂ) * z = ((1 - r₁ / ‖z‖ : ℝ) : ℂ) * z := by
      push_cast; ring
    rw [dist_eq_norm, hd, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 : 1 - r₁ / ‖z‖ = (‖z‖ - r₁) / ‖z‖ := by field_simp
    rw [h2, abs_of_nonneg (by apply div_nonneg <;> linarith), div_mul_cancel₀ _ hz0.ne']
    linarith

/-- **Nested Jordan curves around the origin.** Let `J₀` lie inside `J₁`, with the origin inside
`J₀`, and let `E` be an open set containing the closed region between the two curves.  Then an
isotopy of the plane that fixes every point outside a compact subset of `E` carries `J₁` onto
`J₀`. -/
theorem isotopicIn_of_subset_inside_of_zero_mem {J₀ J₁ E : Set ℂ} (hJ₀ : IsJordanCurve J₀)
    (hJ₁ : IsJordanCurve J₁) (h01 : J₀ ⊆ inside J₁) (h0 : (0 : ℂ) ∈ inside J₀) (hE : IsOpen E)
    (hsub : cell J₁ \ inside J₀ ⊆ E) : IsotopicIn E J₁ J₀ := by
  -- the inside of `J₀` lies inside `J₁`
  have hin : inside J₀ ⊆ inside J₁ :=
    hJ₁.subset_inside_of_isOpen hJ₀.isOpen_inside
      ((inside_subset_cell J₀).trans (hJ₁.cell_subset_of_subset_inside hJ₀ h01))
  -- make `J₁` round
  obtain ⟨a₁, ha₁, hball₁⟩ : ∃ a > 0, closedBall (0 : ℂ) a ⊆ inside J₁ := by
    obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.1 hJ₁.isOpen_inside 0 (hin h0)
    exact ⟨δ / 2, half_pos hδ, (closedBall_subset_ball (half_lt_self hδ)).trans hδsub⟩
  obtain ⟨R₁, hR₁⟩ := hJ₁.isCompact.isBounded.subset_ball 0
  obtain ⟨K₁, -, -, hK₁1, hK₁in, -⟩ :=
    Surface.exists_isotopy_sphere_of_isJordanCurve hJ₁ ha₁ hball₁ hR₁
  have hr₁ : 0 < 17 * a₁ / 18 := by positivity
  -- the curve `J₀`, carried along, lies in the round disc; make it round too
  have hJ₀' : IsJordanCurve (K₁ 1 '' J₀) := hJ₀.image (K₁ 1)
  have h0' : (0 : ℂ) ∈ inside (K₁ 1 '' J₀) := by
    rw [inside_image]
    exact ⟨0, h0, hK₁in 1 0 (by rw [norm_zero]; exact half_pos ha₁)⟩
  have hsub₁ : K₁ 1 '' J₀ ⊆ ball 0 (17 * a₁ / 18) := by
    have h1 : K₁ 1 '' J₀ ⊆ K₁ 1 '' inside J₁ := image_mono h01
    rwa [← inside_image, hK₁1, inside_sphere hr₁] at h1
  obtain ⟨b₂, hb₂, hb₂r, hJ₀b⟩ := exists_lt_subset_ball hJ₀'.isCompact hr₁ hsub₁
  obtain ⟨a₂, ha₂, hball₂⟩ : ∃ a > 0, closedBall (0 : ℂ) a ⊆ inside (K₁ 1 '' J₀) := by
    obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.1 hJ₀'.isOpen_inside 0 h0'
    exact ⟨δ / 2, half_pos hδ, (closedBall_subset_ball (half_lt_self hδ)).trans hδsub⟩
  obtain ⟨K₂, -, -, hK₂1, -, hK₂out⟩ :=
    Surface.exists_isotopy_sphere_of_isJordanCurve hJ₀' ha₂ hball₂ hJ₀b
  have hr₀ : 0 < 17 * a₂ / 18 := by positivity
  have ha₂b : a₂ < b₂ := by
    have h1 : ((a₂ : ℝ) : ℂ) ∈ inside (K₁ 1 '' J₀) :=
      hball₂ (by rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg ha₂.le])
    have := Surface.norm_lt_of_mem_inside hJ₀' (fun w hw => (mem_ball_zero_iff.1 (hJ₀b hw)).le) h1
    rwa [Complex.norm_real, Real.norm_of_nonneg ha₂.le] at this
  have hr₀₁ : 17 * a₂ / 18 < 17 * a₁ / 18 := by linarith
  -- the change of coordinates: both curves are round and concentric
  have hΨJ₁ : (K₁ 1).trans (K₂ 1) '' J₁ = sphere 0 (17 * a₁ / 18) := by
    show (fun z => K₂ 1 (K₁ 1 z)) '' J₁ = _
    rw [← image_image (K₂ 1) (K₁ 1), hK₁1]
    refine (image_congr fun z hz => ?_).trans (image_id _)
    exact hK₂out 1 z (by rw [mem_sphere_zero_iff_norm.1 hz]; exact hb₂r.le)
  have hΨJ₀ : (K₁ 1).trans (K₂ 1) '' J₀ = sphere 0 (17 * a₂ / 18) := by
    show (fun z => K₂ 1 (K₁ 1 z)) '' J₀ = _
    rw [← image_image (K₂ 1) (K₁ 1), hK₂1]
  -- the round annulus lies in the image of `E`, with some margin
  have hann : closedBall (0 : ℂ) (17 * a₁ / 18) \ ball 0 (17 * a₂ / 18) ⊆
      (K₁ 1).trans (K₂ 1) '' E := by
    have h1 : (K₁ 1).trans (K₂ 1) '' (cell J₁ \ inside J₀) ⊆ (K₁ 1).trans (K₂ 1) '' E :=
      image_mono hsub
    rwa [image_sdiff ((K₁ 1).trans (K₂ 1)).injective, ← cell_image, ← inside_image, hΨJ₁, hΨJ₀,
      cell, inside_sphere hr₁, inside_sphere hr₀, ball_union_sphere] at h1
  obtain ⟨δ, hδ, hδr, hthick⟩ :=
    exists_annulus_subset (((K₁ 1).trans (K₂ 1)).isOpen_image.2 hE) hr₀ hr₀₁.le hann
  -- squeeze the inner margin towards the origin
  obtain ⟨Θ, hΘfix, hΘimg⟩ := exists_homeomorph_radial (ρ := 17 * a₂ / 18 - δ)
    (R := 17 * a₂ / 18) (r := a₂ / 2) (by linarith) (by linarith) (half_pos ha₂) (by linarith)
  -- the radial isotopy
  obtain ⟨K₃, hK₃c, hK₃0, hK₃1, hK₃in, hK₃out⟩ :=
    Surface.exists_isotopy_sphere_of_isJordanCurve (isJordanCurve_sphere hr₁) ha₂
      (by rw [inside_sphere hr₁]; exact closedBall_subset_ball (ha₂b.trans hb₂r))
      (sphere_subset_closedBall.trans
        (closedBall_subset_ball (by linarith : 17 * a₁ / 18 < 17 * a₁ / 18 + δ)))
  apply IsotopicIn.of_image ((K₁ 1).trans (K₂ 1))
  rw [hΨJ₁, hΨJ₀]
  refine ⟨fun t => Θ.trans ((K₃ t).trans Θ.symm), ?_, ?_, ?_,
    closedBall 0 (17 * a₁ / 18 + δ) \ ball 0 (17 * a₂ / 18 - δ),
    (isCompact_closedBall 0 _).diff isOpen_ball, hthick, ?_⟩
  · exact Θ.symm.continuous.comp
      (hK₃c.comp (continuous_fst.prodMk (Θ.continuous.comp continuous_snd)))
  · ext z
    simp [hK₃0]
  · show (fun z => Θ.symm (K₃ 1 (Θ z))) '' sphere 0 (17 * a₁ / 18) = sphere 0 (17 * a₂ / 18)
    have hΘ₁ : Θ '' sphere 0 (17 * a₁ / 18) = sphere 0 (17 * a₁ / 18) :=
      (image_congr fun z hz => hΘfix z (by
        rw [mem_sphere_zero_iff_norm.1 hz]; exact hr₀₁.le)).trans (image_id _)
    have hΘ₀ : Θ.symm '' sphere 0 (17 * a₂ / 18) = sphere 0 (17 * a₂ / 18) := by
      refine (image_congr fun z hz => ?_).trans (image_id _)
      show Θ.symm z = z
      rw [Homeomorph.symm_apply_eq, hΘfix z (mem_sphere_zero_iff_norm.1 hz).ge]
    rw [← image_image (fun w => Θ.symm (K₃ 1 w)) Θ, hΘ₁, ← image_image Θ.symm (K₃ 1), hK₃1,
      hΘ₀]
  · intro t z hz
    show Θ.symm (K₃ t (Θ z)) = z
    rw [Homeomorph.symm_apply_eq]
    by_cases h1 : ‖z‖ < 17 * a₂ / 18 - δ
    · have : Θ z ∈ ball (0 : ℂ) (a₂ / 2) :=
        hΘimg ▸ mem_image_of_mem Θ (mem_ball_zero_iff.2 h1)
      exact hK₃in t _ (mem_ball_zero_iff.1 this)
    · have h2 : 17 * a₁ / 18 + δ < ‖z‖ := by
        by_contra hcon
        exact hz ⟨mem_closedBall_zero_iff.2 (not_lt.1 hcon), by rwa [mem_ball_zero_iff]⟩
      rw [hΘfix z (by linarith)]
      exact hK₃out t z h2.le

/-- **Nested Jordan curves are isotopic near the annulus between them.** Let the Jordan curve
`J₀` lie inside the Jordan curve `J₁`, and let `E` be an open set containing the closed region
between the two curves.  Then an isotopy of the plane that fixes every point outside a compact
subset of `E` carries `J₁` onto `J₀`. -/
theorem isotopicIn_of_subset_inside {J₀ J₁ E : Set ℂ} (hJ₀ : IsJordanCurve J₀)
    (hJ₁ : IsJordanCurve J₁) (h01 : J₀ ⊆ inside J₁) (hE : IsOpen E)
    (hsub : cell J₁ \ inside J₀ ⊆ E) : IsotopicIn E J₁ J₀ := by
  obtain ⟨p, hp⟩ := hJ₀.isConnected_inside.nonempty
  apply IsotopicIn.of_image (Homeomorph.addRight (-p))
  refine isotopicIn_of_subset_inside_of_zero_mem (hJ₀.image _) (hJ₁.image _) ?_ ?_
    ((Homeomorph.addRight (-p)).isOpen_image.2 hE) ?_
  · rw [inside_image]
    exact image_mono h01
  · rw [inside_image]
    exact ⟨p, hp, by simp⟩
  · rw [cell_image, inside_image, ← image_sdiff (Homeomorph.addRight (-p)).injective]
    exact image_mono hsub

end FurtherProofs.DInvariant.Jordan
