/-
Discs with a row of round holes and a round circle, as standard spheres with holes.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.CircleSlide
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.DrawnCut

/-!
# Rows of holes with a circle

A round disc with disjoint round holes of any radii about real points is blown up from a standard
disc with small holes.  A round circle about a real point stays round, and the lowest points of the
circles go to any given points of their lower halves.

## Main result

* `FurtherTheorems.MaximalMarkings.exists_axial_standard`: the homeomorphism.
-/

open Metric Set Filter Topology BordismPresentation Surface.Planar

noncomputable section

namespace FurtherTheorems.MaximalMarkings

/-- A point whose distance from the centre is nearly the radius is near the circle. -/
theorem mem_thickening_sphere {c z : ℂ} {r δ : ℝ} (hr : 0 < r) (hδ : δ ≤ r)
    (h : |dist z c - r| < δ) : z ∈ thickening δ (sphere c r) := by
  have hz : 0 < dist z c := by
    rw [abs_lt] at h
    linarith
  rw [dist_eq_norm] at h hz
  refine mem_thickening_iff.2 ⟨c + (r / ‖z - c‖ : ℝ) * (z - c), ?_, ?_⟩
  · rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hz.ne']
  · have e : z - (c + (r / ‖z - c‖ : ℝ) * (z - c)) = ((‖z - c‖ - r) / ‖z - c‖ : ℝ) * (z - c) := by
      rw [sub_div, div_self hz.ne']
      push_cast
      ring
    rwa [dist_eq_norm, e, norm_mul, Complex.norm_real, norm_div, norm_norm,
      div_mul_cancel₀ _ hz.ne', Real.norm_eq_abs]

variable {ι : Type*} {F : Finset ι} {R₀ e s : ℝ} {c ρ : ι → ℝ} {p : ι → ℂ} {p₀ : ℂ}

/-- **A disc with a row of round holes and a round circle is blown up from a standard one.** -/
theorem exists_axial_standard (hρ : ∀ i ∈ F, 0 < ρ i) (hs : 0 < s)
    (hR : ∀ i ∈ F, closedBall (c i : ℂ) (ρ i) ⊆ ball 0 R₀) (hR' : sphere (e : ℂ) s ⊆ ball 0 R₀)
    (hd : (F : Set ι).PairwiseDisjoint fun i => closedBall (c i : ℂ) (ρ i))
    (hd' : ∀ i ∈ F, Disjoint (sphere (e : ℂ) s) (closedBall (c i : ℂ) (ρ i)))
    (hp : ∀ i ∈ F, dist (p i) (c i) = ρ i ∧ (p i).im < 0) (hp₀ : dist p₀ e = s ∧ p₀.im < 0) :
    ∃ (κ : ℝ) (T : ℂ ≃ₜ ℂ), 0 < κ ∧ IsAxial T ∧
      IsRowDisc (κ * R₀) (F.image fun i => ((κ * c i : ℝ) : ℂ)) ∧
      IsRoundCut (κ * R₀) (F.image fun i => ((κ * c i : ℝ) : ℂ)) (κ * e) (κ * s) ∧
      (∀ z, (‖T z‖ ≤ R₀ ↔ ‖z‖ ≤ κ * R₀) ∧ (‖T z‖ < R₀ ↔ ‖z‖ < κ * R₀)) ∧
      T (-(κ * R₀ : ℝ) * Complex.I) = -R₀ * Complex.I ∧
      (∀ i ∈ F, (∀ z, (dist (T z) (c i) ≤ ρ i ↔ dist z (κ * c i : ℝ) ≤ 1 / 2) ∧
        (dist (T z) (c i) < ρ i ↔ dist z (κ * c i : ℝ) < 1 / 2)) ∧
        T ((κ * c i : ℝ) - Complex.I / 2) = p i) ∧
      (∀ z, dist (T z) e = s ↔ dist z (κ * e : ℝ) = κ * s) ∧
      T ((κ * e : ℝ) - (κ * s : ℝ) * Complex.I) = p₀ := by
  classical
  have hR₀ : 0 < R₀ := by
    obtain ⟨z, hz⟩ := (NormedSpace.sphere_nonempty (x := (e : ℂ))).2 hs.le
    exact (norm_nonneg z).trans_lt (mem_ball_zero_iff.1 (hR' hz))
  -- the closed holes and the circle
  set K : Option ι → Set ℂ := fun o => o.elim (sphere (e : ℂ) s) fun i => closedBall (c i : ℂ) (ρ i)
  have hK : ∀ o ∈ Finset.insertNone F, IsCompact (K o) ∧ K o ⊆ ball 0 R₀ := by
    rintro (_ | i) hi
    · exact ⟨isCompact_sphere _ _, hR'⟩
    · exact ⟨isCompact_closedBall _ _, hR i (Finset.some_mem_insertNone.1 hi)⟩
  have hKd : (Finset.insertNone F : Set (Option ι)).PairwiseDisjoint K := by
    rintro (_ | i) hi (_ | j) hj hne
    · exact absurd rfl hne
    · exact hd' j (Finset.some_mem_insertNone.1 hj)
    · exact (hd' i (Finset.some_mem_insertNone.1 hi)).symm
    · exact hd (Finset.some_mem_insertNone.1 hi) (Finset.some_mem_insertNone.1 hj)
        fun h => hne (congrArg some h)
  -- their neighbourhoods
  obtain ⟨δ, hδ, hδs, hδR, hδd⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ s ∧
      (∀ o ∈ Finset.insertNone F, thickening δ (K o) ⊆ ball 0 R₀) ∧
      (Finset.insertNone F : Set (Option ι)).PairwiseDisjoint fun o => thickening δ (K o) := by
    have hle : ∀ {x : ℝ}, 0 < x → ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ x := fun hx =>
      nhdsWithin_le_nhds (Iic_mem_nhds hx)
    have h₁ : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ o ∈ Finset.insertNone F, thickening δ (K o) ⊆ ball 0 R₀ :=
      (Finset.eventually_all _).2 fun o ho => by
        obtain ⟨x, hx, h⟩ := (hK o ho).1.exists_thickening_subset_open isOpen_ball (hK o ho).2
        exact (hle hx).mono fun δ hδ => (thickening_mono hδ _).trans h
    have h₂ : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ o ∈ Finset.insertNone F, ∀ o' ∈ Finset.insertNone F, o ≠ o' →
        Disjoint (thickening δ (K o)) (thickening δ (K o')) :=
      (Finset.eventually_all _).2 fun o ho => (Finset.eventually_all _).2 fun o' ho' =>
        eventually_imp_distrib_left.2 fun hne => by
          obtain ⟨x, hx, h⟩ :=
            (hKd ho ho' hne).exists_thickenings (hK o ho).1 (hK o' ho').1.isClosed
          exact (hle hx).mono fun δ hδ => h.mono (thickening_mono hδ _) (thickening_mono hδ _)
    obtain ⟨δ, ⟨h₁, h₂, h₃⟩, hδ⟩ := ((h₁.and (h₂.and (hle hs))).and self_mem_nhdsWithin).exists
    exact ⟨δ, hδ, h₃, h₁, fun o ho o' ho' => h₂ o ho o' ho'⟩
  -- the radius of the small holes
  obtain ⟨ε, hε, hεR, hεF⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < R₀ ∧ ∀ i ∈ F, ε < ρ i ∧ |c i| + ε < R₀ ∧
      ∀ j ∈ F, i ≠ j → 2 * ε < |c i - c j| := by
    have hlt : ∀ {x : ℝ}, 0 < x → ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < x := fun hx =>
      nhdsWithin_le_nhds (Iio_mem_nhds hx)
    have hmem : ∀ i ∈ F, (c i : ℂ) ∈ closedBall (c i : ℂ) (ρ i) := fun i hi =>
      mem_closedBall_self (hρ i hi).le
    have h : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i ∈ F, ε < ρ i ∧ |c i| + ε < R₀ ∧
        ∀ j ∈ F, i ≠ j → 2 * ε < |c i - c j| := by
      refine (Finset.eventually_all _).2 fun i hi => (hlt (hρ i hi)).and (.and ?_
        ((Finset.eventually_all _).2 fun j hj => eventually_imp_distrib_left.2 fun hne => ?_))
      · have := mem_ball_zero_iff.1 (hR i hi (hmem i hi))
        rw [Complex.norm_real, Real.norm_eq_abs] at this
        exact (hlt (sub_pos.2 this)).mono fun ε hε => by linarith
      · have : 0 < |c i - c j| := abs_pos.2 <| sub_ne_zero.2 fun e =>
          disjoint_left.1 (hd hi hj hne) (hmem i hi) (e ▸ hmem j hj)
        exact (hlt (half_pos this)).mono fun ε hε => by linarith
    obtain ⟨ε, ⟨h₁, h₂⟩, hε⟩ := (((hlt hR₀).and h).and self_mem_nhdsWithin).exists
    exact ⟨ε, hε, h₁, h₂⟩
  -- the maps near them
  have hloc : ∀ o ∈ Finset.insertNone F, ∃ S : ℂ ≃ₜ ℂ, IsAxial S ∧
      (∀ z ∉ thickening δ (K o), S z = z) ∧
      o.elim ((∀ z, dist (S z) e = dist z e) ∧ S (e - s * Complex.I) = p₀) fun i =>
        (∀ z, (dist (S z) (c i) ≤ ρ i ↔ dist z (c i) ≤ ε) ∧
          (dist (S z) (c i) < ρ i ↔ dist z (c i) < ε)) ∧
          S (c i - ε * Complex.I) = p i := by
    rintro (_ | i) hi
    · obtain ⟨S, hS, hSd, hS₀, hS₁⟩ := exists_axial_slide e (half_pos hδ) (by linarith) hp₀.1 hp₀.2
      refine ⟨S, hS, fun z hz => hS₀ z ?_, hSd, hS₁⟩
      by_contra h
      exact hz (mem_thickening_sphere hs hδs (by linarith))
    · have hi := Finset.some_mem_insertNone.1 hi
      obtain ⟨S, hS, hS₀, hSd, hS₁⟩ := exists_axial_blowUp (c i) hε (hεF i hi).1 hδ (hp i hi).1
        (hp i hi).2
      refine ⟨S, hS, fun z hz => hS₀ z ?_, hSd, hS₁⟩
      have : thickening δ (K (some i)) = ball (c i : ℂ) (δ + ρ i) :=
        thickening_closedBall hδ (hρ i hi).le _
      rw [this, mem_ball, not_lt] at hz
      linarith
  choose! S hS hS₀ hS₁ using hloc
  obtain ⟨T, hT, hT₁, hTU, hT₀⟩ := exists_axial_glue (Finset.insertNone F) hS hS₀ hδd
  have hKU : ∀ o, K o ⊆ thickening δ (K o) := fun o => self_subset_thickening hδ _
  have hball : ∀ v, (‖T v‖ ≤ R₀ ↔ ‖v‖ ≤ R₀) ∧ (‖T v‖ < R₀ ↔ ‖v‖ < R₀) := fun v => by
    by_cases h : ∃ o ∈ Finset.insertNone F, v ∈ thickening δ (K o)
    · obtain ⟨o, ho, hv⟩ := h
      have h₁ := mem_ball_zero_iff.1 (hδR o ho hv)
      have h₂ := mem_ball_zero_iff.1 (hδR o ho ((hTU o ho v).2 hv))
      exact ⟨iff_of_true h₂.le h₁.le, iff_of_true h₂ h₁⟩
    · push Not at h
      rw [hT₀ v h]
      exact ⟨.rfl, .rfl⟩
  have hhole : ∀ i ∈ F, (∀ v, (dist (T v) (c i) ≤ ρ i ↔ dist v (c i) ≤ ε) ∧
      (dist (T v) (c i) < ρ i ↔ dist v (c i) < ε)) ∧ T (c i - ε * Complex.I) = p i := fun i hi => by
    have hi' := Finset.some_mem_insertNone.2 hi
    have hε' := (hεF i hi).1
    have hmem : ∀ v : ℂ, dist v (c i) ≤ ρ i → v ∈ thickening δ (K (some i)) := fun v hv => hKU _ hv
    refine ⟨fun v => ?_, ?_⟩
    · by_cases hv : v ∈ thickening δ (K (some i))
      · rw [hT₁ _ hi' v hv]
        exact (hS₁ _ hi').1 v
      · have h₁ := not_le.1 fun h => hv (hmem v h)
        have h₂ := not_le.1 fun h => hv ((hTU _ hi' v).1 (hmem _ h))
        have h₃ := hε'.trans h₁
        exact ⟨iff_of_false h₂.not_ge h₃.not_ge, iff_of_false h₂.not_gt h₃.not_gt⟩
    · rw [hT₁ _ hi' _ (hmem _ (by simpa [abs_of_pos hε] using hε'.le))]
      exact (hS₁ _ hi').2
  have hcirc : (∀ v, dist (T v) e = s ↔ dist v e = s) ∧ T (e - s * Complex.I) = p₀ := by
    have hn := Finset.none_mem_insertNone (s := F)
    have hmem : ∀ v : ℂ, dist v e = s → v ∈ thickening δ (K none) := fun v hv => hKU _ hv
    refine ⟨fun v => ?_, ?_⟩
    · by_cases hv : v ∈ thickening δ (K none)
      · rw [hT₁ _ hn v hv, (hS₁ _ hn).1]
      · exact iff_of_false (fun h => hv ((hTU _ hn v).1 (hmem _ h))) fun h => hv (hmem v h)
    · rw [hT₁ _ hn _ (hmem _ (by simp [abs_of_pos hs]))]
      exact (hS₁ _ hn).2
  -- the holes get radius `1/2`
  obtain ⟨κ, hκ, hεκ⟩ : ∃ κ : ℝ, 0 < κ ∧ 2 * ε * κ = 1 :=
    ⟨(2 * ε)⁻¹, by positivity, mul_inv_cancel₀ (by positivity)⟩
  set L := axialAffine (2 * ε) 0 (by positivity)
  have hL : ∀ x : ℝ, L (κ * x : ℝ) = x := fun x => by
    rw [axialAffine_apply, Complex.ofReal_zero, add_zero, ← Complex.ofReal_mul, ← mul_assoc, hεκ,
      one_mul]
  have hLd : ∀ (z : ℂ) (x : ℝ), dist (L z) x = 2 * ε * dist z (κ * x : ℝ) := fun z x => by
    rw [← hL x, dist_axialAffine]
  have hLi : ∀ x y : ℝ, L ((κ * x : ℝ) - (κ * y : ℝ) * Complex.I) = x - y * Complex.I := by
    intro x y
    have h : (2 * ε * κ : ℂ) = 1 := by exact_mod_cast hεκ
    rw [axialAffine_apply]
    push_cast
    linear_combination (x - y * Complex.I) * h
  have hle : ∀ {x y : ℝ}, (2 * ε * x ≤ y ↔ x ≤ κ * y) ∧ (2 * ε * x < y ↔ x < κ * y) := by
    intro x y
    have h : κ * (2 * ε * x) = x := by linear_combination x * hεκ
    rw [← mul_le_mul_iff_right₀ hκ, ← mul_lt_mul_iff_right₀ hκ, h]
    exact ⟨.rfl, .rfl⟩
  have hκε : κ * ε = 1 / 2 := by linarith
  have hL0 : ∀ z : ℂ, ‖L z‖ = 2 * ε * ‖z‖ := fun z => by
    rw [axialAffine_apply, Complex.ofReal_zero, add_zero, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hmem : ∀ z ∈ F.image fun i => ((κ * c i : ℝ) : ℂ), z.im = 0 ∧ ‖z‖ + 1 / 2 < κ * R₀ :=
    Finset.forall_mem_image.2 fun i hi => ⟨Complex.ofReal_im _, by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hκ, ← hκε, ← mul_add]
      exact mul_lt_mul_of_pos_left (hεF i hi).2.1 hκ⟩
  have hpw : ((F.image fun i => ((κ * c i : ℝ) : ℂ) : Finset ℂ) : Set ℂ).Pairwise
      fun z w => 1 < dist z w := by
    refine fun z hz w hw => ?_
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hw
    intro hne
    rw [dist_ofReal, ← mul_sub, abs_mul, abs_of_pos hκ]
    have := mul_lt_mul_of_pos_left ((hεF i hi).2.2 j hj fun h => hne (by rw [h])) hκ
    linarith
  refine ⟨κ, L.trans T, hκ, (isAxial_axialAffine _).trans hT, ⟨?_, hmem, hpw⟩,
    ⟨hmem, hpw, mul_pos hκ hs, fun z hz => ?_⟩, fun z => ?_, ?_, fun i hi => ⟨fun z => ?_, ?_⟩,
    fun z => ?_, ?_⟩
  · rw [← hκε]
    exact mul_lt_mul_of_pos_left hεR hκ
  · have hz' : L z ∈ sphere (e : ℂ) s := by
      rw [mem_sphere, hLd, mem_sphere.1 hz, ← mul_assoc, hεκ, one_mul]
    refine ⟨mem_ball_zero_iff.2 (hle.2.1 (hL0 z ▸ mem_ball_zero_iff.1 (hR' hz'))), fun h => ?_⟩
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hw
    refine disjoint_left.1 (hd' i hi) hz' (mem_closedBall.2 ?_)
    rw [mem_closedBall, ← hκε] at hzw
    exact (hLd z _).trans_le ((hle.1.2 hzw).trans (hεF i hi).1.le)
  · rw [Homeomorph.trans_apply, (hball _).1, (hball _).2, hL0]
    exact hle
  · have h := hLi 0 R₀
    rw [mul_zero, Complex.ofReal_zero, zero_sub, zero_sub, ← neg_mul, ← neg_mul] at h
    rw [Homeomorph.trans_apply, h]
    exact hT₀ _ fun o ho h => (mem_ball_zero_iff.1 (hδR o ho h)).ne (by simp [abs_of_pos hR₀])
  · rw [Homeomorph.trans_apply, ((hhole i hi).1 _).1, ((hhole i hi).1 _).2, hLd, ← hκε]
    exact hle
  · have h := hLi (c i) ε
    rw [hκε] at h
    rw [Homeomorph.trans_apply, ← (hhole i hi).2, ← h]
    congr 2
    push_cast
    ring
  · rw [Homeomorph.trans_apply, hcirc.1, hLd]
    exact ⟨fun h => by linear_combination κ * h - dist z (κ * e : ℝ) * hεκ,
      fun h => by linear_combination 2 * ε * h + s * hεκ⟩
  · rw [Homeomorph.trans_apply, hLi, hcirc.2]

end FurtherTheorems.MaximalMarkings
