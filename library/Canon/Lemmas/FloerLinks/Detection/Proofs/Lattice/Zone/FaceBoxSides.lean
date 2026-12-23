/-
Lemmas only: the two sides of the zeros of a placed sheet on a face.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Overlap
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Zone.CubeExtensions
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.PathConnected

/-!
# The two sides of a zero on a face

Next to a zero on a face there is an axis along which the imaginary part grows and along which the
point is inner.  So in a small box in the face either side of the zeros is preconnected, and both
come arbitrarily near along that axis, on every square through the point.

## Main results

* `FloerLinks.Lattice.IsPlacedSheet.exists_zeroBox`
-/

noncomputable section

open Set Filter Topology Grid.Cubical Canon.Sutured
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

/-- A coordinate of a moved point. -/
theorem pointCoord_add_axisUnit (r q : Plane) (z : ℝ × ℝ × ℝ) (t : ℝ) :
    pointCoord q (z + t • axisUnit r) = pointCoord q z + if q = r then t else 0 := by
  rw [pointCoord_add_smul, pointCoord_axisUnit]
  split_ifs <;> simp

/-- A point moved along an axis stays on a square on which it has room along it. -/
theorem add_axisUnit_mem_carrier {s : Square} {z : ℝ × ℝ × ℝ} (hz : z ∈ s.carrier) {r : Plane}
    {n : ℤ} (h₁ : (n : ℝ) < pointCoord r z) (h₂ : pointCoord r z < n + 1) {t : ℝ}
    (ht₁ : (n : ℝ) ≤ pointCoord r z + t) (ht₂ : pointCoord r z + t ≤ n + 1) :
    z + t • axisUnit r ∈ s.carrier := by
  have key : ∀ c, z ∈ closedCube c → z + t • axisUnit r ∈ closedCube c := fun c hc q => by
    obtain ⟨k₁, k₂⟩ := hc q
    rw [pointCoord_add_axisUnit]
    split_ifs with hq
    · subst hq
      have a₁ : (normalCoord q c : ℝ) < n + 1 := lt_of_le_of_lt k₁ h₂
      have a₂ : (n : ℝ) < normalCoord q c + 1 := lt_of_lt_of_le h₁ k₂
      have : normalCoord q c = n := le_antisymm (Int.lt_add_one_iff.1 (by exact_mod_cast a₁))
        (Int.lt_add_one_iff.1 (by exact_mod_cast a₂))
      rw [this]
      exact ⟨ht₁, ht₂⟩
    · rw [add_zero]
      exact ⟨k₁, k₂⟩
  exact mem_carrier_iff.2 ⟨key _ (mem_carrier_iff.1 hz).1, key _ (mem_carrier_iff.1 hz).2⟩

/-- A set in a box around a point that grows to one end of each column and contains that end is
preconnected. -/
theorem isPreconnected_side {h : ℝ × ℝ × ℝ → ℝ} {K : Set (ℝ × ℝ × ℝ)} {r : Plane} {c : ℝ}
    (hconv : Convex ℝ K) (hproj : ∀ z ∈ K, z + (c - pointCoord r z) • axisUnit r ∈ K)
    (hend : ∀ z ∈ K, pointCoord r z = c → 0 < h z)
    (hgrow : ∀ z ∈ K, ∀ t ∈ Icc (0 : ℝ) 1,
      h z ≤ h (z + (t * (c - pointCoord r z)) • axisUnit r)) :
    IsPreconnected {z ∈ K | 0 < h z} := by
  rcases {z ∈ K | 0 < h z}.eq_empty_or_nonempty with e | ⟨w, hwK, -⟩
  · rw [e]
    exact isPreconnected_empty
  have hc : ∀ z, pointCoord r (z + (c - pointCoord r z) • axisUnit r) = c := fun z => by
    rw [pointCoord_add_axisUnit, if_pos rfl]
    ring
  set x₀ := w + (c - pointCoord r w) • axisUnit r
  refine isPreconnected_of_forall x₀ fun z hz => ?_
  set z₁ := z + (c - pointCoord r z) • axisUnit r
  refine ⟨segment ℝ z z₁ ∪ segment ℝ z₁ x₀, union_subset ?_ ?_, .inr (right_mem_segment ℝ z₁ x₀),
    .inl (left_mem_segment ℝ z z₁), IsPreconnected.union z₁ (right_mem_segment ℝ z z₁)
      (left_mem_segment ℝ z₁ x₀) (convex_segment z z₁).isPreconnected
      (convex_segment z₁ x₀).isPreconnected⟩
  · intro u hu
    refine ⟨hconv.segment_subset hz.1 (hproj z hz.1) hu, hz.2.trans_le ?_⟩
    rw [segment_eq_image'] at hu
    obtain ⟨t, ht, rfl⟩ := hu
    simpa [z₁, smul_smul] using hgrow z hz.1 t ht
  · intro u hu
    refine ⟨hconv.segment_subset (hproj z hz.1) (hproj w hwK) hu, hend u
      (hconv.segment_subset (hproj z hz.1) (hproj w hwK) hu) ?_⟩
    obtain ⟨a, b, -, -, hab, rfl⟩ := hu
    have key : pointCoord r (a • z₁ + b • x₀) = a * pointCoord r z₁ + b * pointCoord r x₀ := by
      cases r <;> rfl
    rw [key, hc, hc, ← add_mul, hab, one_mul]

variable {N : ℕ} {κ : ℝ} {L : Layout} {c₀ : Vertex} {P : Piece SphereThree} {φ : SphereThree → ℂ}
  {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {g : Space → ℂ} {G : ℝ × ℝ × ℝ → ℂ}

set_option maxHeartbeats 400000 in
/-- **A box at a zero on a face.**  Some axis, along which the point is inner, meets both sides
next to the point, and in a small neighbourhood in the face both sides are preconnected. -/
theorem IsPlacedSheet.exists_zeroBox (hN : 0 < N) (hac : ∀ u, IsAcuteAt L.sheets u)
    (h : IsPlacedSheet N κ L c₀ P φ e g) {s : Square} {up : Bool}
    (hs : L.IsFaceOf c₀ s up) (hG : IsCubeExtension N g (s.cubeOn up) G) {y : ℝ × ℝ × ℝ}
    (hy : y ∈ s.carrier) (h1 : G y = 1) :
    ∃ (r : Plane) (n : ℤ), (n : ℝ) < pointCoord r y ∧ pointCoord r y < n + 1 ∧
      (∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ U ∈ 𝓝 y, ∃ z ∈ U, 0 < σ * (G z).im ∧
        ∀ t : Square, y ∈ t.carrier → z ∈ t.carrier) ∧
      ∃ K ∈ 𝓝 y, (∀ z ∈ K ∩ s.carrier, 15 / 16 < (G z).re) ∧
        ∀ σ : ℝ, σ = 1 ∨ σ = -1 → IsPreconnected {z ∈ K ∩ s.carrier | 0 < σ * (G z).im} := by
  obtain ⟨r, hr, hD, hn₁, hn₂⟩ := h.exists_faceAxis hN hac hs hG hy h1
  set n := normalCoord r (s.cubeOn up)
  set f := fun z => (G z).im with hf
  set D := fderiv ℝ f y (axisUnit r) with hDdef
  obtain ⟨s₀, hs₀, hs₀D⟩ : ∃ s₀ : ℝ, (s₀ = 1 ∨ s₀ = -1) ∧ 0 < s₀ * D := by
    rcases lt_or_gt_of_ne hD with hneg | hpos
    · exact ⟨-1, .inr rfl, by linarith⟩
    · exact ⟨1, .inl rfl, by linarith⟩
  have hfs : ContDiff ℝ ∞ f := Complex.imCLM.contDiff.comp hG.contDiff
  have hderiv : ∀ z (t : ℝ), HasDerivAt (fun t => s₀ * f (z + t • axisUnit r))
      (s₀ * fderiv ℝ f (z + t • axisUnit r) (axisUnit r)) t := fun z t => by
    have hline : HasDerivAt (fun t : ℝ => z + t • axisUnit r) (axisUnit r) t := by
      simpa using ((hasDerivAt_id t).smul_const (axisUnit r)).const_add z
    exact ((hfs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hline).const_mul s₀
  have hcont : Continuous fun z => s₀ * fderiv ℝ f z (axisUnit r) :=
    continuous_const.mul ((hfs.continuous_fderiv (by simp)).clm_apply continuous_const)
  obtain ⟨ρ, hρ, hball⟩ : ∃ ρ > 0, ∀ z, ‖z - y‖ ≤ ρ →
      0 < s₀ * fderiv ℝ f z (axisUnit r) ∧ 15 / 16 < (G z).re := by
    have hev : ∀ᶠ z in 𝓝 y, 0 < s₀ * fderiv ℝ f z (axisUnit r) ∧ 15 / 16 < (G z).re :=
      ((hcont.tendsto y).eventually (lt_mem_nhds hs₀D)).and
        (((Complex.continuous_re.comp hG.contDiff.continuous).tendsto y).eventually
          (lt_mem_nhds (by simp [h1]; norm_num)))
    obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hev
    exact ⟨ρ, hρ, fun z hz => hball (by rwa [Metric.mem_closedBall, dist_eq_norm])⟩
  obtain ⟨τ, hτ, hτρ, hτ₁, hτ₂⟩ : ∃ τ > 0, τ ≤ ρ ∧ (n : ℝ) < pointCoord r y - τ ∧
      pointCoord r y + τ < n + 1 := by
    refine ⟨min ρ (min (pointCoord r y - n) (n + 1 - pointCoord r y) / 2), ?_, min_le_left _ _,
      ?_, ?_⟩
    · exact lt_min hρ (half_pos (lt_min (by linarith) (by linarith)))
    all_goals
      have := min_le_right ρ (min (pointCoord r y - n) (n + 1 - pointCoord r y) / 2)
      linarith [min_le_left (pointCoord r y - n) ((n : ℝ) + 1 - pointCoord r y),
        min_le_right (pointCoord r y - n) ((n : ℝ) + 1 - pointCoord r y)]
  have hnorm : ∀ z w : ℝ × ℝ × ℝ, ∀ a : ℝ, 0 ≤ a →
      (∀ q, |pointCoord q z - pointCoord q w| ≤ a) → ‖z - w‖ ≤ a := fun z w a _ hq => by
    simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    exact ⟨hq .yz, hq .xz, hq .xy⟩
  -- strict growth along the axis
  have hmono : ∀ z (a b : ℝ), a < b → (∀ t ∈ Icc a b, ‖z + t • axisUnit r - y‖ ≤ ρ) →
      s₀ * f (z + a • axisUnit r) < s₀ * f (z + b • axisUnit r) := fun z a b hab hin =>
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b)
      (fun t _ => (hderiv z t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv z t).hasDerivWithinAt)
      (fun t ht => (hball _ (hin t (interior_subset ht))).1) (left_mem_Icc.2 hab.le)
      (right_mem_Icc.2 hab.le) hab
  have hline : ∀ t : ℝ, |t| ≤ τ → ‖y + t • axisUnit r - y‖ ≤ ρ := fun t ht =>
    hnorm _ _ ρ hρ.le fun q => by
      rw [pointCoord_add_axisUnit]
      split_ifs <;> simp <;> linarith
  have hy0 : s₀ * f y = 0 := by simp [hf, h1]
  refine ⟨r, n, hn₁, hn₂, fun σ hσ U hU => ?_, ?_⟩
  · -- a point of either side on the axis
    have hc : Tendsto (fun t : ℝ => y + t • axisUnit r) (𝓝 0) (𝓝 y) := by
      have := ((continuous_id.smul continuous_const).const_add y).tendsto (0 : ℝ)
        (f := fun t : ℝ => y + t • axisUnit r)
      simpa using this
    obtain ⟨d, hd, hdU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hc hU)
    set t := min d τ
    have ht : 0 < t := lt_min hd hτ
    have hmem : ∀ u : ℝ, |u| ≤ t → y + u • axisUnit r ∈ U ∧
        ∀ x : Square, y ∈ x.carrier → y + u • axisUnit r ∈ x.carrier := fun u hu => by
      refine ⟨hdU (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
                      exact hu.trans (min_le_left _ _)), fun x hx => ?_⟩
      have := abs_le.1 (hu.trans (min_le_right _ _))
      exact add_axisUnit_mem_carrier hx hn₁ hn₂ (by linarith) (by linarith)
    have hin : ∀ u, |u| ≤ t → ‖y + u • axisUnit r - y‖ ≤ ρ := fun u hu =>
      hline u (hu.trans (min_le_right _ _))
    have hup := hmono y 0 t ht fun u hu => hin u (by rw [abs_of_nonneg hu.1]; exact hu.2)
    have hdn := hmono y (-t) 0 (by linarith) fun u hu =>
      hin u (by rw [abs_of_nonpos hu.2]; linarith [hu.1])
    simp only [zero_smul, add_zero] at hup hdn
    rw [hy0] at hup hdn
    have habs : |t| ≤ t ∧ |(-t)| ≤ t := by rw [abs_neg, abs_of_pos ht]; exact ⟨le_rfl, le_rfl⟩
    rcases eq_or_ne σ s₀ with rfl | hne
    · exact ⟨_, (hmem t habs.1).1, hup, (hmem t habs.1).2⟩
    · refine ⟨_, (hmem (-t) habs.2).1, ?_, (hmem (-t) habs.2).2⟩
      rw [show σ = -s₀ by rcases hσ with rfl | rfl <;> rcases hs₀ with rfl | rfl <;> simp_all]
      simpa [hf] using neg_pos.2 hdn
  · -- the box
    have hends : s₀ * f (y + (-τ) • axisUnit r) < 0 ∧ 0 < s₀ * f (y + τ • axisUnit r) := by
      have hup := hmono y 0 τ hτ fun u hu => hline u (by rw [abs_of_nonneg hu.1]; exact hu.2)
      have hdn := hmono y (-τ) 0 (by linarith) fun u hu =>
        hline u (by rw [abs_of_nonpos hu.2]; linarith [hu.1])
      simp only [zero_smul, add_zero] at hup hdn
      rw [hy0] at hup hdn
      exact ⟨hdn, hup⟩
    obtain ⟨ϱ, hϱ, hϱτ, hnear⟩ : ∃ ϱ > 0, ϱ ≤ τ ∧ ∀ u, ‖u‖ ≤ ϱ →
        s₀ * f (y + (-τ) • axisUnit r + u) < 0 ∧ 0 < s₀ * f (y + τ • axisUnit r + u) := by
      have hev : ∀ᶠ u in 𝓝 (0 : ℝ × ℝ × ℝ),
          s₀ * f (y + (-τ) • axisUnit r + u) < 0 ∧ 0 < s₀ * f (y + τ • axisUnit r + u) := by
        have hf0 := hfs.continuous
        refine Filter.Eventually.and ?_ ?_
        · exact ((continuous_const.mul (hf0.comp (continuous_const.add continuous_id))).tendsto
            (0 : ℝ × ℝ × ℝ)).eventually (gt_mem_nhds (by simpa using hends.1))
        · exact ((continuous_const.mul (hf0.comp (continuous_const.add continuous_id))).tendsto
            (0 : ℝ × ℝ × ℝ)).eventually (lt_mem_nhds (by simpa using hends.2))
      obtain ⟨ϱ, hϱ, hball'⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hev
      exact ⟨min ϱ τ, lt_min hϱ hτ, min_le_right _ _, fun u hu => hball'
        (by rw [Metric.mem_closedBall, dist_zero_right]; exact hu.trans (min_le_left _ _))⟩
    set a : Plane → ℝ := fun q => if q = r then τ else ϱ
    set B : Set (ℝ × ℝ × ℝ) := {z | ∀ q, |pointCoord q z - pointCoord q y| ≤ a q}
    have hBn : B ∈ 𝓝 y := by
      refine Filter.mem_of_superset (Metric.closedBall_mem_nhds y hϱ) fun z hz q => ?_
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have hle : |pointCoord q z - pointCoord q y| ≤ ‖z - y‖ := by
        rw [show pointCoord q z - pointCoord q y = pointCoord q (z - y) by cases q <;> rfl]
        exact abs_pointCoord_le q _
      simp only [a]
      split_ifs <;> linarith
    have hBρ : ∀ z ∈ B, ‖z - y‖ ≤ ρ := fun z hz => hnorm z y ρ hρ.le fun q => (hz q).trans (by
      simp only [a]; split_ifs <;> linarith)
    have hconvB : Convex ℝ B := by
      intro z hz w hw α β hα hβ hab q
      have key : pointCoord q (α • z + β • w) = α * pointCoord q z + β * pointCoord q w := by
        cases q <;> rfl
      obtain ⟨z₁, z₂⟩ := abs_le.1 (hz q)
      obtain ⟨w₁, w₂⟩ := abs_le.1 (hw q)
      rw [key, abs_le, show pointCoord q y = α * pointCoord q y + β * pointCoord q y by
        rw [← add_mul, hab, one_mul]]
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left z₁ hα, mul_le_mul_of_nonneg_left w₁ hβ]
      · nlinarith [mul_le_mul_of_nonneg_left z₂ hα, mul_le_mul_of_nonneg_left w₂ hβ]
    have hconv : Convex ℝ (B ∩ s.carrier) :=
      hconvB.inter ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _)))
    refine ⟨B, hBn, fun z hz => (hball z (hBρ z hz.1)).2, fun σ hσ => ?_⟩
    -- to the end on the side of the sign
    set ε := σ * s₀
    have hε : ε = 1 ∨ ε = -1 := by
      rcases hσ with rfl | rfl <;> rcases hs₀ with rfl | rfl <;> simp [ε]
    have hεf : ∀ z, σ * (G z).im = ε * (s₀ * f z) := fun z => by
      rcases hs₀ with rfl | rfl <;> simp [ε, hf]
    simp only [hεf]
    have hslide : ∀ z ∈ B ∩ s.carrier, ∀ u : ℝ, |pointCoord r z + u - pointCoord r y| ≤ τ →
        z + u • axisUnit r ∈ B ∩ s.carrier := fun z hz u hu => by
      refine ⟨fun q => ?_, ?_⟩
      · rw [pointCoord_add_axisUnit]
        by_cases hq : q = r
        · subst hq
          simpa [a] using hu
        · simpa [hq] using hz.1 q
      · have := hz.1 r
        simp only [a, if_pos] at this
        obtain ⟨b₁, b₂⟩ := abs_le.1 this
        obtain ⟨c₁, c₂⟩ := abs_le.1 hu
        exact add_axisUnit_mem_carrier hz.2 (n := n) (by linarith) (by linarith) (by linarith)
          (by linarith)
    refine isPreconnected_side (r := r) (c := pointCoord r y + ε * τ) hconv (fun z hz => ?_)
      (fun z hz hzc => ?_) fun z hz t ht => ?_
    · refine hslide z hz _ ?_
      rcases hε with hε | hε <;> simp [hε, abs_of_pos hτ]
    · -- the end
      set u := z - (y + (ε * τ) • axisUnit r)
      have hu : ‖u‖ ≤ ϱ := by
        refine hnorm _ _ ϱ hϱ.le fun q => ?_
        rw [pointCoord_add_axisUnit]
        by_cases hq : q = r
        · subst hq
          simp [hzc, hϱ.le]
        · simpa [a, hq] using hz.1 q
      have hz' : z = y + (ε * τ) • axisUnit r + u := by simp [u]
      obtain ⟨hlo, hhi⟩ := hnear u hu
      rw [hz']
      rcases hε with hε | hε <;> simp only [hε, one_mul, neg_one_mul, neg_pos]
      exacts [hhi, hlo]
    · rcases (ht.1).eq_or_lt with rfl | ht0
      · simp
      have hbd := hz.1 r
      simp only [a, if_pos] at hbd
      obtain ⟨b₁, b₂⟩ := abs_le.1 hbd
      rcases hε with hε | hε <;> simp only [hε, one_mul, neg_one_mul]
      · rcases (show 0 ≤ pointCoord r y + τ - pointCoord r z by linarith).eq_or_lt with e0 | hpos
        · simp [← e0]
        have := hmono z 0 (t * (pointCoord r y + τ - pointCoord r z)) (mul_pos ht0 hpos) fun u hu =>
          hBρ _ (hslide z hz u (abs_le.2 ⟨by linarith [hu.1],
            by nlinarith [hu.2, ht.2, hpos]⟩)).1
        simp only [zero_smul, add_zero] at this
        exact this.le
      · rcases (show pointCoord r y + -τ - pointCoord r z ≤ 0 by linarith).eq_or_lt with e0 | hneg
        · simp [e0]
        have := hmono z (t * (pointCoord r y + -τ - pointCoord r z)) 0
          (mul_neg_of_pos_of_neg ht0 hneg) fun u hu =>
          hBρ _ (hslide z hz u (abs_le.2 ⟨by nlinarith [hu.1, ht.2, hneg],
            by linarith [hu.2]⟩)).1
        simp only [zero_smul, add_zero] at this
        linarith

end FloerLinks.Lattice

end
