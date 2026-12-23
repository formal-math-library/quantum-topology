/-
The balls at infinity of a foam.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.LeftInverse
import Canon.Lemmas.FurtherProofs.FoamMaps.Implant

/-!
# The balls at infinity

The singular set of the cobordism of a foam contains a Hopf link in a ball at infinity for each
time.  The size of these balls may be changed by a diffeomorphism.

## Main result

* `FurtherProofs.FoamMaps.exists_diffeomorph_balls`
-/

open scoped Manifold ContDiff
open Set Metric InstantonWeb InstantonWeb.SphereModel Manifold
open GaugeAnalysis.WebAtlas (coordMap signedPoint_true signedPoint_false norm_le_of_mem_hopfWeb)

noncomputable section

namespace FurtherProofs.FoamMaps

variable {K₀ K₁ : Web} {F : Foam K₀ K₁} {r₀ r₁ : ℝ} {ρ ρ' : ℝ → ℝ}

/-- The coordinates at infinity of the points off the foam. -/
private def offFoam (F : Foam K₀ K₁) : Set SpaceTime :=
  {q | ∀ x, (q.1, x) ∈ F.carrier → toSphere x ≠ fromInfinity q.2}

private theorem isOpen_offFoam (F : Foam K₀ K₁) : IsOpen (offFoam F) := by
  have h1 : Continuous toSphere := signedPoint_true ▸ continuous_signedPoint _
  have h2 : Continuous fromInfinity := signedPoint_false ▸ continuous_signedPoint _
  have h3 : IsCompact ((fun q : SpaceTime => (q.1, toSphere q.2)) '' F.carrier) :=
    F.isCompact_carrier.image (continuous_fst.prodMk (h1.comp continuous_snd))
  have h4 : offFoam F = (fun q : SpaceTime => (q.1, fromInfinity q.2)) ⁻¹'
      ((fun q : SpaceTime => (q.1, toSphere q.2)) '' F.carrier)ᶜ := ext fun q =>
    ⟨fun h ⟨z, hz, e⟩ => h z.2 ((congrArg Prod.fst e) ▸ hz) (congrArg Prod.snd e),
      fun h x hx e => h ⟨_, hx, Prod.ext rfl e⟩⟩
  exact h4 ▸ h3.isClosed.isOpen_compl.preimage (continuous_fst.prodMk (h2.comp continuous_snd))

private theorem radius_eq (hρ : IsBallPath F r₀ r₁ ρ) (hρ' : IsBallPath F r₀ r₁ ρ') {t : ℝ}
    (ht : t ∉ Ioo 0 1) : ρ' t = ρ t := by
  rcases le_or_gt t 0 with h | h
  · rw [hρ.2.2.1 t h, hρ'.2.2.1 t h]
  · have h1 : 1 ≤ t := not_lt.1 fun h2 => ht ⟨h, h2⟩
    rw [hρ.2.2.2.1 t h1, hρ'.2.2.2.1 t h1]

/-- The stretching of the balls at infinity is the end of a family of diffeomorphisms off the
foam. -/
private theorem exists_supportedFamily_stretch (hρ : IsBallPath F r₀ r₁ ρ)
    (hρ' : IsBallPath F r₀ r₁ ρ') : ∃ Φ, IsSupportedFamily (offFoam F) Φ ∧
      (∀ q : SpaceTime, q.1 ∉ Ioo 0 1 → Φ 1 q = q) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        ∀ y ∈ closedBall (0 : Space) (ρ t), Φ 1 (t, y) = (t, (ρ' t / ρ t) • y) := by
  let m (s t : ℝ) : ℝ := 1 + Real.smoothTransition s * (ρ' t / ρ t - 1)
  have hm (s t : ℝ) : 0 < m s t :=
    (convex_Ioi (0 : ℝ)).add_smul_sub_mem (mem_Ioi.2 one_pos) (div_pos (hρ'.2.1 t) (hρ.2.1 t))
      ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hms : ContDiff ℝ ∞ fun p : ℝ × SpaceTime => m p.1 p.2.1 :=
    contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (((hρ'.1.div hρ.1 fun t => (hρ.2.1 t).ne').comp contDiff_snd.fst).sub contDiff_const))
  have hm1 (s t : ℝ) (ht : t ∉ Ioo (0 : ℝ) 1) : m s t = 1 := by
    simp [m, radius_eq hρ hρ' ht, div_self (hρ.2.1 t).ne']
  let f (s : ℝ) (q : SpaceTime) : SpaceTime := (q.1, m s q.1 • q.2)
  let f' (s : ℝ) (q : SpaceTime) : SpaceTime := (q.1, (m s q.1)⁻¹ • q.2)
  have hf : ContDiff ℝ ∞ (Function.uncurry f) :=
    (contDiff_snd.fst).prodMk (hms.smul contDiff_snd.snd)
  have hf' : ContDiff ℝ ∞ (Function.uncurry f') :=
    (contDiff_snd.fst).prodMk ((hms.inv fun p => (hm _ _).ne').smul contDiff_snd.snd)
  have hff (s q) : f' s (f s q) = q := Prod.ext rfl (inv_smul_smul₀ (hm _ _).ne' _)
  let K : Set SpaceTime := (fun q : SpaceTime => (q.1, ρ q.1 • q.2)) '' (Icc 0 1 ×ˢ closedBall 0 1)
  have hK : IsCompact K := (isCompact_Icc.prod (isCompact_closedBall _ _)).image
    (continuous_fst.prodMk ((hρ.1.continuous.comp continuous_fst).smul continuous_snd))
  have h0 (q) : f 0 q = q := by simp [f, m]
  have hder (s y) : Function.Bijective (fderiv ℝ (f s) y) := by
    have h1 : ContDiff ℝ ∞ (f s) := hf.comp (contDiff_const.prodMk contDiff_id)
    have h2 : ContDiff ℝ ∞ (f' s) := hf'.comp (contDiff_const.prodMk contDiff_id)
    rw [← mfderiv_eq_fderiv]
    exact bijective_mfderiv_of_leftInverse (h1.differentiable (by simp) y).mdifferentiableAt
      (h2.differentiable (by simp) _).mdifferentiableAt (.of_forall (hff s)) rfl
  have hmaps : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, f s y ∈ offFoam F := by
    rintro s - _ ⟨⟨t, u⟩, ⟨-, hu⟩, rfl⟩ x hx e
    have h1 := Real.smoothTransition.nonneg s
    have h2 := Real.smoothTransition.le_one s
    have h3 : m s t * ρ t = ρ t + Real.smoothTransition s * (ρ' t - ρ t) := by
      have := (hρ.2.1 t).ne'
      simp only [m]
      field_simp
    have h4 : ‖m s t • ρ t • u‖ ≤ m s t * ρ t := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (hm s t).le, Real.norm_of_nonneg (hρ.2.1 t).le,
        ← mul_assoc]
      exact mul_le_of_le_one_right (mul_pos (hm s t) (hρ.2.1 t)).le (mem_closedBall_zero_iff.1 hu)
    rcases le_total (ρ t) (ρ' t) with h | h
    · refine hρ'.2.2.2.2 t x hx ⟨_, mem_closedBall_zero_iff.2 (h4.trans ?_), e.symm⟩
      nlinarith
    · refine hρ.2.2.2.2 t x hx ⟨_, mem_closedBall_zero_iff.2 (h4.trans ?_), e.symm⟩
      nlinarith
  obtain ⟨Φ, τ, hΦ, -, -, h1, -, -, h2, -, h3⟩ := exists_supportedFamily_extending_fixing hK
    isOpen_univ (subset_univ K) (f := f) hf.contDiffOn (fun q _ => h0 q) (isOpen_offFoam F)
      isOpen_empty (fun s y hy => hy.1.elim) (fun s _ =>
        (Function.LeftInverse.injective (hff s)).injOn) (fun s _ y _ => hder s y)
        (fun s hs y hy => .inl (hmaps s hs y hy))
          (A₀ := {q | q.1 ∉ Ioo 0 1}) (isOpen_Ioo.preimage continuous_fst).isClosed_compl
            (fun s _ y hy => by simp [f, hm1 s y.1 hy.1]) fun s _ y _ hy => hy
  refine ⟨Φ, hΦ, fun q hq => h1 1 q hq, fun t ht y hy => ?_⟩
  have h4 : (t, y) ∈ K := by
    refine ⟨(t, (ρ t)⁻¹ • y), ⟨ht, ?_⟩, Prod.ext rfl (smul_inv_smul₀ (hρ.2.1 t).ne' y)⟩
    rw [mem_closedBall_zero_iff] at hy ⊢
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hρ.2.1 t).le]
    exact inv_mul_le_one_of_le₀ hy (hρ.2.1 t).le
  rw [h3.self_of_nhdsSet _ h4 1, h2]
  simp [f, m]

private theorem smul_mem_hopfLink {r r' : ℝ} (hr : 0 < r) {y : Space} (hy : y ∈ hopfLink r) :
    (r' / r) • y ∈ hopfLink r' := by
  have h1 : r' / r * r = r' := div_mul_cancel₀ _ hr.ne'
  rcases hy with ⟨e, q⟩ | ⟨e, q⟩
  · refine Or.inl ⟨by simp [e], ?_⟩
    simp only [PiLp.smul_apply, smul_eq_mul]
    linear_combination (r' / r) ^ 2 * q - (r' / r * y 0 / 4 - 3 * (r' + r' / r * r) / 64) * h1
  · refine Or.inr ⟨by simp [e], ?_⟩
    simp only [PiLp.smul_apply, smul_eq_mul]
    linear_combination (r' / r) ^ 2 * q + (r' / r * y 0 / 4 + 3 * (r' + r' / r * r) / 64) * h1

private theorem smul_mem_hopfSegment {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') {y : Space}
    (hy : y ∈ hopfSegment r) : (r' / r) • y ∈ hopfSegment r' := by
  have h1 : r' / r * r = r' := div_mul_cancel₀ _ hr.ne'
  have h2 := div_pos hr' hr
  refine ⟨by simp [hy.1], by simp [hy.2.1], ?_, ?_⟩ <;>
    simp only [PiLp.smul_apply, smul_eq_mul]
  · nlinarith [hy.2.2.1]
  · nlinarith [hy.2.2.2]

/-- The arc between the circles of the Hopf link lies in the ball. -/
theorem mem_closedBall_of_mem_hopfSegment {r : ℝ} (hr : 0 < r) {y : Space}
    (hy : y ∈ hopfSegment r) : y ∈ closedBall 0 r := by
  have h1 : ‖y‖ ^ 2 = y 0 ^ 2 := by simp [norm_sq_space, hy.1, hy.2.1]
  refine mem_closedBall_zero_iff.2 (abs_le_of_sq_le_sq' ?_ hr.le).2
  rw [h1]
  nlinarith [hy.2.2.1, hy.2.2.2]

/-- **The balls may be changed** by a diffeomorphism which does not move the foam. -/
theorem exists_diffeomorph_balls (hρ : IsBallPath F r₀ r₁ ρ) (hρ' : IsBallPath F r₀ r₁ ρ') :
    ∃ Θ : CylinderSpace ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ CylinderSpace,
      (∀ p : CylinderSpace, p.1 ∉ Icc 0 1 → Θ p = p) ∧
        Θ ⁻¹' foamSharpSet F ρ' = foamSharpSet F ρ ∧ Θ ⁻¹' markedTube ρ' = markedTube ρ ∧
          Θ ⁻¹' hopfBand ρ' = hopfBand ρ ∧
            ∀ q ∈ F.carrier, Θ (q.1, toSphere q.2) = (q.1, toSphere q.2) := by
  obtain ⟨Φ, hΦ, h1, h2⟩ := exists_supportedFamily_stretch hρ hρ'
  obtain ⟨Θ, h3, h4⟩ := exists_diffeomorph_coordMap false hΦ
  rw [show coordMap false = fromInfinity from signedPoint_false] at h3 h4
  have h5 (p : CylinderSpace) (hp : p.1 ∉ Icc 0 1) : Θ p = p := by
    by_cases h : p.2 ∈ range fromInfinity
    · obtain ⟨y, hy⟩ := h
      have h6 := h3 (p.1, y)
      rw [h1 (p.1, y) fun h => hp (Ioo_subset_Icc_self h), hy] at h6
      exact h6
    · exact h4 p h
  have h6 (t : ℝ) {y : Space} (hy : y ∈ closedBall 0 (ρ t)) :
      Θ (t, fromInfinity y) = (t, fromInfinity ((ρ' t / ρ t) • y)) := by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact (h3 (t, y)).trans (by rw [h2 t ht y hy])
    · rw [radius_eq hρ hρ' fun h => ht (Ioo_subset_Icc_self h), div_self (hρ.2.1 t).ne', one_smul]
      exact h5 _ ht
  have h7 {B : ℝ → Set Space} (hB : ∀ r, 0 < r → B r ⊆ closedBall 0 r)
      (hB' : ∀ r r', 0 < r → 0 < r' → ∀ y ∈ B r, (r' / r) • y ∈ B r') (p : CylinderSpace) :
      (Θ p).2 ∈ fromInfinity '' B (ρ' (Θ p).1) ↔ p.2 ∈ fromInfinity '' B (ρ p.1) := by
    constructor
    · rintro ⟨y, hy, e⟩
      set t := (Θ p).1
      have h8 := hB' _ _ (hρ'.2.1 t) (hρ.2.1 t) y hy
      have h9 := h6 t (hB _ (hρ.2.1 t) h8)
      rw [smul_smul, div_mul_div_cancel₀ (hρ.2.1 t).ne', div_self (hρ'.2.1 t).ne', one_smul,
        e] at h9
      rw [← Θ.injective h9]
      exact mem_image_of_mem _ h8
    · rintro ⟨y, hy, e⟩
      have h8 := h6 p.1 (hB _ (hρ.2.1 _) hy)
      rw [e] at h8
      rw [show Θ p = _ from h8]
      exact mem_image_of_mem _ (hB' _ _ (hρ.2.1 _) (hρ'.2.1 _) y hy)
  have h8 (p : CylinderSpace) (hp : p.2 ∈ toSphere '' {x | (p.1, x) ∈ F.carrier ∨
      p.1 < 0 ∧ x ∈ K₀.carrier ∨ 1 < p.1 ∧ x ∈ K₁.carrier}) : Θ p = p := by
    obtain ⟨x, hx | hx | hx, e⟩ := hp
    · by_cases h : p.2 ∈ range fromInfinity
      · obtain ⟨y, hy⟩ := h
        have h9 := h3 (p.1, y)
        rw [hΦ.eq_of_notMem 1 fun h => h x hx (e.trans hy.symm), hy] at h9
        exact h9
      · exact h4 p h
    · exact h5 p fun h => h.1.not_gt hx.1
    · exact h5 p fun h => h.2.not_gt hx.1
  have h9 {Y : CylinderSpace → Prop} (hY : ∀ p, Y p → Θ p = p) (p : CylinderSpace) :
      Y (Θ p) ↔ Y p := ⟨fun h => Θ.injective (hY _ h) ▸ h, fun h => (hY _ h).symm ▸ h⟩
  refine ⟨Θ, h5, ext fun p => or_congr (h9 h8 p) (h7 ?_ ?_ p), ext (h7 ?_ ?_), ext (h7 ?_ ?_),
    fun q hq => h8 _ (mem_image_of_mem _ (.inl hq))⟩
  · exact fun r hr y hy => mem_closedBall_zero_iff.2
      ((norm_le_of_mem_hopfWeb hr hy).trans (by linarith))
  · exact fun r r' hr _ y => smul_mem_hopfLink hr
  · exact fun r _ => ball_subset_closedBall
  · intro r r' hr hr' y hy
    rw [mem_ball_zero_iff] at hy ⊢
    rw [norm_smul, Real.norm_of_nonneg (div_pos hr' hr).le, div_mul_eq_mul_div, div_lt_iff₀ hr]
    exact mul_lt_mul_of_pos_left hy hr'
  · exact fun r hr y => mem_closedBall_of_mem_hopfSegment hr
  · exact fun r r' hr hr' y => smul_mem_hopfSegment hr hr'

end FurtherProofs.FoamMaps
