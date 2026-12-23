import Canon.Lemmas.EulerStructure.RegionReplace
import Canon.Lemmas.FurtherTheory.ChargeChern.TubeWall

/-!
# The opposite of an opposite

Let a region be bounded by the boundary torus of a tube: the exterior or the solid torus.  The
opposite of a relative vector field on it is homologous to a field in normal form on the collar,
and the opposite of that one is homologous to the first field.

## Main results

* `FurtherTheorems.SurgeryNumber.exists_isOppositeOn_isOppositeOn`
-/

open FurtherTheory.ChargeChern Manifold3.IsChargeStructure Set Knot.Tube
open scoped ContDiff Manifold

noncomputable section

namespace FurtherTheorems.SurgeryNumber

/-- The third coordinate of the collar on the side `β` of the boundary torus, in the coordinates of
the tube. -/
def depth (β : ℝ) (p : ℝ × ℂ) : ℝ := 2 * β * (‖p.2‖ - 1)

/-- The vector which is directed outside along the collar on the side `β`, in the coordinates of the
tube, for the radii from `1 / 4` on. -/
def outward (β : ℝ) (p : ℝ × ℂ) : ℝ × ℂ := (0, ((-β / (2 * max ‖p.2‖ (1 / 4)) : ℝ) : ℂ) * p.2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {L : Knot.Link (𝓡 3) M 1} (T : Knot.Tube L) {β : ℝ} {R : Set M}
  {u ū : ∀ x : M, TangentSpace (𝓡 3) x}

theorem norm_eq_of_depth (hβ : β = 1 ∨ β = -1) (p : ℝ × ℂ) : ‖p.2‖ = 1 + β / 2 * depth β p := by
  rcases hβ with rfl | rfl <;> rw [depth] <;> ring

/-- The points of the collar in the coordinates of the tube. -/
theorem exists_polarMap_eq (hβ : β = 1 ∨ β = -1) (p : ℝ × ℂ) :
    ∃ q : ℝ × ℝ × ℝ, q.2.2 = depth β p ∧ polarMap 1 (β / 2) q = p :=
  ⟨(p.1, Complex.arg p.2, depth β p), rfl, polarMap_arg (norm_eq_of_depth hβ p)⟩

theorem depth_polarMap (hβ : β = 1 ∨ β = -1) {q : ℝ × ℝ × ℝ} (hq : q.2.2 ∈ Icc (0 : ℝ) 1) :
    ‖(polarMap 1 (β / 2) q).2‖ = 1 + β / 2 * q.2.2 ∧ depth β (polarMap 1 (β / 2) q) = q.2.2 := by
  have h0 := hq.1
  have h1 := hq.2
  have hn : ‖(polarMap 1 (β / 2) q).2‖ = 1 + β / 2 * q.2.2 := by
    show ‖((1 + β / 2 * q.2.2 : ℝ) : ℂ) * Complex.exp (q.2.1 * Complex.I)‖ = _
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg]
    rcases hβ with rfl | rfl <;> linarith
  refine ⟨hn, ?_⟩
  rw [depth, hn]
  rcases hβ with rfl | rfl <;> ring

/-- The differential of the collar in the coordinates of the tube. -/
theorem fderiv_collar (hβ : β = 1 ∨ β = -1) {q : ℝ × ℝ × ℝ} (hq : q.2.2 ∈ Icc (0 : ℝ) 1) :
    fderiv ℝ (polarMap 1 (β / 2)) q (0, 0, -1) = outward β (polarMap 1 (β / 2) q) ∧
      fderiv ℝ (polarMap 1 (β / 2)) q (1, 0, 0) = (1, 0) := by
  rw [fderiv_polarMap, fderiv_polarMap]
  refine ⟨Prod.ext rfl ?_, by simp⟩
  have h0 := hq.1
  have h1 := hq.2
  have hr : 1 / 4 < 1 + β / 2 * q.2.2 := by rcases hβ with rfl | rfl <;> linarith
  show _ = ((-β / (2 * max ‖(polarMap 1 (β / 2) q).2‖ (1 / 4)) : ℝ) : ℂ) *
    (((1 + β / 2 * q.2.2 : ℝ) : ℂ) * Complex.exp (q.2.1 * Complex.I))
  have e : ((-β / (2 * (1 + β / 2 * q.2.2)) : ℝ) : ℂ) * ((1 + β / 2 * q.2.2 : ℝ) : ℂ) =
      ((-β / 2 : ℝ) : ℂ) := by
    have h : ∀ r : ℝ, r ≠ 0 → -β / (2 * r) * r = -β / 2 := fun r hr => by field_simp
    rw [← Complex.ofReal_mul, h _ (by linarith)]
  rw [(depth_polarMap hβ hq).1, max_eq_left hr.le]
  simp only [Complex.ofReal_zero, zero_mul, mul_zero, add_zero]
  rw [← mul_assoc, e, mul_neg_one, neg_div]

/-- Opposite fields in the coordinates of the tube. -/
theorem isOppositeOn_collar_iff (hβ : β = 1 ∨ β = -1) :
    IsOppositeOn {collar T 0 β} R u ū ↔
      (∀ p, depth β p ∈ Icc (0 : ℝ) 1 → T.coords 0 u p = outward β p ∧
        T.coords 0 ū p = Real.cos (Real.pi * depth β p) • outward β p +
          Real.sin (Real.pi * depth β p) • ((1 : ℝ), (0 : ℂ))) ∧
      ∀ x ∈ R, (∀ p, depth β p ∈ Icc (0 : ℝ) 1 → T 0 p ≠ x) → ū x = -u x := by
  have hcol : ∀ q : ℝ × ℝ × ℝ, collar T 0 β q = T 0 (polarMap 1 (β / 2) q) :=
    congrFun (Knot.SphereTube.collar_eq_polar T 0 β)
  have hd : ∀ q : ℝ × ℝ × ℝ, q.2.2 ∈ Icc (0 : ℝ) 1 →
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (collar T 0 β) q (0, 0, -1) : EuclideanSpace ℝ (Fin 3)) =
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T 0) (polarMap 1 (β / 2) q)
          (outward β (polarMap 1 (β / 2) q)) ∧
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (collar T 0 β) q (1, 0, 0) : EuclideanSpace ℝ (Fin 3)) =
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T 0) (polarMap 1 (β / 2) q) (1, 0) :=
    fun q hq => by
      rw [Knot.SphereTube.collar_eq_polar, ← (fderiv_collar hβ hq).1, ← (fderiv_collar hβ hq).2]
      exact ⟨T.mfderiv_comp_polarMap 0 1 (β / 2) q _, T.mfderiv_comp_polarMap 0 1 (β / 2) q _⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun p hp => ?_, fun x hx hx' => h2 x hx ?_⟩
    · obtain ⟨q, hq, rfl⟩ := exists_polarMap_eq hβ p
      rw [← hq] at hp ⊢
      obtain ⟨h3, h4⟩ := h1 _ rfl q hp
      obtain ⟨d1, d2⟩ := hd q hp
      rw [d1, hcol] at h3
      have h5 := T.coords_of_eq 0 h3
      rw [← h5]
      refine ⟨rfl, T.coords_add_smul 0 d2 ?_⟩
      rw [hcol] at h4
      exact h4
    · rintro _ rfl q hq rfl
      exact hx' (polarMap 1 (β / 2) q) ((depth_polarMap hβ hq).2 ▸ hq) (hcol q).symm
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun x hx hx' => h2 x hx fun p hp e => ?_⟩
    · rintro _ rfl q hq
      obtain ⟨d1, d2⟩ := hd q hq
      have hq' := (depth_polarMap hβ hq).2
      obtain ⟨h3, h4⟩ := h1 (polarMap 1 (β / 2) q) (hq' ▸ hq)
      rw [hq'] at h4
      have h5 := T.mfderiv_coords 0 (u := u) (polarMap 1 (β / 2) q)
      have h6 := T.mfderiv_coords 0 (u := ū) (polarMap 1 (β / 2) q)
      rw [h3] at h5
      rw [h4] at h6
      set D : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T 0) (polarMap 1 (β / 2) q)
      have e1 : (u (collar T 0 β q) : EuclideanSpace ℝ (Fin 3)) =
          D (outward β (polarMap 1 (β / 2) q)) := by
        rw [hcol]
        exact h5.symm
      have e2 : (ū (collar T 0 β q) : EuclideanSpace ℝ (Fin 3)) =
          D (Real.cos (Real.pi * q.2.2) • outward β (polarMap 1 (β / 2) q) +
            Real.sin (Real.pi * q.2.2) • ((1 : ℝ), (0 : ℂ))) := by
        rw [hcol]
        exact h6.symm
      refine ⟨e1.trans d1.symm, e2.trans (Eq.trans ?_ (congrArg₂
        (fun a b : EuclideanSpace ℝ (Fin 3) => Real.cos (Real.pi * q.2.2) • a +
          Real.sin (Real.pi * q.2.2) • b) e1 d2).symm)⟩
      rw [map_add, map_smul, map_smul]
      rfl
    · obtain ⟨q, hq, rfl⟩ := exists_polarMap_eq hβ p
      exact hx' _ rfl q (hq ▸ hp) (e.symm.trans (hcol q).symm)

/-- The factor of the radius by which the collar on the side `β` is pressed to its boundary. It is
meant for the radii on that side up to `2`: from `1` on if `β = 1`, and up to `1` if `β = -1`. -/
def pressFactor (β r : ℝ) : ℝ := (1 + β * max 0 (2 * β * (r - 1) - 1)) / max r (1 / 2)

/-- The radial deformation which presses the collar on the side `β` to its boundary. -/
def press (β s : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1, ((1 - s + s * pressFactor β ‖p.2‖ : ℝ) : ℂ) * p.2)

theorem continuous_press (β : ℝ) : Continuous fun q : ℝ × ℝ × ℂ => press β q.1 q.2 := by
  have h : Continuous (pressFactor β) :=
    Continuous.div (by fun_prop) (by fun_prop) fun r =>
      (lt_of_lt_of_le (by norm_num) (le_max_right r _)).ne'
  have h1 := h.comp (show Continuous fun q : ℝ × ℝ × ℂ => ‖q.2.2‖ by fun_prop)
  exact (by fun_prop : Continuous fun q : ℝ × ℝ × ℂ => q.2.1).prodMk
    ((Complex.continuous_ofReal.comp ((continuous_const.sub continuous_fst).add
      (continuous_fst.mul h1))).mul (by fun_prop))

/-- The pressed radius. -/
theorem pressFactor_mul (hβ : β = 1 ∨ β = -1) {r : ℝ} (h0 : 0 ≤ r) (h2 : r ≤ 2)
    (hr : 0 ≤ β * (r - 1)) :
    0 ≤ pressFactor β r ∧ 0 ≤ β * (pressFactor β r * r - 1) ∧
      (2 * β * (r - 1) ≤ 1 → pressFactor β r * r = 1) ∧ (r = 2 → pressFactor β r = 1) := by
  have hle := le_max_left (0 : ℝ) (2 * β * (r - 1) - 1)
  have hpos : 0 < max r (1 / 2) := lt_of_lt_of_le (by norm_num) (le_max_right r _)
  have e : pressFactor β r * r =
      (1 + β * max 0 (2 * β * (r - 1) - 1)) * (r / max r (1 / 2)) := by
    rw [pressFactor, div_mul_eq_mul_div, mul_div_assoc]
  rcases hβ with rfl | rfl
  · have hm : r / max r (1 / 2) = 1 := by
      rw [max_eq_left (by linarith), div_self (by linarith)]
    rw [e, hm]
    refine ⟨div_nonneg (by linarith) hpos.le, by linarith, fun h => ?_, ?_⟩
    · rw [max_eq_left (by linarith)]
      norm_num
    · rintro rfl
      norm_num [pressFactor]
  · have hm1 : max 0 (2 * -1 * (r - 1) - 1) ≤ 1 := max_le zero_le_one (by linarith)
    have hr0 : 0 ≤ r / max r (1 / 2) := div_nonneg h0 hpos.le
    have hr1 : r / max r (1 / 2) ≤ 1 := (div_le_one hpos).2 (le_max_left _ _)
    refine ⟨div_nonneg (by linarith) hpos.le, ?_, fun h => ?_, fun h => ?_⟩
    · have h3 := mul_le_one₀ (a := 1 + -1 * max 0 (2 * -1 * (r - 1) - 1)) (by linarith) hr0 hr1
      rw [e]
      linarith
    · rw [e, max_eq_left (by linarith), max_eq_left (by linarith), div_self (by linarith)]
      norm_num
    · linarith

/-- The deformation on the points of the region up to the radius two. -/
theorem norm_press (hβ : β = 1 ∨ β = -1) {p : ℝ × ℂ} (hp : 0 ≤ depth β p) (h2 : ‖p.2‖ ≤ 2) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ depth β (press β s p) ∧ (depth β p ≤ 1 → ‖(press β 1 p).2‖ = 1) ∧
      (‖p.2‖ = 2 ∨ ‖p.2‖ = 1 → press β s p = p) := by
  have h0 := norm_nonneg p.2
  have hp' : 0 ≤ β * (‖p.2‖ - 1) := by rw [depth] at hp; linarith
  obtain ⟨k0, k1, k2, k3⟩ := pressFactor_mul hβ h0 h2 hp'
  have hn : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖(press β s p).2‖ = (1 - s) * ‖p.2‖ + s * (pressFactor β ‖p.2‖ * ‖p.2‖) := fun s hs => by
    have hc : 0 ≤ 1 - s + s * pressFactor β ‖p.2‖ :=
      add_nonneg (by linarith [hs.2]) (mul_nonneg hs.1 k0)
    rw [press, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
    ring
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rw [depth, hn s hs]
    have e : 2 * β * ((1 - s) * ‖p.2‖ + s * (pressFactor β ‖p.2‖ * ‖p.2‖) - 1) =
        2 * ((1 - s) * (β * (‖p.2‖ - 1)) + s * (β * (pressFactor β ‖p.2‖ * ‖p.2‖ - 1))) := by ring
    rw [e]
    exact mul_nonneg zero_le_two (add_nonneg (mul_nonneg (by linarith [hs.2]) hp')
      (mul_nonneg hs.1 k1))
  · rw [hn 1 ⟨zero_le_one, le_rfl⟩, k2 h]
    ring
  · have hk : pressFactor β ‖p.2‖ = 1 := by
      rcases h with h | h
      · exact k3 h
      · simpa [h] using k2 (by rw [h]; norm_num)
    simp [press, hk]

/-- The deformation does not change the outward vector on the points that it moves to the collar. -/
theorem outward_press (hβ : β = 1 ∨ β = -1) {p : ℝ × ℂ} (hp : 0 ≤ depth β p) (h2 : ‖p.2‖ ≤ 2)
    (h1 : depth β (press β 1 p) ≤ 1) :
    outward β (press β 1 p) = outward β p ∧ p.2 ≠ 0 := by
  have h0 := norm_nonneg p.2
  obtain ⟨k0, k1, -, -⟩ := pressFactor_mul hβ h0 h2 (by rw [depth] at hp; linarith)
  have hq : press β 1 p = (p.1, ((pressFactor β ‖p.2‖ : ℝ) : ℂ) * p.2) := by simp [press]
  have hn : ‖(press β 1 p).2‖ = pressFactor β ‖p.2‖ * ‖p.2‖ := by
    rw [hq, norm_mul, Complex.norm_real, Real.norm_of_nonneg k0]
  rw [depth, hn] at h1
  have hk : pressFactor β ‖p.2‖ ≤ 2 := by
    have hr : ‖p.2‖ ≤ max ‖p.2‖ (1 / 2) := le_max_left _ _
    have hr' : 1 / 2 ≤ max ‖p.2‖ (1 / 2) := le_max_right _ _
    rw [pressFactor, div_le_iff₀ (by linarith)]
    rw [depth] at hp
    rcases hβ with rfl | rfl
    · have h3 : max 0 (2 * 1 * (‖p.2‖ - 1) - 1) ≤ 2 * ‖p.2‖ - 1 :=
        max_le (by linarith) (by linarith)
      exact (by linarith : _ ≤ 2 * ‖p.2‖).trans (by linarith)
    · have h3 := le_max_left (0 : ℝ) (2 * -1 * (‖p.2‖ - 1) - 1)
      exact (by linarith : _ ≤ (1 : ℝ)).trans (by linarith)
  have hkr : 1 / 2 ≤ pressFactor β ‖p.2‖ * ‖p.2‖ := by rcases hβ with rfl | rfl <;> linarith
  have hr : 1 / 4 ≤ ‖p.2‖ := by nlinarith
  have hk0 : pressFactor β ‖p.2‖ ≠ 0 := fun h => by
    rw [h, zero_mul] at hkr
    norm_num at hkr
  refine ⟨Prod.ext rfl ?_, norm_pos_iff.1 (by linarith)⟩
  show ((-β / (2 * max ‖(press β 1 p).2‖ (1 / 4)) : ℝ) : ℂ) * (press β 1 p).2 =
    ((-β / (2 * max ‖p.2‖ (1 / 4)) : ℝ) : ℂ) * p.2
  rw [hn, hq, max_eq_left (by linarith), max_eq_left hr, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  have : ‖p.2‖ ≠ 0 := by linarith
  field_simp

/-- The points of the boundary torus in the coordinates of the tube. -/
theorem norm_eq_one_of_collar (hβ : β = 1 ∨ β = -1) {q : ℝ × ℝ × ℝ} (hq : q.2.2 = 0) {p : ℝ × ℂ}
    (e : collar T 0 β q = T 0 p) : ‖p.2‖ = 1 := by
  rw [Knot.SphereTube.collar_eq_polar] at e
  rw [← (T.apply_eq_iff.1 e).2.1]
  exact (depth_polarMap hβ (by rw [hq]; exact ⟨le_rfl, zero_le_one⟩)).1.trans (by rw [hq]; ring)

variable [IsManifold (𝓡 3) ∞ M] [T2Space M]

/-- **A field pressed to the boundary.**  A relative vector field is homologous to the field which
takes on the collar the values of the boundary. -/
theorem exists_homologousOn_press (hβ : β = 1 ∨ β = -1)
    (hR : ∀ p : ℝ × ℂ, T 0 p ∈ R ↔ 0 ≤ depth β p) (hu : IsRelativeOn {collar T 0 β} R u) :
    ∃ v : ∀ x : M, TangentSpace (𝓡 3) x, HomologousOn {collar T 0 β} R u v ∧
      (∀ p, 0 ≤ depth β p → ‖p.2‖ ≤ 2 → T.coords 0 v p = T.coords 0 u (press β 1 p)) ∧
      ∀ x ∈ R, (∀ p, ‖p.2‖ ≤ 2 → T 0 p ≠ x) → v x = u x := by
  have hpress : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, T 0 p ∈ R → ‖p.2‖ ≤ 2 → T 0 (press β s p) ∈ R :=
    fun s hs p hp h2 => (hR _).2 (norm_press hβ ((hR p).1 hp) h2 hs).1
  obtain ⟨v, huv, hin, hoff⟩ := T.exists_homologousOn 2 hu
    (g := fun q => T.coords 0 u (press β q.1 q.2))
    (T.continuousOn_coords 0 (F := fun _ => u) (continuous_press β).continuousOn
      (hu.1.comp ((T.continuous 0).comp (continuous_press β)).continuousOn
        fun q hq => hpress q.1 hq.1 q.2 hq.2.1 hq.2.2))
    (fun s t w => by
      have h := T.coords_add_int_mul 0 (u := u) t 1 (press β s (t, w)).2
      rw [Int.cast_one, one_mul] at h
      exact h)
    (fun p _ _ => by simp [press])
    (fun s hs p hp h2 => by rw [(norm_press hβ ((hR p).1 hp) h2.le hs).2.2 (Or.inl h2)])
    (fun s hs p hp h2 ⟨_, hc, q, hq, e⟩ => by
      rw [(norm_press hβ ((hR p).1 hp) h2 hs).2.2
        (Or.inr (norm_eq_one_of_collar T hβ hq (hc ▸ e)))])
    fun s hs p hp h2 => (T.coords_eq_zero_iff 0).not.2 (hu.2.1 _ (hpress s hs p hp h2))
  exact ⟨v, huv, fun p hp h2 => T.coords_of_eq 0 (hin p ((hR p).2 hp) h2), hoff⟩

/-- **The opposite of the opposite.**  The opposite of a field is homologous to a field in normal
form on the collar, whose opposite is homologous to the first field. -/
theorem exists_isOppositeOn_isOppositeOn (hβ : β = 1 ∨ β = -1)
    (hR : ∀ p : ℝ × ℂ, T 0 p ∈ R ↔ 0 ≤ depth β p) (hu : IsRelativeOn {collar T 0 β} R u)
    (hū : IsRelativeOn {collar T 0 β} R ū) (h : IsOppositeOn {collar T 0 β} R u ū) :
    ∃ v v' : ∀ x : M, TangentSpace (𝓡 3) x, HomologousOn {collar T 0 β} R ū v ∧
      IsOppositeOn {collar T 0 β} R v v' ∧ HomologousOn {collar T 0 β} R u v' := by
  obtain ⟨v, hv, hvin, hvoff⟩ := exists_homologousOn_press T hβ hR hū
  obtain ⟨u', hu', huin, huoff⟩ := exists_homologousOn_press T hβ hR hu
  obtain ⟨h1, h2⟩ := (isOppositeOn_collar_iff T hβ).1 h
  -- the angle of a full turn, first on the collar and then on the points moved to the collar
  let φ : ℝ × ℂ → ℝ := fun p =>
    Real.pi * (min (depth β p) 1 + min (depth β (press β 1 p)) 1)
  let g : ℝ × ℝ × ℂ → ℝ × ℂ := fun q => T.coords 0 u' q.2 +
    (q.1 • ((Real.cos (φ q.2) - 1) • outward β q.2 + Real.sin (φ q.2) • ((1 : ℝ), (0 : ℂ))) +
      (q.1 * (1 - q.1) * (1 - Real.cos (φ q.2))) • ((0 : ℝ), Complex.I * q.2.2))
  have hφ : Continuous φ := by
    have hd : Continuous (depth β) := by unfold depth; fun_prop
    have hp : Continuous (press β 1) := (continuous_press β).comp (Continuous.prodMk_right 1)
    exact continuous_const.mul ((hd.min continuous_const).add ((hd.comp hp).min continuous_const))
  have hg : ContinuousOn g (Icc 0 1 ×ˢ {p | T 0 p ∈ R ∧ ‖p.2‖ ≤ 2}) := by
    have ho : Continuous (outward β) := by
      refine continuous_const.prodMk ((Complex.continuous_ofReal.comp (Continuous.div (by fun_prop)
        (by fun_prop) fun p => ?_)).mul continuous_snd)
      exact (mul_pos two_pos (lt_of_lt_of_le (by norm_num) (le_max_right ‖p.2‖ _))).ne'
    have hφ' : Continuous fun q : ℝ × ℝ × ℂ => φ q.2 := hφ.comp continuous_snd
    have ho' : Continuous fun q : ℝ × ℝ × ℂ => outward β q.2 := ho.comp continuous_snd
    exact (T.continuousOn_coords 0 (F := fun _ => u') continuous_snd.continuousOn
      (hu'.2.1.1.comp ((T.continuous 0).comp continuous_snd).continuousOn fun q hq => hq.2.1)).add
        (by fun_prop : Continuous fun q : ℝ × ℝ × ℂ => _).continuousOn
  have hgu : ∀ s p, Real.cos (φ p) = 1 → Real.sin (φ p) = 0 → g (s, p) = T.coords 0 u' p :=
    fun s p hc hs => by
      simp only [g, hc, hs, sub_self, zero_smul, mul_zero, smul_zero, add_zero]
  -- the angle off the points moved to the collar and on the boundary
  have hφ2 : ∀ p, 0 ≤ depth β p → ‖p.2‖ ≤ 2 → 1 ≤ depth β (press β 1 p) →
      1 < depth β p ∧ Real.cos (φ p) = 1 ∧ Real.sin (φ p) = 0 := fun p hp h2 h3 => by
    have h4 : 1 < depth β p := not_le.1 fun h4 => by
      rw [depth, (norm_press hβ hp h2 ⟨zero_le_one, le_rfl⟩).2.1 h4] at h3
      norm_num at h3
    have h5 : φ p = 2 * Real.pi := by
      simp only [φ]
      rw [min_eq_right h4.le, min_eq_right h3]
      ring
    rw [h5]
    exact ⟨h4, Real.cos_two_pi, Real.sin_two_pi⟩
  have hmem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hin : ∀ p, 0 ≤ depth β p → ‖p.2‖ ≤ 2 → depth β (press β 1 p) ≤ 1 →
      T.coords 0 u' p = outward β p ∧ T.coords 0 v p =
        Real.cos (Real.pi * depth β (press β 1 p)) • outward β p +
          Real.sin (Real.pi * depth β (press β 1 p)) • ((1 : ℝ), (0 : ℂ)) := fun p hp h2 h3 => by
    obtain ⟨h6, h7⟩ := h1 _ ⟨(norm_press hβ hp h2 hmem).1, h3⟩
    rw [huin p hp h2, hvin p hp h2, h6, h7, (outward_press hβ hp h2 h3).1]
    exact ⟨rfl, rfl⟩
  obtain ⟨v', hv', hin', hoff'⟩ := T.exists_homologousOn 2 hu'.2.1 hg
    (fun s t w => by
      have h := T.coords_add_int_mul 0 (u := u') t 1 w
      rw [Int.cast_one, one_mul] at h
      show T.coords 0 u' (t + 2 * Real.pi, w) + _ = T.coords 0 u' (t, w) + _
      rw [h]
      rfl)
    (fun p _ _ => by simp only [g, zero_mul, zero_smul, add_zero])
    (fun s hs p hp h2 => by
      have hp' := (hR p).1 hp
      obtain ⟨-, hc, hs'⟩ := hφ2 p hp' h2.le (by
        rw [(norm_press hβ hp' h2.le hmem).2.2 (Or.inl h2)]
        rw [depth, h2] at hp' ⊢
        rcases hβ with rfl | rfl <;> linarith)
      exact hgu s p hc hs')
    (fun s hs p hp h2 ⟨_, hc, q, hq, e⟩ => by
      have h3 := norm_eq_one_of_collar T hβ hq (hc ▸ e)
      have h4 : φ p = 0 := by
        simp only [φ]
        rw [(norm_press hβ ((hR p).1 hp) h2 hmem).2.2 (Or.inr h3), depth, h3]
        norm_num
      exact hgu s p (by rw [h4, Real.cos_zero]) (by rw [h4, Real.sin_zero]))
    fun s hs p hp h2 => by
      have hp' := (hR p).1 hp
      rcases le_total 1 (depth β (press β 1 p)) with h3 | h3
      · obtain ⟨-, hc, hs'⟩ := hφ2 p hp' h2 h3
        rw [hgu s p hc hs']
        exact (T.coords_eq_zero_iff 0).not.2 (hu'.2.1.2.1 _ hp)
      · intro h0
        obtain ⟨-, hp0⟩ := outward_press hβ hp' h2 h3
        simp only [g, (hin p hp' h2 h3).1] at h0
        have h4 : s * Real.sin (φ p) = 0 := by simpa [outward] using congrArg Prod.fst h0
        have h5 : (((-β / (2 * max ‖p.2‖ (1 / 4)) * (1 + s * (Real.cos (φ p) - 1)) : ℝ) : ℂ) +
            ((s * (1 - s) * (1 - Real.cos (φ p)) : ℝ) : ℂ) * Complex.I) * p.2 = 0 := by
          refine Eq.trans ?_ (congrArg Prod.snd h0)
          simp only [outward, Prod.snd_add, Prod.smul_snd, Complex.real_smul, mul_zero, add_zero]
          push_cast
          ring
        have h6 : ∀ a b : ℝ, (a : ℂ) + b * Complex.I = 0 → a = 0 ∧ b = 0 := fun a b h =>
          ⟨by simpa using congrArg Complex.re h, by simpa using congrArg Complex.im h⟩
        obtain ⟨h7, h8⟩ := h6 _ _ ((mul_eq_zero.1 h5).resolve_right hp0)
        have hβ0 : -β ≠ 0 := by rcases hβ with rfl | rfl <;> norm_num
        have h9 := (mul_eq_zero.1 h7).resolve_left (div_ne_zero hβ0
          (mul_pos two_pos (lt_of_lt_of_le (by norm_num) (le_max_right ‖p.2‖ _))).ne')
        have h10 := Real.sin_sq_add_cos_sq (φ p)
        rcases mul_eq_zero.1 h8 with h | h
        · rcases mul_eq_zero.1 h with h | h
          · rw [h] at h9
            norm_num at h9
          · obtain rfl : s = 1 := by linarith
            rw [one_mul] at h4 h9
            rw [h4, show Real.cos (φ p) = 0 by linarith] at h10
            norm_num at h10
        · rw [show Real.cos (φ p) = 1 by linarith] at h9
          norm_num at h9
  refine ⟨v, v', hv, (isOppositeOn_collar_iff T hβ).2 ⟨fun p hp => ?_, fun x hx hx' => ?_⟩,
    hu'.trans hv'⟩
  · have h2' : ‖p.2‖ ≤ 2 := by
      rw [norm_eq_of_depth hβ p]
      rcases hβ with rfl | rfl <;> linarith [hp.1, hp.2]
    have h3 : depth β (press β 1 p) = 0 := by
      rw [depth, (norm_press hβ hp.1 h2' hmem).2.1 hp.2, sub_self, mul_zero]
    obtain ⟨h4, h5⟩ := hin p hp.1 h2' (h3.trans_le zero_le_one)
    have h6 : φ p = Real.pi * depth β p := by
      simp only [φ]
      rw [h3, min_eq_left hp.2, min_eq_left zero_le_one, add_zero]
    refine ⟨by simpa [h3] using h5, ?_⟩
    rw [T.coords_of_eq 0 (hin' p ((hR p).2 hp.1) h2')]
    simp only [g, h4, h6]
    module
  · by_cases hx2 : ∀ p, ‖p.2‖ ≤ 2 → T 0 p ≠ x
    · rw [hoff' x hx hx2, huoff x hx hx2, hvoff x hx hx2, h2 x hx hx', neg_neg]
    push Not at hx2
    obtain ⟨p, hp2, rfl⟩ := hx2
    have hp := (hR p).1 hx
    have h3 : 1 < depth β p := not_le.1 fun h3 => hx' p ⟨hp, h3⟩ rfl
    suffices h4 : T.coords 0 v' p = -T.coords 0 v p by
      have h5 := T.mfderiv_coords 0 (u := v') p
      rw [h4] at h5
      refine h5.symm.trans ((map_neg (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T 0) p) _).trans ?_)
      exact congrArg Neg.neg (T.mfderiv_coords 0 (u := v) p)
    rw [T.coords_of_eq 0 (hin' p hx hp2)]
    rcases le_or_gt (depth β (press β 1 p)) 1 with h4 | h4
    · obtain ⟨h5, h6⟩ := hin p hp hp2 h4
      have h7 : φ p = Real.pi * depth β (press β 1 p) + Real.pi := by
        simp only [φ]
        rw [min_eq_right h3.le, min_eq_left h4]
        ring
      simp only [g, h5, h6, h7, Real.cos_add_pi, Real.sin_add_pi]
      module
    · obtain ⟨-, hc, hs⟩ := hφ2 p hp hp2 h4.le
      have h5 := h2 (T 0 (press β 1 p)) ((hR _).2 (norm_press hβ hp hp2 hmem).1) fun q hq e => by
        have h6 : q.2 = (press β 1 p).2 := (T.apply_eq_iff.1 e).2.1
        rw [depth, h6] at hq
        exact h4.not_ge hq.2
      rw [hgu 1 p hc hs, huin p hp hp2, hvin p hp hp2, T.coords_eq_symm 0 (u := ū), h5,
        T.coords_eq_symm 0 (u := u)]
      exact (neg_eq_iff_eq_neg.2 (map_neg (T.derivEquiv 0 (press β 1 p)).symm _)).symm

end FurtherTheorems.SurgeryNumber
