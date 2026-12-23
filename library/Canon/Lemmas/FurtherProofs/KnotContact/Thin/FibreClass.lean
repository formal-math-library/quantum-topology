/-
The fibre classes of discs of the quadric.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.QuadricCurve
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.QuadricZeros
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.FibreSum
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Link

/-!
# Fibre classes of discs of the quadric

The quadric `w ⬝ w = 1` has the coordinates `U = w 0 + i w 1`, `V = w 0 - i w 1` and `Z = w 2` with
`U V = (1 - Z) (1 + Z)`.  Where `U / (1 - Z) = (1 + Z) / V` makes sense it gives frames over a disc,
and where its inverse makes sense it gives others.  Both are frames over the whole disc if the
coordinates have no zeros, and so the third classes of the disc are known.

## Main definition

* `KnotContact.IsSpinor g h a`: two functions of the points of the quadric that give frames near
  `a`.

## Main result

* `KnotContact.LinkCoordinates.IsFibreAngle.sum_eq`: the fibre class.
-/

open Filter Metric Quaternion Set Topology
open scoped ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace KnotContact

open Compactness (Chord stripCylinder)

/-- The product with a turn. -/
theorem mul_halfTurn_re_imI (u : ℍ[ℝ]) (φ : ℝ) :
    (u * (halfTurn φ : ℍ[ℝ])).re = Real.cos (φ / 2) * u.re - Real.sin (φ / 2) * u.imI ∧
      (u * (halfTurn φ : ℍ[ℝ])).imI = Real.cos (φ / 2) * u.imI + Real.sin (φ / 2) * u.re := by
  have key (r : ℍ[ℝ]) (hj : r.imJ = 0) (hk : r.imK = 0) :
      (u * r).re = r.re * u.re - r.imI * u.imI ∧ (u * r).imI = r.re * u.imI + r.imI * u.re := by
    constructor <;> simp [hj, hk] <;> ring
  exact key _ rfl rfl

/-- Two functions of the points of the quadric that give frames near the point `a`. -/
structure IsSpinor (g h : (Fin 3 → ℂ) → ℂ) (a : Fin 3 → ℂ) : Prop where
  left : ContinuousAt g a
  right : ContinuousAt h a
  ne_zero : g a ≠ 0 ∨ h a ≠ 0
  mul_left : h a * (a 0 + Complex.I * a 1) = g a * (1 - a 2)
  mul_right : g a * (a 0 - Complex.I * a 1) = h a * (1 + a 2)

section Spinor

variable {g h : (Fin 3 → ℂ) → ℂ} {a : Fin 3 → ℂ}

theorem IsSpinor.continuousAt (H : IsSpinor g h a) :
    ContinuousAt (fun a => spinorFrame (g a) (h a)) a :=
  ContinuousAt.comp (f := fun a => (g a, h a)) (continuousAt_spinorFrame H.ne_zero)
    (H.left.prodMk H.right)

/-- The frame of a point of the quadric is not opposite to the covector. -/
theorem IsSpinor.adPair_ne {x : Phase} (H : IsSpinor g h (quadricPoint x)) :
    (adPair (spinorFrame (g (quadricPoint x)) (h (quadricPoint x)))).1 ≠ -imQuat (direction x) := by
  rw [adPair_spinorFrame H.ne_zero]
  intro h₀
  have h₁ : spinorVector (g (quadricPoint x)) (h (quadricPoint x)) = -direction x :=
    isometry_imQuat.injective (h₀.trans (QuaternionAlgebra.ext neg_zero rfl rfl rfl))
  have h₂ := inner_spinorVector_direction_pos H.ne_zero H.mul_left H.mul_right
  rw [h₁, inner_neg_left, real_inner_self_eq_norm_sq] at h₂
  linarith [sq_nonneg ‖direction x‖]

/-- The common value of `(a 0 + i a 1) / (1 - a 2)` and `(1 + a 2) / (a 0 - i a 1)`. -/
def spinorQuotient (a : Fin 3 → ℂ) : ℂ :=
  ((a 0 + Complex.I * a 1) * star (1 - a 2) + (1 + a 2) * star (a 0 - Complex.I * a 1)) /
    ((1 - a 2) * star (1 - a 2) + (a 0 - Complex.I * a 1) * star (a 0 - Complex.I * a 1))

theorem isSpinor_spinorQuotient (h : ∑ i, a i ^ 2 = 1)
    (h0 : a 2 ≠ 1 ∨ a 0 - Complex.I * a 1 ≠ 0) : IsSpinor spinorQuotient (fun _ => 1) a := by
  have h₁ : (a 0 + Complex.I * a 1) * (a 0 - Complex.I * a 1) = (1 - a 2) * (1 + a 2) := by
    rw [Fin.sum_univ_three] at h
    linear_combination h - a 1 ^ 2 * Complex.I_sq
  have h₂ : (1 - a 2) * star (1 - a 2) +
      (a 0 - Complex.I * a 1) * star (a 0 - Complex.I * a 1) ≠ 0 := by
    have h₃ : (1 - a 2) * star (1 - a 2) + (a 0 - Complex.I * a 1) * star (a 0 - Complex.I * a 1) =
        (Complex.normSq (1 - a 2) + Complex.normSq (a 0 - Complex.I * a 1) : ℝ) := by
      rw [Complex.ofReal_add, ← Complex.mul_conj, ← Complex.mul_conj]
      rfl
    rw [h₃, Complex.ofReal_ne_zero]
    rcases h0 with h0 | h0
    · exact (add_pos_of_pos_of_nonneg (Complex.normSq_pos.2 (sub_ne_zero.2 h0.symm))
        (Complex.normSq_nonneg _)).ne'
    · exact (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.2 h0)).ne'
  refine ⟨?_, continuousAt_const, .inr one_ne_zero, ?_, ?_⟩
  · unfold spinorQuotient
    fun_prop (disch := exact h₂)
  · rw [spinorQuotient, div_mul_eq_mul_div, eq_div_iff h₂]
    linear_combination star (a 0 - Complex.I * a 1) * h₁
  · rw [spinorQuotient, div_mul_eq_mul_div, div_eq_iff h₂]
    linear_combination star (1 - a 2) * h₁

theorem isSpinor_one (h : ∑ i, a i ^ 2 = 1) (h0 : a 0 + Complex.I * a 1 ≠ 0) :
    IsSpinor (fun _ => 1) (fun a => (1 - a 2) / (a 0 + Complex.I * a 1)) a := by
  rw [Fin.sum_univ_three] at h
  refine ⟨continuousAt_const, by fun_prop (disch := exact h0), .inl one_ne_zero, ?_, ?_⟩
  · rw [div_mul_cancel₀ _ h0, one_mul]
  · rw [div_mul_eq_mul_div, eq_div_iff h0]
    linear_combination h - a 1 ^ 2 * Complex.I_sq

end Spinor

namespace LinkCoordinates

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p}

/-- A frame that is turned about its covector has its third coordinate turned. -/
theorem HasCoordinates.mul_halfTurn {x y : Phase} {g : sphere (0 : ℍ[ℝ]) 1} {v : Fin 3 → ℝ}
    (h : S.HasCoordinates x g v) (hx : x.1 ≠ p)
    (hy : torusPoint K S.normal (v 0) (v 1) = unitCovector y) (φ : ℝ) :
    S.HasCoordinates y (g * halfTurn (2 * φ)) ![v 0, v 1, v 2 + φ] := by
  obtain ⟨hx', -⟩ | ⟨-, h⟩ := h
  · exact absurd hx' hx
  refine Or.inr ⟨hy, (isNearest_iff (frameAt_eq _)).2 ?_⟩
  obtain ⟨r, hr, h₁, h₂⟩ := (isNearest_iff (frameAt_eq v)).1 h
  obtain ⟨h₃, h₄⟩ := mul_halfTurn_re_imI
    (star (S.frame (v 0, v 1) * halfTurn (v 0 + v 1) : sphere (0 : ℍ[ℝ]) 1).1 * g) (2 * φ)
  rw [mul_div_cancel_left₀ φ two_ne_zero, h₁, h₂] at h₃ h₄
  refine ⟨r, hr, (congrArg QuaternionAlgebra.re (mul_assoc _ _ _).symm).trans (h₃.trans ?_),
    (congrArg QuaternionAlgebra.imI (mul_assoc _ _ _).symm).trans (h₄.trans ?_)⟩
  · simp only [Matrix.cons_val]
    rw [Real.cos_add]
    ring
  · simp only [Matrix.cons_val]
    rw [Real.sin_add]
    ring

/-- The frame of an exact framed chord is one over its covector. -/
theorem FramedChord.IsExact.adPair_frame {e : S.FramedChord} (he : e.IsExact) {L : Set Phase}
    {c : Chord L} (hc : e.IsOver (stripCylinder (c, false))) :
    (adPair e.frame).1 = imQuat (direction c.start) := by
  have h := congrArg Prod.snd (hc 0 ⟨le_rfl, Real.pi_pos.le⟩).2
  rw [Complex.zero_im] at h
  rw [he 0 ⟨le_rfl, Real.pi_pos.le⟩, ← h]
  simp [unitCovector, stripCylinder, flowCylinder, direction]

variable {κ : ℤ} {γ : ℝ × ℝ → ℝ} {F : Chord (conormalCone K) → S.FramedChord}
  {c : Chord (conormalCone K)} {k : ℕ} {e : Fin k → Chord (conormalCone K)} {x : Fin k → ℝ}
  {u : ℂ → Phase} {A : Fin (k + 1) → Fin 3 → ℤ}

/-- The points of the cone in the coordinates of the quadric. -/
theorem IsFibreAngle.ne_of_mem (hγ : S.IsFibreAngle κ γ) {y : Phase} (hy : y ∈ conormalCone K) :
    quadricPoint y 0 + Complex.I * quadricPoint y 1 ≠ 0 ∧ quadricPoint y 2 ≠ 1 := by
  obtain ⟨h₀, s, hs, ho⟩ := hy
  obtain ⟨a, ha⟩ := exists_torusPoint S.isSeifertNormal (x := unitCovector y)
    ⟨s, hs, by simp [unitCovector, norm_smul, h₀], by simp [unitCovector, real_inner_smul_left, ho]⟩
  have h := hγ.hasCoordinates a (quadricPoint y) (by rw [ha, quadricPoint_unitCovector h₀])
  exact ⟨h.1, h.2.1⟩

/-- The third classes of a disc from frames that are given by its points. -/
theorem IsFibreAngle.sum_eq_of_isSpinor (hγ : S.IsFibreAngle κ γ)
    (hF : ∀ c, (F c).IsExact ∧ (F c).IsOver (stripCylinder (c, false)))
    {J : Phase → Phase →L[ℝ] Phase} (hu : IsDisc (conormalCone K) J x u (stripCylinder (c, false))
      fun i => stripCylinder (e i, false))
    (hA : S.HasClasses u x (fun i => F (e i)) (F c) A) {w : ℂ → Fin 3 → ℂ}
    (hw : ContinuousOn w upperHalf) (hwu : ∀ z ∈ puncturedHalf x, w z = quadricPoint (u z))
    (hwe : ∀ i, w (x i) = quadricPoint (e i).start)
    (hwc : Tendsto w (cocompact ℂ ⊓ 𝓟 upperHalf) (𝓝 (quadricPoint c.start)))
    {g h : (Fin 3 → ℂ) → ℂ} (hgh : ∀ z ∈ upperHalf, IsSpinor g h (w z))
    (hc : IsSpinor g h (quadricPoint c.start)) {ν : ℝ → ℝ} (hν : Continuous ν) {ν₀ ν₁ : ℝ}
    (hν₀ : Tendsto ν atBot (𝓝 ν₀)) (hν₁ : Tendsto ν atTop (𝓝 ν₁))
    (hνw : ∀ t : ℝ, (∀ i, t ≠ x i) → spinorFrame (g (w t)) (h (w t)) =
      spinorFrame ((w t 0 + Complex.I * w t 1) / (1 - w t 2)) 1 * halfTurn (2 * ν t)) :
    2 * Real.pi * ∑ j, (A j 2 : ℝ) =
      2 * Real.pi * κ * ∑ j, (A j 0 : ℝ) + (ν₁ - ν₀) + (F c).turn γ - ∑ i, (F (e i)).turn γ := by
  have hp (t : ℝ) (ht : ∀ i, t ≠ x i) : (u t).1 ≠ p := by
    obtain ⟨-, s, hs, -⟩ := hu.boundary t ht
    exact hs ▸ S.ne s
  have hd : IsDisc (conormalCone K ∪ fibreCone p) J x u (stripCylinder (c, false))
      fun i => stripCylinder (e i, false) :=
    { hu with boundary := fun s hs => Or.inl (hu.boundary s hs) }
  refine HasClasses.sum_eq hu.strictMono (hd.isFramedDisc (hF c).2 fun i => (hF (e i)).2) hA hp
    (fun i => (hF (e i)).1) (hF c).1 (Q := fun z => spinorFrame (g (w z)) (h (w z)))
    (fun z hz => (hgh z hz).continuousAt.comp_continuousWithinAt (hw z hz))
    (hc.continuousAt.tendsto.comp hwc) (fun z hz hzx => ?_) ?_ (fun i => ?_) hγ.continuous
    hγ.add_left hγ.add_right hν hν₀ hν₁ fun t ht a ha => ?_
  · have h₁ := hgh z hz
    rw [hwu z ⟨hz, hzx⟩] at h₁ ⊢
    exact h₁.adPair_ne
  · rw [(hF c).1.adPair_frame (hF c).2]
    exact hc.adPair_ne
  · have h₁ := hgh (x i) (by simp [upperHalf])
    rw [hwe i] at h₁ ⊢
    rw [(hF (e i)).1.adPair_frame (hF (e i)).2]
    exact h₁.adPair_ne
  · have ht' : (t : ℂ) ∈ puncturedHalf x :=
      ⟨by simp, fun i h₁ => ht i (Complex.ofReal_injective h₁)⟩
    have h₁ := hγ.hasCoordinates a (w t) (by
      rw [hwu t ht', ha, quadricPoint_unitCovector (hu.fibre_ne_zero t ht')])
    rw [hνw t ht]
    exact h₁.2.2.mul_halfTurn (S.ne _) ha (ν t)

/-- **The fibre class of a disc of the quadric.**  Let `U V = 1 - Z ^ 2` be the coordinates of the
points of the disc.  If `V` has no zero where `Z = 1`, then the third class is given by the first
one and by numbers of the chords.  If `U` has no zero and the argument of `1 - Z` grows by `N` turns
along the boundary, then it is greater by `N`. -/
theorem IsFibreAngle.sum_eq (hγ : S.IsFibreAngle κ γ) {k₀ : ℝ → ℝ} (hk : ContDiff ℝ ∞ k₀)
    (hk₀ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) {R : ℝ} (hK : ∀ s, ‖K 0 s‖ ≤ R) (h1 : ∀ a ≤ R ^ 2, k₀ a = 1)
    (hF : ∀ c, (F c).IsExact ∧ (F c).IsOver (stripCylinder (c, false)))
    (hu : IsDisc (conormalCone K) (quadricStructure fun q => k₀ (‖q‖ ^ 2)) x u
      (stripCylinder (c, false)) fun i => stripCylinder (e i, false))
    (hA : S.HasClasses u x (fun i => F (e i)) (F c) A) :
    ((∀ y : ℂ, 0 < y.im →
        quadricPoint (u y) 2 ≠ 1 ∨ quadricPoint (u y) 0 - Complex.I * quadricPoint (u y) 1 ≠ 0) →
      2 * Real.pi * ∑ j, (A j 2 : ℝ) =
        2 * Real.pi * κ * ∑ j, (A j 0 : ℝ) + (F c).turn γ - ∑ i, (F (e i)).turn γ) ∧
    ∀ (ν : ℝ → ℝ) (N : ℤ), Continuous ν →
      (∀ y : ℂ, 0 < y.im → quadricPoint (u y) 0 + Complex.I * quadricPoint (u y) 1 ≠ 0) →
      (∀ y : ℝ, (∀ i, y ≠ x i) → 1 - quadricPoint (u y) 2 =
        ‖1 - quadricPoint (u y) 2‖ * Complex.exp (ν y * Complex.I)) →
      (∃ a, Tendsto ν atBot (𝓝 a) ∧ Tendsto ν atTop (𝓝 (a + 2 * Real.pi * N))) →
      2 * Real.pi * ∑ j, (A j 2 : ℝ) =
        2 * Real.pi * κ * ∑ j, (A j 0 : ℝ) + (F c).turn γ - ∑ i, (F (e i)).turn γ +
          2 * Real.pi * N := by
  obtain ⟨w, hw, hwd, hws, hwu, hwe, hwc⟩ := hu.exists_quadricCurve hk hk₀ hK h1
  have hreal (t : ℝ) (ht : ∀ i, t ≠ x i) : (t : ℂ) ∈ puncturedHalf x :=
    ⟨by simp, fun i h₁ => ht i (Complex.ofReal_injective h₁)⟩
  have hin {z : ℂ} (hz : 0 < z.im) : z ∈ puncturedHalf x := ⟨hz.le, fun i h₁ => by simp [h₁] at hz⟩
  have hcases {z : ℂ} (hz : z ∈ upperHalf) : 0 < z.im ∨ ∃ t : ℝ, t = z :=
    (lt_or_eq_of_le (show 0 ≤ z.im from hz)).imp_right fun h₁ => ⟨z.re, Complex.ext rfl h₁⟩
  -- the boundary and the point at infinity
  have hb (t : ℝ) : w t 0 + Complex.I * w t 1 ≠ 0 ∧ w t 2 ≠ 1 := by
    by_cases ht : ∃ i, t = x i
    · obtain ⟨i, rfl⟩ := ht
      rw [hwe i]
      exact hγ.ne_of_mem (e i).start_mem
    · rw [hwu t (hreal t (not_exists.1 ht))]
      exact hγ.ne_of_mem (hu.boundary t (not_exists.1 ht))
  have hc := hγ.ne_of_mem c.start_mem
  have hcs : ∑ i, quadricPoint c.start i ^ 2 = 1 :=
    sum_quadricPoint_sq (norm_ne_zero_iff.1 (c.norm_start ▸ one_ne_zero))
  constructor
  · intro hV
    have h := hγ.sum_eq_of_isSpinor hF hu hA hw hwu hwe hwc (fun z hz =>
      isSpinor_spinorQuotient (hws z hz) ?_) (isSpinor_spinorQuotient hcs (.inl hc.2))
        continuous_const (ν₀ := 0) tendsto_const_nhds tendsto_const_nhds fun t ht => ?_
    · rwa [sub_zero, add_zero] at h
    · obtain hz | ⟨t, rfl⟩ := hcases hz
      · rw [hwu z (hin hz)]
        exact hV z hz
      · exact .inl (hb t).2
    · have h₁ := (isSpinor_spinorQuotient (hws t (hreal t ht).1) (.inl (hb t).2)).mul_left
      rw [one_mul] at h₁
      rw [h₁, mul_div_cancel_right₀ _ (sub_ne_zero.2 (hb t).2.symm), mul_zero, halfTurn_zero,
        mul_one]
  · rintro ν N hν hU hν' ⟨a, ha, ha'⟩
    have hU' : ∀ z ∈ upperHalf, w z 0 + Complex.I * w z 1 ≠ 0 := fun z hz => by
      obtain hz | ⟨t, rfl⟩ := hcases hz
      · rw [hwu z (hin hz)]
        exact hU z hz
      · exact (hb t).1
    obtain ⟨ψ, hψ, hψU, b, hb₀, hb₁⟩ := hasTurn_zero_of_forall_ne_zero
      (f := fun z => w z 0 + Complex.I * w z 1) (by fun_prop) hU'
      ((tendsto_pi_nhds.1 hwc 0).add ((tendsto_pi_nhds.1 hwc 1).const_mul _)) hc.1
    have h := hγ.sum_eq_of_isSpinor hF hu hA hw hwu hwe hwc (fun z hz =>
      isSpinor_one (hws z hz) (hU' z hz)) (isSpinor_one hcs hc.1) (hν.sub hψ) (ha.sub hb₀)
        (ha'.sub hb₁) fun t ht => ?_
    · linarith
    · have h₁ : 1 - w t 2 ≠ 0 := sub_ne_zero.2 (hb t).2.symm
      have h₂ : HasArg (1 - w t 2) (ν t) := .of_norm_eq h₁ (by
        rw [hwu t (hreal t ht)]
        exact hν' t ht)
      have h₃ : HasArg ((1 - w t 2) / (w t 0 + Complex.I * w t 1)) (ν t - ψ t) :=
        .of_mul (by rwa [mul_div_cancel₀ _ (hb t).1]) (hψU t)
      rw [Pi.sub_apply, ← spinorFrame_mul (.inr one_ne_zero) h₃.ne_zero h₃.norm_eq, one_mul,
        div_mul_div_cancel₀ h₁, div_self (hb t).1]

end LinkCoordinates

end KnotContact

end
