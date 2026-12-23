/-
Twisting a framing about its first vector: what changes in a framed Heegaard diagram.
-/
import Canon.Kuperberg.FramedDiagram
import Canon.Lemmas.Kuperberg.FrameTwistDefs
import Canon.Lemmas.Kuperberg.FramedSaddleCircle

/-!
# Twisting a framing about its first vector

Let `F = (b₁, b₂, b₃)` be a frame field on a 3-manifold and `r` a continuous real function. The
twisted frame field `Kuperberg.twistFrame F r` keeps `b₁` and turns `b₂`, `b₃` in their plane by
`r` full turns. In a framed Heegaard diagram this changes neither the combing nor the rotations
of the circles; the twist of a circle at a point `p` changes by `-r p`.

## Main results

* `Kuperberg.isFraming_twistFrame`: the twisted frame field of a framing is a framing.
* `Kuperberg.IsCircleRotation.twist`: rotation and twist along a circle for the twisted frame.
* `Kuperberg.IsFramedHeegaardCode.twist`: if `r` takes integer values at the base points and at
  the crossings, the twisted framing has the same integers of the circles and the same first
  integers of the crossings, and the second integer of a crossing changes by the value of `r` at
  the base point of its upper circle minus the value at the base point of its lower circle.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter

namespace Kuperberg

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {r : M → ℝ}

/-! ### Coordinates in the twisted frame -/

/-- The inverse of the rotation preserves scalar products. -/
theorem inner_planeTurn_symm (a : ℝ) (v w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ ((planeTurn a).symm v) ((planeTurn a).symm w) = inner ℝ v w := by
  have hcs := Real.cos_sq_add_sin_sq (2 * π * a)
  simp only [PiLp.inner_apply, planeTurn_symm_apply, Fin.sum_univ_three]
  simp
  linear_combination (v 1 * w 1 + v 2 * w 2) * hcs

omit [IsManifold I ∞ M] in
/-- The coordinates of a tangent vector in the twisted frame: the coordinates in the frame,
turned back. -/
theorem twistFrame_symm_apply (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p)
    (r : M → ℝ) (p : M) (w : TangentSpace I p) :
    (twistFrame F r p).symm w = (planeTurn (r p)).symm ((F p).symm w) :=
  rfl

omit [IsManifold I ∞ M] in
/-- The derivatives of a function along the vectors of the twisted frame. -/
theorem frameGradient_twistFrame (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p)
    (r : M → ℝ) (h : M → ℝ) (p : M) :
    frameGradient (twistFrame F r) h p 0 = frameGradient F h p 0 ∧
      frameGradient (twistFrame F r) h p 1 =
        Real.cos (2 * π * r p) * frameGradient F h p 1 +
          Real.sin (2 * π * r p) * frameGradient F h p 2 ∧
      frameGradient (twistFrame F r) h p 2 =
        -(Real.sin (2 * π * r p) * frameGradient F h p 1) +
          Real.cos (2 * π * r p) * frameGradient F h p 2 := by
  have e0 : planeTurn (r p) (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
    rw [planeTurn_apply]
    ext i
    fin_cases i <;> simp
  have e1 : planeTurn (r p) (EuclideanSpace.single 1 1) =
      Real.cos (2 * π * r p) • EuclideanSpace.single 1 1 +
        Real.sin (2 * π * r p) • EuclideanSpace.single 2 1 := by
    rw [planeTurn_apply]
    ext i
    fin_cases i <;> simp
  have e2 : planeTurn (r p) (EuclideanSpace.single 2 1) =
      -Real.sin (2 * π * r p) • EuclideanSpace.single 1 1 +
        Real.cos (2 * π * r p) • EuclideanSpace.single 2 1 := by
    rw [planeTurn_apply]
    ext i
    fin_cases i <;> simp
  have key : ∀ i, frameGradient (twistFrame F r) h p i =
      mfderiv I 𝓘(ℝ, ℝ) h p (F p (planeTurn (r p) (EuclideanSpace.single i 1))) := fun i => rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [key, e0]
    rfl
  · rw [key, e1, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
    rfl
  · rw [key, e2, map_add, map_smul, map_smul, map_add, map_smul, map_smul, neg_smul]
    rfl

omit [IsManifold I ∞ M] in
/-- The squares of the derivatives along the frame vectors have the same sum for the twisted
frame. -/
theorem sum_frameGradient_twistFrame_sq
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (r : M → ℝ) (h : M → ℝ)
    (p : M) :
    ∑ i, frameGradient (twistFrame F r) h p i ^ 2 = ∑ i, frameGradient F h p i ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := frameGradient_twistFrame F r h p
  have hcs := Real.cos_sq_add_sin_sq (2 * π * r p)
  rw [Fin.sum_univ_three, Fin.sum_univ_three, h0, h1, h2]
  linear_combination (frameGradient F h p 1 ^ 2 + frameGradient F h p 2 ^ 2) * hcs

omit [IsManifold I ∞ M] in
/-- The first vector of the twisted frame is normal to a level surface exactly where the first
vector of the frame is. -/
theorem isCombingZero_twistFrame_iff
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (r : M → ℝ) (h : M → ℝ)
    (p : M) :
    IsCombingZero (twistFrame F r) h p ↔ IsCombingZero F h p := by
  obtain ⟨-, h1, h2⟩ := frameGradient_twistFrame F r h p
  have hcs := Real.cos_sq_add_sin_sq (2 * π * r p)
  unfold IsCombingZero
  rw [h1, h2]
  constructor
  · rintro ⟨ha, hb⟩
    constructor
    · linear_combination Real.cos (2 * π * r p) * ha - Real.sin (2 * π * r p) * hb -
        frameGradient F h p 1 * hcs
    · linear_combination Real.sin (2 * π * r p) * ha + Real.cos (2 * π * r p) * hb -
        frameGradient F h p 2 * hcs
  · rintro ⟨ha, hb⟩
    rw [ha, hb]
    simp

omit [IsManifold I ∞ M] in
/-- The velocity of a closed curve in the twisted frame: the velocity in the frame, turned
back. -/
theorem frameVelocity_twistFrame
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (r : M → ℝ)
    (c : Circle → M) (τ : ℝ) :
    frameVelocity (twistFrame F r) c τ =
      (planeTurn (r (c (Circle.exp τ)))).symm (frameVelocity F c τ) :=
  rfl

omit [IsManifold I ∞ M] in
/-- The quantity which with the first coordinate of the velocity gives the angle from the
combing to a curve is the same for the twisted frame. -/
theorem frameVelocity_twistFrame_cross
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (r : M → ℝ) (h : M → ℝ)
    (c : Circle → M) (τ : ℝ) :
    frameVelocity (twistFrame F r) c τ 1 *
          frameGradient (twistFrame F r) h (c (Circle.exp τ)) 2 -
        frameVelocity (twistFrame F r) c τ 2 *
          frameGradient (twistFrame F r) h (c (Circle.exp τ)) 1 =
      frameVelocity F c τ 1 * frameGradient F h (c (Circle.exp τ)) 2 -
        frameVelocity F c τ 2 * frameGradient F h (c (Circle.exp τ)) 1 := by
  obtain ⟨-, h1, h2⟩ := frameGradient_twistFrame F r h (c (Circle.exp τ))
  have hcs := Real.cos_sq_add_sin_sq (2 * π * r (c (Circle.exp τ)))
  have v1 : frameVelocity (twistFrame F r) c τ 1 =
      Real.cos (2 * π * r (c (Circle.exp τ))) * frameVelocity F c τ 1 +
        Real.sin (2 * π * r (c (Circle.exp τ))) * frameVelocity F c τ 2 := by
    rw [frameVelocity_twistFrame, planeTurn_symm_apply]
    rfl
  have v2 : frameVelocity (twistFrame F r) c τ 2 =
      -(Real.sin (2 * π * r (c (Circle.exp τ))) * frameVelocity F c τ 1) +
        Real.cos (2 * π * r (c (Circle.exp τ))) * frameVelocity F c τ 2 := by
    rw [frameVelocity_twistFrame, planeTurn_symm_apply]
    rfl
  rw [v1, v2, h1, h2]
  linear_combination (frameVelocity F c τ 1 * frameGradient F h (c (Circle.exp τ)) 2 -
    frameVelocity F c τ 2 * frameGradient F h (c (Circle.exp τ)) 1) * hcs

/-! ### The twisted frame field of a framing -/

/-- The twisted frame field of a framing, for a continuous function, is a framing for the same
orientation. -/
theorem isFraming_twistFrame {o : Manifold.Orientation I M} (hF : Manifold.IsFraming o F)
    (hr : Continuous r) : Manifold.IsFraming o (twistFrame F r) := by
  have hturn : Continuous fun q : M × EuclideanSpace ℝ (Fin 3) => planeTurn (r q.1) q.2 := by
    have hc : Continuous fun q : M × EuclideanSpace ℝ (Fin 3) =>
        Real.cos (2 * π * r q.1) :=
      Real.continuous_cos.comp (continuous_const.mul (hr.comp continuous_fst))
    have hs : Continuous fun q : M × EuclideanSpace ℝ (Fin 3) =>
        Real.sin (2 * π * r q.1) :=
      Real.continuous_sin.comp (continuous_const.mul (hr.comp continuous_fst))
    have hv : ∀ k : Fin 3, Continuous fun q : M × EuclideanSpace ℝ (Fin 3) => q.2 k :=
      fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_snd
    refine (PiLp.homeomorph 2 _).comp_continuous_iff.1 (continuous_pi fun i => ?_)
    fin_cases i
    · exact (hv 0).congr fun q => by
        show q.2 0 = (planeTurn (r q.1) q.2) 0
        rw [planeTurn_apply]
        rfl
    · exact (((hc.mul (hv 1)).sub (hs.mul (hv 2)))).congr fun q => by
        show _ = (planeTurn (r q.1) q.2) 1
        rw [planeTurn_apply]
        rfl
    · exact (((hs.mul (hv 1)).add (hc.mul (hv 2)))).congr fun q => by
        show _ = (planeTurn (r q.1) q.2) 2
        rw [planeTurn_apply]
        rfl
  refine ⟨hF.1.comp (continuous_fst.prodMk hturn), fun p => ?_⟩
  refine (Manifold.Orientation.map_trans_apply _ (F p) _).trans ?_
  have key : ∀ x : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))),
      _root_.Orientation.map _ (planeTurn (r p)) x = x := fun x =>
    (_root_.Orientation.map_eq_iff_det_pos x _ (Fintype.card_fin _)).2
      (by rw [det_planeTurn]; exact one_pos)
  exact (congrArg _ (key _)).trans (hF.2 p)

/-! ### Rotation and twist along a circle -/

section Circle

variable {h : M → ℝ} {c : Circle → M} {σ θ ψ₀ : ℝ} {ϑ ψ : ℝ → ℝ}

omit [IsManifold I ∞ M] in
/-- Rotation and twist along a circle for the twisted frame: the rotation is the same, and the
twist at the point `p` changes by `-r p`. -/
theorem IsCircleRotation.twist (hc : IsCircleRotation F h c σ ϑ ψ θ ψ₀) (hr : Continuous r)
    (hψ₀ : ∀ z : ℤ, ψ₀ - r (c 1) ≠ z) :
    IsCircleRotation (twistFrame F r) h c σ ϑ (fun τ => ψ τ - r (c (Circle.exp τ))) θ
      (ψ₀ - r (c 1)) := by
  obtain ⟨hsm, hϑc, hψc, hang, hϑ0, hϑ2, hψ0, hψ2, -, hg1, hg2, hg0⟩ := hc
  have hrc : Continuous fun τ : ℝ => r (c (Circle.exp τ)) := hr.comp hsm.continuous
  have hr0 : Tendsto (fun τ : ℝ => r (c (Circle.exp τ))) (𝓝[>] 0) (𝓝 (r (c 1))) := by
    have h1 := (hrc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [Circle.exp_zero] at h1
  have hr2 : Tendsto (fun τ : ℝ => r (c (Circle.exp τ))) (𝓝[<] (2 * π)) (𝓝 (r (c 1))) := by
    have h1 := (hrc.tendsto (2 * π)).mono_left (nhdsWithin_le_nhds (s := Iio (2 * π)))
    rwa [Circle.exp_two_pi] at h1
  obtain ⟨hb0, hb1, hb2⟩ := frameGradient_twistFrame F r h (c 1)
  refine ⟨hsm, hϑc, hψc.sub hrc.continuousOn, fun τ hτ => ⟨?_, ?_⟩, hϑ0, hϑ2, hψ0.sub hr0, ?_,
    hψ₀, ?_, ?_, ?_⟩
  · have h0 : frameVelocity (twistFrame F r) c τ 0 = frameVelocity F c τ 0 := by
      rw [frameVelocity_twistFrame, planeTurn_symm_apply]
      rfl
    rw [h0, sum_frameGradient_twistFrame_sq, frameVelocity_twistFrame_cross]
    exact (hang τ hτ).1
  · obtain ⟨-, ha1, ha2⟩ := frameGradient_twistFrame F r h (c (Circle.exp τ))
    have h1 := (hang τ hτ).2.rotate (-(2 * π * r (c (Circle.exp τ))))
    rw [Real.cos_neg, Real.sin_neg] at h1
    have e1 : frameGradient (twistFrame F r) h (c (Circle.exp τ)) 1 =
        frameGradient F h (c (Circle.exp τ)) 1 * Real.cos (2 * π * r (c (Circle.exp τ))) -
          frameGradient F h (c (Circle.exp τ)) 2 *
            -Real.sin (2 * π * r (c (Circle.exp τ))) := by
      rw [ha1]
      ring
    have e2 : frameGradient (twistFrame F r) h (c (Circle.exp τ)) 2 =
        frameGradient F h (c (Circle.exp τ)) 1 * -Real.sin (2 * π * r (c (Circle.exp τ))) +
          frameGradient F h (c (Circle.exp τ)) 2 *
            Real.cos (2 * π * r (c (Circle.exp τ))) := by
      rw [ha2]
      ring
    have e3 : ψ τ - r (c (Circle.exp τ)) =
        ψ τ + -(2 * π * r (c (Circle.exp τ))) / (2 * π) := by
      have hπ : (2 * π) ≠ 0 := by positivity
      rw [neg_div, mul_div_cancel_left₀ _ hπ, sub_eq_add_neg]
    show IsAngle (frameGradient (twistFrame F r) h (c (Circle.exp τ)) 1)
      (frameGradient (twistFrame F r) h (c (Circle.exp τ)) 2) (ψ τ - r (c (Circle.exp τ)))
    rw [e1, e2, e3]
    exact h1
  · have h1 := hψ2.sub hr2
    have e : ψ₀ + σ * θ - r (c 1) = ψ₀ - r (c 1) + σ * θ := by ring
    rwa [e] at h1
  · rw [hb1, hg1, hg2, mul_zero, mul_zero, add_zero]
  · rw [hb2, hg1, hg2, mul_zero, mul_zero, neg_zero, add_zero]
  · rw [hb0]
    exact hg0

end Circle

/-! ### Charts -/

section Chart

variable {o : Manifold.Orientation I M} {h : M → ℝ} {χ : EuclideanSpace ℝ (Fin 3) → M}

omit [IsManifold I ∞ M] in
/-- The first coordinate of a tangent vector is the same in the twisted frame. -/
private theorem twistFrame_symm_apply_zero
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (r : M → ℝ) (p : M)
    (w : TangentSpace I p) : (twistFrame F r p).symm w 0 = (F p).symm w 0 := by
  rw [twistFrame_symm_apply, planeTurn_symm_apply]
  rfl

omit [IsManifold I ∞ M] in
/-- The index of the combing around the unit circle of a chart is the same for the twisted
frame. -/
theorem HasCombingIndex.twist {w : ℤ} (hχ : HasCombingIndex F χ w) (r : M → ℝ) :
    HasCombingIndex (twistFrame F r) χ w := by
  obtain ⟨a, ha, hper, hang⟩ := hχ
  refine ⟨a, ha, hper, fun s => ?_⟩
  rw [twistFrame_symm_apply_zero, twistFrame_symm_apply_zero]
  exact hang s

/-- A chart of a zero is one for the twisted frame, of the same index. -/
theorem IsZeroChart.twist {w : ℤ} (hχ : IsZeroChart o F h χ w) (r : M → ℝ) :
    IsZeroChart o (twistFrame F r) h χ w :=
  ⟨hχ.1, fun v hv hz => hχ.2.1 v hv ((isCombingZero_twistFrame_iff F r h (χ v)).1 hz),
    hχ.2.2.twist r⟩

/-- A base chart is a base chart for the twisted frame. -/
theorem IsBaseChart.twist (hχ : IsBaseChart o F h χ) (r : M → ℝ) :
    IsBaseChart o (twistFrame F r) h χ :=
  IsZeroChart.twist hχ r

/-- A pair of zeros of opposite types is one for the twisted frame. -/
theorem IsOppositePair.twist (hχ : IsOppositePair o F h χ) (r : M → ℝ) :
    IsOppositePair o (twistFrame F r) h χ := by
  obtain ⟨χu, χl, hu, hl, hup, hdown, heq⟩ := hχ
  refine ⟨χu, χl, hu.twist r, hl.twist r, ?_, ?_, ?_⟩
  · rwa [(frameGradient_twistFrame F r h _).1]
  · rwa [(frameGradient_twistFrame F r h _).1]
  · simp only [isCombingZero_twistFrame_iff, heq]

/-- A chart of the zero of index two is one for the twisted frame. -/
theorem IsIndexTwoChart.twist (hχ : IsIndexTwoChart o F h χ) (r : M → ℝ) :
    IsIndexTwoChart o (twistFrame F r) h χ := by
  obtain ⟨hs, ⟨combing, hcont, hzero, hcirc⟩, hidx, hpair⟩ := hχ
  refine ⟨hs, ⟨combing, hcont, hzero, fun s => ?_⟩, hidx.twist r, hpair.twist r⟩
  rw [twistFrame_symm_apply_zero, twistFrame_symm_apply_zero]
  exact hcirc s

end Chart

/-! ### Framed Heegaard diagrams -/

/-- Twisting the framing of a framed Heegaard diagram about its first vector. Let `r` be a
continuous function which takes the integer values `a i` and `b j` at the base points of the
lower and of the upper circles and integer values at all common points of a lower and an upper
circle. Then the diagram is framed by the twisted framing as well, with the same rotations of
the circles and the same first integers of the crossings; the second integer of a crossing of the
lower circle `i` and the upper circle `j` becomes `t x + b j - a i`. -/
theorem IsFramedHeegaardCode.twist [T2Space M] {o : Manifold.Orientation I M} {g : ℕ}
    {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {X : Type*} {lower upper : Fin g → ℝ × List X}
    {n t : X → ℤ} (hcode : IsFramedHeegaardCode o F H₁ H₂ α β lower upper n t)
    (hr : Continuous r) {a b : Fin g → ℤ} (ha : ∀ i, r (α i 1) = a i)
    (hb : ∀ j, r (β j 1) = b j) (hx : ∀ i j z w, α i z = β j w → ∃ k : ℤ, r (α i z) = k) :
    ∃ t' : X → ℤ, IsFramedHeegaardCode o (twistFrame F r) H₁ H₂ α β lower upper n t' ∧
      ∀ x i j, x ∈ (lower i).2 → x ∈ (upper j).2 → t' x = t x + b j - a i := by
  obtain ⟨hF, hd, h, hh, h1, h2, hreg, ϑl, ψl, ϑu, ψu, ψl₀, ψu₀, hl, hu,
    ⟨ε, i, j, s, u, hcr, hinj, hsurj, hlow, hup⟩, χ, hχ, hoff, hzero⟩ := hcode
  -- a real number which is not an integer stays so after subtracting an integer
  have hnotint : ∀ (y : ℝ) (k : ℤ), (∀ z : ℤ, y ≠ z) → ∀ z : ℤ, y - k ≠ z := by
    intro y k hy z hz
    exact hy (z + k) (by push_cast; linarith)
  have hfloor : ∀ (y : ℝ) (k : ℤ), ⌊-(y - k)⌋ = ⌊-y⌋ + k := by
    intro y k
    rw [neg_sub, sub_eq_neg_add, Int.floor_add_intCast]
  refine ⟨fun x => t x + b (j x) - a (i x), ⟨isFraming_twistFrame hF hr, hd, h, hh, h1, h2, ?_,
    ϑl, fun i τ => ψl i τ - r (α i (Circle.exp τ)), ϑu,
    fun j τ => ψu j τ - r (β j (Circle.exp τ)), fun i => ψl₀ i - r (α i 1),
    fun j => ψu₀ j - r (β j 1), ?_, ?_, ⟨ε, i, j, s, u, ?_, hinj, hsurj, hlow, hup⟩, χ,
    hχ.twist r, hoff, ?_⟩, ?_⟩
  · -- the function is regular on the surface for the twisted frame
    intro p hp
    obtain ⟨i₀, hi₀⟩ := hreg p hp
    by_contra hcon
    push Not at hcon
    have hsum := sum_frameGradient_twistFrame_sq F r h p
    rw [Finset.sum_eq_zero fun k _ => by rw [hcon k]; ring] at hsum
    exact hi₀ ((pow_eq_zero_iff two_ne_zero).1
      ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).1 hsum.symm i₀
        (Finset.mem_univ _)))
  · -- the lower circles
    intro i₀
    obtain ⟨hrot, hhalf, χ₀, hχ₀, hχ₀0⟩ := hl i₀
    have hnot : ∀ z : ℤ, ψl₀ i₀ ≠ z := hrot.2.2.2.2.2.2.2.2.1
    refine ⟨hrot.twist hr ?_, hhalf, χ₀, hχ₀.twist r, hχ₀0⟩
    rw [ha i₀]
    exact hnotint _ _ hnot
  · -- the upper circles
    intro j₀
    obtain ⟨hrot, hhalf, χ₀, hχ₀, hχ₀0⟩ := hu j₀
    have hnot : ∀ z : ℤ, ψu₀ j₀ ≠ z := hrot.2.2.2.2.2.2.2.2.1
    refine ⟨hrot.twist hr ?_, hhalf, χ₀, hχ₀.twist r, hχ₀0⟩
    rw [hb j₀]
    exact hnotint _ _ hnot
  · -- the crossings
    intro x
    obtain ⟨⟨p, ⟨hs, hps⟩, ⟨hu', hpu⟩⟩, hcross, hperp, hn, hψ, ht⟩ := hcr x
    have hpt : α (i x) (Circle.exp (s x)) = β (j x) (Circle.exp (u x)) := hps.trans hpu.symm
    obtain ⟨k, hk⟩ := hx (i x) (j x) _ _ hpt
    refine ⟨⟨p, ⟨hs, hps⟩, ⟨hu', hpu⟩⟩, hcross, ?_, hn, ?_, ?_⟩
    · rw [frameVelocity_twistFrame, frameVelocity_twistFrame, ← hpt, inner_planeTurn_symm]
      exact hperp
    · show ∀ z : ℤ, ψl (i x) (s x) - r (α (i x) (Circle.exp (s x))) ≠ z
      rw [hk]
      exact hnotint _ _ hψ
    · show t x + b (j x) - a (i x) =
        (⌊-(ψl (i x) (s x) - r (α (i x) (Circle.exp (s x))))⌋ -
            ⌊-(ψl₀ (i x) - r (α (i x) 1))⌋) -
          (⌊-(ψu (j x) (u x) - r (β (j x) (Circle.exp (u x))))⌋ -
            ⌊-(ψu₀ (j x) - r (β (j x) 1))⌋)
      rw [← hpt, hk, ha, hb, hfloor, hfloor, hfloor, hfloor, ht]
      ring
  · -- the zeros of the combing are the same
    intro p hp hz
    exact hzero p hp ((isCombingZero_twistFrame_iff F r h p).1 hz)
  · -- the second integers of the crossings
    intro x i₀ j₀ hi hj
    show t x + b (j x) - a (i x) = t x + b j₀ - a i₀
    rw [((hlow i₀).2 x).1 hi, ((hup j₀).2 x).1 hj]

end Kuperberg
