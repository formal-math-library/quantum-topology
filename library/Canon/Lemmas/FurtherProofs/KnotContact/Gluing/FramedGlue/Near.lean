/-
The linearised equation of a glued map is near those of the pieces.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylinderWindow
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.FramedGlue.Coordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.FramedGlue.Scales
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NearPieces
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.SmoothSections

/-!
# Glued maps have near linearised equations

Away from the points at which the pieces are glued, the linearised equation of the glued map is near
that of the first piece; near each of these points it is near that of the piece there, at its scale.

## Main results

* `KnotContact.Gluing.bounds_of_jetDist`: a map near a bounded one is bounded.
* `KnotContact.Gluing.exists_isNear_glue`: the linearised equations.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target IsFamily IsLagrangianCone relDist gradientSize)
open ScaledHalfPlane (mapsTo_affine mul_sub_div_add scale_pos)

/-- A map near a bounded one is bounded. -/
theorem bounds_of_jetDist {u u' : ℂ → Phase} {z : ℂ} {s η C : ℝ} (hs : 0 ≤ s) (h0 : (u z).2 ≠ 0)
    (h₁ : ‖(u z).1‖ ≤ C) (hC : s * gradientSize upperHalf u z ≤ C) (h : jetDist s u u' z ≤ η)
    (hη : η ≤ 1 / 2) : (u' z).2 ≠ 0 ∧ ‖(u' z).1‖ ≤ C + 1 ∧
      s * gradientSize upperHalf u' z ≤ 2 * (C + 1) := by
  have hu : 0 < ‖(u z).2‖ := norm_pos_iff.2 h0
  set A := fderivWithin ℝ u upperHalf z with hA
  set B := fderivWithin ℝ u' upperHalf z with hB
  set F := ContinuousLinearMap.fst ℝ Space Space
  set S := ContinuousLinearMap.snd ℝ Space Space
  have h₂ : relDist (u' z) (u z) + s * (‖F.comp (B - A)‖ + ‖(u z).2‖⁻¹ * ‖S.comp (B - A)‖) ≤ η := h
  have h₃ : relDist (u' z) (u z) ≤ 1 / 2 := by
    have : 0 ≤ s * (‖F.comp (B - A)‖ + ‖(u z).2‖⁻¹ * ‖S.comp (B - A)‖) := by positivity
    linarith
  have h₄ : s * (‖F.comp (B - A)‖ + ‖(u z).2‖⁻¹ * ‖S.comp (B - A)‖) ≤ 1 / 2 := by
    linarith [Compactness.relDist_nonneg (u' z) (u z)]
  have h₅ : 2⁻¹ * ‖(u z).2‖ ≤ ‖(u' z).2‖ := by
    have h₆ := Compactness.norm_snd_sub_le h0 (u' z)
    have h₇ := norm_sub_norm_le (u z).2 (u' z).2
    rw [norm_sub_rev] at h₇
    nlinarith
  have hu' : 0 < ‖(u' z).2‖ := by linarith
  have h₆ : ‖(u' z).2‖⁻¹ ≤ 2 * ‖(u z).2‖⁻¹ := by
    rw [← inv_inv (2 : ℝ), ← mul_inv]
    exact inv_anti₀ (by positivity) h₅
  have h₇ (G : Phase →L[ℝ] Space) : ‖G.comp B‖ ≤ ‖G.comp A‖ + ‖G.comp (B - A)‖ := by
    refine le_trans (le_of_eq ?_) (norm_add_le _ _)
    rw [← ContinuousLinearMap.comp_add, add_sub_cancel]
  refine ⟨norm_pos_iff.1 hu', ?_, ?_⟩
  · have h₈ : ‖(u' z).1 - (u z).1‖ ≤ relDist (u' z) (u z) :=
      le_add_of_nonneg_right (by positivity)
    linarith [norm_le_norm_add_norm_sub' (u' z).1 (u z).1]
  · have h₈ : gradientSize upperHalf u' z ≤ 2 * (gradientSize upperHalf u z +
        (‖F.comp (B - A)‖ + ‖(u z).2‖⁻¹ * ‖S.comp (B - A)‖)) := by
      have h₉ := mul_le_mul h₆ (h₇ S) (norm_nonneg _) (by positivity)
      rw [gradientSize, gradientSize, ← hA, ← hB]
      linarith [h₇ F, norm_nonneg (F.comp A), norm_nonneg (F.comp (B - A))]
    linarith [mul_le_mul_of_nonneg_left h₈ hs]

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase} {ι U Q : Type} [Fintype ι]
  {U' Q' : ι → Type} [DecidableEq ι] [DecidableEq U] [∀ i, DecidableEq (U' i)]

/-- The bounds of a piece, but for those of its linearised equation. -/
structure Piece.IsBounded (𝒯 : Set Target) (L : Set Phase) (n : ℕ) (C : ℝ) (P : Piece U Q) :
    Prop where
  mem : P.target ∈ 𝒯
  isMarking : ScaledHalfPlane.IsMarking P.marks
  card_le : P.marks.card ≤ n
  isBoundedMap : IsBoundedMap L P.marks C P.map

theorem Piece.IsFramed.isBounded [Fintype U] [Fintype Q] {P : Piece U Q} {n : ℕ} {C M : ℝ}
    {w : ℂ → ℝ} (h : P.IsFramed 𝒯 L N n C M w) : P.IsBounded 𝒯 L n C :=
  ⟨h.mem, h.isAdmissible.isMarking, h.isAdmissible.card_le, h.isBoundedMap⟩

/-- **Glued maps have near linearised equations**, also if those of the pieces are not known to be
invertible. -/
theorem exists_isNear_glue_of_isBounded (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L)
    (hN : IsRetraction L N) (n : ℕ) (C : ℝ) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (δ' : ℝ) :
    ∃ ρ > 0, ∃ M₁ κ : ℝ, 1 ≤ κ ∧ ∀ (P₀ : Piece U Q) (P : ∀ i, Piece (U' i) (Q' i))
      (x lam c : ι → ℝ) (T : Target) (u : ℂ → Phase) (Λ η : ℝ), 0 ≤ Λ →
      P₀.IsBounded 𝒯 L n C → (∀ i, (P i).IsBounded 𝒯 L n C) →
      IsNest P₀ P x r C → (∀ i, IsSmallScale C r Λ (lam i) ∧ 0 < c i) → T ∈ 𝒯 →
      IsGluedMap L P₀ P x lam c r C Λ η δ T u → η ≤ ρ →
      (P₀.operator N (endWeight P₀.marks δ δ')).IsNear
        ((P₀.glue P x lam δ T u).operator N (endWeight (P₀.glue P x lam δ T u).marks δ δ'))
        {z | ∀ i, Real.exp (-Λ) * √(lam i) < ‖z - x i‖} κ (M₁ * η) ∧
      ∀ i, (((P i).operator N (endWeight (P i).marks δ 0)).placed (x i) (lam i) (lam i ^ δ)).IsNear
        ((P₀.glue P x lam δ T u).operator N (endWeight (P₀.glue P x lam δ T u).marks δ δ'))
        {z | ‖z - x i‖ < Real.exp Λ * √(lam i)} κ (M₁ * η) := by
  obtain ⟨ρ, hρ, M₁, hnear⟩ := exists_isNear h𝒯 hL hN C
  set K : ℝ := 2 * √((n + Fintype.card ι * n : ℕ) + 1)
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ √((n + Fintype.card ι * n : ℕ) + 1) := by
      rw [Real.one_le_sqrt]
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    linarith
  set B : ℝ := (1 + (C + r) ^ 2) ^ |δ'|
  have hB1 : 1 ≤ B := Real.one_le_rpow (le_add_of_nonneg_right (sq_nonneg _)) (abs_nonneg _)
  have hcard {X Y : Finset ℂ} {a : ℝ} {z : ℂ} (hX : X.card ≤ n + Fintype.card ι * n)
      (hY : Y.Nonempty) (hz : z ∉ Y) (h : a ≤ 2 * √X.card * ScaledHalfPlane.scale Y z) :
      a ≤ K * ScaledHalfPlane.scale Y z := by
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_)
      zero_le_two) (scale_pos hY hz).le)
    have : (X.card : ℝ) ≤ (n + Fintype.card ι * n : ℕ) := Nat.cast_le.2 hX
    linarith
  refine ⟨min ρ (1 / 2), lt_min hρ one_half_pos, M₁, K * (K ^ δ * B),
    one_le_mul_of_one_le_of_one_le hK1 (one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow hK1 hδ.le) hB1), fun P₀ P x lam c T u Λ η hΛ h₀ h hnest hlam hT hu hη => ?_⟩
  obtain ⟨hη, hη'⟩ := le_min_iff.1 hη
  have hX₀ := h₀.isMarking.1
  have hX (i : ι) := (h i).isMarking.1
  have hne := Piece.nonempty_marks_glue (x := x) (lam := lam) (δ := δ) (T := T) (u := u) hX₀ hX
  have hc₀ := Piece.card_marks_glue_le (x := x) (lam := lam) (δ := δ) (T := T) (u := u)
    h₀.card_le fun i => (h i).card_le
  refine ⟨?_, fun i => ?_⟩
  · have hmem {z : ℂ} (hz : z ∉ P₀.marks) (hzx : ∀ i, Real.exp (-Λ) * √(lam i) < ‖z - x i‖) :=
      hnest.notMem_marks_of_outer (δ := δ) (T := T) (u := u) (fun i => (hlam i).1) hz hzx
    refine hnear P₀ (P₀.glue P x lam δ T u) _ _ _ _ η h₀.mem hT h₀.isMarking
      h₀.isBoundedMap ?_ (hu.contDiffOn.mono fun z hz => ⟨hz.1.2, hmem hz.2 hz.1.1⟩)
      (fun s hs => hu.boundary s (hmem hs.2 hs.1)) (fun z hz => hu.outer z ⟨hz.1.2, hz.2⟩ hz.1.1) hη
      (fun z hz => hu.agree_outer z ⟨⟨hz.1.2, hz.2⟩, hz.1.1⟩) fun z hz => ?_
    · rw [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)
    · have hz' := hz.2
      simp only [Finset.coe_union, mem_union, not_or] at hz'
      obtain ⟨h₁, h₂⟩ := hnest.scale_outer (T := T) (u := u) (δ := δ) (fun i => (hlam i).1.pos) hX₀
        hX hz'.1 hz'.2 fun i => (hlam i).1.le_outer.trans (hz.1.1 i).le
      have h₃ : (1 + ‖z‖ ^ 2) ^ δ' ≤ B * (1 + ‖z‖ ^ 2) ^ δ' :=
        le_mul_of_one_le_left (by positivity) hB1
      exact compare_endWeight hX₀ hne hz'.1 hz'.2 hδ.le hK1 hB1 (hcard hc₀ hne hz'.2 h₂)
        (hcard (h₀.card_le.trans (Nat.le_add_right _ _)) hX₀ hz'.1 h₁) h₃ h₃
  · have hl := (hlam i).1
    have hc := (hlam i).2
    have hzζ (z : ℂ) : (x i + lam i * ((z - x i) / lam i) : ℂ) = z := by
      rw [add_comm]
      exact mul_sub_div_add hl.pos (x i) z
    have hmem {ζ : ℂ} (hζ : ζ ∉ (P i).marks) (hζ' : √(lam i) * ‖ζ‖ < Real.exp Λ) :=
      hnest.notMem_marks_of_inner (δ := δ) (T := T) (u := u) (fun i => (hlam i).1) hΛ hr hζ hζ'
    have hup {ζ : ℂ} (hζ : ζ ∈ upperHalf) : x i + lam i * ζ ∈ upperHalf := by
      simpa [upperHalf] using mul_nonneg hl.pos.le hζ
    have hO : IsOpen {ζ : ℂ | √(lam i) * ‖ζ‖ < Real.exp Λ} :=
      isOpen_lt (by fun_prop) continuous_const
    let S : Piece (U' i) (Q' i) :=
      { target := T.scale (c i)
        marks := (P i).marks
        map := fun ζ => scaleFibre (c i)⁻¹ (u (x i + lam i * ζ))
        motion := (P i).motion
        form := (P i).form }
    have h₁ := hnear (P i) S (endWeight (P i).marks δ 0) (endWeight (P i).marks δ 0)
      {ζ | √(lam i) * ‖ζ‖ < Real.exp Λ} 1 η (h i).mem (h𝒯.scale_mem T hT _ hc)
      (h i).isMarking (h i).isBoundedMap hO ?_ ?_
      (fun z hz => hu.inner i z ⟨hz.1.2, hz.2⟩ hz.1.1) hη
      (fun z hz => hu.agree_inner i z ⟨⟨hz.1.2, hz.2⟩, hz.1.1⟩) fun z hz => by simp [S]
    · have hdiv (z : ℂ) : lam i * ‖(z - x i) / lam i‖ = ‖z - x i‖ := by
        rw [norm_div, Complex.norm_of_nonneg hl.pos.le, mul_div_cancel₀ _ hl.pos.ne']
      refine (h₁.placed hO hl.pos (fun z hz => ?_) (fun s hs => ?_) fun z hz hz' => ?_).mono
        (fun z hz => ?_) le_rfl
      · have hz' := hz.2
        simp only [Finset.coe_union, mem_union, not_or] at hz'
        have hzx : ‖z - x i‖ ≤ r / 2 := hdiv z ▸ hl.norm_mul_le hz.1.1
        obtain ⟨h₂, h₃⟩ := hnest.scale_inner (T := T) (u := u) (δ := δ)
          (fun i => ⟨(hlam i).1.pos, (hlam i).1.two_mul_le hΛ hr.le⟩) (hX i) hz'.1 hz'.2
            (hzx.trans (half_le_self hr.le))
        have hY := (hX i).image fun a : ℂ => lam i * a + x i
        have hzR : ‖z‖ ≤ C + r := by
          have h₄ := norm_le_norm_add_norm_sub' z (x i)
          rw [Complex.norm_real, Real.norm_eq_abs] at h₄
          linarith [hnest.abs_le i]
        obtain ⟨h₄, h₅⟩ := rpow_le_rpow_abs (a := 1 + ‖z‖ ^ 2) (b := 1 + (C + r) ^ 2)
          (le_add_of_nonneg_right (sq_nonneg _)) (by gcongr) δ'
        have h₆ := compare_endWeight (δ₁ := 0) (δ₂ := δ') hY hne hz'.1 hz'.2 hδ.le hK1 hB1
          (hcard hc₀ hne hz'.2 h₃) (hcard (Finset.card_image_le.trans
            ((h i).card_le.trans (Nat.le_add_right _ _))) hY hz'.1 h₂)
              (by rwa [Real.rpow_zero, mul_one]) (by rwa [Real.rpow_zero])
        rw [← placed_endWeight _ δ hl.pos] at h₆
        exact h₆
      · have h₂ : (x i + lam i * ((s - x i) / lam i : ℝ) : ℂ) = s := by
          push_cast
          exact hzζ s
        have h₃ := hmem hs.2 hs.1
        rw [h₂] at h₃
        have h₄ : (scaleFibre (c i)⁻¹ (u s)).2 ≠ 0 :=
          smul_ne_zero (inv_ne_zero hc.ne') (hL.subset (hu.boundary s h₃))
        have h₅ := boundarySpace_scaleFibre (T := T) hN hc h₄
        rw [scaleFibre_scaleFibre_inv hc.ne'] at h₅
        refine h₅.trans ?_
        change _ = boundarySpace N _ (scaleFibre (c i)⁻¹ (u (x i + lam i * _)))
        rw [h₂]
      · have h₃ := hmem hz'.2 hz'.1
        rw [hzζ] at h₃
        have h₄ : (z - x i) / lam i ∈ upperHalf \ (P i).marks :=
          ⟨mapsTo_affine hl.pos (x i) hz, hz'.2⟩
        have h₅ : (u z).2 ≠ 0 := fun h₅ => by
          refine (bounds_of_jetDist (scale_pos (hX i) h₄.2).le
            ((h i).isBoundedMap.fibre_ne_zero _ h₄) ((h i).isBoundedMap.norm_le _ h₄)
              ((h i).isBoundedMap.gradient_le _ h₄) (hu.inner i _ h₄ hz'.1) hη').1 ?_
          rw [hzζ, scaleFibre, h₅, smul_zero]
        have h₆ := linearTerm_scaleFibre_comp_affine (T := T) (u := u) (x := x i) (l := lam i)
          (z := (z - x i) / lam i) hN (h𝒯.contDiffOn_acs T hT) hl.pos hc h₄.1 (by
            rw [hzζ]
            exact (ScaledHalfPlane.contDiffWithinAt_of_sdiff hu.contDiffOn
              ⟨hz, h₃⟩).differentiableWithinAt (by simp)) (by rwa [hzζ])
        rw [hzζ] at h₆
        change linearTerm N T.acs u z = (lam i : ℂ)⁻¹ • linearTerm N (T.scale (c i)).acs
          (fun ζ => scaleFibre (c i)⁻¹ (u (x i + lam i * ζ))) ((z - x i) / lam i)
        rw [h₆]
        ext v j
        have := hl.pos.ne'
        simp [this]
      · have h₂ : √(lam i) * (√(lam i) * ‖(z - x i) / lam i‖) = ‖z - x i‖ := by
          rw [← mul_assoc, Real.mul_self_sqrt hl.pos.le, hdiv]
        refine lt_of_mul_lt_mul_left ?_ (Real.sqrt_nonneg (lam i))
        rw [h₂, mul_comm]
        exact hz
    · exact (Compactness.fibreScaling (c i)⁻¹).contDiff.comp_contDiffOn (hu.contDiffOn.comp
        (by fun_prop) fun ζ hζ => ⟨hup hζ.1.2, hmem hζ.2 hζ.1.1⟩)
    · intro s hs
      have h₂ := hL.scale_mem _ (hu.boundary (x i + lam i * s) (by
        have := hmem hs.2 hs.1
        push_cast
        exact this)) _ (inv_pos.2 hc)
      push_cast at h₂
      exact h₂

/-- **Glued maps have near linearised equations.** -/
theorem exists_isNear_glue [Fintype U] [Fintype Q] [∀ i, Fintype (U' i)] [∀ i, Fintype (Q' i)]
    (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L) (hN : IsRetraction L N) (n : ℕ) (C M : ℝ)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (δ' : ℝ) :
    ∃ ρ > 0, ∃ M₁ κ : ℝ, 1 ≤ κ ∧ ∀ (P₀ : Piece U Q) (P : ∀ i, Piece (U' i) (Q' i))
      (x lam c : ι → ℝ) (T : Target) (u : ℂ → Phase) (Λ η : ℝ), 0 ≤ Λ →
      P₀.IsFramed 𝒯 L N n C M (endWeight P₀.marks δ δ') →
      (∀ i, (P i).IsFramed 𝒯 L N n C M (endWeight (P i).marks δ 0)) →
      IsNest P₀ P x r C → (∀ i, IsSmallScale C r Λ (lam i) ∧ 0 < c i) → T ∈ 𝒯 →
      IsGluedMap L P₀ P x lam c r C Λ η δ T u → η ≤ ρ →
      (P₀.operator N (endWeight P₀.marks δ δ')).IsNear
        ((P₀.glue P x lam δ T u).operator N (endWeight (P₀.glue P x lam δ T u).marks δ δ'))
        {z | ∀ i, Real.exp (-Λ) * √(lam i) < ‖z - x i‖} κ (M₁ * η) ∧
      ∀ i, (((P i).operator N (endWeight (P i).marks δ 0)).placed (x i) (lam i) (lam i ^ δ)).IsNear
        ((P₀.glue P x lam δ T u).operator N (endWeight (P₀.glue P x lam δ T u).marks δ δ'))
        {z | ‖z - x i‖ < Real.exp Λ * √(lam i)} κ (M₁ * η) := by
  obtain ⟨ρ, hρ, M₁, κ, hκ, key⟩ := exists_isNear_glue_of_isBounded (ι := ι) (U := U) (Q := Q)
    (U' := U') (Q' := Q') h𝒯 hL hN n C hr hδ δ'
  exact ⟨ρ, hρ, M₁, κ, hκ, fun P₀ P x lam c T u Λ η hΛ h₀ h =>
    key P₀ P x lam c T u Λ η hΛ h₀.isBounded fun i => (h i).isBounded⟩

end KnotContact.Gluing

end
