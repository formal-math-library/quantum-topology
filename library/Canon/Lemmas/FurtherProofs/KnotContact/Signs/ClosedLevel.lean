/-
Problems with pieces at their punctures, closed by an operator at infinity.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedAffine
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedStar
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CutLevel
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FarCoefficients

/-!
# The top level of a building, closed at infinity

Coefficients that are near a problem with pieces about its punctures, and far out near an operator
that is turned to infinity, make a problem on the closed disc.  Its sign is the product of those of
the problem and of its pieces, up to a number that depends on the two operators at infinity alone.

## Main definitions

* `KnotContact.EndProblem.closedAt`: a problem on the half plane, closed at infinity.

## Main results

* `KnotContact.DiscProblem.exists_hasClosedSign_assembled`: the sign.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact

open ScaledHalfPlane (scale)

namespace EndProblem

/-- A problem on the half plane is closed at infinity by the operator `C` at the scale `ν`: there is
another unknown, with the image `φ`, and there are the equations of `C`. -/
def closedAt (Z : EndProblem) (C : EndOperator) (φ : ℂ → Vec) (ν : ℝ) : EndProblem where
  frame := Z.frame
  potential := Z.potential
  unknowns := Z.unknowns + 1
  image := Fin.append Z.image fun _ => φ
  equations := Z.equations + C.index
  form := Fin.append Z.form fun j ξ => C.forms j fun w => ξ (invert w / ν)

/-- A glued problem in the coordinate of the problem that it is glued from. -/
private theorem affine_closedWith (Z : EndProblem) (C : EndOperator) (φ : ℂ → Vec) {ν : ℝ}
    (hν : ν ≠ 0) (T : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)) :
    (Z.closedWith C (fun w => ν⁻¹ • φ (w / ν)) ν (fun s => T.1 (s / ν)) fun z =>
        ν⁻¹ • T.2 (z / ν)).affine ν 0 =
      closedAt { Z with frame := T.1, potential := T.2 } C φ ν := by
  have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hν
  have hz (z : ℂ) : (ν * z + (0 : ℝ) : ℂ) / ν = z := by
    rw [Complex.ofReal_zero, add_zero, mul_div_cancel_left₀ _ hν']
  have key {F F' : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B B' : ℂ → Vec →L[ℝ] Vec} {u q : ℕ}
      {a a' : Fin u → ℂ → Vec} {f f' : Fin q → (ℂ → Vec) → ℝ} (h1 : F = F') (h2 : B = B')
      (h3 : a = a') (h4 : f = f') : EndProblem.mk F B u a q f = ⟨F', B', u, a', q, f'⟩ := by
    rw [h1, h2, h3, h4]
  refine key (funext fun s => ?_) (funext fun z => ?_) (funext₂ fun j z => ?_)
    (funext₂ fun i ξ => ?_)
  · change T.1 ((ν * s + 0) / ν) = T.1 s
    rw [add_zero, mul_div_cancel_left₀ _ hν]
  · change ν • ν⁻¹ • T.2 ((ν * z + (0 : ℝ) : ℂ) / ν) = T.2 z
    rw [hz, smul_inv_smul₀ hν]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [closedWith, Fin.append_left, hz, smul_inv_smul₀ hν]
    · simp only [closedWith, Fin.append_right, hz, smul_inv_smul₀ hν]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [closedWith, Fin.append_left, Complex.ofReal_zero, sub_zero,
        mul_div_cancel_left₀ _ hν']
    · simp only [closedWith, Fin.append_right, Complex.ofReal_zero, sub_zero]

end EndProblem

namespace DiscProblem

/-- **Closed levels.**  Coefficients near a problem and its pieces, and far out near an operator
that is turned to infinity, make a problem on the closed disc.  Its sign is the product of those of
the problem and of its pieces, and of the number `κ₀` of the two operators at infinity. -/
theorem exists_hasClosedSign_assembled {P : DiscProblem} {k : ℤ}
    {top C' : EndOperator} {C : Fin P.arity → EndOperator} {r : Fin P.arity → Vec} {n : ℕ}
    {Q : Fin n → (ℂ → Vec) → ℝ} {X : Finset ℂ} {σ κ₀ : ℤˣ} {R : ℝ}
    (hP : P.HasIndex k) (htop : top.IsCap P.radial) (hC : ∀ i, (C i).IsCap (r i))
    (hends : P.HasEnds top C) (hQ : P.IsFramedBy Q) (h : P.HasSign top C Q σ)
    (hX : P.IsMarkedBy X) (hu : Even P.unknowns) (hκ₀ : top.HasGluedSign C' P.radial R κ₀) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ (N : ℕ) (A M : ℝ), ∃ K η : ℝ, 0 < η ∧
      ∀ κ ∈ Ioc (0 : ℝ) 1, ∃ t > 0, ∀ (Z : Fin P.arity → EndProblem) (τ : Fin P.arity → ℤˣ)
        (y lam : Fin P.arity → ℝ) (L ν : ℝ) (φ : Fin P.unknowns → ℂ → Vec) (φ' : ℂ → Vec)
        (T : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)),
        ContDiff ℝ ∞ T.1 → ContDiffOn ℝ ∞ T.2 upperHalf → 1 ≤ t * L → 0 < ν → K * (ν * L) ≤ 1 →
        (∀ i, 0 < lam i ∧ lam i ≤ t ∧ |y i - P.puncture i| ≤ t) →
        IsNearBy (scale X) {z | z ∉ X ∧ ‖z‖ ≤ K * L ∧ ∀ i, t ≤ ‖z - P.puncture i‖} η
          (P.frame, P.potential) T →
        (∀ i, IsNearBy (‖·‖) {ζ | t ≤ lam i * ‖ζ‖ ∧ lam i * ‖ζ‖ ≤ 2 * κ} η
          ((C i).frame, (C i).potential) (T.zoom (y i) (lam i))) →
        (∀ i, ((Z i).frame, (Z i).potential) = Coefficients.cut (κ / lam i)
          (T.zoom (y i) (lam i)) ((C i).frame, (C i).potential)) →
        (∀ i, (Z i).IsComparable (C i) (r i) ∧ Even (Z i).unknowns ∧
          (Z i).HasSign (C i) (r i) (τ i) ∧ (Z i).IsPiece N A M δ) →
        (∀ i k, (Z i).image k ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) →
        (∀ j z, ‖φ j z - P.image j z‖ ≤ η ∧ (P.image j =ᶠ[nhds z] 0 → φ j z = 0)) →
        (∀ j, φ j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) →
        IsNearBy (‖·‖) {z | L ≤ ‖z‖} η (Coefficients.far (C'.frame, C'.potential) ν) T →
        (∀ s : ℝ, 1 ≤ ν * |s| → T.1 s = C'.frame (-1 / (ν * s))) →
        (∀ z ∈ upperHalf, 1 ≤ ν * ‖z‖ → T.2 z = ν • invertForm C'.potential (ν * z)) →
        φ' ∈ discTargets (Fin.elim0 : Fin 0 → ℝ) →
        C'.IsNearNeck P.radial R η (fun z => ν⁻¹ • φ' (z / ν)) →
        ((EndProblem.assembled φ Q Z y lam T).closedAt C' φ' ν).HasClosedSign
          (κ₀ * (σ * ∏ i, τ i)) := by
  obtain ⟨K, hK, hcut⟩ := exists_isNearBy_cut
  obtain ⟨δ₁, hδ₁, hlevel⟩ := exists_hasSign_cut_assembled hP htop hC hends hQ h hX
  obtain ⟨δ₂, hδ₂, hglue⟩ := hκ₀
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ N A M => ?_⟩
  obtain ⟨N', A', M', η₁, hη₁, hlevel⟩ := hlevel δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩ N A M
  obtain ⟨Λ, η₂, hη₂, hglue⟩ := hglue δ ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩ N' A' M'
  have hK0 : 0 < K := one_pos.trans_le hK
  obtain ⟨b, hb, hscale⟩ := exists_norm_le_scale hX.1.1
  have hm : 1 ≤ √(X.card : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hX.1.1.card_pos)
  generalize √(X.card : ℝ) = m at hm hscale
  have hm0 : 0 < m := one_pos.trans_le hm
  obtain ⟨R₁, hR₁, htopnear⟩ := hends.top.exists_isNearBy_top (η := η₂ / (4 * K)) (by positivity)
  obtain ⟨B, hB⟩ := Finite.exists_le fun i => |P.puncture i|
  have hE : Real.exp (-Λ) * Real.exp Λ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hE0 : 0 < Real.exp Λ := Real.exp_pos _
  obtain ⟨e, he0, he1, he2, he3⟩ : ∃ e > 0, e ≤ η₁ ∧ e ≤ η₂ ∧ e ≤ η₂ / (8 * m * K) :=
    ⟨min (min η₁ η₂) (η₂ / (8 * m * K)), by positivity, by simp, by simp, by simp⟩
  refine ⟨2 * Real.exp Λ ^ 2, e, he0, fun κ hκ => ?_⟩
  obtain ⟨t₁, ht₁, hlevel⟩ := hlevel κ hκ
  set L₀ := b + R₁ + |B| + 2
  have hL₀0 : 0 < L₀ := by positivity
  obtain ⟨t, ht0, ht1, ht2, ht3⟩ : ∃ t > 0, t ≤ t₁ ∧ t ≤ t₁ * Real.exp Λ ^ 2 ∧ t ≤ L₀⁻¹ :=
    ⟨min (min t₁ (t₁ * Real.exp Λ ^ 2)) L₀⁻¹, by positivity, by simp, by simp, by simp⟩
  refine ⟨t, ht0, fun Z τ y lam L ν φ φ' T hT hT' hL hν hνL hy hnear hann hZ hpiece hZi hφ hφt hfar
    hfar1 hfar2 hφ' hneck => ?_⟩
  have ht4 : t * L₀ ≤ 1 := by rwa [← le_div_iff₀ hL₀0, one_div]
  have hL₀L : L₀ ≤ L := le_of_mul_le_mul_left (ht4.trans hL) ht0
  have ht5 : t ≤ 1 := by nlinarith [abs_nonneg B]
  have hL0 : 0 < L := hL₀0.trans_le hL₀L
  have hL1 : 1 ≤ L := by linarith [abs_nonneg B]
  set κ' := Real.exp Λ ^ 2 * L with hκ'
  have hκ'0 : 0 < κ' := by positivity
  have hκ't : 1 ≤ t₁ * κ' :=
    hL.trans ((mul_le_mul_of_nonneg_right ht2 hL0.le).trans_eq (mul_assoc _ _ _))
  have hKL : 2 * Real.exp Λ ^ 2 * L = 2 * κ' := mul_assoc _ _ _
  rw [hKL] at hnear
  obtain ⟨hcomp, hsign, hD⟩ := hlevel Z τ y lam κ' φ T hT hT' hκ't
    (fun i => ⟨(hy i).1, (hy i).2.1.trans ht1, (hy i).2.2.trans ht1⟩)
    (hnear.mono (fun z hz => ⟨hz.1, hz.2.1, fun i => ht1.trans (hz.2.2 i)⟩) le_rfl he0.le
      ((one_mul e).trans_le he1) fun z _ => (one_mul _).ge)
    (fun i => (hann i).mono (fun z hz => ⟨ht1.trans hz.1, hz.2⟩) le_rfl he0.le
      ((one_mul e).trans_le he1) fun z _ => (one_mul _).ge)
    hZ hpiece hZi (fun j z => ⟨(hφ j z).1.trans he1, (hφ j z).2⟩) hφt
  set D := EndProblem.assembled φ Q Z y lam (Coefficients.cut κ' T (top.frame, top.potential))
  have hzoom (S : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)) :
      S.zoom 0 ν⁻¹ = (fun s => S.1 (s / ν), fun z => ν⁻¹ • S.2 (z / ν)) :=
    Prod.ext (funext fun s => congrArg S.1 (by ring)) (funext fun z => congrArg (ν⁻¹ • S.2 ·) (by
      push_cast
      ring))
  have hνL' : Real.exp (-Λ) * (ν * Real.exp Λ * L) = ν * L := by linear_combination (ν * L) * hE
  have hclose : IsClose {-Complex.I} {z | Real.exp (-Λ) * (ν * Real.exp Λ * L) ≤ ν * ‖z‖} η₂
      top.frame D.frame top.potential D.potential := by
    have hsc {z : ℂ} (hz : L ≤ ‖z‖) : scale {-Complex.I} z ≤ 2 * ‖z‖ := by
      rw [scale_singleton]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_neg, Complex.norm_I]
      linarith
    have h1 : IsNearBy (scale {-Complex.I}) ({z | L ≤ ‖z‖} ∩ {z | ‖z‖ ≤ 2 * κ'}) (η₂ / (2 * K))
        (top.frame, top.potential) (P.frame, P.potential) :=
      htopnear.mono (fun z hz => show R₁ ≤ ‖z‖ by linarith [abs_nonneg B, show L ≤ ‖z‖ from hz.1])
        one_le_two (by positivity) (le_of_eq (by field_simp; norm_num)) fun z hz => hsc hz.1
    have h2 : IsNearBy (scale {-Complex.I}) ({z | L ≤ ‖z‖} ∩ {z | ‖z‖ ≤ 2 * κ'}) (η₂ / (2 * K))
        (P.frame, P.potential) T := by
      have h3 {z : ℂ} (hz : L ≤ ‖z‖) := hscale z (by linarith [abs_nonneg B])
      refine hnear.mono (c := 4 * m) (fun z hz => ⟨(h3 hz.1).1, hz.2, fun i => ?_⟩) (by linarith)
        he0.le ((mul_le_mul_of_nonneg_left he3 (by positivity)).trans_eq (by field_simp; norm_num))
        fun z hz => (hsc hz.1).trans (by linarith [(h3 hz.1).2])
      have h4 := norm_sub_norm_le z (P.puncture i)
      rw [Complex.norm_real, Real.norm_eq_abs] at h4
      linarith [hB i, le_abs_self B, show L ≤ ‖z‖ from hz.1]
    refine isClose_iff.2 ((hcut (d := scale {-Complex.I}) (O := {z | L ≤ ‖z‖}) hκ'0 (by positivity)
      (fun z hz => ⟨inv_nonneg.2 (Real.sqrt_nonneg _), fun h3 => (hsc hz).trans (by linarith)⟩)
      (fun s _ _ _ => ⟨(hT.differentiable (by simp)).differentiableAt,
        (htop.isFramed.1.differentiable (by simp)).differentiableAt⟩)
      (h1.trans h2 fun z _ => inv_nonneg.2 (Real.sqrt_nonneg _)) (.refl (by positivity))).mono
        (fun z hz => ?_) le_rfl (by positivity) (le_of_eq (by field_simp; norm_num))
          fun z _ => (one_mul _).ge)
    have h3 : Real.exp (-Λ) * (ν * Real.exp Λ * L) ≤ ν * ‖z‖ := hz.1
    rw [hνL'] at h3
    exact le_of_mul_le_mul_left h3 hν
  have hstar : D.IsClosedStar C' ν (ν * Real.exp Λ * L) Λ η₂ (fun s => T.1 (s / ν))
      fun z => ν⁻¹ • T.2 (z / ν) := by
    have h1 := Coefficients.contDiff_zoom hT 0 ν⁻¹
    have h2 := Coefficients.contDiffOn_zoom hT' 0 (inv_pos.2 hν).le
    rw [hzoom] at h1 h2
    have hout : Real.exp Λ * (ν * Real.exp Λ * L) = ν * κ' := by rw [hκ']; ring
    have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hν.ne'
    refine ⟨hν, ?_, ?_, h1, h2, fun s hs => ?_, fun z hz hz' => ?_, ?_, fun s hs => ?_,
      fun z hz hz' => ?_⟩
    · rw [mul_comm (Real.exp Λ)]
      exact le_mul_of_one_le_right (by positivity) hL1
    · rw [hout]
      have h3 : ν * κ' ≤ 2 * Real.exp Λ ^ 2 * (ν * L) := by
        rw [hκ']
        nlinarith [show 0 < Real.exp Λ ^ 2 * (ν * L) by positivity]
      exact h3.trans hνL
    · refine (Coefficients.cut_fst_of_le hκ'0 ?_).symm
      rw [abs_div, abs_of_pos hν, div_le_iff₀' hν]
      exact hs.trans_eq hout
    · refine congrArg (ν⁻¹ • ·) (Coefficients.cut_snd_of_le hκ'0 ?_).symm
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hν.le, div_le_iff₀' hν]
      exact hz'.trans_eq hout
    · have h3 := hfar.zoom 0 (inv_pos.2 hν)
      have h4 : (Coefficients.far (C'.frame, C'.potential) ν).zoom 0 ν⁻¹ =
          (fun s => C'.frame (-1 / s), invertForm C'.potential) := by
        rw [hzoom]
        refine Prod.ext (funext fun s => ?_) (funext fun z => ?_)
        · change C'.frame (-1 / (ν * (s / ν))) = C'.frame (-1 / s)
          rw [mul_div_cancel₀ _ hν.ne']
        · change ν⁻¹ • ν • invertForm C'.potential (ν * (z / ν)) = _
          rw [mul_div_cancel₀ _ hν', inv_smul_smul₀ hν.ne']
      rw [h4, hzoom] at h3
      refine isClose_iff.2 (h3.mono (fun z hz => ?_) le_rfl he0.le ((one_mul e).trans_le he2)
        fun z _ => ?_)
      · have h5 : Real.exp (-Λ) * (ν * Real.exp Λ * L) < ‖z‖ := hz.1
        rw [hνL'] at h5
        change L ≤ ‖((0 : ℝ) : ℂ) + ((ν⁻¹ : ℝ) : ℂ) * z‖
        rw [Complex.ofReal_zero, zero_add, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_pos.2 hν).le, inv_mul_eq_div, le_div_iff₀' hν]
        exact h5.le
      · rw [scale_singleton, sub_zero, Complex.ofReal_zero, zero_add, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_pos.2 hν).le, one_mul, inv_mul_cancel_left₀ (inv_pos.2 hν).ne']
    · have h3 := hfar1 (s / ν) (by rwa [abs_div, abs_of_pos hν, mul_div_cancel₀ _ hν.ne'])
      rwa [mul_div_cancel₀ _ hν.ne'] at h3
    · have h3 := hfar2 (z / ν) (by
        rw [upperHalf, mem_ofPred_eq, Complex.div_ofReal_im]
        exact div_nonneg hz hν.le) (by
          rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg hν.le, mul_div_cancel₀ _ hν.ne'])
      rw [mul_div_cancel₀ _ hν'] at h3
      rw [h3, inv_smul_smul₀ hν.ne']
  have hnec : (fun z => ν⁻¹ • φ' (z / ν)) ∈ discTargets (Fin.elim0 : Fin 0 → ℝ) := by
    refine (congrArg (· ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) (funext fun z => ?_)).mp
      ((discTargetSpace _).smul_mem ν⁻¹ (affine_mem_discTargets hφ' (inv_pos.2 hν) 0))
    refine congrArg (ν⁻¹ • φ' ·) ?_
    push_cast
    ring
  have key := (hglue _ D _ ν _ _ _ hnec (hneck.mono he2) hcomp
    (hu.add (Finset.even_sum _ fun i _ => (hpiece i).2.1)) hsign
    (EndProblem.assembled_image_mem hφt hZi fun i => (hy i).1) hD hclose hstar).affine hν 0
  rw [EndProblem.affine_closedWith _ _ _ hν.ne'] at key
  exact key

end DiscProblem

end KnotContact

end
