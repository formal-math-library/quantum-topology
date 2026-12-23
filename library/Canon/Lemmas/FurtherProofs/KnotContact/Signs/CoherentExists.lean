/-
Coherent capping and cocapping operators of chords exist.
-/
import Canon.Lemmas.InstantonFloer.RelSignNegRow
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FarFrames
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.NeckRadius
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.OfficialCaps

/-!
# Coherent operators exist

A capping and a cocapping operator of a chord have opposite ends.  Glued to the closed disc they
have a sign that does not depend on the scale, and it changes with an equation of the capping
operator.  So every chord has coherent operators.

## Main results

* `KnotContact.EndOperator.IsStaticBeyond.isOpposite`: the ends are opposite.
* `KnotContact.EndOperator.IsOpposite.exists_isNeck`: opposite operators are glued at their ends.
* `KnotContact.AreCoherent.hasGluedSign`: the sign of coherent operators.
* `KnotContact.IsCapping.areCoherent_or`, `KnotContact.AreCoherent.not_negForm`: two operators of a
  chord are coherent, either as they are or with an equation reversed.
* `KnotContact.LinkChord.exists_areCoherent`: coherent operators exist.
-/

open Filter Set SingularInstanton Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {C C' : EndOperator}

/-- The argument of a point turned about. -/
theorem arg_invert {z : ℂ} (hz : z ∈ upperHalf) (h0 : z ≠ 0) :
    (invert z).arg = Real.pi - z.arg := by
  have h1 : Complex.exp (Real.pi * Complex.I - Complex.log z) = invert z := by
    rw [Complex.exp_sub, Complex.exp_pi_mul_I, Complex.exp_log h0, invert]
  have h2 : (Real.pi * Complex.I - Complex.log z).im = Real.pi - z.arg := by
    simp [Complex.log_im]
  have h3 := Complex.arg_nonneg_iff.2 hz
  rw [← Complex.log_im, ← h1, Complex.log_exp (by
    rw [h2]
    linarith [Complex.arg_le_pi z, Real.pi_pos]) (by
    rw [h2]
    linarith), h2]

/-- **The ends** of a capping and a cocapping operator of a chord are opposite. -/
theorem EndOperator.IsStaticBeyond.isOpposite (hJ : IsCylindrical J) {c : LinkChord K p}
    {R R₁ R₂ : ℝ} (h : C.IsStaticBeyond J (c.cylinder false) (linkCondition K p J c.start)
      (linkCondition K p J c.finish) R₁)
    (h' : C'.IsStaticBeyond J (c.cylinder true) (linkCondition K p J c.finish)
      (linkCondition K p J c.start) R₂) (hR₁ : R₁ ≤ R) (hR₂ : R₂ ≤ R) : C.IsOpposite C' R := by
  have h0 : 0 < R := h.1.trans_le hR₁
  refine ⟨h.isStatic.mono hR₁, h'.isStatic.mono hR₂, ?_, ?_, fun z hz hz1 => ?_⟩
  · rw [h'.2.2.1 (-R) (neg_le_neg hR₂), h.2.1 R hR₁]
  · rw [h'.2.1 R hR₂, h.2.2.1 (-R) (neg_le_neg hR₁)]
  · have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by simp [hz1])
    have hn (w : ℂ) (hw : ‖w‖ = 1) : ‖(R : ℂ) * w‖ = R := by
      rw [norm_mul, hw, mul_one, Complex.norm_real, Real.norm_of_nonneg h0.le]
    have hu (w : ℂ) (hw : w ∈ upperHalf) : (R : ℂ) * w ∈ upperHalf := by
      rw [upperHalf, mem_ofPred_eq, Complex.im_ofReal_mul]
      exact mul_nonneg h0.le hw
    have hi := invert_mem_upperHalf hz
    have h1 := FramedTarget.endTerm_cylinder_true (isComplex_linkTarget (K := K) (p := p) hJ) c
      (θ := Real.pi - z.arg) ⟨by linarith [Complex.arg_le_pi z],
        by linarith [Complex.arg_nonneg_iff.2 hz]⟩
    rw [sub_sub_cancel] at h1
    refine ContinuousLinearMap.ext fun v => ?_
    have h2 := h.2.2.2 _ (hu z hz) (by rwa [hn z hz1]) v
    have h3 := h'.2.2.2 _ (hu _ hi) (by rwa [hn _ (by rw [norm_invert, hz1, inv_one])]) v
    rw [Complex.arg_real_mul _ h0] at h2 h3
    rw [arg_invert hz hz0] at h3
    have h4 : linearPotential J (c.cylinder true) endStrip ((Real.pi - z.arg : ℝ) * Complex.I) v =
        -linearPotential J (c.cylinder false) endStrip (z.arg * Complex.I) v :=
      DFunLike.congr_fun h1 v
    change C.potential (R * z) v = ((starRingEnd ℂ) z ^ 2)⁻¹ • C'.potential (R * invert z) v
    rw [h2, h3, h4, smul_neg, smul_neg, smul_smul, ← neg_smul]
    congr 1
    rw [invert, map_mul, map_mul, map_div₀, map_neg, map_one]
    have : (starRingEnd ℂ) z ≠ 0 := (map_ne_zero _).2 hz0
    field_simp

namespace EndOperator.IsOpposite

variable {r : Vec} {R R' : ℝ}

/-- Operators that are opposite at a radius are so at each larger one. -/
theorem mono (h : C.IsOpposite C' R) (hR : R ≤ R') : C.IsOpposite C' R' := by
  have hs := h.isStatic
  have hs' := h.isStatic_turned
  have h0 : 0 < R := hs.1
  have h1 {D : EndOperator} (hD : D.IsStatic R) {z : ℂ} (hz : z ∈ upperHalf) (hz1 : ‖z‖ = 1) :
      (R' / R) • D.potential (R' * z) = D.potential (R * z) := by
    have h2 := hD.2.2.2 (R * z) (by
      rw [upperHalf, mem_ofPred_eq, Complex.im_ofReal_mul]
      exact mul_nonneg h0.le hz) (by simp [hz1, abs_of_pos h0]) (R' / R) ((one_le_div h0).2 hR)
    rwa [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ h0.ne'] at h2
  refine ⟨hs.mono hR, hs'.mono hR, ?_, ?_, fun z hz hz1 => ?_⟩
  · rw [hs'.2.2.1 _ (neg_le_neg hR), hs.2.1 _ hR, h.frame_right]
  · rw [hs'.2.1 _ hR, hs.2.2.1 _ (neg_le_neg hR), h.frame_left]
  · have h3 : (0 : ℝ) < R' / R := div_pos (h0.trans_le hR) h0
    refine smul_right_injective _ h3.ne' ((h1 hs hz hz1).trans ((h.potential z hz hz1).trans ?_))
    have hi := invert_mem_upperHalf hz
    simp only [invertForm]
    rw [← h1 hs' hi (by rw [norm_invert, hz1, inv_one]), smul_comm]

/-- Turned about, opposite operators are opposite. -/
theorem symm (h : C.IsOpposite C' R) : C'.IsOpposite C R := by
  refine ⟨h.isStatic_turned, h.isStatic, h.frame_left.symm, h.frame_right.symm, fun z hz hz1 => ?_⟩
  exact ((congrArg (((starRingEnd ℂ) z ^ 2)⁻¹ • ·) (h.potential (invert z) (invert_mem_upperHalf hz)
    (by rw [norm_invert, hz1, inv_one]))).trans (invertForm_invertForm _
      (norm_ne_zero_iff.1 (by simp [hz1])))).symm

/-- **Opposite operators are glued at their ends**, at each large radius. -/
theorem exists_isNeck (h : C.IsOpposite C' R) (hC : C.IsCap r) (hC' : C'.IsCap r)
    (hf : ∀ i, C'.forms i ∈ discForms fun _ : Fin 1 => (0 : ℝ)) (hi : C.index + C'.index = 4) :
    ∃ (ρ : ℝ) (Θ : ℂ → Vec →L[ℂ] Vec), ∀ᶠ R in atTop, C.IsNeck C' r R ρ Θ := by
  choose f hfs hf using fun j => exists_finsupp_of_mem_discForms (hf j)
  obtain ⟨N, hN⟩ : BddAbove ((fun z : ℂ => max ‖z‖ ‖z‖⁻¹) '' ⋃ j, (f j).support) :=
    ((finite_iUnion fun j => (f j).support.finite_toSet).image _).bddAbove
  obtain ⟨ρ, hρ, Θ, hΘ⟩ := exists_isFarFrame hC'.isFramed.1 hC'.isFramed.2.1 (ρ₀ := max N 2)
    (by positivity)
  have hρ2 : 2 ≤ ρ := (le_max_right _ _).trans hρ
  refine ⟨ρ, Θ, ?_⟩
  filter_upwards [eventually_ge_atTop R, eventually_ge_atTop N, eventually_ge_atTop 1]
    with R' h1 h2 h3
  refine ⟨hC, hC', h.mono h1, by linarith, by nlinarith, hΘ, ⟨f, fun j z hz => ?_,
    fun j ξ => congrFun (hf j) ξ⟩, hi⟩
  have h4 := hN (mem_image_of_mem _ (mem_iUnion.2 ⟨j, hz⟩))
  have h5 := mem_puncturedHalf_zero.1 (hfs j z hz)
  refine ⟨h5.1, ((le_max_left _ _).trans h4).trans h2, ?_⟩
  rw [← inv_le_iff_one_le_mul₀ (norm_pos_iff.2 h5.2)]
  exact ((le_max_right _ _).trans h4).trans ((le_max_left _ _).trans hρ)

end EndOperator.IsOpposite

/-- The ends of a capping and a cocapping operator of a chord are opposite. -/
theorem IsCapping.exists_isOpposite {c : LinkChord K p} (hC : IsCapping J c C)
    (hC' : IsCocapping J c C') : ∃ R, C.IsOpposite C' R := by
  obtain ⟨-, ⟨hJ, R₁, hR₁⟩, -⟩ := hC
  obtain ⟨-, -, ⟨-, R₂, hR₂⟩, -⟩ := hC'
  exact ⟨_, hR₁.isOpposite hJ hR₂ (le_max_left _ _) (le_max_right _ _)⟩

/-- The indices of a capping and a cocapping operator of a chord. -/
theorem IsCapping.index_add {c : LinkChord K p} (hC : IsCapping J c C)
    (hC' : IsCocapping J c C') : C.index + C'.index = 4 := by
  rw [hC.1, hC'.2.1, LinkChord.capIndex, LinkChord.cocapIndex]
  have := hC'.1
  omega

/-- A capping and a cocapping operator of a chord are glued at their ends. -/
theorem IsCapping.exists_isNeck (h : HasMorseLinkChords K p) {c : LinkChord K p}
    (hC : IsCapping J c C) (hC' : IsCocapping J c C') :
    ∃ (ρ : ℝ) (Θ : ℂ → Vec →L[ℂ] Vec), ∀ᶠ R in atTop, C.IsNeck C' (c.radial J) R ρ Θ := by
  obtain ⟨R, hR⟩ := hC.exists_isOpposite hC'
  exact hR.exists_isNeck (hC.isCap h) (hC'.isCap h) hC'.2.2.2.2 (hC.index_add hC')

/-- Glued to the closed disc, two operators have one sign for all small scales, all radii at the
neck and all trivialisations. -/
theorem EndOperator.HasGluedSign.exists_hasClosedSign_neck {r : Vec} {R R' ρ : ℝ}
    {Θ : ℂ → Vec →L[ℂ] Vec} {κ : ℤˣ} (hκ : C.HasGluedSign C' r R κ) (hN : C.IsNeck C' r R ρ Θ)
    (hR' : C'.IsStatic R') : ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, (∃ Φ, IsClosedGauge C C' ε Φ) ∧
      ∀ Φ : ℂ → Vec →L[ℂ] Vec, IsClosedGauge C C' ε Φ →
        HasClosedSign (gaugePotential Φ (closedPotential C C' ε))
          ⟨1, C.index + C'.index, fun _ z => (Φ z).inverse
              (invertForm (C'.operator (neckVariation r R')) z),
            pairForms C C' ε Φ,
            Matrix.of fun i _ => Fin.append (fun _ : Fin C.index => (0 : ℝ))
              (fun i => C'.forms i (neckVariation r R')) i⟩ κ := by
  obtain ⟨ε₁, hε₁, h1⟩ := hκ.exists_hasClosedSign hN.isCap hN.isCap_turned hN.isOpposite
  obtain ⟨f, hf, hQ⟩ := hN.exists_form
  obtain ⟨ε₂, hε₂, h2⟩ := hN.isOpposite.exists_hasClosedSign_neck hN.isCap.isFramed hN.isCap_turned
    (fun j ξ ξ' hξ => by
      rw [hQ, hQ]
      exact Finset.sum_congr rfl fun z hz => congrArg (f j z) (hξ z (hf j z hz).1 (hf j z hz).2.1))
    hR'
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε => ?_⟩
  have h3 := h1 ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  exact ⟨h3.1, h2 ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩ κ h3⟩

/-- **Coherent operators** are glued with the sign one. -/
theorem AreCoherent.hasGluedSign {c : LinkChord K p} {R ρ : ℝ} {Θ : ℂ → Vec →L[ℂ] Vec}
    (h : AreCoherent J c C C') (hN : C.IsNeck C' (c.radial J) R ρ Θ) :
    C.HasGluedSign C' (c.radial J) R 1 := by
  obtain ⟨κ, hκ⟩ := hN.exists_hasGluedSign
  obtain ⟨⟨R', hR'⟩, h2⟩ := areCoherent_iff.1 h
  obtain ⟨ε₁, hε₁, h1⟩ := hκ.exists_hasClosedSign_neck hN hR'.isStatic
  obtain ⟨ε₂, hε₂, h2⟩ := h2 R' hR'
  obtain ⟨ε, hε⟩ := nonempty_Ioo.2 (lt_min hε₁ hε₂)
  obtain ⟨⟨Φ, hΦ⟩, h1⟩ := h1 ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have h3 : (κ : ℤ) = 1 :=
    (h1 Φ hΦ).unique ((h2 ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩).2 Φ hΦ)
  rwa [Units.val_eq_one.1 h3] at hκ

/-- Glued to the closed disc, the operators of a chord have one sign for all small scales, all radii
at the neck and all trivialisations. -/
theorem IsCapping.exists_hasClosedSign (h : HasMorseLinkChords K p) {c : LinkChord K p}
    (hC : IsCapping J c C) (hC' : IsCocapping J c C') : ∃ κ : ℤˣ, ∀ R, C'.IsStatic R →
      ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, (∃ Φ, IsClosedGauge C C' ε Φ) ∧
        ∀ Φ : ℂ → Vec →L[ℂ] Vec, IsClosedGauge C C' ε Φ →
          HasClosedSign (gaugePotential Φ (closedPotential C C' ε))
            ⟨1, C.index + C'.index, fun _ z => (Φ z).inverse
                (invertForm (C'.operator (neckVariation (c.radial J) R)) z),
              pairForms C C' ε Φ,
              Matrix.of fun i _ => Fin.append (fun _ : Fin C.index => (0 : ℝ))
                (fun i => C'.forms i (neckVariation (c.radial J) R)) i⟩ κ := by
  obtain ⟨ρ, Θ, hN⟩ := hC.exists_isNeck h hC'
  obtain ⟨R₀, hN⟩ := hN.exists
  obtain ⟨κ, hκ⟩ := hN.exists_hasGluedSign
  exact ⟨κ, fun R hR => hκ.exists_hasClosedSign_neck hN hR⟩

/-- The operator with its equation `i` reversed. -/
def EndOperator.negForm (C : EndOperator) (i : Fin C.index) : EndOperator :=
  (C.frame, C.potential, ⟨C.index, fun j ξ =>
    Function.update (fun j => C.forms j ξ) i (-C.forms i ξ) j⟩)

private theorem neg_mem_discForms {k : ℕ} {x : Fin k → ℝ} :
    ∀ q ∈ (discForms x : Set ((ℂ → Vec) → ℝ)), (fun ξ => -q ξ) ∈ discForms x :=
  fun _ hq => Submodule.neg_mem _ hq

/-- A capping operator with an equation reversed is one. -/
theorem IsCapping.negForm {c : LinkChord K p} (hC : IsCapping J c C) (i : Fin C.index) :
    IsCapping J c (C.negForm i) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hC
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  have h7 : (0 : Matrix (Fin C.index) (Fin 0) ℝ).updateRow i (-0) = 0 := Subsingleton.elim _ _
  have h8 := h6.negRow neg_mem_discForms i
  change Border.IsFraming (⟨0, C.index, Fin.elim0, _, (0 : Matrix (Fin C.index)
    (Fin 0) ℝ).updateRow i (-0)⟩ : Border (ℂ → Vec) (ℂ → Vec)) _ _ _ _ at h8
  rwa [h7] at h8

/-- Reversing an equation of the capping operator reverses the sign of the glued pair. -/
theorem HasClosedSign.negForm {B : ℂ → Vec →L[ℝ] Vec} {ψ : Fin 1 → ℂ → Vec} {w : ℂ → Vec} {ε : ℝ}
    {Φ : ℂ → Vec →L[ℂ] Vec} {s : ℤ} (h : HasClosedSign B ⟨1, C.index + C'.index, ψ,
      pairForms C C' ε Φ, Matrix.of fun k _ => Fin.append (fun _ : Fin C.index => (0 : ℝ))
        (fun i => C'.forms i w) k⟩ s) (i : Fin C.index) :
    HasClosedSign B ⟨1, C.index + C'.index, ψ, pairForms (C.negForm i) C' ε Φ,
      Matrix.of fun k _ => Fin.append (fun _ : Fin C.index => (0 : ℝ))
        (fun i => C'.forms i w) k⟩ (-s) := by
  have h2 := TransportSign.negRow_left neg_mem_discForms closedTargetSpace.zero_mem
    (fun a ha b hb => closedTargetSpace.sub_mem ha hb) h (Fin.castAdd C'.index i)
  have hL (k : Fin C.index) (ξ : ℂ → Vec) : pairForms C C' ε Φ ξ (Fin.castAdd C'.index k) =
      C.forms k fun z => Φ (ε • z) (ξ (ε • z)) := Fin.append_left _ _ k
  have hL' (k : Fin C'.index) (ξ : ℂ → Vec) : pairForms C C' ε Φ ξ (Fin.natAdd C.index k) =
      C'.forms k fun z => Φ (invert z) (ξ (invert z)) := Fin.append_right _ _ k
  have e1 : pairForms (C.negForm i) C' ε Φ = fun ξ => Function.update (pairForms C C' ε Φ ξ)
      (Fin.castAdd C'.index i) (-pairForms C C' ε Φ ξ (Fin.castAdd C'.index i)) := by
    funext ξ k
    change Fin (C.index + C'.index) at k
    induction k using Fin.addCases with
    | left k =>
      refine (Fin.append_left _ _ k).trans ?_
      rw [Function.update_apply_of_injective _ (Fin.castAdd_injective _ _)]
      simp only [hL]
      rfl
    | right k =>
      refine (Fin.append_right _ _ k).trans ?_
      rw [Function.update_of_ne (Fin.ne_of_val_ne (by
        rw [Fin.val_natAdd, Fin.val_castAdd]
        omega))]
      exact (hL' k ξ).symm
  set M : Matrix (Fin (C.index + C'.index)) (Fin 1) ℝ := .of fun k _ =>
    Fin.append (fun _ => 0) (fun i => C'.forms i w) k
  have e2 : M.updateRow (Fin.castAdd C'.index i) (-M (Fin.castAdd C'.index i)) = M := by
    have h3 : M (Fin.castAdd C'.index i) = 0 := funext fun _ =>
      Fin.append_left (fun _ => (0 : ℝ)) (fun i => C'.forms i w) i
    rw [h3, neg_zero, ← h3, Matrix.updateRow_eq_self]
  exact (congrArg₂ (fun Q M => HasClosedSign B
    (⟨1, C.index + C'.index, ψ, Q, M⟩ : Border (ℂ → Vec) (ℂ → Vec)) (-s)) e1 e2.symm).mpr h2

/-- **Coherence** holds for a capping and a cocapping operator, perhaps after an equation of the
first is reversed. -/
theorem IsCapping.areCoherent_or (h : HasMorseLinkChords K p) {c : LinkChord K p}
    (hC : IsCapping J c C) (hC' : IsCocapping J c C') (i : Fin C.index) :
    AreCoherent J c C C' ∨ AreCoherent J c (C.negForm i) C' := by
  obtain ⟨κ, hκ⟩ := hC.exists_hasClosedSign h hC'
  have hs := hC'.2.2.1.2
  rcases Int.units_eq_one_or κ with rfl | rfl
  · exact .inl (areCoherent_iff.2 ⟨hs, fun R hR => hκ R hR.isStatic⟩)
  refine .inr (areCoherent_iff.2 ⟨hs, fun R hR => ?_⟩)
  obtain ⟨ε₀, hε₀, h1⟩ := hκ R hR.isStatic
  refine ⟨ε₀, hε₀, fun ε hε => ⟨(h1 ε hε).1, fun Φ hΦ => ?_⟩⟩
  have h2 := ((h1 ε hε).2 Φ hΦ).negForm i
  rw [Units.val_neg, Units.val_one, neg_neg] at h2
  exact h2

/-- **Coherence is an orientation**: it does not hold after an equation is reversed. -/
theorem AreCoherent.not_negForm {c : LinkChord K p} (h : AreCoherent J c C C') (i : Fin C.index) :
    ¬ AreCoherent J c (C.negForm i) C' := fun h' => by
  obtain ⟨⟨R, hR⟩, h1⟩ := areCoherent_iff.1 h
  obtain ⟨ε₁, hε₁, h1⟩ := h1 R hR
  obtain ⟨ε₂, hε₂, h2⟩ := (areCoherent_iff.1 h').2 R hR
  obtain ⟨ε, hε⟩ := nonempty_Ioo.2 (lt_min hε₁ hε₂)
  obtain ⟨⟨Φ, hΦ⟩, h1⟩ := h1 ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have h3 := ((h1 Φ hΦ).negForm i).unique
    ((h2 ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩).2 Φ hΦ)
  norm_num at h3

/-- **Coherent operators exist** for each chord. -/
theorem LinkChord.exists_areCoherent (hJ : IsCylindrical J) (h : HasMorseLinkChords K p)
    (c : LinkChord K p) :
    ∃ C C', IsCapping J c C ∧ IsCocapping J c C' ∧ AreCoherent J c C C' := by
  obtain ⟨C, hC⟩ := c.exists_isCapping hJ h
  obtain ⟨C', hC'⟩ := c.exists_isCocapping hJ h
  have hi : 0 < C.index := by
    rw [hC.1, capIndex]
    omega
  rcases hC.areCoherent_or h hC' ⟨0, hi⟩ with h1 | h1
  exacts [⟨C, C', hC, hC', h1⟩, ⟨_, C', hC.negForm _, hC', h1⟩]

end KnotContact

end
