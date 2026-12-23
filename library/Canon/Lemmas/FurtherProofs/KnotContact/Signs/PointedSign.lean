/-
The signs of closed stars that are cut off far out.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.NearStars
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.NeckProblem
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.TurnedFramed

/-!
# Signs of pointed stars

A closed star, cut off far out and in the frame of a boundary point, is a star over the operator
turned about.  So its sign is that of its piece up to a constant.

## Main definitions

* `KnotContact.EndOperator.IsNeck`: two operators that are glued at their ends, and the frame near
  infinity.

## Main results

* `KnotContact.EndOperator.IsNeck.exists_pointed_hasSign`: the sign.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- The image of translation at the neck is smooth. -/
theorem EndOperator.IsCap.image_neck_mem {C' : EndOperator} {r : Vec} {R : ℝ} (h : C'.IsCap r)
    (hR : C'.IsStatic R) : invertForm (C'.operator (neckVariation r R)) ∈
      discTargets (Fin.elim0 : Fin 0 → ℝ) := by
  have hn : ContDiff ℝ ∞ (neckVariation r R) := contDiff_neckVariation hR.1
  obtain ⟨η, hη, h0⟩ := h.exists_invertForm_eq_zero hR
  refine mem_discTargets_of_eq_zero (fun z hz => ?_) (fun z hz => ?_) (fun i => i.elim0) ?_
  · rcases eq_or_ne z 0 with rfl | hz0
    · exact h0 0 (.inr (by simpa using hη.le))
    · refine smul_eq_zero_of_right _ (if_neg fun h1 => hz (puncturedHalf_elim0 ▸ ?_))
      rw [← invert_invert hz0]
      exact invert_mem_upperHalf h1.1
  · rw [puncturedHalf_elim0] at hz ⊢
    rcases eq_or_ne z 0 with rfl | hz0
    · refine (contDiffWithinAt_const (c := (0 : Vec))).congr_of_eventuallyEq ?_
        (h0 0 (.inr (by simpa using hη.le)))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0 : ℂ) hη)] with w hw
      exact h0 w (.inr (by simpa using hw))
    · exact contDiffWithinAt_invertForm (puncturedHalf_elim0 ▸ contDiffOn_dbarOperator
        (puncturedHalf_elim0 ▸ h.isFramed.2.2.1) hn.contDiffOn) hz hz0
  · filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop η⁻¹] with z hz _
    exact h0 z (.inl ((inv_le_iff_one_le_mul₀' hη).1 hz))

/-- The ends of the operators `C` and `C'` are glued at the radius `R`.  The equations of `C'` read
values up to this radius and beyond `1 / ρ`, and `Θ` makes its boundary condition real near the
origin. -/
structure EndOperator.IsNeck (C C' : EndOperator) (r : Vec) (R ρ : ℝ) (Θ : ℂ → Vec →L[ℂ] Vec) :
    Prop where
  isCap : C.IsCap r
  isCap_turned : C'.IsCap r
  isOpposite : C.IsOpposite C' R
  one_lt : 1 < ρ
  one_le_mul : 1 ≤ ρ * R
  isFarFrame : C'.IsFarFrame ρ Θ
  exists_form : ∃ f : Fin C'.index → ℂ →₀ (Vec →L[ℝ] ℝ),
    (∀ j, ∀ z ∈ (f j).support, z ∈ upperHalf ∧ ‖z‖ ≤ R ∧ 1 ≤ ρ * ‖z‖) ∧
      ∀ j ξ, C'.forms j ξ = (f j).sum fun z ℓ => ℓ (ξ z)
  index_add : C.index + C'.index = 4

namespace EndOperator.IsNeck

variable {C C' : EndOperator} {r : Vec} {R ρ : ℝ} {Θ : ℂ → Vec →L[ℂ] Vec}

theorem pos (h : C.IsNeck C' r R ρ Θ) : 0 < ρ :=
  one_pos.trans h.one_lt

/-- The origin is the puncture of the operator turned about. -/
theorem isMarkedBy_turned : (C'.turned r R ρ Θ).IsMarkedBy {0} := by
  refine ⟨⟨Finset.singleton_nonempty _, fun a ha => ?_⟩, fun a => ?_⟩
  · rw [Finset.mem_singleton.1 ha, Complex.zero_im]
  · rw [Finset.mem_singleton, Complex.ofReal_eq_zero]
    exact ⟨fun h => ⟨(0 : Fin 1), h⟩, fun ⟨_, h⟩ => h⟩

variable (h : C.IsNeck C' r R ρ Θ)
include h

theorem hasEnds : (C'.turned r R ρ Θ).HasEnds (pointOperator (2 * ρ)) fun _ => C :=
  h.isOpposite.hasEnds_turned h.isCap_turned h.one_lt.le h.one_le_mul h.isFarFrame

theorem hasIndex : (C'.turned r R ρ Θ).HasIndex C'.index :=
  h.isCap_turned.hasIndex_turned h.isOpposite.isStatic_turned h.one_lt.le h.isFarFrame

theorem isFramedBy :
    (C'.turned r R ρ Θ).IsFramedBy fun j ξ => C'.forms j fun z => ξ (invert z) := by
  obtain ⟨f, hf, hq⟩ := h.exists_form
  exact h.isCap_turned.isFramedBy_turned h.isOpposite.isStatic_turned h.one_lt.le h.one_le_mul
    h.isFarFrame hf hq

theorem isCap_top : (pointOperator (2 * ρ)).IsCap (Pi.single 0 1) :=
  isCap_pointOperator (by linarith [h.one_lt])

/-- The image of translation at the neck vanishes beyond the radius `ρ`. -/
theorem image_neck_eq_zero {z : ℂ} (hz : ρ < ‖z‖) :
    invertForm (C'.operator (neckVariation r R)) =ᶠ[𝓝 z] 0 := by
  have hR := h.isOpposite.isStatic_turned.1
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with z (hz : ρ < ‖z‖)
  have h4 : neckVariation r R =ᶠ[𝓝 (invert z)] 0 := by
    have h5 : ‖invert z‖ < R := by
      rw [norm_invert, inv_lt_iff_one_lt_mul₀ (h.pos.trans hz)]
      nlinarith [h.one_le_mul]
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h5] with w hw
    exact neckVariation_of_le hR (le_of_lt hw)
  rw [invertForm, operator, dbarOperator_congr h4, dbarOperator_zero]
  simp

/-- **The signs of pointed stars.** -/
theorem exists_pointed_hasSign : ∃ κ : ℤˣ, ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ (N : ℕ) (A M : ℝ),
    ∃ Λ η N₀ : ℝ, 0 < η ∧
    ∀ (φ : ℂ → Vec) (Z : EndProblem) (σ : ℤˣ) (lam ρ' : ℝ) (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec)
      (B : ℂ → Vec →L[ℝ] Vec), φ ∈ discTargets (Fin.elim0 : Fin 0 → ℝ) → C'.IsNearNeck r R η φ →
      Z.IsComparable C r → Even Z.unknowns → Z.HasSign C r σ →
      (∀ j, Z.image j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) → Z.IsPiece N A M δ →
      IsClose {-Complex.I} {z | Real.exp (-Λ) * ρ' ≤ lam * ‖z‖} η C.frame Z.frame C.potential
        Z.potential →
      Z.IsClosedStar C' lam ρ' Λ η F B → ∀ T ≥ N₀,
        (((Z.neckStar C' φ lam F B).reframed Θ).pointed (2 * ρ) T).HasSign (pointOperator (2 * ρ))
          (Pi.single 0 1) (κ * σ) := by
  have hX := isMarkedBy_turned (C' := C') (r := r) (R := R) (ρ := ρ) (Θ := Θ)
  have hC (_ : Fin (C'.turned r R ρ Θ).arity) : C.IsCap r := h.isCap
  obtain ⟨κ, hκ, -⟩ := DiscProblem.existsUnique_hasSign (r := fun _ => r) h.hasIndex h.isCap_top hC
    h.hasEnds h.isFramedBy (by
      change C'.index + ∑ _ : Fin 1, C.index = 1 + 3
      rw [Fin.sum_univ_one]
      linarith [h.index_add])
  obtain ⟨δ₀, hδ₀, h₀⟩ := hκ.of_isStar (r := fun _ => r) h.hasIndex h.isCap_top hC h.hasEnds
    h.isFramedBy hX
  have hover {C : EndOperator} {r : Vec} (hC : C.IsCap r) : ∃ R : EndProblem, R.IsOver C :=
    ⟨C.toProblem, hC.isFramed.1, hC.isFramed.2.1, hC.isFramed.2.2.1, 0, fun _ _ => rfl,
      fun _ _ _ => rfl⟩
  obtain ⟨A₀, hA₀⟩ := h.hasEnds.exists_isTameFrame hX (hover h.isCap_top) fun _ => hover h.isCap
  refine ⟨κ, δ₀, hδ₀, fun δ hδ N A M => ?_⟩
  obtain ⟨Λ₁, η₁, hη₁, h₁⟩ := h₀ δ hδ N A M
  set Λ := max Λ₁ (max 0 (Real.log (|A| + 1)))
  obtain ⟨η, hη, hηη₁, hηA⟩ : ∃ η > 0, η ≤ η₁ ∧ 4 * A₀ * η < 1 := by
    refine ⟨min η₁ (1 / (4 * |A₀| + 1)), by positivity, min_le_left _ _, ?_⟩
    calc _ ≤ 4 * |A₀| * (1 / (4 * |A₀| + 1)) := by
          gcongr
          exacts [le_abs_self _, min_le_right _ _]
      _ < 1 := by
        rw [mul_one_div, div_lt_one (by positivity)]
        exact lt_add_one _
  obtain ⟨N₀, hN₀⟩ := h.isFarFrame.exists_isStar h.one_lt h.hasEnds hη
  refine ⟨Λ, η, max N₀ 1, hη, fun φ Z σ lam ρ' F B hφ hφN hZ hZe hZs hZi hZp hcl hs T hT => ?_⟩
  have hst := hN₀ T ((le_max_left _ _).trans hT) hs hφN
  have hlam := hs.lam_pos
  have hΛ : 1 ≤ Real.exp Λ :=
    Real.one_le_exp ((le_max_left _ _).trans (le_max_right _ _))
  have hρ' : 0 < ρ' := (mul_pos (Real.exp_pos _) hlam).trans_le hs.inner
  have hA : A * lam ≤ ρ := by
    have h2 : |A| + 1 ≤ Real.exp Λ := by
      rw [← Real.log_le_iff_le_exp (by positivity)]
      exact (le_max_right _ _).trans (le_max_right _ _)
    calc A * lam ≤ Real.exp Λ * lam := by
          gcongr
          linarith [le_abs_self A]
      _ ≤ 1 * ρ' := (one_mul ρ').symm ▸ hs.inner
      _ ≤ Real.exp Λ * ρ' := by gcongr
      _ ≤ ρ := hs.outer.trans h.one_lt.le
  have hr := hst.totallyReal hX hA₀ hηA ((le_max_left _ _).trans (le_max_right _ _)) fun _ =>
    hZ.isOver.totallyReal
  obtain ⟨hEF, hEr, hEB⟩ := hs.reframed (φ := φ) h.isFarFrame (by linarith [h.one_lt])
    h.isCap_turned.isFramed.2.2.1
  have key := h₁ (fun _ => Z) (fun _ => σ) (fun _ => 0) (fun _ => lam) (fun _ => ρ') _ _ _
    (fun _ => ⟨hZ, hZe, hZs, hZp, hcl.mono (fun z hz => ?_) hηη₁⟩)
    (EndProblem.isOver_pointed (by linarith [h.pos]) (by linarith [(le_max_right N₀ 1).trans hT])
      hEF hr hEr hEB.1) (fun j => ?_) (hst.mono (le_max_left _ _) hηη₁)
  · have e : (∏ _ : Fin (C'.turned r R ρ Θ).arity, σ) = σ := Fin.prod_univ_one _
    rwa [e] at key
  · have h2 : Real.exp (-Λ₁) * ρ' ≤ lam * ‖z‖ := hz
    refine le_trans ?_ h2
    gcongr
    exact le_max_left _ _
  · obtain ⟨f, hf, hq⟩ := h.exists_form
    exact ((hZp.neckStar hZi hlam hA hφ (fun z hz => (hφN z).2 (h.image_neck_eq_zero hz))
      (fun j z hz => ⟨(hf j z hz).1, (hf j z hz).2.2⟩) hq).1 j).1

end EndOperator.IsNeck

end KnotContact

end
