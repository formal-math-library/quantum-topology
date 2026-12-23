/-
The page of an open book off a tube as a common piece of two open books.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.PageFunction.Proofs.RelatedBooks
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.InnerPage
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.TubePage

/-!
# The page off a tube as a common piece

The page of an open book without a thin open tube about the binding is where a smooth function is at
least one.  So it has a smooth edge, and if it is an inner page of a second open book too, it is a
common piece of the two books.

## Main results

* `FurtherProofs.ContactClass.IsSmoothTurn.mem_closure_tubePage_iff`: the function.
* `FurtherProofs.ContactClass.IsSmoothTurn.isCommonPiece`: the common piece.
-/

open Set Function Filter Topology ContactClass FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {r : ℝ}

omit [T2Space M] in
/-- Off the thin tubes the book function is large. -/
theorem IsSmoothTurn.le_norm_bookFunction (h : IsSmoothTurn π T H) (hr : r ≤ 1 / 2) {x : M}
    (hx : ∀ i t (w : ℂ), T i (t, w) = x → r ≤ ‖w‖) : r ≤ ‖bookFunction π T x‖ := by
  by_cases hT : ∃ i, ∃ p : ℝ × ℂ, T i p = x
  · obtain ⟨i, ⟨t, w⟩, rfl⟩ := hT
    rw [bookFunction_apply, radialMap, norm_smul]
    rcases eq_or_ne w 0 with rfl | hw
    · simpa using hx i t 0 rfl
    · have h0 := norm_pos_iff.2 hw
      rw [Real.norm_of_nonneg (div_nonneg (radialWeight_pos h0).le h0.le),
        div_mul_cancel₀ _ h0.ne', ← radialWeight_of_le hr]
      exact radialWeight_mono (hx i t w rfl)
  · rw [bookFunction, dif_neg hT, (h.angle x fun hL => hT ?_).2.1]
    · linarith
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hL
      exact ⟨i, (t, 0), T.core i t⟩

/-- **The page off a tube** is where the book function is large. -/
theorem IsSmoothTurn.mem_closure_tubePage_iff (h : IsSmoothTurn π T H) (hr : 0 < r)
    (hr' : r ≤ 1 / 2) {x : M} :
    x ∈ closure (tubePage T π r) ↔ x ∈ openPage L π ∧ r ≤ ‖bookFunction π T x‖ := by
  constructor
  · have hc := h.contMDiff_bookFunction.continuous
    have hC : IsClosed {x | bookFunction π T x = -(‖bookFunction π T x‖ : ℂ) ∧
        r ≤ ‖bookFunction π T x‖} :=
      (isClosed_eq hc (Complex.continuous_ofReal.comp hc.norm).neg).inter
        (isClosed_le continuous_const hc.norm)
    have hsub : tubePage T π r ⊆ {x | bookFunction π T x = -(‖bookFunction π T x‖ : ℂ) ∧
        r ≤ ‖bookFunction π T x‖} := fun y hy => by
      have h3 : ∀ i t (w : ℂ), T i (t, w) = y → r < ‖w‖ := fun i t w e =>
        not_le.1 fun hw => hy.2 (e ▸ apply_mem_thickLink.2 hw)
      have h4 : y ∉ ⋃ i, range (L i) := fun h4 => by
        obtain ⟨i, t, e⟩ := mem_iUnion.1 h4
        have := h3 i t 0 ((T.core i t).trans e)
        rw [norm_zero] at this
        exact this.not_ge hr.le
      have h5 := (h.bookFunction_eq h4).1
      rw [show π y = -1 from hy.1, mul_neg_one] at h5
      exact ⟨h5, h.le_norm_bookFunction hr' fun i t w e => (h3 i t w e).le⟩
    intro hx
    obtain ⟨h1, h2⟩ := closure_minimal hsub hC hx
    have h3 : x ∉ ⋃ i, range (L i) := fun h3 => by
      rw [h.bookFunction_eq_zero_iff.2 h3, norm_zero] at h2
      linarith
    refine ⟨⟨mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hr.trans_le h2).ne') ?_, h3⟩, h2⟩
    rw [← (h.bookFunction_eq h3).1, mul_neg_one]
    exact h1
  · rintro ⟨⟨h1, -⟩, h2⟩
    by_contra h3
    obtain ⟨i, t, w, hw, rfl⟩ := exists_eq_of_notMem_closure h.angle_tube hr h1 h3
    rw [bookFunction_apply, radialMap_of_le (hw.le.trans hr')] at h2
    exact h2.not_gt hw

/-- The square of its norm is smooth. -/
theorem IsSmoothTurn.contMDiff_norm_sq (h : IsSmoothTurn π T H) (r : ℝ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => (‖bookFunction π T x‖ / r) ^ 2 := by
  simp only [div_pow]
  exact (((contDiff_norm_sq ℝ).div_const (r ^ 2)).contMDiff (n := ∞)).comp h.contMDiff_bookFunction

/-- Where the book function is small its norm is regular on the page. -/
theorem IsSmoothTurn.exists_mfderiv_norm_ne_zero (h : IsSmoothTurn π T H) (hr : 0 < r)
    (hr' : r < 1 / 2) {x : M} (hx : ‖bookFunction π T x‖ = r) :
    ∃ v : TangentSpace (𝓡 3) x, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x v = 0 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => (‖bookFunction π T x‖ / r) ^ 2) x v ≠ 0 := by
  obtain ⟨i, t, w, hw, rfl⟩ : ∃ i t, ∃ w : ℂ, ‖w‖ < 1 / 2 ∧ T i (t, (1 : ℝ) • w) = x := by
    by_contra! h0
    have := h.le_norm_bookFunction le_rfl fun i t w e => not_lt.1 fun hw =>
      h0 i t w hw (by rwa [one_smul])
    linarith
  rw [bookFunction_apply, one_smul, radialMap_of_le hw.le] at hx
  have hw0 : w ≠ 0 := norm_pos_iff.1 (hr.trans_eq hx.symm)
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun u : ℝ => T i (t, u • w)) 1 :=
    ((T.contMDiff_self i).mdifferentiableAt (by simp)).comp (1 : ℝ)
      (f := fun u : ℝ => (t, u • w)) (by fun_prop : DifferentiableAt ℝ _ _).mdifferentiableAt
  have hL : T i (t, (1 : ℝ) • w) ∉ ⋃ i, range (L i) :=
    notMem_iUnion_range_of_ne_zero T i t (by rwa [one_smul])
  refine ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun u : ℝ => T i (t, u • w)) 1 (1 : ℝ), ?_, ?_⟩
  · refine (mfderiv_comp_apply (1 : ℝ) ((h.angle _ hL).1.mdifferentiableAt (by simp)) hc
      (1 : ℝ)).symm.trans ?_
    have he : π ∘ (fun u : ℝ => T i (t, u • w)) =ᶠ[𝓝 1] fun _ => w / (‖w‖ : ℂ) := by
      filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 from one_pos)] with u hu
      rw [comp_apply, h.angle_tube i t _ (smul_ne_zero hu.ne' hw0), norm_smul,
        Real.norm_of_nonneg hu.le, Complex.real_smul, Complex.ofReal_mul,
        mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hu.ne')]
    rw [he.mfderiv_eq, mfderiv_const]
    rfl
  · intro h0
    have h1 := (mfderiv_comp_apply (1 : ℝ) ((h.contMDiff_norm_sq r).mdifferentiableAt (by simp)) hc
      (1 : ℝ)).trans h0
    have he : (fun x => (‖bookFunction π T x‖ / r) ^ 2) ∘ (fun u : ℝ => T i (t, u • w)) =ᶠ[𝓝 1]
        fun u => u ^ 2 := by
      have h2 : ∀ᶠ u : ℝ in 𝓝 1, ‖u • w‖ < 1 / 2 :=
        (by fun_prop : ContinuousAt (fun u : ℝ => ‖u • w‖) 1).eventually_lt_const
          (by simpa using hw)
      filter_upwards [h2] with u hu
      rw [comp_apply, bookFunction_apply, radialMap_of_le hu.le, norm_smul, ← hx,
        mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hw0), Real.norm_eq_abs, sq_abs]
    rw [he.mfderiv_eq, mfderiv_eq_fderiv] at h1
    have h2 : deriv (fun u : ℝ => u ^ 2) 1 = 0 := h1
    norm_num at h2

/-- **The page off a tube is a common piece** of two open books if it is an inner page of both, and
the angles agree near it. -/
theorem IsSmoothTurn.isCommonPiece (h : IsSmoothTurn π T H) (hr : 0 < r) (hr' : r < 1 / 2)
    {n' d d' : ℕ} {L' : Knot.Link (𝓡 3) M n'} {π' : M → ℂ} {κ κ' : Type*} {F : Fin d → ℝ × ℝ → M}
    {F' : Fin d' → ℝ × ℝ → M} {j : κ → Fin d} {j' : κ' → Fin d'} {σ : κ → ℝ → ℝ} {σ' : κ' → ℝ → ℝ}
    (hQ : IsInnerPage L π F j σ (tubePage T π r))
    (hQ' : IsInnerPage L' π' F' j' σ' (tubePage T π r))
    (hπ : ∀ᶠ x in 𝓝ˢ (closure (tubePage T π r)), π' x = π x) :
    IsCommonPiece L π L' π' (closure (tubePage T π r)) where
  isClosed := isClosed_closure
  subset_left := hQ.closure_subset
  subset_right := hQ'.closure_subset
  sign_eq := hπ.mono fun x hx => by rw [hx]
  exists_edge := ⟨univ, fun x => (‖bookFunction π T x‖ / r) ^ 2, isOpen_univ, subset_univ _,
    (h.contMDiff_norm_sq r).contMDiffOn, fun x hx => by
      rw [h.mem_closure_tubePage_iff hr hr'.le, and_iff_right hx.2, one_le_sq_iff₀ (by positivity),
        one_le_div hr], fun x _ hx => h.exists_mfderiv_norm_ne_zero hr hr'
      ((div_eq_one_iff_eq hr.ne').1 ((pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 hx))⟩
  joined_left x hx := hQ.exists_isPreconnected x ⟨hx.1.1, hx.2⟩
  joined_right x hx := hQ'.exists_isPreconnected x ⟨hx.1.1, hx.2⟩

end FurtherProofs.ContactClass
