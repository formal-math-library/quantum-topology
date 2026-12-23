/-
Doubles are rings.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.DoubleFields
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ConnectedSpace

/-!
# Doubles are rings

The two copies in a double are joined along the edge zero and along the edge at infinity.  Each of
the two unions has the complex structure of the product after a change of the space along its edge,
and both unions together are a ring.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.IsDouble.exists_isRing`
* `FurtherProofs.PropertyP.SurfaceNeck.IsDouble.isConnected_compl_circle`: the middle circle of
  the edge zero does not separate the space.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP.SurfaceNeck.IsDouble

variable {K : SurfaceNeck} {X : TwistedSpace} {O O₁ O₂ : Opens ℂ} {q ρ : ℝ}
  {h₀ : IsPlaneLabelling ![fun w => 1 - w, fun w => w] O} {χ : ℤˣ → K.planePiece h₀ → X.toPiece}
  (H : K.IsDouble X χ q ρ)

include H

/-- The radii of the circles around zero. -/
theorem bounds : q < q / ρ ∧ q / ρ < ρ ∧ q * ρ < q ∧ 1 < ρ⁻¹ ∧ ρ⁻¹ < ρ / q := by
  have hq := H.pos
  have hρ := H.radius_pos
  have hρ1 := H.radius_lt_one
  refine ⟨?_, ?_, mul_lt_of_lt_one_right hq hρ1, (one_lt_inv₀ hρ).2 hρ1, ?_⟩
  · rw [lt_div_iff₀ hρ]
    exact mul_lt_of_lt_one_right hq hρ1
  · rw [div_lt_iff₀ hρ, ← sq]
    exact H.lt_sq
  · rw [lt_div_iff₀ hq, inv_mul_eq_div, div_lt_iff₀ hρ, ← sq]
    exact H.lt_sq

/-- The copies lie over the edge zero. -/
theorem mem_innerEdge (hO : ∀ w, w ∈ O₁ ↔ q * ρ < ‖w‖ ∧ ‖w‖ < ρ⁻¹ ∧ w ≠ 1 ∧ w ≠ q) {w : ℂ}
    (hw : w ∈ O) (hw' : ‖w‖ < ρ⁻¹) :
    w ∈ O₁ ∧ (q / w : ℂ) ∈ O₁ ∧ ‖(q / w : ℂ)‖ < ρ ∧ q / (q / w : ℂ) = w := by
  have hq := H.pos
  have hρ := H.radius_pos
  have hρ1 := H.radius_lt_one
  obtain ⟨h1, h2, h3, h4, h5⟩ := H.bounds
  have hn : ‖(q : ℂ)‖ = q := by rw [Complex.norm_real, Real.norm_of_nonneg hq.le]
  obtain ⟨h7, -, h8⟩ := (H.mem_iff w).1 hw
  have h9 : 0 < ‖w‖ := (div_pos hq hρ).trans h7
  have h10 : ‖(q / w : ℂ)‖ < ρ := by
    rw [norm_div, hn, div_lt_iff₀ h9, ← div_lt_iff₀' hρ]
    exact h7
  refine ⟨(hO w).2 ⟨by linarith, hw', h8, fun h => by rw [h, hn] at h7; linarith⟩,
    (hO _).2 ⟨?_, by linarith, fun h => ?_, fun h => ?_⟩, h10, ?_⟩
  · rw [norm_div, hn, lt_div_iff₀ h9, mul_assoc]
    exact mul_lt_of_lt_one_right hq ((lt_inv_mul_iff₀ hρ).1 (by simpa using hw'))
  · rw [h, norm_one] at h10
    linarith
  · rw [div_eq_iff (norm_pos_iff.1 h9), eq_comm,
      mul_eq_left₀ (Complex.ofReal_ne_zero.2 hq.ne')] at h
    exact h8 h
  · rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hq.ne')]

/-- The copies have the complex structure of the product if their union has it. -/
theorem carriesPlane_of_isPlaneCopy {Y : TwistedSpace} {χ' : ℤˣ → K.planePiece h₀ → Y.toPiece}
    {h : IsPlaneLabelling ![fun w => (1 - w) * (1 - q / w), fun w => w] O₁}
    (hO : ∀ w, w ∈ O₁ ↔ q * ρ < ‖w‖ ∧ ‖w‖ < ρ⁻¹ ∧ w ≠ 1 ∧ w ≠ q) {σ : K.planePiece h → Y.toPiece}
    (hσ : Piece.IsPart σ) (hσ' : Piece.CarriesField σ
      (fun x => normalField K.normal (K.planeBase h x).2) Y.complexField)
    (hσ₁ : IsPlaneCopy σ (χ' 1) id {w | q / ρ < ‖w‖})
    (hσ₂ : IsPlaneCopy σ (χ' (-1)) (fun w => q / w) {w | ‖w‖ < ρ}) (s : ℤˣ) :
    CarriesPlane (χ' s) Y.complexField {w | ‖w‖ < ρ⁻¹} := by
  have h1 := carriesPlane_of_carriesField hσ' hσ
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact hσ₁.carriesPlane_copy hσ (isOpen_lt continuous_const continuous_norm) (h1 _)
      fun w hw hw' => ⟨w, (H.mem_innerEdge hO hw hw').1, ((H.mem_iff w).1 hw).1, rfl⟩
  · exact hσ₂.carriesPlane_copy hσ (isOpen_lt continuous_norm continuous_const) (h1 _)
      fun w hw hw' => ⟨q / w, (H.mem_innerEdge hO hw hw').2⟩

/-- **The complex structure along the edge zero.** -/
theorem exists_inner_carriesPlane (hX : X.IsConnected)
    (h : IsPlaneLabelling ![fun w => (1 - w) * (1 - q / w), fun w => w] O₁)
    (hO : ∀ w, w ∈ O₁ ↔ q * ρ < ‖w‖ ∧ ‖w‖ < ρ⁻¹ ∧ w ≠ 1 ∧ w ≠ q) :
    ∃ (Y : TwistedSpace) (g : X.toPiece → Y.toPiece) (σ : K.planePiece h → Y.toPiece),
      Piece.IsPart g ∧ Function.Surjective g ∧
      (∃ C, IsCompact C ∧ ∀ x ∉ C, Piece.IsRotationAt g x) ∧
      Piece.IsPart σ ∧ Piece.CarriesField σ (fun x => normalField K.normal (K.planeBase h x).2)
        Y.complexField ∧ IsPlaneCopy σ (g ∘ χ 1) id {w | q / ρ < ‖w‖} ∧
      IsPlaneCopy σ (g ∘ χ (-1)) (fun w => q / w) {w | ‖w‖ < ρ} := by
  have hq := H.pos
  have hρ := H.radius_pos
  have hρ1 := H.radius_lt_one
  obtain ⟨h1, h2, h3, h4, h5⟩ := H.bounds
  have hn : ‖(q : ℂ)‖ = q := by rw [Complex.norm_real, Real.norm_of_nonneg hq.le]
  obtain ⟨σ, hσ, hσ₁, hσ₂⟩ := H.exists_innerEdge h hO
  have hP₁ : IsOpen {w : ℂ | q / ρ < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hP₂ : IsOpen {w : ℂ | ‖w‖ < ρ} := isOpen_lt continuous_norm continuous_const
  have hdiv : ∀ {w : ℂ}, ‖(q : ℂ) / w‖ = q / ‖w‖ := fun {w} => by rw [norm_div, hn]
  have hA₀ : IsOpen {w : ℂ | w ∈ O ∧ ρ < ‖w‖} :=
    O.2.inter (isOpen_lt continuous_const continuous_norm)
  -- the middle of the edge
  have hCσ : ∀ x, q / ρ ≤ ‖(K.planeBase h x).1‖ → ‖(K.planeBase h x).1‖ ≤ ρ →
      ∃ s y, χ s y = σ x := fun x h6 h7 => by
    rcases h7.lt_or_eq with h8 | h8
    · obtain ⟨y, hy, -⟩ := hσ₂.exists_eq hP₂ (x := x) h8
      exact ⟨_, y, hy⟩
    · obtain ⟨y, hy, -⟩ := hσ₁.exists_eq hP₁ (x := x) (h2.trans_eq h8.symm)
      exact ⟨_, y, hy⟩
  have hCχ : ∀ s y, ρ < ‖(K.planeBase h₀ y).1‖ ↔ ∀ x, σ x = χ s y →
      ¬(q / ρ ≤ ‖(K.planeBase h x).1‖ ∧ ‖(K.planeBase h x).1‖ ≤ ρ) := fun s y => by
    obtain ⟨hy₁, hy₂, hy₃⟩ := (H.mem_iff _).1 (planeBase_mem y)
    constructor
    · rintro h6 x hx ⟨h7, h8⟩
      rcases Int.units_eq_one_or s with rfl | rfl
      · rcases h7.lt_or_eq with h9 | h9
        · obtain ⟨z, hz, hzb⟩ := hσ₁.exists_eq hP₁ (x := x) h9
          rw [(H.isPart 1).injective (hz.trans hx)] at hzb
          rw [hzb] at h6
          exact h8.not_gt h6
        · obtain ⟨z, hz, hzb⟩ := hσ₂.exists_eq hP₂ (x := x) (h9.symm.trans_lt h2)
          rcases H.eq_or_eq y z (hz.trans hx) with ⟨h10, -⟩ | ⟨-, h10⟩
          · exact h6.not_gt h10
          · have h11 := congrArg norm ((congrArg Prod.fst hzb).symm.trans (congrArg Prod.fst h10))
            rw [lt_div_iff₀ hq] at hy₂
            simp only [norm_inv, norm_mul, hn, hdiv, ← h9, div_div_cancel₀ hq.ne'] at h11
            have h12 : q * ‖(K.planeBase h₀ y).1‖ = ρ⁻¹ := by rw [h11, inv_inv]
            linarith
      · rcases h8.lt_or_eq with h9 | h9
        · obtain ⟨z, hz, hzb⟩ := hσ₂.exists_eq hP₂ (x := x) h9
          rw [(H.isPart (-1)).injective (hz.trans hx)] at hzb
          rw [hzb, hdiv, lt_div_iff₀ ((div_pos hq hρ).trans_le h7), ← lt_div_iff₀' hρ] at h6
          exact h7.not_gt h6
        · obtain ⟨z, hz, hzb⟩ := hσ₁.exists_eq hP₁ (x := x) (h2.trans_eq h9.symm)
          have h10 : ‖(K.planeBase h₀ z).1‖ = ρ := by rw [hzb, id, h9]
          rcases H.eq_or_eq z y (hx.symm.trans hz.symm) with ⟨h11, -⟩ | ⟨h11, -⟩
          · exact h11.ne h10
          · linarith
    · intro h6
      by_contra! h7
      have h8 : ‖(K.planeBase h₀ y).1‖ < ρ⁻¹ := by linarith
      rcases Int.units_eq_one_or s with rfl | rfl
      · obtain ⟨x, hx, hxb⟩ := hσ₁.exists_eq_copy hσ (H.isPart 1) hP₁
          (H.mem_innerEdge hO (planeBase_mem y) h8).1 hy₁ rfl
        exact h6 x hx (by rw [hxb]; exact ⟨hy₁.le, h7⟩)
      · obtain ⟨-, h9, h10, h11⟩ := H.mem_innerEdge hO (planeBase_mem y) h8
        obtain ⟨x, hx, hxb⟩ := hσ₂.exists_eq_copy hσ (H.isPart (-1)) hP₂ h9 h10 h11
        refine h6 x hx ?_
        rw [hxb, hdiv]
        exact ⟨div_le_div_of_nonneg_left hq.le ((div_pos hq hρ).trans hy₁) h7, hdiv ▸ h10.le⟩
  have hE : IsOpen {w : ℂ | ρ < ‖w‖ ∧ ‖w‖ < ρ⁻¹} := (isOpen_lt continuous_const
    continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hσC : CarriesPlane σ X.complexField ({w | ρ < ‖w‖} ∪ {w | ‖w‖ < q / ρ}) := by
    refine (hσ₁.carriesPlane (H.isPart 1) (E := ⟨_, hE⟩) (H.carriesPlane 1) fun w hw hw' =>
      ⟨h2.trans hw', hw', ((hO w).1 hw).2.1⟩).union (hσ₂.carriesPlane (H.isPart (-1)) (E := ⟨_, hE⟩)
        (H.carriesPlane (-1)) fun w hw hw' => ⟨lt_trans hw' h2, ?_⟩) hσ
      (isOpen_lt continuous_const continuous_norm) (isOpen_lt continuous_norm continuous_const)
      (disjoint_left.2 fun w h6 h7 => lt_asymm (h2.trans h6) h7)
    have h6 := ((hO w).1 hw).1
    have h7 : 0 < ‖w‖ := (mul_pos hq hρ).trans h6
    show ρ < ‖(q / w : ℂ)‖ ∧ ‖(q / w : ℂ)‖ < ρ⁻¹
    rw [hdiv, lt_div_iff₀ h7, div_lt_iff₀ h7, inv_mul_eq_div, lt_div_iff₀ hρ]
    exact ⟨(lt_div_iff₀' hρ).1 hw', h6⟩
  obtain ⟨Y, g, hg, hgs, hgC, hgσ, hgτ⟩ := H.exists_carriesPlane hX (h := h) (σ := σ)
    (C := {w | q / ρ ≤ ‖w‖ ∧ ‖w‖ ≤ ρ}) (A := ⟨_, hA₀⟩) (w₀ := -1) (by
      convert isPreconnected_annulus_diff (mul_pos hq hρ) (inv_pos.2 hρ) (F := {1, (q : ℂ)}) (by
        rintro w (rfl | rfl)
        exacts [by simp, by rw [hn]]) using 1
      ext w
      simpa [not_or] using hO w) hσ
    ((isCompact_closedBall (0 : ℂ) ρ).of_isClosed_subset ((isClosed_le continuous_const
      continuous_norm).inter (isClosed_le continuous_norm continuous_const)) fun w hw => by
        simpa using hw.2)
    (fun w ⟨h6, h7⟩ => (hO w).2 ⟨by linarith, by linarith, fun h => by
      rw [h, norm_one] at h7
      linarith, fun h => by
      rw [h, hn] at h6
      linarith⟩)
    ((hO _).2 ⟨by simp; linarith [H.radius_lt_one], by simpa using h4, by norm_num, fun h => by
      have := congrArg Complex.re h
      simp at this
      linarith⟩) (fun h => by
      have := h.2
      simp at this
      linarith [H.radius_lt_one])
    (hσC.mono fun w hw => (lt_or_ge ρ ‖w‖).imp_right fun h6 => not_le.1 fun h7 => hw ⟨h7, h6⟩) (by
      convert isPreconnected_annulus_diff hρ (div_pos hρ hq) (F := {1}) (by
        rintro w rfl
        simp) using 1
      ext w
      show w ∈ O ∧ ρ < ‖w‖ ↔ _
      rw [H.mem_iff]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h2.trans h.1, h.2⟩, h.1⟩⟩)
    (fun w hw => hw.1) (fun w hw h6 _ => ⟨hw, h6⟩) (fun x hx => hCσ x hx.1 hx.2)
    fun s y => (and_iff_right (planeBase_mem y)).trans (hCχ s y)
  exact ⟨Y, g, g ∘ σ, hg, hgs, hgC, hg.comp hσ, hgσ, hσ₁.map g, hσ₂.map g⟩

/-- **The complex structure along the edge at infinity.** -/
theorem exists_outer_carriesPlane (hX : X.IsConnected)
    (hχ : ∀ s, CarriesPlane (χ s) X.complexField {w | ‖w‖ < ρ⁻¹})
    (h : IsPlaneLabelling ![fun w => (1 - w) * (1 - q * w), fun w => w] O₁)
    (hO : ∀ w, w ∈ O₁ ↔ √q < ‖w‖ ∧ ‖w‖ < (q * √q)⁻¹ ∧ w ≠ 1 ∧ w ≠ (q : ℂ)⁻¹) :
    ∃ (Y : TwistedSpace) (g : X.toPiece → Y.toPiece) (τ : K.planePiece h → Y.toPiece),
      Piece.IsPart g ∧ Function.Surjective g ∧
      (∃ C, IsCompact C ∧ ∀ x ∉ C, Piece.IsRotationAt g x) ∧
      Piece.IsPart τ ∧ Piece.CarriesField τ (fun x => normalField K.normal (K.planeBase h x).2)
        Y.complexField ∧ IsPlaneCopy τ (g ∘ χ 1) id {w | ‖w‖ < ρ / q} ∧
      IsPlaneCopy τ (g ∘ χ (-1)) (fun w => (q * w)⁻¹) {w | ρ⁻¹ < ‖w‖} ∧
      ∀ {F : Fin 2 → ℂ → ℂ} {O' : Opens ℂ} {h' : IsPlaneLabelling F O'}
        {σ : K.planePiece h' → X.toPiece}, Piece.IsPart σ → Piece.CarriesField σ
          (fun x => normalField K.normal (K.planeBase h' x).2) X.complexField →
        (∀ x, ∃ s y, χ s y = σ x ∧ ‖(K.planeBase h₀ y).1‖ < ρ⁻¹) → Piece.CarriesField (g ∘ σ)
          (fun x => normalField K.normal (K.planeBase h' x).2) Y.complexField := by
  have hq := H.pos
  have hρ := H.radius_pos
  have hρ1 := H.radius_lt_one
  obtain ⟨h1, h2, h3, h4, h5⟩ := H.bounds
  have hn : ‖(q : ℂ)‖ = q := by rw [Complex.norm_real, Real.norm_of_nonneg hq.le]
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq.ne'
  obtain ⟨e, he, heq⟩ : ∃ e : ℝ, 0 < e ∧ e ^ 2 = q := ⟨√q, Real.sqrt_pos.2 hq, Real.sq_sqrt hq.le⟩
  have he' : √q = e := by rw [← heq, Real.sqrt_sq he.le]
  have heρ : e < ρ := lt_of_pow_lt_pow_left₀ 2 hρ.le (heq ▸ H.lt_sq)
  obtain ⟨τ, hτ, hτ₁, hτ₂⟩ := H.exists_outerEdge h hO
  rw [he'] at hO
  have hP₁ : IsOpen {w : ℂ | ‖w‖ < ρ / q} := isOpen_lt continuous_norm continuous_const
  have hP₂ : IsOpen {w : ℂ | ρ⁻¹ < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hinv : ∀ {w : ℂ}, ‖(q * w : ℂ)⁻¹‖ = (q * ‖w‖)⁻¹ := fun {w} => by
    rw [norm_inv, norm_mul, hn]
  -- the middle of the edge
  have hCO : ∀ w : ℂ, ρ⁻¹ ≤ ‖w‖ → ‖w‖ ≤ ρ / q → w ∈ O₁ := fun w h6 h7 =>
    (hO w).2 ⟨by linarith, h7.trans_lt (by
      rw [mul_inv, ← div_eq_inv_mul]
      exact div_lt_div_of_pos_right (hρ1.trans ((one_lt_inv₀ he).2 (heρ.trans hρ1))) hq),
      fun h => by
      rw [h, norm_one] at h6
      linarith, fun h => by
      rw [h, norm_inv, hn, inv_eq_one_div] at h7
      exact hρ1.not_ge ((div_le_div_iff_of_pos_right hq).1 h7)⟩
  have hCτ : ∀ x, ρ⁻¹ ≤ ‖(K.planeBase h x).1‖ → ‖(K.planeBase h x).1‖ ≤ ρ / q →
      ∃ s y, χ s y = τ x := fun x h6 h7 => by
    rcases h7.lt_or_eq with h8 | h8
    · obtain ⟨y, hy, -⟩ := hτ₁.exists_eq hP₁ (x := x) h8
      exact ⟨_, y, hy⟩
    · obtain ⟨y, hy, -⟩ := hτ₂.exists_eq hP₂ (x := x) (h5.trans_eq h8.symm)
      exact ⟨_, y, hy⟩
  have hCχ : ∀ s y, ‖(K.planeBase h₀ y).1‖ < ρ⁻¹ ↔ ∀ x, τ x = χ s y →
      ¬(ρ⁻¹ ≤ ‖(K.planeBase h x).1‖ ∧ ‖(K.planeBase h x).1‖ ≤ ρ / q) := fun s y => by
    obtain ⟨hy₁, hy₂, hy₃⟩ := (H.mem_iff _).1 (planeBase_mem y)
    constructor
    · rintro h6 x hx ⟨h7, h8⟩
      rcases Int.units_eq_one_or s with rfl | rfl
      · rcases h8.lt_or_eq with h9 | h9
        · obtain ⟨z, hz, hzb⟩ := hτ₁.exists_eq hP₁ (x := x) h9
          rw [(H.isPart 1).injective (hz.trans hx)] at hzb
          rw [hzb] at h6
          exact h7.not_gt h6
        · obtain ⟨z, hz, hzb⟩ := hτ₂.exists_eq hP₂ (x := x) (h5.trans_eq h9.symm)
          rcases H.eq_or_eq y z (hz.trans hx) with ⟨-, h10⟩ | ⟨h10, -⟩
          · have h11 := congrArg norm ((congrArg Prod.fst hzb).symm.trans (congrArg Prod.fst h10))
            rw [hinv, h9, mul_div_cancel₀ _ hq.ne', norm_div, hn] at h11
            linarith [(div_lt_comm₀ hρ ((div_pos hq hρ).trans hy₁)).1 hy₁]
          · exact h6.not_gt h10
      · rcases h7.lt_or_eq with h9 | h9
        · obtain ⟨z, hz, hzb⟩ := hτ₂.exists_eq hP₂ (x := x) h9
          rw [(H.isPart (-1)).injective (hz.trans hx)] at hzb
          rw [hzb, hinv] at h6
          exact h6.not_ge (inv_anti₀ (mul_pos hq ((inv_pos.2 hρ).trans h9))
            ((le_div_iff₀' hq).1 h8))
        · obtain ⟨z, hz, hzb⟩ := hτ₁.exists_eq hP₁ (x := x) (h9.symm.trans_lt h5)
          have h10 : ‖(K.planeBase h₀ z).1‖ = ρ⁻¹ := by rw [hzb, id, h9]
          rcases H.eq_or_eq z y (hx.symm.trans hz.symm) with ⟨h11, -⟩ | ⟨h11, -⟩
          · linarith
          · exact h11.ne' h10
    · intro h6
      by_contra! h7
      rcases Int.units_eq_one_or s with rfl | rfl
      · obtain ⟨x, hx, hxb⟩ := hτ₁.exists_eq_copy hτ (H.isPart 1) hP₁ (hCO _ h7 hy₂.le) hy₂ rfl
        exact h6 x hx (by rw [hxb]; exact ⟨h7, hy₂.le⟩)
      · have h8 : 0 < ‖(K.planeBase h₀ y).1‖ := (inv_pos.2 hρ).trans_le h7
        have h9 : ρ⁻¹ < ‖(q * (K.planeBase h₀ y).1 : ℂ)⁻¹‖ := by
          rw [hinv]
          exact inv_strictAnti₀ (mul_pos hq h8) ((lt_div_iff₀' hq).1 hy₂)
        have h10 : ‖(q * (K.planeBase h₀ y).1 : ℂ)⁻¹‖ ≤ ρ / q := by
          rw [hinv, ← inv_div, div_eq_mul_inv]
          exact inv_anti₀ (mul_pos hq (inv_pos.2 hρ)) (mul_le_mul_of_nonneg_left h7 hq.le)
        obtain ⟨x, hx, hxb⟩ := hτ₂.exists_eq_copy hτ (H.isPart (-1)) hP₂ (hCO _ h9.le h10) h9
          (by rw [mul_inv, inv_inv, inv_mul_cancel_left₀ hq0])
        exact h6 x hx (by rw [hxb]; exact ⟨h9.le, h10⟩)
  have hA₀ : IsOpen {w : ℂ | w ∈ O ∧ ‖w‖ < ρ⁻¹} :=
    O.2.inter (isOpen_lt continuous_norm continuous_const)
  have hE : IsOpen {w : ℂ | ‖w‖ < ρ⁻¹} := isOpen_lt continuous_norm continuous_const
  have hσC : CarriesPlane τ X.complexField ({w | ‖w‖ < ρ⁻¹} ∪ {w | ρ / q < ‖w‖}) := by
    refine (hτ₁.carriesPlane (H.isPart 1) (E := ⟨_, hE⟩) (hχ 1) fun w hw hw' =>
      ⟨lt_trans hw' h5, hw'⟩).union (hτ₂.carriesPlane (H.isPart (-1)) (E := ⟨_, hE⟩)
        (hχ (-1)) fun w hw hw' => ⟨h5.trans hw', ?_⟩) hτ hE
      (isOpen_lt continuous_const continuous_norm)
      (disjoint_left.2 fun w h6 h7 => lt_asymm (h5.trans h7) h6)
    show ‖(q * w : ℂ)⁻¹‖ < ρ⁻¹
    rw [hinv]
    exact inv_strictAnti₀ hρ ((div_lt_iff₀' hq).1 hw')
  obtain ⟨Y, g, hg, hgs, hgC, hgτ, hgσ⟩ := H.exists_carriesPlane hX (h := h) (σ := τ)
    (C := {w | ρ⁻¹ ≤ ‖w‖ ∧ ‖w‖ ≤ ρ / q}) (A := ⟨_, hA₀⟩) (w₀ := -1) (by
      convert isPreconnected_annulus_diff he (inv_pos.2 (mul_pos hq he)) (F := {1, (q : ℂ)⁻¹}) (by
        rintro w (rfl | rfl)
        exacts [by simp, by rw [norm_inv, hn, Complex.ofReal_inv]]) using 1
      ext w
      simpa [not_or] using hO w) hτ
    ((isCompact_closedBall (0 : ℂ) (ρ / q)).of_isClosed_subset ((isClosed_le continuous_const
      continuous_norm).inter (isClosed_le continuous_norm continuous_const)) fun w hw => by
        simpa using hw.2)
    (fun w hw => hCO w hw.1 hw.2)
    ((hO _).2 ⟨by simp; linarith, by
      rw [norm_neg, norm_one]
      exact (one_lt_inv₀ (mul_pos hq he)).2 (by nlinarith), by norm_num, fun h => by
      have h6 := congrArg Complex.re h
      rw [← Complex.ofReal_inv, Complex.ofReal_re] at h6
      simp at h6
      linarith [inv_pos.2 hq]⟩) (fun h6 => by
      have h7 := h6.1
      rw [norm_neg, norm_one] at h7
      linarith)
    (hσC.mono fun w hw => (lt_or_ge ‖w‖ ρ⁻¹).imp_right fun h6 => not_le.1 fun h7 => hw ⟨h6, h7⟩) (by
      convert isPreconnected_annulus_diff (div_pos hq hρ) (inv_pos.2 hρ) (F := {1}) (by
        rintro w rfl
        simp) using 1
      ext w
      show w ∈ O ∧ ‖w‖ < ρ⁻¹ ↔ _
      rw [H.mem_iff]
      exact ⟨fun h => ⟨h.1.1, h.2, h.1.2.2⟩, fun h => ⟨⟨h.1, h.2.1.trans h5, h.2.2⟩, h.2.1⟩⟩)
    (fun w hw => hw.1) (fun w hw _ h6 => ⟨hw, h6⟩) (fun x hx => hCτ x hx.1 hx.2)
    fun s y => (and_iff_right (planeBase_mem y)).trans (hCχ s y)
  refine ⟨Y, g, g ∘ τ, hg, hgs, hgC, hg.comp hτ, hgτ, hτ₁.map g, hτ₂.map g, fun hσ hσ' hσχ => ?_⟩
  refine (hgσ hσ (carriesPlane_of_carriesField hσ' hσ univ) fun x y _ hxy => ?_).carriesField
    (hg.comp hσ)
  obtain ⟨s, z, hz, hzx⟩ := hσχ x
  exact (hCχ s z).1 hzx y (hxy.trans hz.symm)

/-- **A double is a ring** if both unions have the complex structure of the product. -/
theorem isRing_of_isPlaneCopy
    {h : IsPlaneLabelling ![fun w => (1 - w) * (1 - q / w), fun w => w] O₁}
    (hO : ∀ w, w ∈ O₁ ↔ q * ρ < ‖w‖ ∧ ‖w‖ < ρ⁻¹ ∧ w ≠ 1 ∧ w ≠ q) {σ : K.planePiece h → X.toPiece}
    (hσ : Piece.IsPart σ) (hσ' : Piece.CarriesField σ
      (fun x => normalField K.normal (K.planeBase h x).2) X.complexField)
    (hσ₁ : IsPlaneCopy σ (χ 1) id {w | q / ρ < ‖w‖})
    (hσ₂ : IsPlaneCopy σ (χ (-1)) (fun w => q / w) {w | ‖w‖ < ρ})
    {h' : IsPlaneLabelling ![fun w => (1 - w) * (1 - q * w), fun w => w] O₂}
    (hO' : ∀ w, w ∈ O₂ ↔ √q < ‖w‖ ∧ ‖w‖ < (q * √q)⁻¹ ∧ w ≠ 1 ∧ w ≠ (q : ℂ)⁻¹)
    {τ : K.planePiece h' → X.toPiece} (hτ : Piece.IsPart τ) (hτ' : Piece.CarriesField τ
      (fun x => normalField K.normal (K.planeBase h' x).2) X.complexField)
    (hτ₁ : IsPlaneCopy τ (χ 1) id {w | ‖w‖ < ρ / q})
    (hτ₂ : IsPlaneCopy τ (χ (-1)) (fun w => (q * w)⁻¹) {w | ρ⁻¹ < ‖w‖}) : K.IsRing X σ τ ρ := by
  have hq := H.pos
  have hρ := H.radius_pos
  have hρ1 := H.radius_lt_one
  obtain ⟨h1, h2, h3, h4, h5⟩ := H.bounds
  have hn : ‖(q : ℂ)‖ = q := by rw [Complex.norm_real, Real.norm_of_nonneg hq.le]
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq.ne'
  have he : 0 < √q := Real.sqrt_pos.2 hq
  have hee : √q * √q = q := Real.mul_self_sqrt hq.le
  have heρ : √q < ρ := (Real.sqrt_lt' hρ).2 H.lt_sq
  have hqe : q / ρ < √q := by
    rw [div_lt_iff₀ hρ]
    nlinarith
  have hρe : ρ⁻¹ < (q * √q)⁻¹ := inv_strictAnti₀ (mul_pos hq he) (by nlinarith)
  refine ⟨hq, H.lt_sq, hρ, hρ1, hO, hO', hσ, hτ, hσ', hτ', fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · obtain ⟨h6, h7, h8, h9⟩ := (hO _).1 (planeBase_mem x)
    obtain ⟨z, hz, hzb⟩ := hσ₁.exists_eq (isOpen_lt continuous_const continuous_norm) (x := x)
      (hqe.trans hx)
    obtain ⟨y, hy, hyb⟩ := hτ₁.exists_eq_copy hτ (H.isPart 1)
      (isOpen_lt continuous_norm continuous_const) (w := (K.planeBase h x).1) ((hO' _).2 ⟨hx,
        h7.trans hρe, h8, fun h => by
        rw [h, norm_inv, hn] at h7
        linarith [(inv_lt_inv₀ hq hρ).1 h7]⟩) (h7.trans h5) (y := z) (by rw [hzb])
    exact ⟨y, hy.trans hz, by rw [hyb, hzb]⟩
  · obtain ⟨h6, h7, h8, h9⟩ := (hO _).1 (planeBase_mem x)
    obtain ⟨z, hz, hzb⟩ := hσ₂.exists_eq (isOpen_lt continuous_norm continuous_const) (x := x)
      (hx.trans heρ)
    have h10 : ‖(K.planeBase h x).1 / (q : ℂ) ^ 2‖ = ‖(K.planeBase h x).1‖ / q ^ 2 := by
      rw [norm_div, norm_pow, hn]
    have h11 : ρ⁻¹ < ‖(K.planeBase h x).1 / (q : ℂ) ^ 2‖ := by
      rw [h10, lt_div_iff₀ (by positivity), inv_mul_eq_div, div_lt_iff₀ hρ]
      nlinarith [H.lt_sq]
    obtain ⟨y, hy, hyb⟩ := hτ₂.exists_eq_copy hτ (H.isPart (-1))
      (isOpen_lt continuous_const continuous_norm) (w := (K.planeBase h x).1 / (q : ℂ) ^ 2)
      ((hO' _).2 ⟨by linarith, by
        rw [h10, div_lt_iff₀ (by positivity)]
        refine hx.trans_eq ?_
        rw [inv_mul_eq_div, eq_div_iff (mul_pos hq he).ne', mul_left_comm, hee, sq], fun h => by
        rw [h, norm_one] at h11
        linarith, fun h => h9 (by
        rw [(div_eq_iff (pow_ne_zero 2 hq0)).1 h, sq, inv_mul_cancel_left₀ hq0])⟩) h11 (y := z) (by
          rw [hzb]
          show (q * ((K.planeBase h x).1 / (q : ℂ) ^ 2))⁻¹ = q / (K.planeBase h x).1
          rw [mul_div_left_comm, sq, div_mul_cancel_left₀ hq0, ← div_eq_mul_inv, inv_div])
    exact ⟨y, hy.trans hz, by rw [hyb, hzb]⟩
  · rintro ⟨y, hy⟩
    obtain ⟨z, hz, hzb⟩ := hσ₁.exists_eq (isOpen_lt continuous_const continuous_norm) (x := x)
      (hqe.trans_eq hx.symm)
    obtain ⟨h6, h7, -⟩ := (hO' _).1 (planeBase_mem y)
    rcases lt_or_ge ‖(K.planeBase h' y).1‖ (ρ / q) with h8 | h8
    · obtain ⟨z', hz', hzb'⟩ := hτ₁.exists_eq (isOpen_lt continuous_norm continuous_const)
        (x := y) h8
      rw [(H.isPart 1).injective (hz'.trans (hy.trans hz.symm)), hzb] at hzb'
      have h9 : (K.planeBase h x).1 = (K.planeBase h' y).1 := congrArg Prod.fst hzb'
      rw [← h9, hx] at h6
      exact h6.false
    · obtain ⟨z', hz', hzb'⟩ := hτ₂.exists_eq (isOpen_lt continuous_const continuous_norm)
        (x := y) (h5.trans_le h8)
      rcases H.eq_or_eq z z' (hz'.trans (hy.trans hz.symm)) with ⟨-, h9⟩ | ⟨h9, -⟩
      · have h10 := congrArg norm ((congrArg Prod.fst hzb').symm.trans (congrArg Prod.fst h9))
        rw [hzb] at h10
        simp only [id, norm_div, norm_inv, norm_mul, hn, hx] at h10
        rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff hq.ne', mul_right_comm] at h10
        refine h7.ne (eq_inv_of_mul_eq_one_left (mul_left_cancel₀ hq.ne' ?_))
        linear_combination √q * h10 + hee
      · rw [hzb, id, hx] at h9
        linarith

/-- **Doubles are rings**, after a change of the complex structure along the edges. -/
theorem exists_isRing (hX : X.IsConnected)
    (h : IsPlaneLabelling ![fun w => (1 - w) * (1 - q / w), fun w => w] O₁)
    (hO : ∀ w, w ∈ O₁ ↔ q * ρ < ‖w‖ ∧ ‖w‖ < ρ⁻¹ ∧ w ≠ 1 ∧ w ≠ q)
    (h' : IsPlaneLabelling ![fun w => (1 - w) * (1 - q * w), fun w => w] O₂)
    (hO' : ∀ w, w ∈ O₂ ↔ √q < ‖w‖ ∧ ‖w‖ < (q * √q)⁻¹ ∧ w ≠ 1 ∧ w ≠ (q : ℂ)⁻¹) :
    ∃ (Y : TwistedSpace) (g : X.toPiece → Y.toPiece) (σ : K.planePiece h → Y.toPiece)
      (τ : K.planePiece h' → Y.toPiece), Piece.IsPart g ∧ Function.Surjective g ∧
      (∃ C, IsCompact C ∧ ∀ x ∉ C, Piece.IsRotationAt g x) ∧ K.IsDouble Y (fun s => g ∘ χ s) q ρ ∧
      K.IsRing Y σ τ ρ ∧ IsPlaneCopy σ (g ∘ χ 1) id {w | q / ρ < ‖w‖} ∧
      IsPlaneCopy σ (g ∘ χ (-1)) (fun w => q / w) {w | ‖w‖ < ρ} := by
  obtain ⟨Y, g, σ, hg, hgs, ⟨C, hC, hgC⟩, hσ, hσ', hσ₁, hσ₂⟩ := H.exists_inner_carriesPlane hX h hO
  have h1 := H.carriesPlane_of_isPlaneCopy (χ' := fun s => g ∘ χ s) hO hσ hσ' hσ₁ hσ₂
  have H₁ := H.map hg hgs fun s => (h1 s).mono fun w hw => hw.2
  obtain ⟨Z, f, τ, hf, hfs, ⟨D, hD, hfD⟩, hτ, hτ', hτ₁, hτ₂, hfσ⟩ :=
    H₁.exists_outer_carriesPlane ((hg.isConnected_iff hgs).1 hX) h1 h' hO'
  have h2 : Piece.CarriesField (f ∘ σ) _ _ := hfσ hσ hσ' fun x => by
    obtain ⟨h3, h4, -⟩ := (hO _).1 (planeBase_mem x)
    have h5 : 0 < ‖(K.planeBase h x).1‖ := (mul_pos H.pos H.radius_pos).trans h3
    rcases lt_or_ge (q / ρ) ‖(K.planeBase h x).1‖ with h6 | h6
    · obtain ⟨y, hy, hyb⟩ := hσ₁.exists_eq (isOpen_lt continuous_const continuous_norm) (x := x) h6
      exact ⟨1, y, hy, by rwa [hyb]⟩
    · obtain ⟨y, hy, hyb⟩ := hσ₂.exists_eq (isOpen_lt continuous_norm continuous_const) (x := x)
        (h6.trans_lt H.bounds.2.1)
      refine ⟨-1, y, hy, ?_⟩
      rw [hyb, norm_div, Complex.norm_real, Real.norm_of_nonneg H.pos.le, div_lt_iff₀ h5,
        inv_mul_eq_div, lt_div_iff₀ H.radius_pos]
      exact h3
  have H₂ := H.map (hf.comp hg) (hfs.comp hgs) fun s =>
    (H.carriesPlane_of_isPlaneCopy (χ' := fun s => (f ∘ g) ∘ χ s) hO (hf.comp hσ) h2 (hσ₁.map f)
      (hσ₂.map f) s).mono fun w hw => hw.2
  exact ⟨Z, f ∘ g, f ∘ σ, τ, hf.comp hg, hfs.comp hgs, ⟨C ∪ g ⁻¹' D, hC.union
    ((hg.isOpenEmbedding.isInducing.isCompact_preimage_iff (by simp [hgs.range_eq])).2 hD),
    fun x hx => (hfD _ fun h => hx (.inr h)).comp hf hg (hgC x fun h => hx (.inl h))⟩, H₂,
    H₂.isRing_of_isPlaneCopy hO (hf.comp hσ) h2 (hσ₁.map f) (hσ₂.map f) hO' hτ hτ' hτ₁ hτ₂,
    hσ₁.map f, hσ₂.map f⟩

/-- The double is connected without the middle circle of an edge. -/
theorem isConnected_compl_circle
    {h : IsPlaneLabelling ![fun w => (1 - w) * (1 - q / w), fun w => w] O₁}
    (hO : ∀ w, w ∈ O₁ ↔ q * ρ < ‖w‖ ∧ ‖w‖ < ρ⁻¹ ∧ w ≠ 1 ∧ w ≠ q) {σ : K.planePiece h → X.toPiece}
    (hσ : Piece.IsPart σ) (hσ₁ : IsPlaneCopy σ (χ 1) id {w | q / ρ < ‖w‖})
    (hσ₂ : IsPlaneCopy σ (χ (-1)) (fun w => q / w) {w | ‖w‖ < ρ}) {V : Opens X.toPiece}
    (hV : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V)
    (hVσ : ∀ y, y ∈ V ↔ ∀ x, σ x = y → ‖(K.planeBase h x).1‖ ≠ √q) :
    (X.toPiece.restrict V hV).IsConnected := by
  have hq := H.pos
  have hρ := H.radius_pos
  have hρ1 := H.radius_lt_one
  obtain ⟨h1, h2, h3, h4, h5⟩ := H.bounds
  have he : 0 < √q := Real.sqrt_pos.2 hq
  have heρ : √q < ρ := (Real.sqrt_lt' hρ).2 H.lt_sq
  have hqe : q / ρ < √q := by
    rw [div_lt_iff₀ hρ]
    nlinarith [Real.mul_self_sqrt hq.le]
  have hP₁ : IsOpen {w : ℂ | q / ρ < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hP₂ : IsOpen {w : ℂ | ‖w‖ < ρ} := isOpen_lt continuous_norm continuous_const
  have hdiv : ∀ {w : ℂ}, ‖(q : ℂ) / w‖ = q / ‖w‖ := fun {w} => by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hq.le]
  have hA₀ : IsOpen {w : ℂ | w ∈ O ∧ √q < ‖w‖} :=
    O.2.inter (isOpen_lt continuous_const continuous_norm)
  refine H.isConnected_restrict (A := ⟨_, hA₀⟩) ?_ (fun w hw => hw.1)
    (fun w hw h6 _ => ⟨hw, heρ.trans h6⟩) hV (fun s x hx => (hVσ _).2 fun z hz h6 => ?_)
    (fun s x hx => ?_) fun y hy => ?_
  · convert isPreconnected_annulus_diff he (div_pos hρ hq) (F := {1}) (by
      rintro w rfl
      simp) using 1
    ext w
    show w ∈ O ∧ √q < ‖w‖ ↔ _
    rw [H.mem_iff]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hqe.trans h.1, h.2⟩, h.1⟩⟩
  · have h7 : √q < ‖(K.planeBase h₀ x).1‖ := hx.2
    rcases Int.units_eq_one_or s with rfl | rfl
    · obtain ⟨y, hy, hyb⟩ := hσ₁.exists_eq hP₁ (x := z) (hqe.trans_eq h6.symm)
      rw [← (H.isPart 1).injective (hy.trans hz), hyb, id, h6] at h7
      exact h7.false
    · obtain ⟨y, hy, hyb⟩ := hσ₂.exists_eq hP₂ (x := z) (h6.trans_lt heρ)
      rw [← (H.isPart (-1)).injective (hy.trans hz), hyb, hdiv, h6, Real.div_sqrt] at h7
      exact h7.false
  · rcases lt_or_ge √q ‖(K.planeBase h₀ x).1‖ with h6 | h6
    · exact ⟨s, x, rfl, planeBase_mem x, h6⟩
    have h7 : 0 < ‖(K.planeBase h₀ x).1‖ :=
      (div_pos hq hρ).trans ((H.mem_iff _).1 (planeBase_mem x)).1
    have h8 : √q ≤ q / ‖(K.planeBase h₀ x).1‖ := by
      rw [le_div_iff₀ h7]
      exact (mul_le_mul_of_nonneg_left h6 he.le).trans_eq (Real.mul_self_sqrt hq.le)
    obtain ⟨h9, h10, h11, h12⟩ := H.mem_innerEdge hO (planeBase_mem x) (by linarith)
    rcases Int.units_eq_one_or s with rfl | rfl
    · obtain ⟨z, hz, hzb⟩ := hσ₁.exists_eq_copy hσ (H.isPart 1) hP₁ h9
        ((H.mem_iff _).1 (planeBase_mem x)).1 rfl
      obtain ⟨y, hy, hyb⟩ := hσ₂.exists_eq hP₂ (x := z) (by rw [hzb]; exact h6.trans_lt heρ)
      refine ⟨-1, y, hy.trans hz, planeBase_mem y, ?_⟩
      rw [hyb, hzb, hdiv]
      refine h8.lt_of_ne fun h13 => (hVσ _).1 hx z hz ?_
      rw [eq_div_iff h7.ne'] at h13
      rw [hzb]
      exact mul_left_cancel₀ he.ne' (h13.trans (Real.mul_self_sqrt hq.le).symm)
    · obtain ⟨z, hz, hzb⟩ := hσ₂.exists_eq_copy hσ (H.isPart (-1)) hP₂ h10 h11 h12
      obtain ⟨y, hy, hyb⟩ := hσ₁.exists_eq hP₁ (x := z) (by
        rw [hzb]
        exact hqe.trans_le (h8.trans_eq hdiv.symm))
      refine ⟨1, y, hy.trans hz, planeBase_mem y, ?_⟩
      rw [hyb, hzb, id, hdiv]
      exact h8.lt_of_ne fun h13 => (hVσ _).1 hx z hz (by rw [hzb, hdiv, h13])
  · obtain ⟨z, hz, h6⟩ : ∃ z, σ z = y ∧ ‖(K.planeBase h z).1‖ = √q := by
      simpa using mt (hVσ y).2 hy
    obtain ⟨x, hx, -⟩ := hσ₁.exists_eq hP₁ (x := z) (hqe.trans_eq h6.symm)
    exact ⟨1, x, hx.trans hz⟩

end FurtherProofs.PropertyP.SurfaceNeck.IsDouble
